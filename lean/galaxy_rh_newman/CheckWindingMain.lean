/-
  CheckWindingMain.lean
  Native CLI executable (`check_winding_cert`) backed by the proved-sound
  `GalaxyRhNewman.computeWinding` and `GalaxyRhNewman.checkWindingLoop` verifier.

  Pure Init Lean 4.36.0: fast ByteArray `.wloop` wire-format parser,
  JSON result reporting, and built-in `--self-test` suite.
-/

import WindingCert

open GalaxyRhNewman

namespace CheckWindingCli

/-! ## Wire-Format Types -/

structure RectLoop where
  name : String
  t0 : String
  xLo : String
  xHi : String
  yLo : String
  yHi : String
  boxes : List ComplexBox
  boxCount : Nat
  deriving Repr, Inhabited

structure RectResult where
  name : String
  boxes : Nat
  winding : Option Int
  zeroFree : Bool
  deriving Repr

/-! ## Fast Pure `ByteArray` `.wloop` Parser -/

@[inline] private def isHspace (b : UInt8) : Bool :=
  b == 32 || b == 9 || b == 13 -- ' ', '\t', '\r'

@[inline] private def isLineEnd (b : UInt8) : Bool :=
  b == 10 -- '\n'

@[inline] private def isHash (b : UInt8) : Bool :=
  b == 35 -- '#'

@[inline] private def isDigit (b : UInt8) : Bool :=
  48 ≤ b && b ≤ 57 -- '0'..'9'

private def skipHspace (data : ByteArray) (start : Nat) : Nat := Id.run do
  let mut i := start
  let n := data.size
  while h : i < n do
    if isHspace (data[i]'h) then
      i := i + 1
    else
      break
  return i

private def skipToNextLine (data : ByteArray) (start : Nat) : Nat := Id.run do
  let mut i := start
  let n := data.size
  while h : i < n do
    let b := data[i]'h
    i := i + 1
    if isLineEnd b then
      break
  return i

private def scanTokenEnd (data : ByteArray) (start : Nat) : Nat := Id.run do
  let mut i := start
  let n := data.size
  while h : i < n do
    let b := data[i]'h
    if isHspace b || isLineEnd b then
      break
    i := i + 1
  return i

private def tokenEqAscii (data : ByteArray) (lo hi : Nat) (lit : ByteArray) : Bool := Id.run do
  if hi - lo != lit.size then
    return false
  let mut k := 0
  while h : k < lit.size do
    let idx := lo + k
    if hidx : idx < data.size then
      if data[idx]'hidx != lit[k]'h then
        return false
    else
      return false
    k := k + 1
  return true

private def sliceToString (data : ByteArray) (lo hi : Nat) : Except String String :=
  match String.fromUTF8? (data.extract lo hi) with
  | some s => .ok s
  | none => .error "invalid UTF-8 sequence in token"

private def parseNatSlice (data : ByteArray) (lo hi : Nat) : Option Nat := Id.run do
  if lo ≥ hi || hi > data.size then
    return none
  let mut i := lo
  let mut acc : Nat := 0
  while i < hi do
    if h2 : i < data.size then
      let b := data[i]'h2
      if !isDigit b then
        return none
      acc := acc * 10 + (b.toNat - 48)
      i := i + 1
    else
      return none
  return some acc

private def parseIntSlice (data : ByteArray) (lo hi : Nat) : Option Int :=
  if lo < hi then
    if h2 : lo < data.size then
      let b0 := data[lo]'h2
      if b0 == 45 then -- '-'
        (parseNatSlice data (lo + 1) hi).map fun n => -(Int.ofNat n)
      else if b0 == 43 then -- '+'
        (parseNatSlice data (lo + 1) hi).map Int.ofNat
      else
        (parseNatSlice data lo hi).map Int.ofNat
    else
      none
  else
    none

private def nextTokenOnLine (data : ByteArray) (pos : Nat) : Option (Nat × Nat × Nat) :=
  let lo := skipHspace data pos
  if h : lo < data.size then
    let b := data[lo]'h
    if isLineEnd b || isHash b then
      none
    else
      let hi := scanTokenEnd data lo
      some (lo, hi, hi)
  else
    none

private def expectEndOfLine (data : ByteArray) (pos lineNo : Nat) : Except String Nat :=
  let i := skipHspace data pos
  if h : i < data.size then
    let b := data[i]'h
    if isLineEnd b then
      .ok (i + 1)
    else if isHash b then
      .ok (skipToNextLine data i)
    else
      .error s!"line {lineNo}: unexpected trailing tokens"
  else
    .ok i

private def kwRect : ByteArray := "RECT".toUTF8
private def kwBox : ByteArray := "BOX".toUTF8
private def kwEnd : ByteArray := "END".toUTF8

private structure ActiveRect where
  name : String
  t0 : String
  xLo : String
  xHi : String
  yLo : String
  yHi : String
  boxesRev : List ComplexBox
  boxCount : Nat

private def finalizeRect (r : ActiveRect) : RectLoop :=
  { name := r.name
    t0 := r.t0
    xLo := r.xLo
    xHi := r.xHi
    yLo := r.yLo
    yHi := r.yHi
    boxes := r.boxesRev.reverse
    boxCount := r.boxCount }

/-- Parse `.wloop` wire format directly from raw `ByteArray`. -/
def parseWloopBytes (data : ByteArray) : Except String (Array RectLoop) := do
  let n := data.size
  let mut i : Nat := 0
  let mut lineNo : Nat := 1
  let mut rects : Array RectLoop := #[]
  let mut active : Option ActiveRect := none

  while i < n do
    let start := skipHspace data i
    if h : start < n then
      let b := data[start]'h
      if isLineEnd b then
        i := start + 1
        lineNo := lineNo + 1
      else if isHash b then
        i := skipToNextLine data start
        lineNo := lineNo + 1
      else
        let kwEndIdx := scanTokenEnd data start
        if tokenEqAscii data start kwEndIdx kwRect then
          -- Close any preceding open RECT block
          if let some cur := active then
            rects := rects.push (finalizeRect cur)
            active := none
          -- Parse 6 tokens: <name> <t0> <x_lo> <x_hi> <y_lo> <y_hi>
          let mut p := kwEndIdx
          let mut fields : Array String := #[]
          for _ in [:6] do
            match nextTokenOnLine data p with
            | none =>
              throw s!"line {lineNo}: RECT requires 6 fields (<name> <t0> <x_lo> <x_hi> <y_lo> <y_hi>)"
            | some (lo, hi, p') =>
              match sliceToString data lo hi with
              | .error msg => throw s!"line {lineNo}: {msg}"
              | .ok tok =>
                fields := fields.push tok
                p := p'
          let nextPos ← expectEndOfLine data p lineNo
          active := some
            { name := fields[0]!
              t0 := fields[1]!
              xLo := fields[2]!
              xHi := fields[3]!
              yLo := fields[4]!
              yHi := fields[5]!
              boxesRev := []
              boxCount := 0 }
          i := nextPos
          lineNo := lineNo + 1
        else if tokenEqAscii data start kwEndIdx kwBox then
          let some cur := active
            | throw s!"line {lineNo}: BOX outside RECT block"
          let parseIntTok (p : Nat) (label : String) : Except String (Int × Nat) :=
            match nextTokenOnLine data p with
            | none => .error s!"line {lineNo}: BOX missing {label}"
            | some (lo, hi, p') =>
              match parseIntSlice data lo hi with
              | some v => .ok (v, p')
              | none => .error s!"line {lineNo}: BOX invalid integer for {label}"
          let parseNatTok (p : Nat) (label : String) : Except String (Nat × Nat) :=
            match nextTokenOnLine data p with
            | none => .error s!"line {lineNo}: BOX missing {label}"
            | some (lo, hi, p') =>
              match parseNatSlice data lo hi with
              | some v => .ok (v, p')
              | none => .error s!"line {lineNo}: BOX invalid non-negative shift for {label}"
          let p0 := kwEndIdx
          let (reLoM, p1) ← parseIntTok p0 "re_lo_m"
          let (reLoS, p2) ← parseNatTok p1 "re_lo_s"
          let (reHiM, p3) ← parseIntTok p2 "re_hi_m"
          let (reHiS, p4) ← parseNatTok p3 "re_hi_s"
          let (imLoM, p5) ← parseIntTok p4 "im_lo_m"
          let (imLoS, p6) ← parseNatTok p5 "im_lo_s"
          let (imHiM, p7) ← parseIntTok p6 "im_hi_m"
          let (imHiS, p8) ← parseNatTok p7 "im_hi_s"
          let nextPos ← expectEndOfLine data p8 lineNo
          let box : ComplexBox :=
            { re := { lo := ⟨reLoM, reLoS⟩, hi := ⟨reHiM, reHiS⟩ }
              im := { lo := ⟨imLoM, imLoS⟩, hi := ⟨imHiM, imHiS⟩ } }
          active := some { cur with boxesRev := box :: cur.boxesRev, boxCount := cur.boxCount + 1 }
          i := nextPos
          lineNo := lineNo + 1
        else if tokenEqAscii data start kwEndIdx kwEnd then
          let some cur := active
            | throw s!"line {lineNo}: END without active RECT block"
          let nextPos ← expectEndOfLine data kwEndIdx lineNo
          rects := rects.push (finalizeRect cur)
          active := none
          i := nextPos
          lineNo := lineNo + 1
        else
          let kwStr := match sliceToString data start kwEndIdx with
            | .ok s => s
            | .error _ => "<binary>"
          throw s!"line {lineNo}: unknown directive '{kwStr}'"
    else
      break

  if let some cur := active then
    rects := rects.push (finalizeRect cur)

  return rects

/-! ## Minimal RFC-8259 JSON Formatting -/

private def hexDigit (n : Nat) : Char :=
  match n with
  | 0 => '0' | 1 => '1' | 2 => '2' | 3 => '3'
  | 4 => '4' | 5 => '5' | 6 => '6' | 7 => '7'
  | 8 => '8' | 9 => '9' | 10 => 'a' | 11 => 'b'
  | 12 => 'c' | 13 => 'd' | 14 => 'e' | _ => 'f'

private def jsonEscape (s : String) : String := Id.run do
  let mut out := "\""
  for c in s.toList do
    match c with
    | '"'  => out := out ++ "\\\""
    | '\\' => out := out ++ "\\\\"
    | '\n' => out := out ++ "\\n"
    | '\r' => out := out ++ "\\r"
    | '\t' => out := out ++ "\\t"
    | _ =>
      let code := c.toNat
      if code < 32 then
        out := out ++ "\\u00" ++
          String.singleton (hexDigit (code / 16)) ++
          String.singleton (hexDigit (code % 16))
      else
        out := out.push c
  return out ++ "\""

private def jsonOptInt : Option Int → String
  | none => "null"
  | some v => toString v

private def jsonBool : Bool → String
  | true => "true"
  | false => "false"

private def formatRectResultJson (r : RectResult) : String :=
  "{\"name\":" ++ jsonEscape r.name ++
  ",\"boxes\":" ++ toString r.boxes ++
  ",\"winding\":" ++ jsonOptInt r.winding ++
  ",\"zero_free\":" ++ jsonBool r.zeroFree ++ "}"

private def formatReportJson (status : String) (rectCount totalBoxes : Nat)
    (allZero : Bool) (results : Array RectResult) (errMsg : Option String := none) : String :=
  let resJson := "[" ++ String.intercalate "," (results.toList.map formatRectResultJson) ++ "]"
  let errPart := match errMsg with
    | none => ""
    | some msg => ",\"error\":" ++ jsonEscape msg
  "{\"status\":" ++ jsonEscape status ++
  errPart ++
  ",\"rectangles\":" ++ toString rectCount ++
  ",\"total_boxes\":" ++ toString totalBoxes ++
  ",\"all_zero_winding\":" ++ jsonBool allZero ++
  ",\"results\":" ++ resJson ++ "}"

/-! ## Verification Driver Calling Proved-Sound `WindingCert` Functions -/

def verifyRectangles (rects : Array RectLoop) :
    (Bool × Nat × Array RectResult) := Id.run do
  let mut results : Array RectResult := Array.mkEmpty rects.size
  let mut totalBoxes : Nat := 0
  let mut allZero : Bool := rects.size > 0
  for r in rects do
    -- Execute the exact proved-sound verifier functions from WindingCert
    let w := computeWinding r.boxes
    let zf := checkWindingLoop r.boxes
    totalBoxes := totalBoxes + r.boxCount
    if !zf then
      allZero := false
    results := results.push
      { name := r.name
        boxes := r.boxCount
        winding := w
        zeroFree := zf }
  return (allZero, totalBoxes, results)

/-! ## Built-in `--self-test` Suite -/

private def boxToWloopLine (b : ComplexBox) : String :=
  s!"BOX {b.re.lo.mant} {b.re.lo.shift} {b.re.hi.mant} {b.re.hi.shift} " ++
  s!"{b.im.lo.mant} {b.im.lo.shift} {b.im.hi.mant} {b.im.hi.shift}"

private def loopToWloopBlock (name : String) (boxes : List ComplexBox) (emitEnd : Bool) : String :=
  let header := s!"RECT {name} 0.20 0.0 10.0 0.25 4.0\n"
  let body := String.intercalate "\n" (boxes.map boxToWloopLine)
  let trailer := if emitEnd then "\nEND\n" else "\n"
  header ++ body ++ trailer

private def runSelfTest : IO UInt32 := do
  let mut passed : Nat := 0
  let mut total : Nat := 0
  let mut kernelOk : Bool := true
  let mut roundtripOk : Bool := true
  let mut negativeOk : Bool := true

  -- 1. Proved-sound kernel self-test loops
  let kChecks : List Bool :=
    [ computeWinding sampleZeroFreeLoop == some 0 && checkWindingLoop sampleZeroFreeLoop == true
    , computeWinding sampleZeroEnclosingLoop == some 1 && checkWindingLoop sampleZeroEnclosingLoop == false
    , computeWinding sampleCwZeroLoop == some (-1) && checkWindingLoop sampleCwZeroLoop == false
    , computeWinding sampleOppositeJumpLoop == none && checkWindingLoop sampleOppositeJumpLoop == false
    , computeWinding sampleOriginBoxLoop == none && checkWindingLoop sampleOriginBoxLoop == false
    , computeWinding sampleMalformedBoxLoop == none && checkWindingLoop sampleMalformedBoxLoop == false
    , computeWinding [] == none && checkWindingLoop [] == false
    ]
  for ok in kChecks do
    total := total + 1
    if ok then passed := passed + 1 else kernelOk := false

  -- 2. High-shift (128-bit dyadic) + mixed-shift parser round-trip test
  let hiShiftBoxE : ComplexBox :=
    ⟨⟨⟨1, 128⟩, ⟨3, 128⟩⟩, ⟨⟨-1, 64⟩, ⟨1, 64⟩⟩⟩
  let hiShiftBoxN : ComplexBox :=
    ⟨⟨⟨-1, 64⟩, ⟨1, 64⟩⟩, ⟨⟨1, 128⟩, ⟨3, 128⟩⟩⟩
  let hiShiftLoop : List ComplexBox := [hiShiftBoxE, hiShiftBoxN, hiShiftBoxE]

  let sampleDoc : String :=
    "# Galaxy RH-Newman self-test .wloop fixture\n\n" ++
    loopToWloopBlock "zero_free_basic" sampleZeroFreeLoop true ++
    "# Next RECT omits END and is terminated by following RECT\n" ++
    loopToWloopBlock "zero_free_128bit" hiShiftLoop false ++
    loopToWloopBlock "zero_enclosing_ccw" sampleZeroEnclosingLoop true ++
    loopToWloopBlock "zero_enclosing_cw" sampleCwZeroLoop true ++
    loopToWloopBlock "opposite_jump" sampleOppositeJumpLoop true ++
    "# Final RECT terminated by EOF without END\n" ++
    loopToWloopBlock "origin_straddle" sampleOriginBoxLoop false

  total := total + 1
  match parseWloopBytes sampleDoc.toUTF8 with
  | .error _ =>
    roundtripOk := false
  | .ok rects =>
    let expectedOk :=
      rects.size == 6 &&
      rects[0]!.name == "zero_free_basic" &&
      rects[0]!.boxes == sampleZeroFreeLoop &&
      computeWinding rects[0]!.boxes == some 0 &&
      checkWindingLoop rects[0]!.boxes == true &&
      rects[1]!.name == "zero_free_128bit" &&
      rects[1]!.boxes == hiShiftLoop &&
      computeWinding rects[1]!.boxes == some 0 &&
      checkWindingLoop rects[1]!.boxes == true &&
      rects[2]!.name == "zero_enclosing_ccw" &&
      computeWinding rects[2]!.boxes == some 1 &&
      checkWindingLoop rects[2]!.boxes == false &&
      rects[3]!.name == "zero_enclosing_cw" &&
      computeWinding rects[3]!.boxes == some (-1) &&
      checkWindingLoop rects[3]!.boxes == false &&
      rects[4]!.name == "opposite_jump" &&
      computeWinding rects[4]!.boxes == none &&
      checkWindingLoop rects[4]!.boxes == false &&
      rects[5]!.name == "origin_straddle" &&
      computeWinding rects[5]!.boxes == none &&
      checkWindingLoop rects[5]!.boxes == false
    if expectedOk then passed := passed + 1 else roundtripOk := false

  -- 3. Negative parser error-handling checks
  let badDocs : List String :=
    [ "BOX 1 0 2 0 1 0 2 0\n"                             -- BOX outside RECT
    , "END\n"                                             -- stray END
    , "RECT only_two 0.2\nEND\n"                          -- truncated RECT header
    , "RECT bad_shift 0.2 0 1 0 1\nBOX 1 -2 2 0 1 0 2 0\nEND\n" -- negative shift
    , "RECT bad_tok 0.2 0 1 0 1\nBOX 1 0 2 0 1 0 2\nEND\n"      -- missing 8th int
    , "UNKNOWN_DIRECTIVE 1 2 3\n"                         -- unknown keyword
    ]
  for doc in badDocs do
    total := total + 1
    match parseWloopBytes doc.toUTF8 with
    | .error _ => passed := passed + 1
    | .ok _ => negativeOk := false

  -- 4. Empty-file / empty-RECT rejection check
  total := total + 1
  match parseWloopBytes "# comments only\n\n".toUTF8 with
  | .ok rects =>
    let (allZero, _, _) := verifyRectangles rects
    if rects.size == 0 && !allZero then passed := passed + 1 else negativeOk := false
  | .error _ => negativeOk := false

  let allPassed := kernelOk && roundtripOk && negativeOk && passed == total
  let status := if allPassed then "SELF_TEST_PASSED" else "SELF_TEST_FAILED"
  IO.println <|
    "{\"status\":" ++ jsonEscape status ++
    ",\"checks_passed\":" ++ toString passed ++
    ",\"checks_total\":" ++ toString total ++
    ",\"kernel_tests_ok\":" ++ jsonBool kernelOk ++
    ",\"parser_roundtrip_ok\":" ++ jsonBool roundtripOk ++
    ",\"negative_tests_ok\":" ++ jsonBool negativeOk ++ "}"
  return if allPassed then 0 else 1

/-! ## CLI Entry Point -/

def runFile (path : String) : IO UInt32 := do
  let data ← try
    IO.FS.readBinFile path
  catch e =>
    IO.println (formatReportJson "REJECTED" 0 0 false #[] (some s!"failed to read file: {e}"))
    return 1
  match parseWloopBytes data with
  | .error msg =>
    IO.println (formatReportJson "REJECTED" 0 0 false #[] (some msg))
    return 1
  | .ok rects =>
    let (allZero, totalBoxes, results) := verifyRectangles rects
    let verified := rects.size > 0 && allZero
    let status := if verified then "VERIFIED_ZERO_WINDING" else "REJECTED"
    IO.println (formatReportJson status rects.size totalBoxes verified results)
    return if verified then 0 else 1

end CheckWindingCli

def main (args : List String) : IO UInt32 :=
  match args with
  | ["--self-test"] => CheckWindingCli.runSelfTest
  | [path] => CheckWindingCli.runFile path
  | _ => do
    IO.println (CheckWindingCli.formatReportJson "REJECTED" 0 0 false #[]
      (some "usage: check_winding_cert [--self-test | <file.wloop>]"))
    return 1
