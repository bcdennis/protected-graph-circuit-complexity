/-
  CheckAigLratMain.lean
  Standalone pure-Lean 4.36.0 (`Init`/`Std` only) CLI executable `check_aig_lrat`
  executing the exact proven-sound `OodAigNpn4.checkLratFast` checker
  (`OodAigNpn4.checkLratFast_sound`, `OodAigNpn4.aig_lrat_certifies_lb`).

  Usage:
    check_aig_lrat <cnf_path> <lrat_path>
    check_aig_lrat --batch <manifest_path>
    check_aig_lrat --self-test
-/

import AigSatBridge

open OodAigNpn4

namespace OodAigNpn4.LratMain

@[inline] private def isSpace (b : UInt8) : Bool :=
  b == 32 || b == 9 || b == 13 || b == 10

@[inline] private def isLineSpace (b : UInt8) : Bool :=
  b == 32 || b == 9 || b == 13

@[inline] private def isDigit (b : UInt8) : Bool :=
  48 ≤ b && b ≤ 57

private def skipToEol (bs : ByteArray) (pos : Nat) : Nat := Id.run do
  let n := bs.size
  let mut p := pos
  for _ in [:n - pos] do
    if p < n then
      let b := bs.get! p
      p := p + 1
      if b == 10 then
        break
    else
      break
  return p

private def skipWs (bs : ByteArray) (pos : Nat) : Nat := Id.run do
  let n := bs.size
  let mut p := pos
  for _ in [:n - pos] do
    if p < n && isSpace (bs.get! p) then
      p := p + 1
    else
      break
  return p

private def skipLineWs (bs : ByteArray) (pos : Nat) : Nat := Id.run do
  let n := bs.size
  let mut p := pos
  for _ in [:n - pos] do
    if p < n && isLineSpace (bs.get! p) then
      p := p + 1
    else
      break
  return p

private def parseSignedInt (bs : ByteArray) (pos : Nat) : Except String (Int × Nat) := do
  let n := bs.size
  let mut p := pos
  let mut neg := false
  if p < n && bs.get! p == 45 then
    neg := true
    p := p + 1
  else if p < n && bs.get! p == 43 then
    p := p + 1
  let start := p
  let mut acc : Nat := 0
  for _ in [:n - p] do
    if p < n then
      let b := bs.get! p
      if isDigit b then
        acc := acc * 10 + (b.toNat - 48)
        p := p + 1
      else
        break
    else
      break
  if p == start then
    throw s!"expected integer at byte {pos}"
  let v : Int := if neg then -(acc : Int) else (acc : Int)
  return (v, p)

private def parseNat (bs : ByteArray) (pos : Nat) : Except String (Nat × Nat) := do
  let n := bs.size
  let mut p := pos
  let start := p
  let mut acc : Nat := 0
  for _ in [:n - p] do
    if p < n then
      let b := bs.get! p
      if isDigit b then
        acc := acc * 10 + (b.toNat - 48)
        p := p + 1
      else
        break
    else
      break
  if p == start then
    throw s!"expected non-negative integer at byte {pos}"
  return (acc, p)

/-- Parse a standard DIMACS CNF from raw UTF-8/ASCII bytes into an ID-indexed `DimacsCnf`
    (1-indexed clause IDs) together with `(numClauses, maxClauseWidth)`. -/
def parseDimacsCnfBytes (bs : ByteArray) : Except String (DimacsCnf × Nat × Nat) := do
  let n := bs.size
  let mut p : Nat := 0
  let mut cid : Nat := 1
  let mut clauses : Array (Nat × DimacsClause) := #[]
  let mut cur : Array DimacsLit := #[]
  let mut maxWidth : Nat := 0
  for _ in [:n + 1] do
    p := skipWs bs p
    if p ≥ n then
      break
    let b := bs.get! p
    if b == 99 || b == 112 then -- 'c' or 'p'
      if !cur.isEmpty then
        throw s!"unexpected comment/header inside unterminated clause at byte {p}"
      p := skipToEol bs p
    else if b == 37 then -- '%' end-of-DIMACS marker
      break
    else
      let (v, p') ← parseSignedInt bs p
      p := p'
      if v == 0 then
        let cl := cur.toList
        if cur.size > maxWidth then
          maxWidth := cur.size
        clauses := clauses.push (cid, cl)
        cid := cid + 1
        cur := #[]
      else
        cur := cur.push (DimacsLit.ofInt v)
  if !cur.isEmpty then
    throw "unterminated clause at end of DIMACS CNF (missing trailing 0)"
  return (clauses.toList, clauses.size, maxWidth)

structure LratStats where
  addSteps : Nat
  delSteps : Nat
  totalHints : Nat
  maxLearnedWidth : Nat
deriving Repr

/-- Parse a standard text LRAT proof from raw bytes into `LratProof` + proof statistics.
    Strictly rejects negative (RAT) hints or malformed lines. -/
def parseLratBytes (bs : ByteArray) : Except String (LratProof × LratStats) := do
  let n := bs.size
  let mut p : Nat := 0
  let mut steps : Array LratStep := #[]
  let mut addSteps : Nat := 0
  let mut delSteps : Nat := 0
  let mut totalHints : Nat := 0
  let mut maxLearnedWidth : Nat := 0
  for _ in [:n + 1] do
    p := skipWs bs p
    if p ≥ n then
      break
    let b := bs.get! p
    if b == 99 then -- 'c' comment line
      p := skipToEol bs p
      continue
    let (stepId, p1) ← parseNat bs p
    p := skipLineWs bs p1
    if p ≥ n then
      throw s!"unexpected EOF after step id {stepId}"
    let b2 := bs.get! p
    if b2 == 100 then -- 'd' deletion step
      p := p + 1
      let mut delIds : Array Nat := #[]
      let mut terminated := false
      for _ in [:n - p + 1] do
        p := skipWs bs p
        if p ≥ n then
          break
        let (did, p') ← parseSignedInt bs p
        p := p'
        if did == 0 then
          terminated := true
          break
        else if did < 0 then
          throw s!"negative clause id {did} in LRAT deletion step {stepId}"
        else
          delIds := delIds.push did.toNat
      if !terminated then
        throw s!"unterminated LRAT deletion step {stepId}"
      steps := steps.push (.del delIds.toList)
      delSteps := delSteps + 1
    else
      let mut lits : Array DimacsLit := #[]
      let mut litsDone := false
      for _ in [:n - p + 1] do
        p := skipWs bs p
        if p ≥ n then
          break
        let (lit, p') ← parseSignedInt bs p
        p := p'
        if lit == 0 then
          litsDone := true
          break
        else
          lits := lits.push (DimacsLit.ofInt lit)
      if !litsDone then
        throw s!"unterminated clause literals in LRAT add step {stepId}"
      let mut hints : Array Nat := #[]
      let mut hintsDone := false
      for _ in [:n - p + 1] do
        p := skipWs bs p
        if p ≥ n then
          break
        let (hid, p') ← parseSignedInt bs p
        p := p'
        if hid == 0 then
          hintsDone := true
          break
        else if hid < 0 then
          throw s!"unsupported negative (RAT) hint {hid} in LRAT add step {stepId}"
        else
          hints := hints.push hid.toNat
      if !hintsDone then
        throw s!"unterminated hints in LRAT add step {stepId}"
      let w := lits.size
      if w > maxLearnedWidth then
        maxLearnedWidth := w
      totalHints := totalHints + hints.size
      addSteps := addSteps + 1
      steps := steps.push (.add stepId lits.toList hints.toList)
  return (steps.toList, {
    addSteps := addSteps
    delSteps := delSteps
    totalHints := totalHints
    maxLearnedWidth := maxLearnedWidth
  })

private def php32CnfText : String :=
  "c PHP(3,2) self-test\n" ++
  "p cnf 6 9\n" ++
  "1 2 0\n3 4 0\n5 6 0\n" ++
  "-1 -3 0\n-1 -5 0\n-3 -5 0\n" ++
  "-2 -4 0\n-2 -6 0\n-4 -6 0\n"

private def php32ValidLratText : String :=
  "10 1 3 0 1 2 7 0\n" ++
  "11 1 0 10 6 3 1 8 0\n" ++
  "11 d 10 0\n" ++
  "12 0 11 4 2 5 3 9 0\n"

private def php32ForgedHintText : String :=
  "10 1 3 0 1 2 7 0\n" ++
  "11 1 0 10 6 3 1 8 0\n" ++
  "11 d 10 0\n" ++
  "12 0 11 4 2 5 3 7 0\n"

private def php32ForgedTruncText : String :=
  "10 1 3 0 1 2 7 0\n" ++
  "11 1 0 10 6 3 1 8 0\n" ++
  "11 d 10 0\n"

def runSelfTest : IO UInt32 := do
  let ok1 := checkLratFast php32Cnf php32LratProof
  let rej1 := !checkLratFast php32Cnf forgedBadHintProof
  let rej2 := !checkLratFast php32Cnf forgedIncompleteProof
  let parseOk : Bool :=
    match parseDimacsCnfBytes php32CnfText.toUTF8,
          parseLratBytes php32ValidLratText.toUTF8,
          parseLratBytes php32ForgedHintText.toUTF8,
          parseLratBytes php32ForgedTruncText.toUTF8 with
    | .ok (cnf, _, _), .ok (pValid, _), .ok (pBadHint, _), .ok (pTrunc, _) =>
      checkLratFast cnf pValid && !checkLratFast cnf pBadHint && !checkLratFast cnf pTrunc
    | _, _, _, _ => false
  if ok1 && rej1 && rej2 && parseOk then
    IO.println "{\"status\":\"SELF_TEST_PASSED\",\"valid_accepted\":true,\"forged_bad_hint_rejected\":true,\"forged_incomplete_rejected\":true,\"parser_roundtrip_ok\":true}"
    return 0
  else
    IO.println "{\"status\":\"SELF_TEST_FAILED\"}"
    return 1

def verifyOne (cnfPath lratPath : System.FilePath) : IO (Bool × Nat × Nat × Nat) := do
  let cnfBytes ← IO.FS.readBinFile cnfPath
  let lratBytes ← IO.FS.readBinFile lratPath
  match parseDimacsCnfBytes cnfBytes, parseLratBytes lratBytes with
  | .ok (cnf, cnfClauses, _), .ok (proof, stats) =>
    let ok := checkLratFast cnf proof
    return (ok, cnfClauses, stats.addSteps, stats.totalHints)
  | .error e, _ =>
    IO.eprintln s!"CNF parse error ({cnfPath}): {e}"
    return (false, 0, 0, 0)
  | _, .error e =>
    IO.eprintln s!"LRAT parse error ({lratPath}): {e}"
    return (false, 0, 0, 0)

def verifyFiles (cnfPath lratPath : System.FilePath) : IO UInt32 := do
  let (ok, cnfClauses, addSteps, totalHints) ← verifyOne cnfPath lratPath
  if ok then
    IO.println s!"\{\"status\":\"VERIFIED_UNSAT\",\"cnf_clauses\":{cnfClauses},\"lrat_add_steps\":{addSteps},\"lrat_total_hints\":{totalHints}}"
    return 0
  else
    IO.println "{\"status\":\"REJECTED\"}"
    return 1

def verifyBatch (manifestPath : System.FilePath) : IO UInt32 := do
  let content ← IO.FS.readFile manifestPath
  let lines := content.splitOn "\n"
  let mut total : Nat := 0
  let mut passed : Nat := 0
  let mut failed : Nat := 0
  let mut sumSteps : Nat := 0
  for rawLine in lines do
    let line := rawLine.trimAscii.toString
    if line.isEmpty then continue
    let parts := line.splitOn "\t"
    match parts with
    | [tag, cnfStr, lratStr] =>
      total := total + 1
      let (ok, cnfClauses, addSteps, totalHints) ← verifyOne ⟨cnfStr⟩ ⟨lratStr⟩
      if ok then
        passed := passed + 1
        sumSteps := sumSteps + addSteps
        IO.println s!"OK\t{tag}\t{cnfClauses}\t{addSteps}\t{totalHints}"
      else
        failed := failed + 1
        IO.println s!"FAIL\t{tag}\t{cnfClauses}\t{addSteps}\t{totalHints}"
    | _ =>
      IO.eprintln s!"Malformed manifest line: {line}"
      failed := failed + 1
  IO.println s!"SUMMARY\ttotal={total}\tpassed={passed}\tfailed={failed}\tsum_lrat_steps={sumSteps}"
  return if failed == 0 && total > 0 then 0 else 1

end OodAigNpn4.LratMain

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--self-test"] => OodAigNpn4.LratMain.runSelfTest
  | ["--batch", manifestPath] => OodAigNpn4.LratMain.verifyBatch ⟨manifestPath⟩
  | [cnfPath, lratPath] => OodAigNpn4.LratMain.verifyFiles ⟨cnfPath⟩ ⟨lratPath⟩
  | _ =>
    IO.eprintln "Usage: check_aig_lrat <cnf_path> <lrat_path> | --batch <manifest> | --self-test"
    IO.println "{\"status\":\"REJECTED\"}"
    return 1
