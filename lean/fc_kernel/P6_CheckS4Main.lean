/-
  P6_CheckS4Main.lean
  Fast streaming pure-Lean 4.36.0 (`Init`/`Std` only, ZERO `sorry`, ZERO `admit`,
  ZERO `axiom`, ZERO `native_decide`, ZERO `unsafe`/`extern`/`implemented_by`)
  CLI certificate verifier invoking the EXACT proven-sound checkers in
  `FcKernel.P6_S4Checker`:
    - `checkS4FcStep` / `checkS4FcCert` (`checkS4FcCert_sound`)
    - `checkS4MonStep` / `checkS4MonCert` (`checkS4MonCert_sound`)

  Supports:
    - S4 certificate JSONL format (`cert_s4_fc48.jsonl`, `cert_s4_mon49.jsonl`,
      `f3_fc_16.jsonl`, `q3_fc_18.jsonl`, `q3_mon_18.jsonl`)
    - Round 3–5 compact JSONL format (`diamond_fc_7.jsonl`, `k4_fc_9.jsonl`,
      `two_c4_bridge_fc_11.jsonl`, `k33_bare_mon_14.jsonl`, etc.)

  Usage:
    lake env lean --run P6_CheckS4Main.lean [--full-cert] <cert.jsonl> [<cert2.jsonl> ...]
-/

import Std.Data.HashMap
import FcKernel.P6_S4Checker

open FcKernel FcKernel.P6C FcKernel.P6S4Checker

namespace P6CheckS4Main

/-! ============================================================================
    SECTION 1: Pure `Init`/`Std` ByteArray JSON Parser (Total, O(1) Stack Loops)
    ============================================================================ -/

inductive JVal where
  | null
  | bool (b : Bool)
  | int (n : Int)
  | str (s : String)
  | arr (xs : Array JVal)
  | obj (kvs : Array (String × JVal))
deriving Inhabited

private def isWs (b : UInt8) : Bool :=
  b == 32 || b == 9 || b == 10 || b == 13

private def skipWs (bytes : ByteArray) (pos : Nat) : Nat := Id.run do
  let n := bytes.size
  let mut p := pos
  for _ in [:n - pos] do
    if p < n && isWs (bytes.get! p) then
      p := p + 1
    else
      break
  return p

private def parseStr (bytes : ByteArray) (pos : Nat) : Except String (String × Nat) := do
  let n := bytes.size
  if pos ≥ n || bytes.get! pos != 34 then
    throw s!"expected '\"' at byte {pos}"
  let mut p := pos + 1
  let mut out : ByteArray := ByteArray.empty
  let mut done := false
  for _ in [:n - pos] do
    if p ≥ n then
      throw s!"unterminated string starting at byte {pos}"
    let b := bytes.get! p
    p := p + 1
    if b == 34 then
      done := true
      break
    else if b == 92 then
      if p ≥ n then
        throw s!"unterminated escape at byte {p}"
      let e := bytes.get! p
      p := p + 1
      let ch : UInt8 :=
        if e == 110 then 10       -- \n
        else if e == 114 then 13  -- \r
        else if e == 116 then 9   -- \t
        else if e == 34 then 34   -- \"
        else if e == 92 then 92   -- \\
        else if e == 47 then 47   -- \/
        else e
      out := out.push ch
    else
      out := out.push b
  if !done then
    throw s!"unterminated string at byte {pos}"
  return (String.fromUTF8! out, p)

private def parseInt (bytes : ByteArray) (pos : Nat) : Except String (Int × Nat) := do
  let n := bytes.size
  let mut p := pos
  let mut neg := false
  if p < n && bytes.get! p == 45 then
    neg := true
    p := p + 1
  let start := p
  let mut acc : Nat := 0
  for _ in [:n - p] do
    if p < n then
      let b := bytes.get! p
      if 48 ≤ b && b ≤ 57 then
        acc := acc * 10 + (b.toNat - 48)
        p := p + 1
      else
        break
    else
      break
  if p == start then
    throw s!"expected integer at byte {pos}"
  -- Skip optional fractional / exponent suffix if present
  if p < n && (bytes.get! p == 46 || bytes.get! p == 101 || bytes.get! p == 69) then
    for _ in [:n - p] do
      if p < n then
        let b := bytes.get! p
        if (48 ≤ b && b ≤ 57) || b == 46 || b == 101 || b == 69 || b == 43 || b == 45 then
          p := p + 1
        else
          break
      else
        break
  let v : Int := if neg then -(acc : Int) else (acc : Int)
  return (v, p)

private def parseValAux (bytes : ByteArray) : Nat → Nat → Except String (JVal × Nat)
  | 0, pos => throw s!"JSON nesting depth exceeded at byte {pos}"
  | fuel + 1, pos => do
    let n := bytes.size
    let p := skipWs bytes pos
    if p ≥ n then
      throw s!"unexpected EOF at byte {p}"
    let b := bytes.get! p
    if b == 34 then -- '"'
      let (s, p') ← parseStr bytes p
      return (.str s, p')
    else if b == 91 then -- '['
      let mut cur := skipWs bytes (p + 1)
      if cur < n && bytes.get! cur == 93 then
        return (.arr #[], cur + 1)
      let mut xs : Array JVal := #[]
      let mut closed := false
      for _ in [:n - p] do
        let (v, cur') ← parseValAux bytes fuel cur
        xs := xs.push v
        cur := skipWs bytes cur'
        if cur ≥ n then
          throw s!"unterminated array starting at byte {p}"
        let sep := bytes.get! cur
        if sep == 44 then -- ','
          cur := skipWs bytes (cur + 1)
        else if sep == 93 then -- ']'
          cur := cur + 1
          closed := true
          break
        else
          throw s!"expected ',' or ']' in array at byte {cur}"
      if !closed then
        throw s!"unterminated array at byte {p}"
      return (.arr xs, cur)
    else if b == 123 then -- '{'
      let mut cur := skipWs bytes (p + 1)
      if cur < n && bytes.get! cur == 125 then
        return (.obj #[], cur + 1)
      let mut kvs : Array (String × JVal) := #[]
      let mut closed := false
      for _ in [:n - p] do
        let (k, cur1) ← parseStr bytes cur
        let cur2 := skipWs bytes cur1
        if cur2 ≥ n || bytes.get! cur2 != 58 then -- ':'
          throw s!"expected ':' after key '{k}' at byte {cur2}"
        let (v, cur3) ← parseValAux bytes fuel (cur2 + 1)
        kvs := kvs.push (k, v)
        cur := skipWs bytes cur3
        if cur ≥ n then
          throw s!"unterminated object starting at byte {p}"
        let sep := bytes.get! cur
        if sep == 44 then -- ','
          cur := skipWs bytes (cur + 1)
        else if sep == 125 then -- '}'
          cur := cur + 1
          closed := true
          break
        else
          throw s!"expected ',' or '}}' in object at byte {cur}"
      if !closed then
        throw s!"unterminated object at byte {p}"
      return (.obj kvs, cur)
    else if b == 116 then -- 't' (true)
      if p + 4 ≤ n && bytes.get! (p+1) == 114 && bytes.get! (p+2) == 117 && bytes.get! (p+3) == 101 then
        return (.bool true, p + 4)
      else
        throw s!"invalid literal at byte {p}"
    else if b == 102 then -- 'f' (false)
      if p + 5 ≤ n && bytes.get! (p+1) == 97 && bytes.get! (p+2) == 108 &&
         bytes.get! (p+3) == 115 && bytes.get! (p+4) == 101 then
        return (.bool false, p + 5)
      else
        throw s!"invalid literal at byte {p}"
    else if b == 110 then -- 'n' (null)
      if p + 4 ≤ n && bytes.get! (p+1) == 117 && bytes.get! (p+2) == 108 && bytes.get! (p+3) == 108 then
        return (.null, p + 4)
      else
        throw s!"invalid literal at byte {p}"
    else if b == 45 || (48 ≤ b && b ≤ 57) then
      let (v, p') ← parseInt bytes p
      return (.int v, p')
    else
      throw s!"unexpected byte {b} at offset {p}"

def parseJson (s : String) : Except String JVal := do
  let bytes := s.toUTF8
  -- JSON nesting depth of certificate lines is <= 12; use depth 64
  let (v, pos) ← parseValAux bytes 64 0
  let pos' := skipWs bytes pos
  if pos' != bytes.size then
    throw s!"trailing characters at byte {pos'}"
  return v

/-! ============================================================================
    SECTION 2: JSON Extractors & Certificate Schema Decoding
    ============================================================================ -/

private def jGet? (v : JVal) (key : String) : Option JVal :=
  match v with
  | .obj kvs =>
    match kvs.find? (fun kv => kv.1 == key) with
    | some (_, val) => some val
    | none => none
  | _ => none

private def jGet (v : JVal) (key : String) : Except String JVal :=
  match jGet? v key with
  | some val => pure val
  | none => throw s!"missing key '{key}'"

private def jAsStr (v : JVal) : Except String String :=
  match v with
  | .str s => pure s
  | _ => throw "expected JSON string"

private def jAsNat (v : JVal) : Except String Nat :=
  match v with
  | .int n => if n ≥ 0 then pure n.toNat else throw s!"expected non-negative int, got {n}"
  | _ => throw "expected JSON integer"

private def jAsBoolBit (v : JVal) : Except String Bool :=
  match v with
  | .bool b => pure b
  | .int 0 => pure false
  | .int 1 => pure true
  | _ => throw "expected 0/1 or bool"

private def jAsArr (v : JVal) : Except String (Array JVal) :=
  match v with
  | .arr xs => pure xs
  | _ => throw "expected JSON array"

private def jAsObj (v : JVal) : Except String (Array (String × JVal)) :=
  match v with
  | .obj kvs => pure kvs
  | _ => throw "expected JSON object"

private def jAsNatList (v : JVal) : Except String (List Nat) := do
  let xs ← jAsArr v
  let mut res : List Nat := []
  for x in xs do
    let n ← jAsNat x
    res := n :: res
  return res.reverse

private def jAsNormCNF (v : JVal) : Except String CNF := do
  let xs ← jAsArr v
  let mut cs : List Clause := []
  for x in xs do
    let cl ← jAsNatList x
    cs := sortClause cl :: cs
  return normalizeCNF cs.reverse

private def parseNatStr (s : String) : Except String Nat :=
  match s.toNat? with
  | some n => pure n
  | none => throw s!"invalid Nat string '{s}'"

private def parsePermMap (v : JVal) : Except String (Option (List Nat)) := do
  let kvs ← jAsObj v
  if kvs.isEmpty then
    return none
  let mut pairs : Array (Nat × Nat) := #[]
  let mut maxK : Nat := 0
  for (ks, vv) in kvs do
    let k ← parseNatStr ks
    let val ← jAsNat vv
    if k > maxK then maxK := k
    pairs := pairs.push (k, val)
  let mut arr : Array Nat := Array.ofFn (n := maxK + 1) (fun i => i.val)
  for (k, val) in pairs do
    arr := arr.set! k val
  return some arr.toList

private def parseChildRef (idMap : Std.HashMap Nat Nat) (v : JVal) : Except String ChildRef := do
  match v with
  | .int rawId =>
    if rawId < 0 then throw s!"negative child id {rawId}"
    match idMap[rawId.toNat]? with
    | some idx => return { cid := idx, perm := none }
    | none => throw s!"unverified or forward child id {rawId}"
  | .arr xs =>
    if xs.size != 2 then
      throw s!"expected [cid, perm] array of length 2, got {xs.size}"
    let rawId ← jAsNat xs[0]!
    let idx ← match idMap[rawId]? with
      | some idx => pure idx
      | none => throw s!"unverified or forward child id {rawId}"
    let perm ← parsePermMap xs[1]!
    return { cid := idx, perm := perm }
  | _ => throw "expected child ref (int or [int, perm])"

private def jGetChild (idMap : Std.HashMap Nat Nat) (v : JVal) (k1 : String) (k2 : Option String := none) :
    Except String ChildRef := do
  match jGet? v k1 with
  | some cv => parseChildRef idMap cv
  | none =>
    match k2 with
    | some alt =>
      match jGet? v alt with
      | some cv => parseChildRef idMap cv
      | none => throw s!"missing child field '{k1}' / '{alt}'"
    | none => throw s!"missing child field '{k1}'"

private def buildCasesMap (casesVal : JVal) : Except String (Std.HashMap String JVal) := do
  match casesVal with
  | .obj kvs =>
    let mut m : Std.HashMap String JVal := Std.HashMap.emptyWithCapacity kvs.size
    for (k, v) in kvs do
      m := m.insert k v
    return m
  | .arr xs =>
    let mut m : Std.HashMap String JVal := Std.HashMap.emptyWithCapacity xs.size
    for item in xs do
      let x ← jAsNat (← jGet item "x")
      let a ← jAsBoolBit (← jGet item "a")
      let y ← jAsNat (← jGet item "y")
      let b ← jAsBoolBit (← jGet item "b")
      let key := s!"{x},{if a then 1 else 0},{y},{if b then 1 else 0}"
      m := m.insert key item
    return m
  | _ => throw "FIRST_GATE 'cases' must be JSON object or array"

private def parseFgKind (w : JVal) : Except String String :=
  match jGet? w "k" with
  | some kv => jAsStr kv
  | none =>
    match jGet? w "kind" with
    | some kv => jAsStr kv
    | none => throw "missing first-gate witness kind ('k' or 'kind')"

private def parseFcFgWitness (idMap : Std.HashMap Nat Nat) (w : JVal) : Except String FcFgWitness := do
  let kind ← parseFgKind w
  match kind with
  | "CTRL_X" => return .ctrlX (← jGetChild idMap w "c" (some "c1"))
  | "CTRL_Y" => return .ctrlY (← jGetChild idMap w "c" (some "c1"))
  | "NCTRL_X" => return .nctrlX (← jGetChild idMap w "c" (some "c1"))
  | "NCTRL_Y" => return .nctrlY (← jGetChild idMap w "c" (some "c1"))
  | "SPLIT_POL_X" =>
    let c1 ← jGetChild idMap w "c1"
    let c2 ← jGetChild idMap w "c2"
    return .splitPolX c1 c2
  | "SPLIT_POL_Y" =>
    let c1 ← jGetChild idMap w "c1"
    let c2 ← jGetChild idMap w "c2"
    return .splitPolY c1 c2
  | "PAIR_XY" =>
    let cx ← jAsBoolBit (← jGet w "cx")
    let cy ← jAsBoolBit (← jGet w "cy")
    let c ← jGetChild idMap w "c" (some "c1")
    return .pairXY cx cy c
  | other => throw s!"unknown FC first-gate witness kind '{other}'"

private def parseMonFgWitness (idMap : Std.HashMap Nat Nat) (w : JVal) : Except String MonFgWitness := do
  let kind ← parseFgKind w
  match kind with
  | "CTRL_X" => return .ctrlX (← jGetChild idMap w "c" (some "c1"))
  | "CTRL_Y" => return .ctrlY (← jGetChild idMap w "c" (some "c1"))
  | "NCTRL_X" => return .nctrlX (← jGetChild idMap w "c" (some "c1"))
  | "NCTRL_Y" => return .nctrlY (← jGetChild idMap w "c" (some "c1"))
  | "SPLIT_POL_X" =>
    let c1 ← jGetChild idMap w "c1"
    let c2 ← jGetChild idMap w "c2"
    return .splitPolX c1 c2
  | "SPLIT_POL_Y" =>
    let c1 ← jGetChild idMap w "c1"
    let c2 ← jGetChild idMap w "c2"
    return .splitPolY c1 c2
  | "PAIR_XY" =>
    let cx ← jAsBoolBit (← jGet w "cx")
    let cy ← jAsBoolBit (← jGet w "cy")
    let c ← jGetChild idMap w "c" (some "c1")
    return .pairXY cx cy c
  | "MON_DICHOT_5" =>
    let sideIsX ← match jGet? w "ctrl_side" with
      | none => pure true
      | some (.str "x") => pure true
      | some (.str "y") => pure false
      | some (.int 0) => pure true
      | some (.int 1) => pure false
      | _ => throw "invalid ctrl_side in MON_DICHOT_5"
    let xNc ← jGetChild idMap w "x_nc" (some "c1")
    let yNc ← jGetChild idMap w "y_nc" (some "c2")
    let ctrl ← jGetChild idMap w "ctrl" (some "c3")
    let ncNc ← jGetChild idMap w "nc_nc" (some "c4")
    return .monDichot5 sideIsX xNc yNc ctrl ncNc
  | other => throw s!"unknown MON first-gate witness kind '{other}'"

private def parseFcNode (idMap : Std.HashMap Nat Nat) (rec : JVal) :
    Except String (Nat × String × S4FcNode) := do
  let nid ← jAsNat (← jGet rec "id")
  let lb ← jAsNat (← jGet rec "lb")
  let ruleStr ← jAsStr (← jGet rec "rule")
  let cnf ← jAsNormCNF (← jGet rec "clauses")
  let args := (jGet? rec "args").getD (.obj #[])
  let rule : S4FcRule ← match ruleStr with
    | "BASE_CONST" => pure .baseConst
    | "BASE_ESS" => pure .baseEss
    | "BASE_NON_RO" => pure .baseNonRo
    | "BASE_E2_COLLAPSE" => pure .baseE2Collapse
    | "REDUCE_UNIT" =>
      let v ← jAsNat (← jGet args "v")
      let ch ← jGetChild idMap args "child"
      pure (.reduceUnit v ch)
    | "REDUCE_DUP" =>
      let u ← jAsNat (← jGet args "u")
      let v ← jAsNat (← jGet args "v")
      let ch ← jGetChild idMap args "child"
      pure (.reduceDup u v ch)
    | "REDUCE_RO_COMP" =>
      let cv ← jAsNatList (← jGet args "comp_vars")
      let ch ← jGetChild idMap args "child"
      pure (.reduceRoComp cv ch)
    | "PIN_1" =>
      let v ← jAsNat (← jGet args "v")
      let val ← jAsBoolBit (← jGet args "val")
      let ch ← jGetChild idMap args "child"
      pure (.pin1 v val ch)
    | "SPLIT_2" =>
      let v ← jAsNat (← jGet args "v")
      let c0 ← jGetChild idMap args "child0"
      let c1 ← jGetChild idMap args "child1"
      pure (.split2 v c0 c1)
    | "F1_XESS_PAIR" =>
      let v1 ← jAsNat (← jGet args "v1")
      let a1 ← jAsBoolBit (← jGet args "a1")
      let v2 ← jAsNat (← jGet args "v2")
      let a2 ← jAsBoolBit (← jGet args "a2")
      let n1 ← jGetChild idMap args "n1"
      let n2 ← jGetChild idMap args "n2"
      let caa ← jGetChild idMap args "caa"
      pure (.f1XessPair v1 a1 v2 a2 n1 n2 caa)
    | "F1_PAIR_CASCADE" =>
      let v1 ← jAsNat (← jGet args "v1")
      let a1 ← jAsBoolBit (← jGet args "a1")
      let v2 ← jAsNat (← jGet args "v2")
      let a2 ← jAsBoolBit (← jGet args "a2")
      let n1 ← jGetChild idMap args "kill_v1"
      let n2 ← jGetChild idMap args "kill_v2"
      let neqW ← jGet args "neq_witness"
      let nk ← parseFgKind neqW
      if nk != "AA" then
        throw s!"unsupported F1_PAIR_CASCADE neq_witness kind '{nk}' (only AA supported via f1XessPair)"
      let caa ← jGetChild idMap neqW "c_aa"
      pure (.f1XessPair v1 a1 v2 a2 n1 n2 caa)
    | "FIRST_GATE" =>
      let cmap ← buildCasesMap (← jGet args "cases")
      let keys := fcPairKeys (essVars cnf)
      let mut ws : Array FcFgWitness := Array.mkEmpty keys.length
      for (x, y, a, b) in keys do
        let k := s!"{x},{if a then 1 else 0},{y},{if b then 1 else 0}"
        match cmap[k]? with
        | none => throw s!"node {nid}: missing FC FIRST_GATE case '{k}'"
        | some wv =>
          let w ← parseFcFgWitness idMap wv
          ws := ws.push w
      pure (.firstGate ws.toList)
    | other => throw s!"unknown FC rule '{other}' at node {nid}"
  return (nid, ruleStr, { cnf := cnf, lb := lb, rule := rule })

private def parseMonNode (idMap : Std.HashMap Nat Nat) (rec : JVal) :
    Except String (Nat × String × S4MonNode) := do
  let nid ← jAsNat (← jGet rec "id")
  let lb ← jAsNat (← jGet rec "lb")
  let ruleStr ← jAsStr (← jGet rec "rule")
  let cnf ← jAsNormCNF (← jGet rec "clauses")
  let args := (jGet? rec "args").getD (.obj #[])
  let rule : S4MonRule ← match ruleStr with
    | "BASE_CONST" => pure .baseConst
    | "BASE_ESS" => pure .baseEss
    | "BASE_NON_RO" => pure .baseNonRo
    | "BASE_E2_COLLAPSE" => pure .baseE2Collapse
    | "REDUCE_UNIT" =>
      let v ← jAsNat (← jGet args "v")
      let ch ← jGetChild idMap args "child"
      pure (.reduceUnit v ch)
    | "REDUCE_DUP" =>
      let u ← jAsNat (← jGet args "u")
      let v ← jAsNat (← jGet args "v")
      let ch ← jGetChild idMap args "child"
      pure (.reduceDup u v ch)
    | "REDUCE_RO_COMP" =>
      let cv ← jAsNatList (← jGet args "comp_vars")
      let ch ← jGetChild idMap args "child"
      pure (.reduceRoComp cv ch)
    | "PIN_1" =>
      let v ← jAsNat (← jGet args "v")
      let val ← jAsBoolBit (← jGet args "val")
      let ch ← jGetChild idMap args "child"
      pure (.pin1 v val ch)
    | "SPLIT_2" =>
      let v ← jAsNat (← jGet args "v")
      let c0 ← jGetChild idMap args "child0"
      let c1 ← jGetChild idMap args "child1"
      pure (.split2 v c0 c1)
    | "F1_XESS_PAIR" =>
      let v1 ← jAsNat (← jGet args "v1")
      let a1 ← jAsBoolBit (← jGet args "a1")
      let v2 ← jAsNat (← jGet args "v2")
      let a2 ← jAsBoolBit (← jGet args "a2")
      let n1 ← jGetChild idMap args "n1"
      let n2 ← jGetChild idMap args "n2"
      let caa ← jGetChild idMap args "caa"
      pure (.f1XessPair v1 a1 v2 a2 n1 n2 caa)
    | "F1_PAIR_CASCADE" =>
      let v1 ← jAsNat (← jGet args "v1")
      let a1 ← jAsBoolBit (← jGet args "a1")
      let v2 ← jAsNat (← jGet args "v2")
      let a2 ← jAsBoolBit (← jGet args "a2")
      let n1 ← jGetChild idMap args "kill_v1"
      let n2 ← jGetChild idMap args "kill_v2"
      let neqW ← jGet args "neq_witness"
      let nk ← parseFgKind neqW
      if nk != "AA" then
        throw s!"unsupported F1_PAIR_CASCADE neq_witness kind '{nk}' (only AA supported via f1XessPair)"
      let caa ← jGetChild idMap neqW "c_aa"
      pure (.f1XessPair v1 a1 v2 a2 n1 n2 caa)
    | "FIRST_GATE" =>
      let cmap ← buildCasesMap (← jGet args "cases")
      let keys := monPairKeys (essVars cnf)
      let mut ws : Array MonFgWitness := Array.mkEmpty keys.length
      for (x, y, a) in keys do
        let k := s!"{x},{if a then 1 else 0},{y},{if a then 1 else 0}"
        match cmap[k]? with
        | none => throw s!"node {nid}: missing MON FIRST_GATE case '{k}'"
        | some wv =>
          let w ← parseMonFgWitness idMap wv
          ws := ws.push w
      pure (.firstGate ws.toList)
    | other => throw s!"unknown MON rule '{other}' at node {nid}"
  return (nid, ruleStr, { cnf := cnf, lb := lb, rule := rule })

/-! ============================================================================
    SECTION 3: Streaming & Full-Cert Verification Driver
    ============================================================================ -/

private def bumpCount (m : Std.HashMap String Nat) (k : String) : Std.HashMap String Nat :=
  m.insert k ((m[k]?.getD 0) + 1)

private def isBlankLine (s : String) : Bool :=
  let bs := s.toUTF8
  skipWs bs 0 == bs.size

def verifyCertFile (path : System.FilePath) (fullCert : Bool) : IO Bool := do
  let h ← IO.FS.Handle.mk path .read
  let headerLine ← h.getLine
  if isBlankLine headerLine then
    IO.eprintln s!"ERROR [{path}]: empty certificate file"
    return false
  let header ← match parseJson headerLine with
    | .ok j => pure j
    | .error e =>
      IO.eprintln s!"ERROR [{path}]: header JSON parse error: {e}"
      return false
  let mode ← match jGet header "mode" >>= jAsStr with
    | .ok m => pure m
    | .error e =>
      IO.eprintln s!"ERROR [{path}]: {e}"
      return false
  let name := match jGet? header "name" with
    | some (.str s) => s
    | _ => path.toString
  let rootIdRaw ← match jGet header "root_id" >>= jAsNat with
    | .ok r => pure r
    | .error e =>
      IO.eprintln s!"ERROR [{path}]: {e}"
      return false
  let target ← match jGet header "target" >>= jAsNat with
    | .ok t => pure t
    | .error e =>
      IO.eprintln s!"ERROR [{path}]: {e}"
      return false
  let rootCnf ← match jGet header "root_clauses" >>= jAsNormCNF with
    | .ok c => pure c
    | .error e =>
      IO.eprintln s!"ERROR [{path}]: {e}"
      return false

  let isMon := mode == "monotone" || mode == "mon"
  let isFc := mode == "free_complement" || mode == "fc"
  if !isMon && !isFc then
    IO.eprintln s!"ERROR [{path}]: unsupported mode '{mode}'"
    return false

  let mut verified : Array (CNF × Nat) := #[]
  let mut idMap : Std.HashMap Nat Nat := {}
  let mut ruleCounts : Std.HashMap String Nat := {}
  let mut fcNodes : Array S4FcNode := #[]
  let mut monNodes : Array S4MonNode := #[]
  let mut lineNo : Nat := 1
  let mut fgCases : Nat := 0

  repeat
    let line ← h.getLine
    if line.isEmpty then
      break
    lineNo := lineNo + 1
    if isBlankLine line then
      continue
    let recJson ← match parseJson line with
      | .ok j => pure j
      | .error e =>
        IO.eprintln s!"ERROR [{path}] line {lineNo}: JSON parse error: {e}"
        return false
    if isFc then
      let (nid, ruleStr, node) ← match parseFcNode idMap recJson with
        | .ok res => pure res
        | .error e =>
          IO.eprintln s!"ERROR [{path}] line {lineNo}: decode error: {e}"
          return false
      if idMap.contains nid then
        IO.eprintln s!"ERROR [{path}] line {lineNo}: duplicate node id {nid}"
        return false
      if !checkS4FcStep verified node then
        IO.eprintln s!"ERROR [{path}] line {lineNo}: checkS4FcStep FAILED at node {nid} (rule={ruleStr}, lb={node.lb})"
        return false
      match node.rule with
      | .firstGate ws => fgCases := fgCases + ws.length
      | _ => pure ()
      idMap := idMap.insert nid verified.size
      verified := verified.push (node.cnf, node.lb)
      ruleCounts := bumpCount ruleCounts ruleStr
      if fullCert then
        fcNodes := fcNodes.push node
    else
      let (nid, ruleStr, node) ← match parseMonNode idMap recJson with
        | .ok res => pure res
        | .error e =>
          IO.eprintln s!"ERROR [{path}] line {lineNo}: decode error: {e}"
          return false
      if idMap.contains nid then
        IO.eprintln s!"ERROR [{path}] line {lineNo}: duplicate node id {nid}"
        return false
      if !checkS4MonStep verified node then
        IO.eprintln s!"ERROR [{path}] line {lineNo}: checkS4MonStep FAILED at node {nid} (rule={ruleStr}, lb={node.lb})"
        return false
      match node.rule with
      | .firstGate ws => fgCases := fgCases + ws.length
      | _ => pure ()
      idMap := idMap.insert nid verified.size
      verified := verified.push (node.cnf, node.lb)
      ruleCounts := bumpCount ruleCounts ruleStr
      if fullCert then
        monNodes := monNodes.push node

  let rootIdx ← match idMap[rootIdRaw]? with
    | some idx => pure idx
    | none =>
      IO.eprintln s!"ERROR [{path}]: root_id {rootIdRaw} not found in certificate"
      return false
  let (rcnf, rlb) := verified[rootIdx]!
  if rcnf != rootCnf then
    IO.eprintln s!"ERROR [{path}]: root CNF mismatch at node {rootIdRaw}"
    return false
  if rlb < target then
    IO.eprintln s!"ERROR [{path}]: root LB {rlb} < target {target}"
    return false

  if fullCert then
    let ok :=
      if isFc then
        checkS4FcCert { root := rootCnf, rootId := rootIdx, target := target, nodes := fcNodes }
      else
        checkS4MonCert { root := rootCnf, rootId := rootIdx, target := target, nodes := monNodes }
    if !ok then
      IO.eprintln s!"ERROR [{path}]: top-level checkS4{if isFc then "Fc" else "Mon"}Cert returned false!"
      return false

  let modeTag := if isFc then "FC / checkS4FcStep_sound" else "MON / checkS4MonStep_sound"
  let certTag := if fullCert then " + checkS4*Cert=true" else ""
  IO.println s!"VERIFIED OK [{modeTag}{certTag}]: {name} -> LB >= {rlb} (target {target})"
  let countsStr := String.intercalate ", " (ruleCounts.toList.map (fun (k, v) => s!"{k}:{v}"))
  IO.println s!"  Nodes: {verified.size}, FIRST_GATE cases: {fgCases}, Rules: [{countsStr}]"
  return true

end P6CheckS4Main

def main (args : List String) : IO UInt32 := do
  let mut fullCert := false
  let mut files : List String := []
  for a in args do
    if a == "--full-cert" then
      fullCert := true
    else
      files := a :: files
  files := files.reverse
  if files.isEmpty then
    IO.eprintln "Usage: lake env lean --run P6_CheckS4Main.lean [--full-cert] <cert.jsonl> ..."
    return 1
  let mut allOk := true
  for f in files do
    let ok ← P6CheckS4Main.verifyCertFile ⟨f⟩ fullCert
    if !ok then
      allOk := false
  return if allOk then 0 else 1
