/-
  P7_CheckLratMain.lean
  Fast standalone pure-Lean 4.36.0 (`Init`/`Std` only) CLI executable
  `check_lrat_cert` executing the exact proven-sound
  `FcKernel.P7_LratFast.checkLratFast` checker (`checkLratFast_sound`).

  Usage:
    check_lrat_cert <cnf_path> <lrat_path>
    check_lrat_cert --self-test
-/

import FcKernel.P7_LratFast

open FcKernel.P6Lrat
open FcKernel.P7_LratFast

namespace P7CheckLratMain

/-! ============================================================================
    SECTION 1: Fast Pure-Lean ByteArray Parsers for DIMACS CNF and Text LRAT
    ============================================================================ -/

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
  sumLearnedWidth : Nat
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
  let mut sumLearnedWidth : Nat := 0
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
    if b2 == 100 then -- 'd' deletion step: `<id> d <id1> ... 0`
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
      -- RUP addition step: `<id> <lits...> 0 <hints...> 0`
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
      sumLearnedWidth := sumLearnedWidth + w
      totalHints := totalHints + hints.size
      addSteps := addSteps + 1
      steps := steps.push (.add stepId lits.toList hints.toList)
  let stats : LratStats := {
    addSteps := addSteps
    delSteps := delSteps
    totalHints := totalHints
    sumLearnedWidth := sumLearnedWidth
    maxLearnedWidth := maxLearnedWidth
  }
  return (steps.toList, stats)

/-- Format `num / den` with 4 decimal places as a clean JSON number string. -/
private def formatFixed4 (num den : Nat) : String :=
  if den == 0 then "0.0"
  else
    let scaled := (num * 10000 + den / 2) / den
    let whole := scaled / 10000
    let frac := scaled % 10000
    let fStr := toString frac
    let pad := String.ofList (List.replicate (4 - fStr.length) '0')
    s!"{whole}.{pad}{fStr}"

/-! ============================================================================
    SECTION 2: Built-In Self-Test (`--self-test`) & CLI Verification Driver
    ============================================================================ -/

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

private def php32ForgedDelText : String :=
  "10 1 3 0 1 2 7 0\n" ++
  "10 d 10 0\n" ++
  "11 1 0 10 6 3 1 8 0\n" ++
  "12 0 11 4 2 5 3 9 0\n"

private def php32ForgedTruncText : String :=
  "10 1 3 0 1 2 7 0\n" ++
  "11 1 0 10 6 3 1 8 0\n" ++
  "11 d 10 0\n"

private def satCnfText : String :=
  "p cnf 2 2\n1 2 0\n-1 2 0\n"

private def satForgedLratText : String :=
  "3 0 1 2 0\n"

def runSelfTest : IO UInt32 := do
  let ok1 := checkLratFast php32Cnf php32LratProof
  let rej1 := !checkLratFast php32Cnf forgedBadHintProof
  let rej2 := !checkLratFast php32Cnf forgedDeletedClauseProof
  let rej3 := !checkLratFast php32Cnf forgedIncompleteProof
  let rej4 := !checkLratFast satTrivialCnf forgedSatProof
  let parseOk : Bool :=
    match parseDimacsCnfBytes php32CnfText.toUTF8,
          parseDimacsCnfBytes satCnfText.toUTF8,
          parseLratBytes php32ValidLratText.toUTF8,
          parseLratBytes php32ForgedHintText.toUTF8,
          parseLratBytes php32ForgedDelText.toUTF8,
          parseLratBytes php32ForgedTruncText.toUTF8,
          parseLratBytes satForgedLratText.toUTF8 with
    | .ok (cnf, _, _), .ok (satCnf, _, _),
      .ok (pValid, _), .ok (pBadHint, _), .ok (pDel, _), .ok (pTrunc, _), .ok (pSat, _) =>
      checkLratFast cnf pValid &&
      !checkLratFast cnf pBadHint &&
      !checkLratFast cnf pDel &&
      !checkLratFast cnf pTrunc &&
      !checkLratFast satCnf pSat
    | _, _, _, _, _, _, _ => false
  if ok1 && rej1 && rej2 && rej3 && rej4 && parseOk then
    IO.println "{\"status\":\"SELF_TEST_PASSED\",\"valid_accepted\":true,\"forged_bad_hint_rejected\":true,\"forged_deleted_clause_rejected\":true,\"forged_incomplete_rejected\":true,\"forged_sat_cnf_rejected\":true,\"parser_roundtrip_ok\":true}"
    return 0
  else
    IO.println "{\"status\":\"SELF_TEST_FAILED\"}"
    return 1

def verifyFiles (cnfPath lratPath : System.FilePath) : IO UInt32 := do
  let t0 ← IO.monoNanosNow
  let cnfBytes ← IO.FS.readBinFile cnfPath
  let lratBytes ← IO.FS.readBinFile lratPath
  let (cnf, cnfClauses, cnfMaxWidth) ← match parseDimacsCnfBytes cnfBytes with
    | .ok res => pure res
    | .error e =>
      IO.eprintln s!"CNF parse error ({cnfPath}): {e}"
      IO.println "{\"status\":\"REJECTED\"}"
      return 1
  let (proof, stats) ← match parseLratBytes lratBytes with
    | .ok res => pure res
    | .error e =>
      IO.eprintln s!"LRAT parse error ({lratPath}): {e}"
      IO.println "{\"status\":\"REJECTED\"}"
      return 1
  let t1 ← IO.monoNanosNow
  let ok := checkLratFast cnf proof
  let t2 ← IO.monoNanosNow
  let parseNs := t1 - t0
  let checkNs := t2 - t1
  let totalNs := t2 - t0
  if ok then
    let maxProofWidth := Nat.max cnfMaxWidth stats.maxLearnedWidth
    let meanStr := formatFixed4 stats.sumLearnedWidth stats.addSteps
    let parseMs := formatFixed4 parseNs 1000000
    let checkMs := formatFixed4 checkNs 1000000
    let totalMs := formatFixed4 totalNs 1000000
    let denomNs := if checkNs == 0 then 1 else checkNs
    let clausesPerSec := (stats.addSteps * 1000000000) / denomNs
    let hintsPerSec := (stats.totalHints * 1000000000) / denomNs
    IO.println s!"\{\"status\":\"VERIFIED_UNSAT\",\"cnf_clauses\":{cnfClauses},\"cnf_max_width\":{cnfMaxWidth},\"lrat_add_steps\":{stats.addSteps},\"lrat_del_steps\":{stats.delSteps},\"lrat_total_hints\":{stats.totalHints},\"max_learned_width\":{stats.maxLearnedWidth},\"max_proof_width\":{maxProofWidth},\"mean_learned_width\":{meanStr},\"parse_ms\":{parseMs},\"check_ms\":{checkMs},\"total_ms\":{totalMs},\"clauses_per_sec\":{clausesPerSec},\"hints_per_sec\":{hintsPerSec}}"
    return 0
  else
    IO.println "{\"status\":\"REJECTED\"}"
    return 1

end P7CheckLratMain

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--self-test"] => P7CheckLratMain.runSelfTest
  | [cnfPath, lratPath] => P7CheckLratMain.verifyFiles ⟨cnfPath⟩ ⟨lratPath⟩
  | _ =>
    IO.eprintln "Usage: check_lrat_cert <cnf_path> <lrat_path> | --self-test"
    IO.println "{\"status\":\"REJECTED\"}"
    return 1
