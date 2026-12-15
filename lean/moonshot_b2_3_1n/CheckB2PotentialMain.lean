import B2Potential
import Baseline3n

/-!
# CheckB2PotentialMain: Standalone Verified `.b2cert` Checker CLI (`check_b2_potential`)

Usage:
  check_b2_potential --self-test
  check_b2_potential <file.b2cert>

Format (`B2_POTENTIAL_V1`):
```
B2_POTENTIAL_V1
TARGET <c_num> <c_den>
WEIGHTS <m> <w0_num>/<w0_den> <w1_num>/<w1_den> ...
BRANCH <id> <deltaN> <deltaG> <df0> <df1> ...
# Optional Farkas dual obstruction lines:
DUAL <id> <y_num>/<y_den>
# Optional explicit dual upper bound:
DUAL_BOUND <b_num> <b_den>
```
-/

open B2Potential
open Baseline3n

private def tokenizeLine (line : String) : List String :=
  (line.splitOn " ").foldr (fun seg acc =>
    (seg.splitOn "\t").foldr (fun tok acc2 =>
      let t := tok.trimAscii.toString
      if t.isEmpty then acc2 else t :: acc2) acc) []

private def parseRatQ (tok : String) : Option RatQ :=
  match tok.splitOn "/" with
  | [nStr] =>
    match nStr.toInt? with
    | some n => some ⟨n, 1⟩
    | none => none
  | [nStr, dStr] =>
    match nStr.toInt?, dStr.toNat? with
    | some n, some d => some ⟨n, d⟩
    | _, _ => none
  | _ => none

private structure ParsedCertFile where
  cert       : PotentialCert
  dualPairs  : Array (String × RatQ)
  dualBound  : Option (Nat × Nat)

private def parseB2CertText (text : String) : Except String ParsedCertFile := do
  let rawLines := text.splitOn "\n"
  let mut sawHeader := false
  let mut targetOpt : Option (Nat × Nat) := none
  let mut weightsOpt : Option (Array RatQ) := none
  let mut branches : Array BranchRule := #[]
  let mut dualPairs : Array (String × RatQ) := #[]
  let mut dualBound : Option (Nat × Nat) := none
  let mut reqTags : Array Nat := #[]
  let mut lineNo : Nat := 0
  for rawLine in rawLines do
    lineNo := lineNo + 1
    let line := rawLine.trimAscii.toString
    if line.isEmpty || line.startsWith "#" then
      continue
    let toks := tokenizeLine line
    if !sawHeader then
      match toks with
      | ["B2_POTENTIAL_V1"] => sawHeader := true
      | _ => throw s!"line {lineNo}: expected header B2_POTENTIAL_V1, got '{line}'"
    else
      match toks with
      | ["TARGET", nStr, dStr] =>
        match nStr.toNat?, dStr.toNat? with
        | some cn, some cd => targetOpt := some (cn, cd)
        | _, _ => throw s!"line {lineNo}: invalid TARGET numbers"
      | ["TARGET", fracStr] =>
        match fracStr.splitOn "/" with
        | [nStr, dStr] =>
          match nStr.toNat?, dStr.toNat? with
          | some cn, some cd => targetOpt := some (cn, cd)
          | _, _ => throw s!"line {lineNo}: invalid TARGET fraction"
        | _ => throw s!"line {lineNo}: invalid TARGET line"
      | "WEIGHTS" :: mStr :: rest =>
        match mStr.toNat? with
        | none => throw s!"line {lineNo}: invalid WEIGHTS count '{mStr}'"
        | some m =>
          if rest.length != m then
            throw s!"line {lineNo}: WEIGHTS count mismatch (expected {m}, got {rest.length})"
          let mut ws : Array RatQ := Array.mkEmpty m
          for tok in rest do
            match parseRatQ tok with
            | some q => ws := ws.push q
            | none => throw s!"line {lineNo}: invalid rational weight '{tok}'"
          weightsOpt := some ws
      | "BRANCH" :: brId :: dnStr :: dgStr :: dfToks =>
        match dnStr.toNat?, dgStr.toNat? with
        | some dn, some dg =>
          let mut dfs : Array Int := Array.mkEmpty dfToks.length
          for tok in dfToks do
            match tok.toInt? with
            | some v => dfs := dfs.push v
            | none => throw s!"line {lineNo}: invalid feature delta '{tok}'"
          branches := branches.push {
            id := brId
            deltaN := dn
            deltaG := dg
            deltaFeat := dfs
            coverTag := branches.size
          }
        | _, _ => throw s!"line {lineNo}: invalid BRANCH deltaN/deltaG"
      | ["DUAL", brId, yTok] =>
        match parseRatQ yTok with
        | some y => dualPairs := dualPairs.push (brId, y)
        | none => throw s!"line {lineNo}: invalid DUAL multiplier '{yTok}'"
      | ["DUAL_BOUND", nStr, dStr] =>
        match nStr.toNat?, dStr.toNat? with
        | some bn, some bd => dualBound := some (bn, bd)
        | _, _ => throw s!"line {lineNo}: invalid DUAL_BOUND numbers"
      | "COVER" :: tagToks =>
        for tok in tagToks do
          match tok.toNat? with
          | some t => reqTags := reqTags.push t
          | none => throw s!"line {lineNo}: invalid COVER tag '{tok}'"
      | _ =>
        throw s!"line {lineNo}: unrecognized directive '{line}'"
  if !sawHeader then
    throw "missing header B2_POTENTIAL_V1"
  let (tNum, tDen) ← match targetOpt with
    | some p => pure p
    | none => throw "missing TARGET directive"
  let ws ← match weightsOpt with
    | some w => pure w
    | none => throw "missing WEIGHTS directive"
  pure {
    cert := {
      targetNum := tNum
      targetDen := tDen
      weights := ws
      branches := branches
      requiredTags := reqTags
    }
    dualPairs := dualPairs
    dualBound := dualBound
  }

private def buildDualCert (cert : PotentialCert) (pairs : Array (String × RatQ))
    (boundOpt : Option (Nat × Nat)) : Except String DualCert := do
  let mut mults : Array RatQ := Array.replicate cert.branches.size RatQ.zero
  let mut seen : Array Bool := Array.replicate cert.branches.size false
  for (brId, y) in pairs do
    let mut found : Option Nat := none
    for i in [0 : cert.branches.size] do
      if (cert.branches.getD i default).id == brId then
        found := some i
    match found with
    | none => throw s!"DUAL references unknown branch id '{brId}'"
    | some idx =>
      if seen.getD idx false then
        throw s!"duplicate DUAL entry for branch '{brId}'"
      seen := seen.set! idx true
      mults := mults.set! idx y
  let sumN := dualSumN cert.branches mults
  let sumG := dualSumG cert.branches mults
  let (bNum, bDen) := match boundOpt with
    | some (bn, bd) => (bn, bd)
    | none =>
      if 0 < sumN.num && 0 ≤ sumG.num then
        let q := RatQ.divPos sumG sumN
        (q.num.natAbs, q.den)
      else
        (0, 0)
  pure { boundNum := bNum, boundDen := bDen, multipliers := mults }

private def verifyParsedCert (p : ParsedCertFile) : Except String String := do
  let cert := p.cert
  if !checkB2Potential cert then
    throw s!"primal potential check failed (target={cert.targetNum}/{cert.targetDen}, branches={cert.branches.size})"
  if p.dualPairs.isEmpty then
    pure s!"VERIFIED_B2_POTENTIAL target={cert.targetNum}/{cert.targetDen} branches={cert.branches.size}"
  else
    let dual ← buildDualCert cert p.dualPairs p.dualBound
    if !checkDualObstruction cert.branches cert.weights.size dual then
      throw s!"dual obstruction check failed (dual_bound={dual.boundNum}/{dual.boundDen})"
    pure s!"VERIFIED_B2_POTENTIAL target={cert.targetNum}/{cert.targetDen} branches={cert.branches.size} dual_bound={dual.boundNum}/{dual.boundDen}"

private def sampleValidCertText : String :=
  "B2_POTENTIAL_V1\n" ++
  "# Self-test FGHK 259/86 certificate with matching tight Farkas dual\n" ++
  "TARGET 259 86\n" ++
  "WEIGHTS 4 87/86 2/86 9/86 28/86\n" ++
  "BRANCH fghk_bn_collapse 1 2 -1 0 0 0\n" ++
  "BRANCH fghk_quad_kill_with_bn 1 4 1 -1 0 0\n" ++
  "BRANCH fghk_xor_cascade_split 1 3 0 4 -1 0\n" ++
  "BRANCH fghk_deg2_pair_elim 1 3 0 0 3 -1\n" ++
  "BRANCH fghk_two_step_deep_elim 2 7 0 0 0 3\n" ++
  "DUAL fghk_bn_collapse 36/1\n" ++
  "DUAL fghk_quad_kill_with_bn 36/1\n" ++
  "DUAL fghk_xor_cascade_split 9/1\n" ++
  "DUAL fghk_deg2_pair_elim 3/1\n" ++
  "DUAL fghk_two_step_deep_elim 1/1\n"

private def sampleInvalidCertText : String :=
  "B2_POTENTIAL_V1\n" ++
  "TARGET 31 10\n" ++
  "WEIGHTS 1 1/1\n" ++
  "BRANCH too_weak 1 3 0\n"

private def runSelfTest : IO UInt32 := do
  if !checkB2Potential baseline_3n_cert then
    IO.println "REJECTED_B2_POTENTIAL self_test=baseline_3n_failed"
    return 1
  if !checkDualObstruction baseline_3n_cert.branches baseline_3n_cert.weights.size baseline_3n_dual then
    IO.println "REJECTED_B2_POTENTIAL self_test=baseline_3n_dual_failed"
    return 1
  if !checkB2Potential demenkov_kulikov_4n_cert then
    IO.println "REJECTED_B2_POTENTIAL self_test=dk_4n_failed"
    return 1
  if !checkB2Potential fghk_259_86_cert then
    IO.println "REJECTED_B2_POTENTIAL self_test=fghk_259_86_failed"
    return 1
  if !checkDualObstruction fghk_259_86_cert.branches fghk_259_86_cert.weights.size fghk_259_86_dual then
    IO.println "REJECTED_B2_POTENTIAL self_test=fghk_259_86_dual_failed"
    return 1
  -- Negative rejection checks
  if checkB2Potential negBadDropCert ||
     checkB2Potential negWeightCert ||
     checkB2Potential negZeroDeltaNCert ||
     checkB2Potential negMissingCoverCert ||
     checkDualObstruction #[{ id := "b0", deltaN := 1, deltaG := 2, deltaFeat := #[-1] }] 1 negBadDual then
    IO.println "REJECTED_B2_POTENTIAL self_test=negative_test_failed"
    return 1
  -- Round-trip text parser checks
  match parseB2CertText sampleValidCertText >>= verifyParsedCert with
  | .error e =>
    IO.println s!"REJECTED_B2_POTENTIAL self_test=parse_valid_failed reason={e}"
    return 1
  | .ok _ => pure ()
  match parseB2CertText sampleInvalidCertText >>= verifyParsedCert with
  | .ok _ =>
    IO.println "REJECTED_B2_POTENTIAL self_test=parse_invalid_accepted"
    return 1
  | .error _ => pure ()
  IO.println "VERIFIED_B2_POTENTIAL self_test=ok baseline=3/1 dk=4/1 fghk=259/86 neg_rejected=5"
  return 0

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--self-test"] => runSelfTest
  | [path] =>
    try
      let content ← IO.FS.readFile path
      match parseB2CertText content >>= verifyParsedCert with
      | .ok msg =>
        IO.println msg
        return 0
      | .error err =>
        IO.println s!"REJECTED_B2_POTENTIAL reason={err}"
        return 1
    catch e =>
      IO.println s!"REJECTED_B2_POTENTIAL io_error={e}"
      return 1
  | _ =>
    IO.println "Usage: check_b2_potential [--self-test | <file.b2cert>]"
    return 1
