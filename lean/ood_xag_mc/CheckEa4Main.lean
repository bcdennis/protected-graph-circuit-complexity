import Xag
import Ea4Exact
import Ea4Table

/-!
# Native CLI Checker for 4-Variable Exact EA(4) Multiplicative Complexity Tables (`CheckEa4Main`)

Reads 2,048 6-tuples `(classId matA matAinv biasB linC constD)` from `<table_file>`,
invokes the kernel-proved-sound `Xag.checkEa4Table`, prints the exact 8-class and
MC `0..3` histograms across all `65,536` 4-variable Boolean functions, and outputs:
- `VERIFIED_EA4_TABLE entries=2048 total_functions=65536 max_mc=3` (exit 0) on pass
- `REJECTED_EA4_TABLE ...` (exit 1) on failure.
-/

private def isSpaceByte (b : UInt8) : Bool :=
  b == 32 || b == 10 || b == 13 || b == 9

private def parseNatTokens (bytes : ByteArray) : Except String (Array Nat) := Id.run do
  let mut out : Array Nat := Array.mkEmpty (2048 * 6)
  let mut inNum := false
  let mut cur : Nat := 0
  for i in [:bytes.size] do
    let b := bytes.get! i
    if 48 <= b && b <= 57 then
      cur := cur * 10 + (b - 48).toNat
      inNum := true
    else if isSpaceByte b then
      if inNum then
        out := out.push cur
        cur := 0
        inNum := false
    else
      return Except.error s!"invalid byte {b.toNat} at offset {i}"
  if inNum then
    out := out.push cur
  return Except.ok out

private def parseEntries (bytes : ByteArray) : Except String (Array Xag.Ea4Entry) := do
  let toks ← parseNatTokens bytes
  if toks.size % 6 != 0 then
    throw s!"token count {toks.size} is not a multiple of 6"
  let n := toks.size / 6
  let mut out : Array Xag.Ea4Entry := Array.mkEmpty n
  for i in [:n] do
    let base := i * 6
    out := out.push
      { classId := toks[base]!
        matA := toks[base + 1]!
        matAinv := toks[base + 2]!
        biasB := toks[base + 3]!
        linC := toks[base + 4]!
        constD := toks[base + 5]! }
  return out

private def mcOfClassNat : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 2
  | 4 => 2
  | 5 => 3
  | 6 => 3
  | 7 => 3
  | _ => 0

def main (args : List String) : IO UInt32 := do
  match args with
  | [path] =>
    let bytes ← try
      IO.FS.readBinFile path
    catch e =>
      IO.println s!"REJECTED_EA4_TABLE error=read_failed detail={e}"
      return 1
    match parseEntries bytes with
    | Except.error msg =>
      IO.println s!"REJECTED_EA4_TABLE error=parse_failed detail={msg}"
      return 1
    | Except.ok entries =>
      if Xag.checkEa4Table entries then
        let mut classCounts : Array Nat := Array.replicate 8 0
        let mut mcCounts : Array Nat := Array.replicate 4 0
        let mut maxMc : Nat := 0
        for e in entries do
          classCounts := classCounts.set! e.classId (classCounts[e.classId]! + 1)
          let mc := mcOfClassNat e.classId
          if mc > maxMc then
            maxMc := mc
          mcCounts := mcCounts.set! mc (mcCounts[mc]! + 32)
        for cid in [:8] do
          let nl := classCounts[cid]!
          let mc := mcOfClassNat cid
          IO.println s!"class {cid} (MC={mc}): nonlin={nl} total={nl * 32}"
        for k in [:4] do
          IO.println s!"mc {k}: {mcCounts[k]!}"
        IO.println s!"VERIFIED_EA4_TABLE entries={entries.size} total_functions={entries.size * 32} max_mc={maxMc}"
        return 0
      else
        if entries.size != 2048 then
          IO.println s!"REJECTED_EA4_TABLE error=wrong_entry_count entries={entries.size}"
        else
          let mut firstBad : Option Nat := none
          for i in [:entries.size] do
            if firstBad.isNone then
              match entries[i]? with
              | some e =>
                if !Xag.checkEa4Entry i e then
                  firstBad := some i
              | none =>
                firstBad := some i
          match firstBad with
          | some idx =>
            IO.println s!"REJECTED_EA4_TABLE error=invalid_witness first_bad_idx={idx} entries={entries.size}"
          | none =>
            IO.println s!"REJECTED_EA4_TABLE entries={entries.size}"
        return 1
  | _ =>
    IO.println "usage: check_ea4_table <table_file>"
    IO.println "REJECTED_EA4_TABLE error=invalid_args"
    return 1
