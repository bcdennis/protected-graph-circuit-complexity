import Nct3
import Nct3Checker

/-!
# Native CLI Checker for 3-Bit Exact NCT Distance Tables (`CheckNct3Main`)

Reads 40,320 whitespace-separated natural numbers from `<table_file>`, invokes the
kernel-proved-sound `Nct3.checkNct3Table`, prints layer histogram `0..max` and
`VERIFIED_NCT3_TABLE count=40320 max=8` (exit 0) on pass, or `REJECTED_NCT3_TABLE`
(exit 1) on failure.
-/

private def isSpaceByte (b : UInt8) : Bool :=
  b == 32 || b == 10 || b == 13 || b == 9

private def parseNatTable (bytes : ByteArray) : Except String (Array Nat) := Id.run do
  let mut out : Array Nat := Array.mkEmpty 40320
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

def main (args : List String) : IO UInt32 := do
  match args with
  | [path] =>
    let bytes ← try
      IO.FS.readBinFile path
    catch e =>
      IO.println s!"REJECTED_NCT3_TABLE error=read_failed detail={e}"
      return 1
    match parseNatTable bytes with
    | Except.error msg =>
      IO.println s!"REJECTED_NCT3_TABLE error=parse_failed detail={msg}"
      return 1
    | Except.ok table =>
      if Nct3.checkNct3Table table then
        let mut maxDist : Nat := 0
        for d in table do
          if d > maxDist then
            maxDist := d
        let mut hist : Array Nat := Array.replicate (maxDist + 1) 0
        for d in table do
          hist := hist.set! d (hist[d]! + 1)
        for k in [:hist.size] do
          IO.println s!"layer {k}: {hist[k]!}"
        IO.println s!"VERIFIED_NCT3_TABLE count={table.size} max={maxDist}"
        return 0
      else
        IO.println s!"REJECTED_NCT3_TABLE count={table.size}"
        return 1
  | _ =>
    IO.println "usage: check_nct3_table <table_file>"
    IO.println "REJECTED_NCT3_TABLE error=invalid_args"
    return 1
