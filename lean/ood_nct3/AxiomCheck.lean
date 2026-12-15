import Nct3
import Nct3Checker

/-!
# Axiom Audit for `ood_nct3`

Verifies that every headline theorem in `Nct3` and `Nct3Checker` depends ONLY on
standard Lean 4 axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero
unproven placeholders, zero compiler-trust boolean reduction, and zero custom axioms.
-/

#print axioms Nct3.Perm8.ext
#print axioms Nct3.idxToPerm_permToIdx
#print axioms Nct3.permToIdx_idxToPerm
#print axioms Nct3.permToIdx_id
#print axioms Nct3.gatePerm_involutive
#print axioms Nct3.nctUB_wire_perm_invariant
#print axioms Nct3.nctLB_wire_perm_invariant
#print axioms Nct3.nct_wire_perm_invariant
#print axioms Nct3.checkNct3Table_ub
#print axioms Nct3.checkNct3Table_circuit_lb
#print axioms Nct3.checkNct3Table_lb
#print axioms Nct3.checkNct3Table_sound
#print axioms Nct3.checkNct3Table_unique
#print axioms Nct3.checkNct3Table_empty_false
#print axioms Nct3.checkNct3Table_wrong_size_false
#print axioms Nct3.checkEntry_bad_id_false
#print axioms Nct3.checkNct3Table_bad_id_false
