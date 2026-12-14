import FcKernel.CertHelpers
import FcKernel.Certs.Grid3x3_rim_p_c0
import FcKernel.Certs.Grid3x3_rim_p_c1
import FcKernel.Certs.Grid3x3_rim_p_c2

namespace FcKernel.Certs

theorem s_Grid3x3_rim_p_750 : FcLB (evalCNF [[0, 9], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19], [9, 13, 14]]) 10 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_749

theorem s_Grid3x3_rim_p_751 : FcLB (evalCNF [[13, 15], [14, 18], [9, 13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_752 : FcLB (evalCNF [[0, 9], [13, 15], [9, 13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_753 : FcLB (evalCNF [[13, 15], [14, 18]]) 3 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_700

theorem s_Grid3x3_rim_p_754 : FcLB (evalCNF [[9], [13, 15], [14, 18]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_753

theorem s_Grid3x3_rim_p_755 : FcLB (evalCNF [[13], [0, 9]]) 2 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_618

theorem s_Grid3x3_rim_p_756 : FcLB (evalCNF [[0, 9], [13, 15]]) 3 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_755

theorem s_Grid3x3_rim_p_757 : FcLB (evalCNF [[14], [0, 9], [13, 15]]) 4 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_756

theorem s_Grid3x3_rim_p_758 : FcLB (evalCNF [[14], [13, 15]]) 2 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_192

theorem s_Grid3x3_rim_p_759 : FcLB (evalCNF [[9], [14], [13, 15]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_758

theorem s_Grid3x3_rim_p_760 : FcLB (evalCNF [[0, 9], [13, 15], [14, 18], [9, 13, 14]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 18) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_rim_p_751 s_Grid3x3_rim_p_752 s_Grid3x3_rim_p_754 s_Grid3x3_rim_p_757 s_Grid3x3_rim_p_759

theorem s_Grid3x3_rim_p_761 : FcLB (evalCNF [[19], [0, 9], [13, 15], [14, 18], [9, 13, 14]]) 8 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_760

theorem s_Grid3x3_rim_p_762 : FcLB (evalCNF [[0, 9], [13, 15], [14, 18], [18, 19], [9, 13, 14]]) 8 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_760

theorem s_Grid3x3_rim_p_763 : FcLB (evalCNF [[0, 9], [13, 15], [14, 18], [17, 19], [18, 19], [9, 13, 14]]) 10 :=
  cnf_split2 (v := 17) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_761 s_Grid3x3_rim_p_762

theorem s_Grid3x3_rim_p_764 : FcLB (evalCNF [[0, 9], [13, 15], [14, 18], [17, 19], [18, 19], [9, 13, 14], [12, 15, 17]]) 12 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_750 s_Grid3x3_rim_p_763

theorem s_Grid3x3_rim_p_765 : FcLB (evalCNF [[0, 9], [14, 18], [17, 19], [18, 19], [9, 13, 14], [11, 13, 15], [12, 15, 17]]) 13 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_764

theorem s_Grid3x3_rim_p_766 : FcLB (evalCNF [[11]]) 0 :=
  cnf_triv [[11]]

theorem s_Grid3x3_rim_p_767 : FcLB (evalCNF [[11, 13]]) 1 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_766

theorem s_Grid3x3_rim_p_768 : FcLB (evalCNF [[9], [11, 13]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_767

theorem s_Grid3x3_rim_p_769 : FcLB (evalCNF [[0, 9], [11, 13]]) 3 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_768

theorem s_Grid3x3_rim_p_770 : FcLB (evalCNF [[14], [0, 9], [11, 13]]) 4 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_769

theorem s_Grid3x3_rim_p_771 : FcLB (evalCNF [[0, 9], [11, 13], [14, 18], [9, 13, 14]]) 7 :=
  cnf_f1_pair_cc (v1 := 11) (v2 := 18) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_rim_p_163 s_Grid3x3_rim_p_379 s_Grid3x3_rim_p_166 s_Grid3x3_rim_p_770 s_Grid3x3_rim_p_171

theorem s_Grid3x3_rim_p_772 : FcLB (evalCNF [[19], [0, 9], [11, 13], [14, 18], [9, 13, 14]]) 8 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_771

theorem s_Grid3x3_rim_p_773 : FcLB (evalCNF [[0, 9], [11, 13], [14, 18], [18, 19], [9, 13, 14]]) 8 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_771

theorem s_Grid3x3_rim_p_774 : FcLB (evalCNF [[0, 9], [11, 13], [14, 18], [17, 19], [18, 19], [9, 13, 14]]) 10 :=
  cnf_split2 (v := 17) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_772 s_Grid3x3_rim_p_773

theorem s_Grid3x3_rim_p_775 : FcLB (evalCNF [[0, 9], [14, 18], [17, 19], [18, 19], [9, 13, 14], [11, 13, 15]]) 11 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_774

theorem s_Grid3x3_rim_p_776 : FcLB (evalCNF [[0, 9], [10, 11], [14, 18], [17, 19], [18, 19], [9, 13, 14], [11, 13, 15]]) 12 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_775

theorem s_Grid3x3_rim_p_777 : FcLB (evalCNF [[13], [10, 11], [10, 12], [12, 17], [17, 19]]) 6 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_415

theorem s_Grid3x3_rim_p_778 : FcLB (evalCNF [[13], [18], [10, 11], [10, 12], [12, 17], [17, 19]]) 7 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_777

theorem s_Grid3x3_rim_p_779 : FcLB (evalCNF [[17], [11, 13], [13, 14], [14, 18], [18, 19]]) 6 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_499

theorem s_Grid3x3_rim_p_780 : FcLB (evalCNF [[10], [17], [11, 13], [13, 14], [14, 18], [18, 19]]) 7 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_779

theorem s_Grid3x3_rim_p_781 : FcLB (evalCNF [[10, 11], [10, 12], [11, 13], [12, 17], [13, 14], [14, 18], [17, 19], [18, 19]]) 11 :=
  have hn : isNormCNF [[10, 11], [10, 12], [11, 13], [12, 17], [13, 14], [14, 18], [17, 19], [18, 19]] = true := rfl
  have hr0_10 : restrictCNF [[10, 11], [10, 12], [11, 13], [12, 17], [13, 14], [14, 18], [17, 19], [18, 19]] 10 false = [[11], [12], [13, 14], [14, 18], [17, 19], [18, 19]] := rfl
  have hn0_10 : isNormCNF [[11], [12], [13, 14], [14, 18], [17, 19], [18, 19]] = true := rfl
  have hr1_10 : restrictCNF [[10, 11], [10, 12], [11, 13], [12, 17], [13, 14], [14, 18], [17, 19], [18, 19]] 10 true = [[11, 13], [12, 17], [13, 14], [14, 18], [17, 19], [18, 19]] := rfl
  have hn1_10 : isNormCNF [[11, 13], [12, 17], [13, 14], [14, 18], [17, 19], [18, 19]] = true := rfl
  have hr0_11 : restrictCNF [[10, 11], [10, 12], [11, 13], [12, 17], [13, 14], [14, 18], [17, 19], [18, 19]] 11 false = [[10], [13], [12, 17], [14, 18], [17, 19], [18, 19]] := rfl
  have hn0_11 : isNormCNF [[10], [13], [12, 17], [14, 18], [17, 19], [18, 19]] = true := rfl
  have hr1_11 : restrictCNF [[10, 11], [10, 12], [11, 13], [12, 17], [13, 14], [14, 18], [17, 19], [18, 19]] 11 true = [[10, 12], [12, 17], [13, 14], [14, 18], [17, 19], [18, 19]] := rfl
  have hn1_11 : isNormCNF [[10, 12], [12, 17], [13, 14], [14, 18], [17, 19], [18, 19]] = true := rfl
  have hr0_12 : restrictCNF [[10, 11], [10, 12], [11, 13], [12, 17], [13, 14], [14, 18], [17, 19], [18, 19]] 12 false = [[10], [17], [11, 13], [13, 14], [14, 18], [18, 19]] := rfl
  have hn0_12 : isNormCNF [[10], [17], [11, 13], [13, 14], [14, 18], [18, 19]] = true := rfl
  have hr1_12 : restrictCNF [[10, 11], [10, 12], [11, 13], [12, 17], [13, 14], [14, 18], [17, 19], [18, 19]] 12 true = [[10, 11], [11, 13], [13, 14], [14, 18], [17, 19], [18, 19]] := rfl
  have hn1_12 : isNormCNF [[10, 11], [11, 13], [13, 14], [14, 18], [17, 19], [18, 19]] = true := rfl
  have hr0_13 : restrictCNF [[10, 11], [10, 12], [11, 13], [12, 17], [13, 14], [14, 18], [17, 19], [18, 19]] 13 false = [[11], [14], [10, 12], [12, 17], [17, 19], [18, 19]] := rfl
  have hn0_13 : isNormCNF [[11], [14], [10, 12], [12, 17], [17, 19], [18, 19]] = true := rfl
  have hr1_13 : restrictCNF [[10, 11], [10, 12], [11, 13], [12, 17], [13, 14], [14, 18], [17, 19], [18, 19]] 13 true = [[10, 11], [10, 12], [12, 17], [14, 18], [17, 19], [18, 19]] := rfl
  have hr0_14 : restrictCNF [[10, 11], [10, 12], [11, 13], [12, 17], [13, 14], [14, 18], [17, 19], [18, 19]] 14 false = [[13], [18], [10, 11], [10, 12], [12, 17], [17, 19]] := rfl
  have hn0_14 : isNormCNF [[13], [18], [10, 11], [10, 12], [12, 17], [17, 19]] = true := rfl
  have hr1_14 : restrictCNF [[10, 11], [10, 12], [11, 13], [12, 17], [13, 14], [14, 18], [17, 19], [18, 19]] 14 true = [[10, 11], [10, 12], [11, 13], [12, 17], [17, 19], [18, 19]] := rfl
  have hn1_14 : isNormCNF [[10, 11], [10, 12], [11, 13], [12, 17], [17, 19], [18, 19]] = true := rfl
  have hr0_17 : restrictCNF [[10, 11], [10, 12], [11, 13], [12, 17], [13, 14], [14, 18], [17, 19], [18, 19]] 17 false = [[12], [19], [10, 11], [11, 13], [13, 14], [14, 18]] := rfl
  have hn0_17 : isNormCNF [[12], [19], [10, 11], [11, 13], [13, 14], [14, 18]] = true := rfl
  have hr1_17 : restrictCNF [[10, 11], [10, 12], [11, 13], [12, 17], [13, 14], [14, 18], [17, 19], [18, 19]] 17 true = [[10, 11], [10, 12], [11, 13], [13, 14], [14, 18], [18, 19]] := rfl
  have hn1_17 : isNormCNF [[10, 11], [10, 12], [11, 13], [13, 14], [14, 18], [18, 19]] = true := rfl
  have hr0_18 : restrictCNF [[10, 11], [10, 12], [11, 13], [12, 17], [13, 14], [14, 18], [17, 19], [18, 19]] 18 false = [[14], [19], [10, 11], [10, 12], [11, 13], [12, 17]] := rfl
  have hn0_18 : isNormCNF [[14], [19], [10, 11], [10, 12], [11, 13], [12, 17]] = true := rfl
  have hr1_18 : restrictCNF [[10, 11], [10, 12], [11, 13], [12, 17], [13, 14], [14, 18], [17, 19], [18, 19]] 18 true = [[10, 11], [10, 12], [11, 13], [12, 17], [13, 14], [17, 19]] := rfl
  have hn1_18 : isNormCNF [[10, 11], [10, 12], [11, 13], [12, 17], [13, 14], [17, 19]] = true := rfl
  have hr0_19 : restrictCNF [[10, 11], [10, 12], [11, 13], [12, 17], [13, 14], [14, 18], [17, 19], [18, 19]] 19 false = [[17], [18], [10, 11], [10, 12], [11, 13], [13, 14]] := rfl
  have hn0_19 : isNormCNF [[17], [18], [10, 11], [10, 12], [11, 13], [13, 14]] = true := rfl
  have hr1_19 : restrictCNF [[10, 11], [10, 12], [11, 13], [12, 17], [13, 14], [14, 18], [17, 19], [18, 19]] 19 true = [[10, 11], [10, 12], [11, 13], [12, 17], [13, 14], [14, 18]] := rfl
  have hn1_19 : isNormCNF [[10, 11], [10, 12], [11, 13], [12, 17], [13, 14], [14, 18]] = true := rfl
  cnf_first_gate (vs := [10, 11, 12, 13, 14, 17, 18, 19]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_503 rfl (le_of_ble rfl) s_Grid3x3_rim_p_424) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_424) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_492) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_424)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_442 rfl (le_of_ble rfl) s_Grid3x3_rim_p_492) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_480) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_492) (fg_km1_d2 hn hn1_12 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_492)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_511 rfl (le_of_ble rfl) s_Grid3x3_rim_p_417) (fg_km2_d2 hn hn0_10 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_417) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_492) (fg_km2_d2 hn hn1_10 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_417)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_442 rfl (le_of_ble rfl) s_Grid3x3_rim_p_492) (fg_km2_d2 hn hn0_10 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_490) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_492) (fg_km1_d2 hn hn1_14 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_492)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_724 rfl (le_of_ble rfl) s_Grid3x3_rim_p_407) (fg_km2_d2 hn hn0_10 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_407) (fg_km1_d2 hn hn0_17 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_492) (fg_km2_d2 hn hn1_10 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_407)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_431 rfl (le_of_ble rfl) s_Grid3x3_rim_p_496) (fg_km2_d2 hn hn0_10 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_496) (fg_km1_d2 hn hn0_18 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_492) (fg_km2_d2 hn hn1_10 hr1_10 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_496)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_19 hr0_10 hr1_10 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_442 rfl (le_of_ble rfl) s_Grid3x3_rim_p_492) (fg_km2_d2 hn hn0_10 hr0_10 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_419) (fg_km1_d2 hn hn0_19 hr1_10 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_492) (fg_km1_d2 hn hn1_19 hr1_10 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_492)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_503 rfl (le_of_ble rfl) s_Grid3x3_rim_p_424) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_480) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_424) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_424)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_511 rfl (le_of_ble rfl) s_Grid3x3_rim_p_417) (fg_km2_d2 hn hn0_11 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_417) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_424) (fg_km2_d2 hn hn1_11 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_417)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_503 rfl (le_of_ble rfl) s_Grid3x3_rim_p_424) (fg_km2_d2 hn hn0_11 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_490) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_424) (fg_km1_d2 hn hn1_14 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_424)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_11 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_503 rfl (le_of_ble rfl) s_Grid3x3_rim_p_424) (fg_km2_d2 hn hn0_11 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_407) (fg_km1_d2 hn hn0_17 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_424) (fg_km1_d2 hn hn1_17 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_424)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_431 rfl (le_of_ble rfl) s_Grid3x3_rim_p_496) (fg_km2_d2 hn hn0_11 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_496) (fg_km1_d2 hn hn0_18 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_424) (fg_km2_d2 hn hn1_11 hr1_11 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_496)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_19 hr0_11 hr1_11 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_503 rfl (le_of_ble rfl) s_Grid3x3_rim_p_424) (fg_km2_d2 hn hn0_11 hr0_11 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_419) (fg_km1_d2 hn hn0_19 hr1_11 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_424) (fg_km1_d2 hn hn1_19 hr1_11 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_424)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_511 rfl (le_of_ble rfl) s_Grid3x3_rim_p_417) (fg_km2_d2 hn hn0_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_417) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_480) (fg_km2_d2 hn hn1_12 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_417)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_778 rfl (le_of_ble rfl) s_Grid3x3_rim_p_490) (fg_km2_d2 hn hn0_12 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_490) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_480) (fg_km2_d2 hn hn1_12 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_490)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_724 rfl (le_of_ble rfl) s_Grid3x3_rim_p_407) (fg_km2_d2 hn hn0_12 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_407) (fg_km1_d2 hn hn0_17 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_480) (fg_km2_d2 hn hn1_12 hr1_12 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_407)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_431 rfl (le_of_ble rfl) s_Grid3x3_rim_p_496) (fg_km2_d2 hn hn0_12 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_496) (fg_km1_d2 hn hn0_18 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_480) (fg_km2_d2 hn hn1_12 hr1_12 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_496)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_19 hr0_12 hr1_12 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_780 rfl (le_of_ble rfl) s_Grid3x3_rim_p_480) (fg_km2_d2 hn hn0_12 hr0_12 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_419) (fg_km1_d2 hn hn0_19 hr1_12 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_480) (fg_km1_d2 hn hn1_19 hr1_12 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_480)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_511 rfl (le_of_ble rfl) s_Grid3x3_rim_p_417) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_490) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_417) (fg_km1_d2 hn hn1_14 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_417)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_13 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_511 rfl (le_of_ble rfl) s_Grid3x3_rim_p_417) (fg_km2_d2 hn hn0_13 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_407) (fg_km1_d2 hn hn0_17 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_417) (fg_km1_d2 hn hn1_17 hr1_13 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_417)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_13 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_511 rfl (le_of_ble rfl) s_Grid3x3_rim_p_417) (fg_km2_d2 hn hn0_13 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_496) (fg_km1_d2 hn hn0_18 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_417) (fg_km1_d2 hn hn1_18 hr1_13 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_417)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_19 hr0_13 hr1_13 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_511 rfl (le_of_ble rfl) s_Grid3x3_rim_p_417) (fg_km2_d2 hn hn0_13 hr0_13 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_419) (fg_km1_d2 hn hn0_19 hr1_13 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_417) (fg_km1_d2 hn hn1_19 hr1_13 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_417)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_14 hr0_14 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_724 rfl (le_of_ble rfl) s_Grid3x3_rim_p_407) (fg_km2_d2 hn hn0_14 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_407) (fg_km1_d2 hn hn0_17 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_490) (fg_km2_d2 hn hn1_14 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_407)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_14 hr0_14 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_431 rfl (le_of_ble rfl) s_Grid3x3_rim_p_496) (fg_km2_d2 hn hn0_14 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_496) (fg_km1_d2 hn hn0_18 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_490) (fg_km2_d2 hn hn1_14 hr1_14 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_496)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_19 hr0_14 hr1_14 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_778 rfl (le_of_ble rfl) s_Grid3x3_rim_p_490) (fg_km2_d2 hn hn0_14 hr0_14 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_419) (fg_km1_d2 hn hn0_19 hr1_14 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_490) (fg_km1_d2 hn hn1_19 hr1_14 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_490)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_17 hr0_17 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_431 rfl (le_of_ble rfl) s_Grid3x3_rim_p_496) (fg_km2_d2 hn hn0_17 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_496) (fg_km1_d2 hn hn0_18 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_407) (fg_km2_d2 hn hn1_17 hr1_17 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_496)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_19 hr0_17 hr1_17 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_724 rfl (le_of_ble rfl) s_Grid3x3_rim_p_407) (fg_km2_d2 hn hn0_17 hr0_17 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_419) (fg_km1_d2 hn hn0_19 hr1_17 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_407) (fg_km1_d2 hn hn1_19 hr1_17 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_407)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_19 hr0_18 hr1_18 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_431 rfl (le_of_ble rfl) s_Grid3x3_rim_p_496) (fg_km2_d2 hn hn0_18 hr0_18 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_419) (fg_km1_d2 hn hn0_19 hr1_18 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_496) (fg_km1_d2 hn hn1_19 hr1_18 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_496)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_Grid3x3_rim_p_782 : FcLB (evalCNF [[10, 11], [10, 12], [13, 14], [14, 18], [17, 19], [18, 19], [11, 13, 15], [12, 15, 17]]) 12 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_781

theorem s_Grid3x3_rim_p_783 : FcLB (evalCNF [[10, 11], [10, 12], [14, 18], [17, 19], [18, 19], [9, 13, 14], [11, 13, 15], [12, 15, 17]]) 13 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_782

theorem s_Grid3x3_rim_p_784 : FcLB (evalCNF [[0, 9], [9, 13], [10, 11], [10, 12], [17, 19], [11, 13, 15], [12, 15, 17]]) 11 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_720

theorem s_Grid3x3_rim_p_785 : FcLB (evalCNF [[18], [0, 9], [9, 13], [10, 11], [10, 12], [17, 19], [11, 13, 15], [12, 15, 17]]) 12 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_784

theorem s_Grid3x3_rim_p_786 : FcLB (evalCNF [[17], [10, 11], [10, 12], [11, 15]]) 5 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_574

theorem s_Grid3x3_rim_p_787 : FcLB (evalCNF [[10, 11], [10, 12], [11, 15], [12, 15, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_788 : FcLB (evalCNF [[10, 11], [10, 12], [11, 15], [17, 19], [12, 15, 17]]) 7 :=
  cnf_split2 (v := 19) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_786 s_Grid3x3_rim_p_787

theorem s_Grid3x3_rim_p_789 : FcLB (evalCNF [[18], [10, 11], [10, 12], [11, 15], [17, 19], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_788

theorem s_Grid3x3_rim_p_790 : FcLB (evalCNF [[10, 11], [10, 12], [11, 15], [17, 19], [18, 19], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_788

theorem s_Grid3x3_rim_p_791 : FcLB (evalCNF [[10, 11], [10, 12], [11, 15], [14, 18], [17, 19], [18, 19], [12, 15, 17]]) 10 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_789 s_Grid3x3_rim_p_790

theorem s_Grid3x3_rim_p_792 : FcLB (evalCNF [[9], [10, 11], [10, 12], [11, 15], [14, 18], [17, 19], [18, 19], [12, 15, 17]]) 11 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_791

theorem s_Grid3x3_rim_p_793 : FcLB (evalCNF [[9, 14], [10, 11], [10, 12], [11, 15], [14, 18], [17, 19], [18, 19], [12, 15, 17]]) 11 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_591

theorem s_Grid3x3_rim_p_794 : FcLB (evalCNF [[0, 9], [9, 14], [10, 11], [10, 12], [11, 15], [14, 18], [17, 19], [18, 19], [12, 15, 17]]) 13 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_792 s_Grid3x3_rim_p_793

theorem s_Grid3x3_rim_p_795 : FcLB (evalCNF [[13], [10, 11], [10, 12], [12, 15]]) 5 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_708

theorem s_Grid3x3_rim_p_796 : FcLB (evalCNF [[10, 11], [10, 12], [12, 15], [11, 13, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_797 : FcLB (evalCNF [[9, 13], [10, 11], [10, 12], [12, 15], [11, 13, 15]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_795 s_Grid3x3_rim_p_796

theorem s_Grid3x3_rim_p_798 : FcLB (evalCNF [[10, 11], [10, 12], [12, 15], [9, 13, 14], [11, 13, 15]]) 8 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_797

theorem s_Grid3x3_rim_p_799 : FcLB (evalCNF [[10, 11], [10, 12], [12, 15], [14, 18], [9, 13, 14], [11, 13, 15]]) 9 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_798

theorem s_Grid3x3_rim_p_800 : FcLB (evalCNF [[10, 11], [10, 12], [12, 15], [13, 14], [11, 13, 15]]) 7 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_795 s_Grid3x3_rim_p_796

theorem s_Grid3x3_rim_p_801 : FcLB (evalCNF [[10, 11], [10, 12], [12, 15], [9, 13, 14], [11, 13, 15]]) 8 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_800

theorem s_Grid3x3_rim_p_802 : FcLB (evalCNF [[0, 9], [10, 11], [10, 12], [12, 15], [9, 13, 14], [11, 13, 15]]) 9 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_801

theorem s_Grid3x3_rim_p_803 : FcLB (evalCNF [[14], [10, 11], [10, 12], [12, 15], [11, 13, 15]]) 6 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_796

theorem s_Grid3x3_rim_p_804 : FcLB (evalCNF [[10, 11], [10, 12], [12, 15], [14, 18], [11, 13, 15]]) 7 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_803

theorem s_Grid3x3_rim_p_805 : FcLB (evalCNF [[9], [10, 11], [10, 12], [12, 15], [14, 18], [11, 13, 15]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_804

theorem s_Grid3x3_rim_p_806 : FcLB (evalCNF [[9], [10, 11], [10, 12], [12, 15], [11, 13, 15]]) 6 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_796

theorem s_Grid3x3_rim_p_807 : FcLB (evalCNF [[0, 9], [10, 11], [10, 12], [12, 15], [11, 13, 15]]) 7 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_806

theorem s_Grid3x3_rim_p_808 : FcLB (evalCNF [[14], [0, 9], [10, 11], [10, 12], [12, 15], [11, 13, 15]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_807

theorem s_Grid3x3_rim_p_809 : FcLB (evalCNF [[9], [14], [10, 11], [10, 12], [12, 15], [11, 13, 15]]) 7 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_803

theorem s_Grid3x3_rim_p_810 : FcLB (evalCNF [[0, 9], [10, 11], [10, 12], [12, 15], [14, 18], [9, 13, 14], [11, 13, 15]]) 11 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 18) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_rim_p_799 s_Grid3x3_rim_p_802 s_Grid3x3_rim_p_805 s_Grid3x3_rim_p_808 s_Grid3x3_rim_p_809

theorem s_Grid3x3_rim_p_811 : FcLB (evalCNF [[19], [0, 9], [10, 11], [10, 12], [12, 15], [14, 18], [9, 13, 14], [11, 13, 15]]) 12 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_810

theorem s_Grid3x3_rim_p_812 : FcLB (evalCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]]) 8 :=
  have hn : isNormCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] = true := rfl
  have hr0_13 : restrictCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 13 false = [[14], [15], [17, 19], [18, 19]] := rfl
  have hn0_13 : isNormCNF [[14], [15], [17, 19], [18, 19]] = true := rfl
  have hr1_13 : restrictCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 13 true = [[14, 18], [15, 17], [17, 19], [18, 19]] := rfl
  have hn1_13 : isNormCNF [[14, 18], [15, 17], [17, 19], [18, 19]] = true := rfl
  have hr0_14 : restrictCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 14 false = [[13], [18], [15, 17], [17, 19]] := rfl
  have hn0_14 : isNormCNF [[13], [18], [15, 17], [17, 19]] = true := rfl
  have hr1_14 : restrictCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 14 true = [[13, 15], [15, 17], [17, 19], [18, 19]] := rfl
  have hr0_15 : restrictCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 15 false = [[13], [17], [14, 18], [18, 19]] := rfl
  have hn0_15 : isNormCNF [[13], [17], [14, 18], [18, 19]] = true := rfl
  have hr1_15 : restrictCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 15 true = [[13, 14], [14, 18], [17, 19], [18, 19]] := rfl
  have hn1_15 : isNormCNF [[13, 14], [14, 18], [17, 19], [18, 19]] = true := rfl
  have hr0_17 : restrictCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 17 false = [[15], [19], [13, 14], [14, 18]] := rfl
  have hn0_17 : isNormCNF [[15], [19], [13, 14], [14, 18]] = true := rfl
  have hr1_17 : restrictCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 17 true = [[13, 14], [13, 15], [14, 18], [18, 19]] := rfl
  have hn1_17 : isNormCNF [[13, 14], [13, 15], [14, 18], [18, 19]] = true := rfl
  have hr0_18 : restrictCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 18 false = [[14], [19], [13, 15], [15, 17]] := rfl
  have hn0_18 : isNormCNF [[14], [19], [13, 15], [15, 17]] = true := rfl
  have hr1_18 : restrictCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 18 true = [[13, 14], [13, 15], [15, 17], [17, 19]] := rfl
  have hn1_18 : isNormCNF [[13, 14], [13, 15], [15, 17], [17, 19]] = true := rfl
  have hr0_19 : restrictCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 19 false = [[17], [18], [13, 14], [13, 15]] := rfl
  have hn0_19 : isNormCNF [[17], [18], [13, 14], [13, 15]] = true := rfl
  have hr1_19 : restrictCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 19 true = [[13, 14], [13, 15], [14, 18], [15, 17]] := rfl
  have hn1_19 : isNormCNF [[13, 14], [13, 15], [14, 18], [15, 17]] = true := rfl
  cnf_first_gate (vs := [13, 14, 15, 17, 18, 19]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_741 rfl (le_of_ble rfl) s_Grid3x3_rim_p_106) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_106) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_40) (fg_km2_d2 hn hn1_13 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_106)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_744 rfl (le_of_ble rfl) s_Grid3x3_rim_p_440) (fg_km2_d2 hn hn0_13 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_440) (fg_km1_d2 hn hn0_15 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_40) (fg_km2_d2 hn hn1_13 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_440)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_118 rfl (le_of_ble rfl) s_Grid3x3_rim_p_104) (fg_km2_d2 hn hn0_13 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_104) (fg_km1_d2 hn hn0_17 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_40) (fg_km2_d2 hn hn1_13 hr1_13 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_104)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_747 rfl (le_of_ble rfl) s_Grid3x3_rim_p_738) (fg_km2_d2 hn hn0_13 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_738) (fg_km1_d2 hn hn0_18 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_40) (fg_km2_d2 hn hn1_13 hr1_13 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_738)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_19 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_54 rfl (le_of_ble rfl) s_Grid3x3_rim_p_41) (fg_km2_d2 hn hn0_13 hr0_13 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_41) (fg_km1_d2 hn hn0_19 hr1_13 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_40) (fg_km2_d2 hn hn1_13 hr1_13 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_41)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_14 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_741 rfl (le_of_ble rfl) s_Grid3x3_rim_p_106) (fg_km2_d2 hn hn0_14 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_440) (fg_km1_d2 hn hn0_15 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_106) (fg_km1_d2 hn hn1_15 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_106)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_14 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_741 rfl (le_of_ble rfl) s_Grid3x3_rim_p_106) (fg_km2_d2 hn hn0_14 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_104) (fg_km1_d2 hn hn0_17 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_106) (fg_km1_d2 hn hn1_17 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_106)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_14 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_741 rfl (le_of_ble rfl) s_Grid3x3_rim_p_106) (fg_km2_d2 hn hn0_14 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_738) (fg_km1_d2 hn hn0_18 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_106) (fg_km1_d2 hn hn1_18 hr1_14 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_106)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_19 hr0_14 hr1_14 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_741 rfl (le_of_ble rfl) s_Grid3x3_rim_p_106) (fg_km2_d2 hn hn0_14 hr0_14 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_41) (fg_km1_d2 hn hn0_19 hr1_14 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_106) (fg_km1_d2 hn hn1_19 hr1_14 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_106)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_15 hr0_15 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_118 rfl (le_of_ble rfl) s_Grid3x3_rim_p_104) (fg_km2_d2 hn hn0_15 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_104) (fg_km1_d2 hn hn0_17 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_440) (fg_km2_d2 hn hn1_15 hr1_15 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_104)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_15 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_744 rfl (le_of_ble rfl) s_Grid3x3_rim_p_440) (fg_km2_d2 hn hn0_15 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_738) (fg_km1_d2 hn hn0_18 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_440) (fg_km1_d2 hn hn1_18 hr1_15 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_440)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_19 hr0_15 hr1_15 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_744 rfl (le_of_ble rfl) s_Grid3x3_rim_p_440) (fg_km2_d2 hn hn0_15 hr0_15 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_41) (fg_km1_d2 hn hn0_19 hr1_15 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_440) (fg_km1_d2 hn hn1_19 hr1_15 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_440)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_17 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_118 rfl (le_of_ble rfl) s_Grid3x3_rim_p_104) (fg_km2_d2 hn hn0_17 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_738) (fg_km1_d2 hn hn0_18 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_104) (fg_km1_d2 hn hn1_18 hr1_17 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_104)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_19 hr0_17 hr1_17 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_118 rfl (le_of_ble rfl) s_Grid3x3_rim_p_104) (fg_km2_d2 hn hn0_17 hr0_17 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_41) (fg_km1_d2 hn hn0_19 hr1_17 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_104) (fg_km1_d2 hn hn1_19 hr1_17 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_104)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_18 hr0_18 hr0_19 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_54 rfl (le_of_ble rfl) s_Grid3x3_rim_p_41) (fg_km2_d2 hn hn0_18 hr0_18 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_41) (fg_km1_d2 hn hn0_19 hr1_18 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_738) (fg_km2_d2 hn hn1_18 hr1_18 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_41)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_Grid3x3_rim_p_813 : FcLB (evalCNF [[13, 14], [14, 18], [15, 17], [17, 19], [18, 19], [11, 13, 15]]) 9 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_812

theorem s_Grid3x3_rim_p_814 : FcLB (evalCNF [[14, 18], [15, 17], [17, 19], [18, 19], [9, 13, 14], [11, 13, 15]]) 10 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_813

theorem s_Grid3x3_rim_p_815 : FcLB (evalCNF [[0, 9], [14, 18], [15, 17], [17, 19], [18, 19], [9, 13, 14], [11, 13, 15]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_814

theorem s_Grid3x3_rim_p_816 : FcLB (evalCNF [[10], [0, 9], [14, 18], [15, 17], [17, 19], [18, 19], [9, 13, 14], [11, 13, 15]]) 12 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_815

theorem s_Grid3x3_rim_p_817 : FcLB (evalCNF [[10], [0, 9], [13, 15], [14, 18], [17, 19], [18, 19], [9, 13, 14], [12, 15, 17]]) 13 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_764

theorem s_Grid3x3_rim_p_818 : FcLB (evalCNF [[10, 11], [10, 12], [14, 18], [17, 19], [18, 19], [11, 13, 15], [12, 15, 17]]) 11 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_715

theorem s_Grid3x3_rim_p_819 : FcLB (evalCNF [[9], [10, 11], [10, 12], [14, 18], [17, 19], [18, 19], [11, 13, 15], [12, 15, 17]]) 12 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_818

set_option maxHeartbeats 4000000 in
theorem s_Grid3x3_rim_p_820 : FcLB (evalCNF [[0, 9], [10, 11], [10, 12], [14, 18], [17, 19], [18, 19], [9, 13, 14], [11, 13, 15], [12, 15, 17]]) 15 :=
  have hn : isNormCNF [[0, 9], [10, 11], [10, 12], [14, 18], [17, 19], [18, 19], [9, 13, 14], [11, 13, 15], [12, 15, 17]] = true := rfl
  have hr0_0 : restrictCNF [[0, 9], [10, 11], [10, 12], [14, 18], [17, 19], [18, 19], [9, 13, 14], [11, 13, 15], [12, 15, 17]] 0 false = [[9], [10, 11], [10, 12], [14, 18], [17, 19], [18, 19], [11, 13, 15], [12, 15, 17]] := rfl
  have hn0_0 : isNormCNF [[9], [10, 11], [10, 12], [14, 18], [17, 19], [18, 19], [11, 13, 15], [12, 15, 17]] = true := rfl
  have hr1_0 : restrictCNF [[0, 9], [10, 11], [10, 12], [14, 18], [17, 19], [18, 19], [9, 13, 14], [11, 13, 15], [12, 15, 17]] 0 true = [[10, 11], [10, 12], [14, 18], [17, 19], [18, 19], [9, 13, 14], [11, 13, 15], [12, 15, 17]] := rfl
  have hn1_0 : isNormCNF [[10, 11], [10, 12], [14, 18], [17, 19], [18, 19], [9, 13, 14], [11, 13, 15], [12, 15, 17]] = true := rfl
  have hr0_9 : restrictCNF [[0, 9], [10, 11], [10, 12], [14, 18], [17, 19], [18, 19], [9, 13, 14], [11, 13, 15], [12, 15, 17]] 9 false = [[0], [10, 11], [10, 12], [13, 14], [14, 18], [17, 19], [18, 19], [11, 13, 15], [12, 15, 17]] := rfl
  have hn0_9 : isNormCNF [[0], [10, 11], [10, 12], [13, 14], [14, 18], [17, 19], [18, 19], [11, 13, 15], [12, 15, 17]] = true := rfl
  have hr1_9 : restrictCNF [[0, 9], [10, 11], [10, 12], [14, 18], [17, 19], [18, 19], [9, 13, 14], [11, 13, 15], [12, 15, 17]] 9 true = [[10, 11], [10, 12], [14, 18], [17, 19], [18, 19], [11, 13, 15], [12, 15, 17]] := rfl
  have hn1_9 : isNormCNF [[10, 11], [10, 12], [14, 18], [17, 19], [18, 19], [11, 13, 15], [12, 15, 17]] = true := rfl
  have hr0_10 : restrictCNF [[0, 9], [10, 11], [10, 12], [14, 18], [17, 19], [18, 19], [9, 13, 14], [11, 13, 15], [12, 15, 17]] 10 false = [[11], [12], [0, 9], [14, 18], [17, 19], [18, 19], [9, 13, 14]] := rfl
  have hn0_10 : isNormCNF [[11], [12], [0, 9], [14, 18], [17, 19], [18, 19], [9, 13, 14]] = true := rfl
  have hr1_10 : restrictCNF [[0, 9], [10, 11], [10, 12], [14, 18], [17, 19], [18, 19], [9, 13, 14], [11, 13, 15], [12, 15, 17]] 10 true = [[0, 9], [14, 18], [17, 19], [18, 19], [9, 13, 14], [11, 13, 15], [12, 15, 17]] := rfl
  have hn1_10 : isNormCNF [[0, 9], [14, 18], [17, 19], [18, 19], [9, 13, 14], [11, 13, 15], [12, 15, 17]] = true := rfl
  have hr0_11 : restrictCNF [[0, 9], [10, 11], [10, 12], [14, 18], [17, 19], [18, 19], [9, 13, 14], [11, 13, 15], [12, 15, 17]] 11 false = [[10], [0, 9], [13, 15], [14, 18], [17, 19], [18, 19], [9, 13, 14], [12, 15, 17]] := rfl
  have hn0_11 : isNormCNF [[10], [0, 9], [13, 15], [14, 18], [17, 19], [18, 19], [9, 13, 14], [12, 15, 17]] = true := rfl
  have hr1_11 : restrictCNF [[0, 9], [10, 11], [10, 12], [14, 18], [17, 19], [18, 19], [9, 13, 14], [11, 13, 15], [12, 15, 17]] 11 true = [[0, 9], [10, 12], [14, 18], [17, 19], [18, 19], [9, 13, 14], [12, 15, 17]] := rfl
  have hn1_11 : isNormCNF [[0, 9], [10, 12], [14, 18], [17, 19], [18, 19], [9, 13, 14], [12, 15, 17]] = true := rfl
  have hr0_12 : restrictCNF [[0, 9], [10, 11], [10, 12], [14, 18], [17, 19], [18, 19], [9, 13, 14], [11, 13, 15], [12, 15, 17]] 12 false = [[10], [0, 9], [14, 18], [15, 17], [17, 19], [18, 19], [9, 13, 14], [11, 13, 15]] := rfl
  have hn0_12 : isNormCNF [[10], [0, 9], [14, 18], [15, 17], [17, 19], [18, 19], [9, 13, 14], [11, 13, 15]] = true := rfl
  have hr1_12 : restrictCNF [[0, 9], [10, 11], [10, 12], [14, 18], [17, 19], [18, 19], [9, 13, 14], [11, 13, 15], [12, 15, 17]] 12 true = [[0, 9], [10, 11], [14, 18], [17, 19], [18, 19], [9, 13, 14], [11, 13, 15]] := rfl
  have hn1_12 : isNormCNF [[0, 9], [10, 11], [14, 18], [17, 19], [18, 19], [9, 13, 14], [11, 13, 15]] = true := rfl
  have hr0_13 : restrictCNF [[0, 9], [10, 11], [10, 12], [14, 18], [17, 19], [18, 19], [9, 13, 14], [11, 13, 15], [12, 15, 17]] 13 false = [[0, 9], [9, 14], [10, 11], [10, 12], [11, 15], [14, 18], [17, 19], [18, 19], [12, 15, 17]] := rfl
  have hn0_13 : isNormCNF [[0, 9], [9, 14], [10, 11], [10, 12], [11, 15], [14, 18], [17, 19], [18, 19], [12, 15, 17]] = true := rfl
  have hr1_13 : restrictCNF [[0, 9], [10, 11], [10, 12], [14, 18], [17, 19], [18, 19], [9, 13, 14], [11, 13, 15], [12, 15, 17]] 13 true = [[0, 9], [10, 11], [10, 12], [14, 18], [17, 19], [18, 19], [12, 15, 17]] := rfl
  have hn1_13 : isNormCNF [[0, 9], [10, 11], [10, 12], [14, 18], [17, 19], [18, 19], [12, 15, 17]] = true := rfl
  have hr0_14 : restrictCNF [[0, 9], [10, 11], [10, 12], [14, 18], [17, 19], [18, 19], [9, 13, 14], [11, 13, 15], [12, 15, 17]] 14 false = [[18], [0, 9], [9, 13], [10, 11], [10, 12], [17, 19], [11, 13, 15], [12, 15, 17]] := rfl
  have hn0_14 : isNormCNF [[18], [0, 9], [9, 13], [10, 11], [10, 12], [17, 19], [11, 13, 15], [12, 15, 17]] = true := rfl
  have hr1_14 : restrictCNF [[0, 9], [10, 11], [10, 12], [14, 18], [17, 19], [18, 19], [9, 13, 14], [11, 13, 15], [12, 15, 17]] 14 true = [[0, 9], [10, 11], [10, 12], [17, 19], [18, 19], [11, 13, 15], [12, 15, 17]] := rfl
  have hn1_14 : isNormCNF [[0, 9], [10, 11], [10, 12], [17, 19], [18, 19], [11, 13, 15], [12, 15, 17]] = true := rfl
  have hr0_15 : restrictCNF [[0, 9], [10, 11], [10, 12], [14, 18], [17, 19], [18, 19], [9, 13, 14], [11, 13, 15], [12, 15, 17]] 15 false = [[0, 9], [10, 11], [10, 12], [11, 13], [12, 17], [14, 18], [17, 19], [18, 19], [9, 13, 14]] := rfl
  have hn0_15 : isNormCNF [[0, 9], [10, 11], [10, 12], [11, 13], [12, 17], [14, 18], [17, 19], [18, 19], [9, 13, 14]] = true := rfl
  have hr1_15 : restrictCNF [[0, 9], [10, 11], [10, 12], [14, 18], [17, 19], [18, 19], [9, 13, 14], [11, 13, 15], [12, 15, 17]] 15 true = [[0, 9], [10, 11], [10, 12], [14, 18], [17, 19], [18, 19], [9, 13, 14]] := rfl
  have hn1_15 : isNormCNF [[0, 9], [10, 11], [10, 12], [14, 18], [17, 19], [18, 19], [9, 13, 14]] = true := rfl
  have hr0_17 : restrictCNF [[0, 9], [10, 11], [10, 12], [14, 18], [17, 19], [18, 19], [9, 13, 14], [11, 13, 15], [12, 15, 17]] 17 false = [[19], [0, 9], [10, 11], [10, 12], [12, 15], [14, 18], [9, 13, 14], [11, 13, 15]] := rfl
  have hn0_17 : isNormCNF [[19], [0, 9], [10, 11], [10, 12], [12, 15], [14, 18], [9, 13, 14], [11, 13, 15]] = true := rfl
  have hr1_17 : restrictCNF [[0, 9], [10, 11], [10, 12], [14, 18], [17, 19], [18, 19], [9, 13, 14], [11, 13, 15], [12, 15, 17]] 17 true = [[0, 9], [10, 11], [10, 12], [14, 18], [18, 19], [9, 13, 14], [11, 13, 15]] := rfl
  have hn1_17 : isNormCNF [[0, 9], [10, 11], [10, 12], [14, 18], [18, 19], [9, 13, 14], [11, 13, 15]] = true := rfl
  have hr0_18 : restrictCNF [[0, 9], [10, 11], [10, 12], [14, 18], [17, 19], [18, 19], [9, 13, 14], [11, 13, 15], [12, 15, 17]] 18 false = [[14], [19], [0, 9], [10, 11], [10, 12], [11, 13, 15], [12, 15, 17]] := rfl
  have hn0_18 : isNormCNF [[14], [19], [0, 9], [10, 11], [10, 12], [11, 13, 15], [12, 15, 17]] = true := rfl
  have hr1_18 : restrictCNF [[0, 9], [10, 11], [10, 12], [14, 18], [17, 19], [18, 19], [9, 13, 14], [11, 13, 15], [12, 15, 17]] 18 true = [[0, 9], [10, 11], [10, 12], [17, 19], [9, 13, 14], [11, 13, 15], [12, 15, 17]] := rfl
  have hn1_18 : isNormCNF [[0, 9], [10, 11], [10, 12], [17, 19], [9, 13, 14], [11, 13, 15], [12, 15, 17]] = true := rfl
  have hr0_19 : restrictCNF [[0, 9], [10, 11], [10, 12], [14, 18], [17, 19], [18, 19], [9, 13, 14], [11, 13, 15], [12, 15, 17]] 19 false = [[17], [18], [0, 9], [10, 11], [10, 12], [9, 13, 14], [11, 13, 15]] := rfl
  have hn0_19 : isNormCNF [[17], [18], [0, 9], [10, 11], [10, 12], [9, 13, 14], [11, 13, 15]] = true := rfl
  have hr1_19 : restrictCNF [[0, 9], [10, 11], [10, 12], [14, 18], [17, 19], [18, 19], [9, 13, 14], [11, 13, 15], [12, 15, 17]] 19 true = [[0, 9], [10, 11], [10, 12], [14, 18], [9, 13, 14], [11, 13, 15], [12, 15, 17]] := rfl
  cnf_first_gate (vs := [0, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_819) (fg_km4 hn hn0_0 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_737) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_783) (fg_km1_d1 hn hr1_0 rfl (le_of_ble rfl) s_Grid3x3_rim_p_783)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_819) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_819) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_783) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_783)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_817) (fg_km2_d2 hn hn0_0 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_674) (fg_km2_d2 hn hn1_0 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_817) (fg_km2_d2 hn hn1_0 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_674)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_819) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_819) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_783) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_783)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_819) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_819) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_783) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_783)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_785) (fg_km2_d2 hn hn0_0 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_717) (fg_km2_d2 hn hn1_0 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_785) (fg_km2_d2 hn hn1_0 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_717)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_447) (fg_km1_d2 hn hn1_15 hr0_0 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_819) (fg_km2_d2 hn hn1_0 hr1_0 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_447) (fg_km1_d2 hn hn1_15 hr1_0 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_783)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_0 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_819) (fg_km1_d2 hn hn1_17 hr0_0 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_819) (fg_km1_d2 hn hn0_17 hr1_0 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_783) (fg_km1_d2 hn hn1_17 hr1_0 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_783)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_0 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_819) (fg_km2_d2 hn hn0_0 hr0_0 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_722) (fg_km1_d2 hn hn0_18 hr1_0 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_783) (fg_km2_d2 hn hn1_0 hr1_0 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_722)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_0 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_819) (fg_km2_d2 hn hn0_0 hr0_0 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_693) (fg_km1_d2 hn hn0_19 hr1_0 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_783) (fg_km2_d2 hn hn1_0 hr1_0 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_693)) forall_mem_nil)))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_737) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_765) (fg_km4 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_765) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_765)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_817) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_674) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_817) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_674)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_816) (fg_km2_d2 hn hn0_9 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_776) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_816) (fg_km2_d2 hn hn1_9 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_776)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_737) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_737) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_794) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_737)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_785) (fg_km2_d2 hn hn0_9 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_717) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_785) (fg_km2_d2 hn hn1_9 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_717)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_447) (fg_km1_d2 hn hn1_15 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_737) (fg_km2_d2 hn hn1_9 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_447) (fg_km4 hn hn1_9 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_447)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_811) (fg_km2_d2 hn hn0_9 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_707) (fg_km2_d2 hn hn1_9 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_811) (fg_km2_d2 hn hn1_9 hr1_9 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_707)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_9 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_737) (fg_km2_d2 hn hn0_9 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_722) (fg_km3 hn hn0_18 hr0_9 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_737) (fg_km2_d2 hn hn1_9 hr1_9 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_722)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_9 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_737) (fg_km2_d2 hn hn0_9 hr0_9 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_693) (fg_km4 hn hn1_9 hr1_9 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_693) (fg_km2_d2 hn hn1_9 hr1_9 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_693)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_817) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_674) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_817) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_674)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_816) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_776) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_816) (fg_km2_d2 hn hn1_10 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_776)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_794) (fg_km3 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_765) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_765) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_765)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_785) (fg_km2_d2 hn hn0_10 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_717) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_785) (fg_km2_d2 hn hn1_10 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_717)) (forall_mem_cons (forall_bool2 (fg_km2_d1 hn hr0_15 rfl (le_of_ble rfl) s_Grid3x3_rim_p_447) (fg_km3 hn hn1_15 hr1_10 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_765) (fg_km2_d2 hn hn1_10 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_447) (fg_km1_d2 hn hn1_15 hr1_10 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_765)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_811) (fg_km2_d2 hn hn0_10 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_707) (fg_km2_d2 hn hn1_10 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_811) (fg_km2_d2 hn hn1_10 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_707)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_18 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_765) (fg_km2_d2 hn hn0_10 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_722) (fg_km1_d2 hn hn0_18 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_765) (fg_km2_d2 hn hn1_10 hr1_10 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_722)) (forall_mem_cons (forall_bool2 (fg_km4 hn hn0_10 hr0_10 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_693) (fg_km2_d2 hn hn0_10 hr0_10 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_693) (fg_km1_d2 hn hn0_19 hr1_10 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_765) (fg_km2_d2 hn hn1_10 hr1_10 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_693)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_817) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_817) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_674) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_674)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_817) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_817) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_674) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_674)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_817) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_817) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_674) (fg_km1_d2 hn hn1_14 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_674)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_11 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_817) (fg_km1_d2 hn hn1_15 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_817) (fg_km1_d2 hn hn0_15 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_674) (fg_km1_d2 hn hn1_15 hr1_11 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_674)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_11 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_817) (fg_km1_d2 hn hn1_17 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_817) (fg_km1_d2 hn hn0_17 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_674) (fg_km1_d2 hn hn1_17 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_674)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_11 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_817) (fg_km1_d2 hn hn1_18 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_817) (fg_km1_d2 hn hn0_18 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_674) (fg_km1_d2 hn hn1_18 hr1_11 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_674)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_11 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_817) (fg_km2_d2 hn hn0_11 hr0_11 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_693) (fg_km1_d2 hn hn0_19 hr1_11 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_674) (fg_km2_d2 hn hn1_11 hr1_11 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_693)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_816) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_816) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_776) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_776)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_785) (fg_km2_d2 hn hn0_12 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_717) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_785) (fg_km2_d2 hn hn1_12 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_717)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_447) (fg_km1_d2 hn hn1_15 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_816) (fg_km2_d2 hn hn1_12 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_447) (fg_km1_d2 hn hn1_15 hr1_12 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_776)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_811) (fg_km2_d2 hn hn0_12 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_707) (fg_km2_d2 hn hn1_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_811) (fg_km2_d2 hn hn1_12 hr1_12 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_707)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_12 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_816) (fg_km2_d2 hn hn0_12 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_722) (fg_km1_d2 hn hn0_18 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_776) (fg_km2_d2 hn hn1_12 hr1_12 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_722)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_12 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_816) (fg_km2_d2 hn hn0_12 hr0_12 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_693) (fg_km1_d2 hn hn0_19 hr1_12 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_776) (fg_km2_d2 hn hn1_12 hr1_12 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_693)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_785) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_717) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_785) (fg_km2_d2 hn hn1_13 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_717)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_447) (fg_km1_d2 hn hn1_15 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_794) (fg_km2_d2 hn hn1_13 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_447) (fg_km4 hn hn1_13 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_447)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_811) (fg_km2_d2 hn hn0_13 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_707) (fg_km2_d2 hn hn1_13 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_811) (fg_km2_d2 hn hn1_13 hr1_13 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_707)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_13 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_794) (fg_km2_d2 hn hn0_13 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_722) (fg_km3 hn hn0_18 hr0_13 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_794) (fg_km2_d2 hn hn1_13 hr1_13 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_722)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_13 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_794) (fg_km2_d2 hn hn0_13 hr0_13 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_693) (fg_km4 hn hn1_13 hr1_13 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_693) (fg_km2_d2 hn hn1_13 hr1_13 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_693)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_447) (fg_km1_d2 hn hn1_15 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_785) (fg_km2_d2 hn hn1_14 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_447) (fg_km1_d2 hn hn1_15 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_717)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_785) (fg_km1_d2 hn hn1_17 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_785) (fg_km1_d2 hn hn0_17 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_717) (fg_km1_d2 hn hn1_17 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_717)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_14 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_785) (fg_km1_d2 hn hn1_18 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_785) (fg_km1_d2 hn hn0_18 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_717) (fg_km1_d2 hn hn1_18 hr1_14 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_717)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_14 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_785) (fg_km2_d2 hn hn0_14 hr0_14 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_693) (fg_km1_d2 hn hn0_19 hr1_14 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_717) (fg_km2_d2 hn hn1_14 hr1_14 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_693)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_15 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_447) (fg_km1_d2 hn hn1_17 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_447) (fg_km2_d2 hn hn1_15 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_811) (fg_km2_d2 hn hn1_15 hr1_15 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_707)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_15 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_447) (fg_km1_d2 hn hn1_18 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_447) (fg_km3 hn hn0_18 hr0_15 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_447) (fg_km2_d2 hn hn1_15 hr1_15 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_722)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_15 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_447) (fg_km2_d2 hn hn0_15 hr0_15 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_693) (fg_km4 hn hn1_15 hr1_15 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_693) (fg_km2_d2 hn hn1_15 hr1_15 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_693)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_17 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_811) (fg_km2_d2 hn hn0_17 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_722) (fg_km1_d2 hn hn0_18 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_707) (fg_km2_d2 hn hn1_17 hr1_17 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_722)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_17 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_811) (fg_km2_d2 hn hn0_17 hr0_17 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_693) (fg_km1_d2 hn hn0_19 hr1_17 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_707) (fg_km2_d2 hn hn1_17 hr1_17 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_693)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km4 hn hn0_18 hr0_18 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_693) (fg_km2_d2 hn hn0_18 hr0_18 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_693) (fg_km1_d2 hn hn0_19 hr1_18 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_722) (fg_km2_d2 hn hn1_18 hr1_18 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_693)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_Grid3x3_rim_p_821 : FcLB (evalCNF [[0, 9], [10, 11], [10, 12], [17, 19], [18, 19], [6, 14, 18], [9, 13, 14], [11, 13, 15], [12, 15, 17]]) 16 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_820

theorem s_Grid3x3_rim_p_822 : FcLB (evalCNF [[19], [6, 18]]) 2 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_136

theorem s_Grid3x3_rim_p_823 : FcLB (evalCNF [[6, 18], [17, 19]]) 3 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_822

theorem s_Grid3x3_rim_p_824 : FcLB (evalCNF [[16], [6, 18], [17, 19]]) 4 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_823

theorem s_Grid3x3_rim_p_825 : FcLB (evalCNF [[6, 18], [15, 16], [17, 19], [16, 18, 19]]) 7 :=
  cnf_f1_pair_cc (v1 := 15) (v2 := 6) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_rim_p_247 s_Grid3x3_rim_p_145 s_Grid3x3_rim_p_824 s_Grid3x3_rim_p_153 s_Grid3x3_rim_p_157

theorem s_Grid3x3_rim_p_826 : FcLB (evalCNF [[6, 18], [17, 19], [11, 15, 16], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_825

theorem s_Grid3x3_rim_p_827 : FcLB (evalCNF [[6, 18], [10, 11], [17, 19], [11, 15, 16], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_826

theorem s_Grid3x3_rim_p_828 : FcLB (evalCNF [[6, 18], [15, 16], [15, 17], [17, 19], [16, 18, 19]]) 7 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_83 s_Grid3x3_rim_p_84

theorem s_Grid3x3_rim_p_829 : FcLB (evalCNF [[6, 18], [15, 16], [16, 18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_830 : FcLB (evalCNF [[6, 18], [15, 16]]) 3 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_137

theorem s_Grid3x3_rim_p_831 : FcLB (evalCNF [[19], [6, 18], [15, 16]]) 4 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_830

theorem s_Grid3x3_rim_p_832 : FcLB (evalCNF [[6, 18], [15, 16], [17, 19], [16, 18, 19]]) 7 :=
  cnf_f1_pair_cc (v1 := 17) (v2 := 6) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_rim_p_829 s_Grid3x3_rim_p_555 s_Grid3x3_rim_p_831 s_Grid3x3_rim_p_561 s_Grid3x3_rim_p_564

theorem s_Grid3x3_rim_p_833 : FcLB (evalCNF [[6, 18], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]]) 9 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_828 s_Grid3x3_rim_p_832

theorem s_Grid3x3_rim_p_834 : FcLB (evalCNF [[6, 18], [17, 19], [11, 15, 16], [12, 15, 17], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_833

theorem s_Grid3x3_rim_p_835 : FcLB (evalCNF [[6], [10, 11], [10, 12], [16, 19], [17, 19], [11, 15, 16], [12, 15, 17]]) 10 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_569

theorem s_Grid3x3_rim_p_836 : FcLB (evalCNF [[6, 18], [17, 19], [18, 19]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_837 : FcLB (evalCNF [[12], [6, 18], [17, 19], [18, 19]]) 5 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_836

theorem s_Grid3x3_rim_p_838 : FcLB (evalCNF [[6, 18], [12, 17], [17, 19], [18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_839 : FcLB (evalCNF [[6, 18], [10, 12], [12, 17], [17, 19], [18, 19]]) 7 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_837 s_Grid3x3_rim_p_838

theorem s_Grid3x3_rim_p_840 : FcLB (evalCNF [[6, 18], [10, 12], [17, 19], [18, 19], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_839

theorem s_Grid3x3_rim_p_841 : FcLB (evalCNF [[6, 18], [10, 12], [17, 19], [12, 15, 17], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_840

theorem s_Grid3x3_rim_p_842 : FcLB (evalCNF [[6], [10, 11], [10, 12], [11, 15, 16], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_576

theorem s_Grid3x3_rim_p_843 : FcLB (evalCNF [[6, 18], [10, 11], [10, 12], [11, 15, 16], [12, 15, 17]]) 9 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_842

theorem s_Grid3x3_rim_p_844 : FcLB (evalCNF [[6, 18], [10, 11], [10, 12], [11, 16], [16, 18]]) 7 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_580 s_Grid3x3_rim_p_581

theorem s_Grid3x3_rim_p_845 : FcLB (evalCNF [[6, 18], [10, 11], [10, 12], [11, 16], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 19) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_844

theorem s_Grid3x3_rim_p_846 : FcLB (evalCNF [[6, 18], [10, 11], [10, 12], [11, 15, 16], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_845

theorem s_Grid3x3_rim_p_847 : FcLB (evalCNF [[6, 18], [10, 11], [10, 12], [11, 15], [17, 19], [18, 19], [12, 15, 17]]) 10 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_589 s_Grid3x3_rim_p_590

theorem s_Grid3x3_rim_p_848 : FcLB (evalCNF [[6, 18], [15, 17], [17, 19], [11, 15, 16], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_595

theorem s_Grid3x3_rim_p_849 : FcLB (evalCNF [[10], [6, 18], [15, 17], [17, 19], [11, 15, 16], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_848

theorem s_Grid3x3_rim_p_850 : FcLB (evalCNF [[6, 18], [11, 16], [16, 18]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_851 : FcLB (evalCNF [[10], [6, 18], [11, 16], [16, 18]]) 5 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_850

theorem s_Grid3x3_rim_p_852 : FcLB (evalCNF [[6, 18], [10, 11], [11, 16], [16, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_853 : FcLB (evalCNF [[6, 18], [10, 11], [10, 12], [11, 16], [16, 18]]) 7 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_851 s_Grid3x3_rim_p_852

theorem s_Grid3x3_rim_p_854 : FcLB (evalCNF [[6, 18], [10, 11], [10, 12], [16, 18], [11, 15, 16]]) 8 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_853

theorem s_Grid3x3_rim_p_855 : FcLB (evalCNF [[17], [6, 18], [10, 11], [10, 12], [16, 18], [11, 15, 16]]) 9 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_854

theorem s_Grid3x3_rim_p_856 : FcLB (evalCNF [[10], [6, 18], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_833

theorem s_Grid3x3_rim_p_857 : FcLB (evalCNF [[6, 18], [10, 11], [10, 12], [11, 16], [12, 17], [17, 19], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_464

set_option maxHeartbeats 4000000 in
theorem s_Grid3x3_rim_p_858 : FcLB (evalCNF [[6, 18], [10, 11], [10, 12], [17, 19], [11, 15, 16], [12, 15, 17], [16, 18, 19]]) 12 :=
  have hn : isNormCNF [[6, 18], [10, 11], [10, 12], [17, 19], [11, 15, 16], [12, 15, 17], [16, 18, 19]] = true := rfl
  have hr0_6 : restrictCNF [[6, 18], [10, 11], [10, 12], [17, 19], [11, 15, 16], [12, 15, 17], [16, 18, 19]] 6 false = [[18], [10, 11], [10, 12], [17, 19], [11, 15, 16], [12, 15, 17]] := rfl
  have hn0_6 : isNormCNF [[18], [10, 11], [10, 12], [17, 19], [11, 15, 16], [12, 15, 17]] = true := rfl
  have hr1_6 : restrictCNF [[6, 18], [10, 11], [10, 12], [17, 19], [11, 15, 16], [12, 15, 17], [16, 18, 19]] 6 true = [[10, 11], [10, 12], [17, 19], [11, 15, 16], [12, 15, 17], [16, 18, 19]] := rfl
  have hn1_6 : isNormCNF [[10, 11], [10, 12], [17, 19], [11, 15, 16], [12, 15, 17], [16, 18, 19]] = true := rfl
  have hr0_10 : restrictCNF [[6, 18], [10, 11], [10, 12], [17, 19], [11, 15, 16], [12, 15, 17], [16, 18, 19]] 10 false = [[11], [12], [6, 18], [17, 19], [16, 18, 19]] := rfl
  have hn0_10 : isNormCNF [[11], [12], [6, 18], [17, 19], [16, 18, 19]] = true := rfl
  have hr1_10 : restrictCNF [[6, 18], [10, 11], [10, 12], [17, 19], [11, 15, 16], [12, 15, 17], [16, 18, 19]] 10 true = [[6, 18], [17, 19], [11, 15, 16], [12, 15, 17], [16, 18, 19]] := rfl
  have hn1_10 : isNormCNF [[6, 18], [17, 19], [11, 15, 16], [12, 15, 17], [16, 18, 19]] = true := rfl
  have hr0_11 : restrictCNF [[6, 18], [10, 11], [10, 12], [17, 19], [11, 15, 16], [12, 15, 17], [16, 18, 19]] 11 false = [[10], [6, 18], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]] := rfl
  have hn0_11 : isNormCNF [[10], [6, 18], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]] = true := rfl
  have hr1_11 : restrictCNF [[6, 18], [10, 11], [10, 12], [17, 19], [11, 15, 16], [12, 15, 17], [16, 18, 19]] 11 true = [[6, 18], [10, 12], [17, 19], [12, 15, 17], [16, 18, 19]] := rfl
  have hn1_11 : isNormCNF [[6, 18], [10, 12], [17, 19], [12, 15, 17], [16, 18, 19]] = true := rfl
  have hr0_12 : restrictCNF [[6, 18], [10, 11], [10, 12], [17, 19], [11, 15, 16], [12, 15, 17], [16, 18, 19]] 12 false = [[10], [6, 18], [15, 17], [17, 19], [11, 15, 16], [16, 18, 19]] := rfl
  have hn0_12 : isNormCNF [[10], [6, 18], [15, 17], [17, 19], [11, 15, 16], [16, 18, 19]] = true := rfl
  have hr1_12 : restrictCNF [[6, 18], [10, 11], [10, 12], [17, 19], [11, 15, 16], [12, 15, 17], [16, 18, 19]] 12 true = [[6, 18], [10, 11], [17, 19], [11, 15, 16], [16, 18, 19]] := rfl
  have hn1_12 : isNormCNF [[6, 18], [10, 11], [17, 19], [11, 15, 16], [16, 18, 19]] = true := rfl
  have hr0_15 : restrictCNF [[6, 18], [10, 11], [10, 12], [17, 19], [11, 15, 16], [12, 15, 17], [16, 18, 19]] 15 false = [[6, 18], [10, 11], [10, 12], [11, 16], [12, 17], [17, 19], [16, 18, 19]] := rfl
  have hn0_15 : isNormCNF [[6, 18], [10, 11], [10, 12], [11, 16], [12, 17], [17, 19], [16, 18, 19]] = true := rfl
  have hr1_15 : restrictCNF [[6, 18], [10, 11], [10, 12], [17, 19], [11, 15, 16], [12, 15, 17], [16, 18, 19]] 15 true = [[6, 18], [10, 11], [10, 12], [17, 19], [16, 18, 19]] := rfl
  have hn1_15 : isNormCNF [[6, 18], [10, 11], [10, 12], [17, 19], [16, 18, 19]] = true := rfl
  have hr0_16 : restrictCNF [[6, 18], [10, 11], [10, 12], [17, 19], [11, 15, 16], [12, 15, 17], [16, 18, 19]] 16 false = [[6, 18], [10, 11], [10, 12], [11, 15], [17, 19], [18, 19], [12, 15, 17]] := rfl
  have hn0_16 : isNormCNF [[6, 18], [10, 11], [10, 12], [11, 15], [17, 19], [18, 19], [12, 15, 17]] = true := rfl
  have hr1_16 : restrictCNF [[6, 18], [10, 11], [10, 12], [17, 19], [11, 15, 16], [12, 15, 17], [16, 18, 19]] 16 true = [[6, 18], [10, 11], [10, 12], [17, 19], [12, 15, 17]] := rfl
  have hn1_16 : isNormCNF [[6, 18], [10, 11], [10, 12], [17, 19], [12, 15, 17]] = true := rfl
  have hr0_17 : restrictCNF [[6, 18], [10, 11], [10, 12], [17, 19], [11, 15, 16], [12, 15, 17], [16, 18, 19]] 17 false = [[19], [6, 18], [10, 11], [10, 12], [12, 15], [11, 15, 16]] := rfl
  have hn0_17 : isNormCNF [[19], [6, 18], [10, 11], [10, 12], [12, 15], [11, 15, 16]] = true := rfl
  have hr1_17 : restrictCNF [[6, 18], [10, 11], [10, 12], [17, 19], [11, 15, 16], [12, 15, 17], [16, 18, 19]] 17 true = [[6, 18], [10, 11], [10, 12], [11, 15, 16], [16, 18, 19]] := rfl
  have hn1_17 : isNormCNF [[6, 18], [10, 11], [10, 12], [11, 15, 16], [16, 18, 19]] = true := rfl
  have hr0_18 : restrictCNF [[6, 18], [10, 11], [10, 12], [17, 19], [11, 15, 16], [12, 15, 17], [16, 18, 19]] 18 false = [[6], [10, 11], [10, 12], [16, 19], [17, 19], [11, 15, 16], [12, 15, 17]] := rfl
  have hr1_18 : restrictCNF [[6, 18], [10, 11], [10, 12], [17, 19], [11, 15, 16], [12, 15, 17], [16, 18, 19]] 18 true = [[10, 11], [10, 12], [17, 19], [11, 15, 16], [12, 15, 17]] := rfl
  have hn1_18 : isNormCNF [[10, 11], [10, 12], [17, 19], [11, 15, 16], [12, 15, 17]] = true := rfl
  have hr0_19 : restrictCNF [[6, 18], [10, 11], [10, 12], [17, 19], [11, 15, 16], [12, 15, 17], [16, 18, 19]] 19 false = [[17], [6, 18], [10, 11], [10, 12], [16, 18], [11, 15, 16]] := rfl
  have hn0_19 : isNormCNF [[17], [6, 18], [10, 11], [10, 12], [16, 18], [11, 15, 16]] = true := rfl
  have hr1_19 : restrictCNF [[6, 18], [10, 11], [10, 12], [17, 19], [11, 15, 16], [12, 15, 17], [16, 18, 19]] 19 true = [[6, 18], [10, 11], [10, 12], [11, 15, 16], [12, 15, 17]] := rfl
  have hn1_19 : isNormCNF [[6, 18], [10, 11], [10, 12], [11, 15, 16], [12, 15, 17]] = true := rfl
  cnf_first_gate (vs := [6, 10, 11, 12, 15, 16, 17, 18, 19]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_606) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_606) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_592) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_592)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_606) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_606) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_592) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_592)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_606) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_606) (fg_km1_d2 hn hn0_12 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_592) (fg_km1_d2 hn hn1_12 hr1_6 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_592)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_6 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_606) (fg_km1_d2 hn hn1_15 hr0_6 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_606) (fg_km1_d2 hn hn0_15 hr1_6 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_592) (fg_km1_d2 hn hn1_15 hr1_6 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_592)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_847) (fg_km1_d2 hn hn1_16 hr0_6 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_606) (fg_km2_d2 hn hn1_6 hr1_6 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_847) (fg_km1_d2 hn hn1_16 hr1_6 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_592)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_6 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_606) (fg_km1_d2 hn hn1_17 hr0_6 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_606) (fg_km1_d2 hn hn0_17 hr1_6 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_592) (fg_km1_d2 hn hn1_17 hr1_6 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_592)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_835) (fg_km4 hn hn0_6 hr0_6 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_835) (fg_km2_d2 hn hn1_6 hr1_6 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_835) (fg_km1_d1 hn hr1_6 rfl (le_of_ble rfl) s_Grid3x3_rim_p_592)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_6 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_606) (fg_km1_d2 hn hn1_19 hr0_6 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_606) (fg_km1_d2 hn hn0_19 hr1_6 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_592) (fg_km1_d2 hn hn1_19 hr1_6 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_592)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_856) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_841) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_856) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_841)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_849) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_827) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_849) (fg_km2_d2 hn hn1_10 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_827)) (forall_mem_cons (forall_bool2 (fg_km2_d1 hn hr0_15 rfl (le_of_ble rfl) s_Grid3x3_rim_p_857) (fg_km3 hn hn1_15 hr1_10 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_834) (fg_km1_d2 hn hn0_15 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_834) (fg_km1_d2 hn hn1_15 hr1_10 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_834)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_847) (fg_km4 hn hn0_10 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_847) (fg_km2_d2 hn hn1_10 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_847) (fg_km1_d2 hn hn1_16 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_834)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_17 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_834) (fg_km2_d2 hn hn0_10 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_846) (fg_km1_d2 hn hn0_17 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_834) (fg_km1_d2 hn hn1_17 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_834)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_835) (fg_km4 hn hn0_10 hr0_10 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_835) (fg_km2_d2 hn hn1_10 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_835) (fg_km1_d2 hn hn1_18 hr1_10 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_834)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_855) (fg_km2_d2 hn hn0_10 hr0_10 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_843) (fg_km1_d2 hn hn0_19 hr1_10 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_834) (fg_km1_d2 hn hn1_19 hr1_10 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_834)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_849) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_827) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_849) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_827)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_11 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_856) (fg_km1_d2 hn hn1_15 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_856) (fg_km1_d2 hn hn0_15 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_841) (fg_km1_d2 hn hn1_15 hr1_11 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_841)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_847) (fg_km1_d2 hn hn1_16 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_856) (fg_km2_d2 hn hn1_11 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_847) (fg_km1_d2 hn hn1_16 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_841)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_11 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_856) (fg_km1_d2 hn hn1_17 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_856) (fg_km1_d2 hn hn0_17 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_841) (fg_km1_d2 hn hn1_17 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_841)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_835) (fg_km1_d2 hn hn1_18 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_856) (fg_km2_d2 hn hn1_11 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_835) (fg_km1_d2 hn hn1_18 hr1_11 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_841)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_11 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_856) (fg_km1_d2 hn hn1_19 hr0_11 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_856) (fg_km1_d2 hn hn0_19 hr1_11 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_841) (fg_km1_d2 hn hn1_19 hr1_11 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_841)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_12 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_849) (fg_km1_d2 hn hn1_15 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_849) (fg_km1_d2 hn hn0_15 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_827) (fg_km1_d2 hn hn1_15 hr1_12 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_827)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_847) (fg_km1_d2 hn hn1_16 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_849) (fg_km2_d2 hn hn1_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_847) (fg_km1_d2 hn hn1_16 hr1_12 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_827)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_12 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_849) (fg_km1_d2 hn hn1_17 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_849) (fg_km1_d2 hn hn0_17 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_827) (fg_km1_d2 hn hn1_17 hr1_12 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_827)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_835) (fg_km1_d2 hn hn1_18 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_849) (fg_km2_d2 hn hn1_12 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_835) (fg_km1_d2 hn hn1_18 hr1_12 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_827)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_12 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_849) (fg_km1_d2 hn hn1_19 hr0_12 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_849) (fg_km1_d2 hn hn0_19 hr1_12 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_827) (fg_km1_d2 hn hn1_19 hr1_12 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_827)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_847) (fg_km1_d2 hn hn1_16 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_857) (fg_km2_d2 hn hn1_15 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_847) (fg_km4 hn hn1_15 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_847)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_15 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_857) (fg_km1_d2 hn hn1_17 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_857) (fg_km3 hn hn0_17 hr0_15 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_857) (fg_km2_d2 hn hn1_15 hr1_15 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_846)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_835) (fg_km1_d2 hn hn1_18 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_857) (fg_km2_d2 hn hn1_15 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_835) (fg_km4 hn hn1_15 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_835)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_15 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_857) (fg_km1_d2 hn hn1_19 hr0_15 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_857) (fg_km2_d2 hn hn1_15 hr1_15 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_855) (fg_km2_d2 hn hn1_15 hr1_15 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_843)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_847) (fg_km1_d2 hn hn1_17 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_847) (fg_km3 hn hn0_17 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_847) (fg_km2_d2 hn hn1_16 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_846)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_16 hr0_16 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_835) (fg_km1_d2 hn hn1_18 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_847) (fg_km2_d2 hn hn1_16 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_835) (fg_km4 hn hn1_16 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_835)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_16 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_847) (fg_km1_d2 hn hn1_19 hr0_16 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_847) (fg_km2_d2 hn hn1_16 hr1_16 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_855) (fg_km2_d2 hn hn1_16 hr1_16 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_843)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_17 hr0_17 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_835) (fg_km4 hn hn0_17 hr0_17 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_835) (fg_km2_d2 hn hn1_17 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_835) (fg_km1_d2 hn hn1_18 hr1_17 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_846)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_17 hr0_17 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_855) (fg_km2_d2 hn hn0_17 hr0_17 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_843) (fg_km2_d2 hn hn1_17 hr1_17 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_855) (fg_km2_d2 hn hn1_17 hr1_17 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_843)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_18 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_835) (fg_km1_d2 hn hn1_19 hr0_18 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_835) (fg_km2_d2 hn hn1_18 hr1_18 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_855) (fg_km2_d2 hn hn1_18 hr1_18 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_843)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_Grid3x3_rim_p_859 : FcLB (evalCNF [[6, 18], [10, 11], [10, 12], [17, 19], [12, 15, 17], [16, 18, 19], [11, 13, 15, 16]]) 13 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_858

theorem s_Grid3x3_rim_p_860 : FcLB (evalCNF [[9], [6, 18], [10, 11], [10, 12], [17, 19], [12, 15, 17], [16, 18, 19], [11, 13, 15, 16]]) 14 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_859

theorem s_Grid3x3_rim_p_861 : FcLB (evalCNF [[6, 18], [9, 13], [10, 11], [10, 12], [17, 19], [12, 15, 17], [16, 18, 19], [11, 13, 15, 16]]) 14 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_859

theorem s_Grid3x3_rim_p_862 : FcLB (evalCNF [[0, 9], [6, 18], [9, 13], [10, 11], [10, 12], [17, 19], [12, 15, 17], [16, 18, 19], [11, 13, 15, 16]]) 16 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_860 s_Grid3x3_rim_p_861

theorem s_Grid3x3_rim_p_863 : FcLB (evalCNF [[6, 14], [10, 11], [10, 12], [12, 15], [9, 13, 14], [11, 13, 15]]) 9 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_679

theorem s_Grid3x3_rim_p_864 : FcLB (evalCNF [[6, 14], [10, 11], [10, 12], [12, 15], [11, 13, 15]]) 7 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_684

theorem s_Grid3x3_rim_p_865 : FcLB (evalCNF [[9], [6, 14], [10, 11], [10, 12], [12, 15], [11, 13, 15]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_864

theorem s_Grid3x3_rim_p_866 : FcLB (evalCNF [[9], [14], [10, 11], [10, 12], [12, 15], [11, 13, 15]]) 7 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_687

theorem s_Grid3x3_rim_p_867 : FcLB (evalCNF [[0, 9], [6, 14], [10, 11], [10, 12], [12, 15], [9, 13, 14], [11, 13, 15]]) 11 :=
  cnf_f1_pair_cc (v1 := 6) (v2 := 0) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_rim_p_683 s_Grid3x3_rim_p_863 s_Grid3x3_rim_p_689 s_Grid3x3_rim_p_865 s_Grid3x3_rim_p_866

theorem s_Grid3x3_rim_p_868 : FcLB (evalCNF [[6, 14], [11, 13], [9, 13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_869 : FcLB (evalCNF [[6, 14], [11, 13]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_695

theorem s_Grid3x3_rim_p_870 : FcLB (evalCNF [[9], [6, 14], [11, 13]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_869

theorem s_Grid3x3_rim_p_871 : FcLB (evalCNF [[0, 9], [6, 14], [11, 13], [9, 13, 14]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 11) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_rim_p_868 s_Grid3x3_rim_p_613 s_Grid3x3_rim_p_870 s_Grid3x3_rim_p_621 s_Grid3x3_rim_p_624

theorem s_Grid3x3_rim_p_872 : FcLB (evalCNF [[10], [0, 9], [6, 14], [11, 13], [9, 13, 14]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_871

theorem s_Grid3x3_rim_p_873 : FcLB (evalCNF [[0, 9], [6, 14], [10, 11], [11, 13], [9, 13, 14]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_871

theorem s_Grid3x3_rim_p_874 : FcLB (evalCNF [[0, 9], [6, 14], [10, 11], [10, 12], [11, 13], [9, 13, 14]]) 10 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_872 s_Grid3x3_rim_p_873

theorem s_Grid3x3_rim_p_875 : FcLB (evalCNF [[0, 9], [6, 14], [10, 11], [10, 12], [9, 13, 14], [11, 13, 15]]) 11 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_874

theorem s_Grid3x3_rim_p_876 : FcLB (evalCNF [[0, 9], [6, 14], [10, 11], [10, 12], [9, 13, 14], [11, 13, 15], [12, 15, 17]]) 13 :=
  cnf_split2 (v := 17) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_867 s_Grid3x3_rim_p_875

theorem s_Grid3x3_rim_p_877 : FcLB (evalCNF [[0, 9], [6, 14], [10, 11], [10, 12], [9, 13, 14], [12, 15, 17], [11, 13, 15, 16]]) 14 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_876

theorem s_Grid3x3_rim_p_878 : FcLB (evalCNF [[0, 9], [10, 11], [10, 12], [6, 14, 18], [9, 13, 14], [12, 15, 17], [11, 13, 15, 16]]) 15 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_877

theorem s_Grid3x3_rim_p_879 : FcLB (evalCNF [[10], [0, 9], [17, 19], [6, 14, 18], [9, 13, 14], [12, 15, 17], [13, 15, 16], [16, 18, 19]]) 16 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_273

theorem s_Grid3x3_rim_p_880 : FcLB (evalCNF [[19], [10, 11], [11, 13], [13, 14], [14, 18]]) 6 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_475

theorem s_Grid3x3_rim_p_881 : FcLB (evalCNF [[12], [19], [10, 11], [11, 13], [13, 14], [14, 18]]) 7 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_880

theorem s_Grid3x3_rim_p_882 : FcLB (evalCNF [[11], [10, 12], [12, 17], [17, 19], [18, 19]]) 6 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_422

theorem s_Grid3x3_rim_p_883 : FcLB (evalCNF [[11], [14], [10, 12], [12, 17], [17, 19], [18, 19]]) 7 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_882

theorem s_Grid3x3_rim_p_884 : FcLB (evalCNF [[10, 11], [10, 12], [11, 13], [12, 17], [13, 14], [14, 18], [17, 19], [18, 19]]) 11 :=
  have hn : isNormCNF [[10, 11], [10, 12], [11, 13], [12, 17], [13, 14], [14, 18], [17, 19], [18, 19]] = true := rfl
  have hr0_10 : restrictCNF [[10, 11], [10, 12], [11, 13], [12, 17], [13, 14], [14, 18], [17, 19], [18, 19]] 10 false = [[11], [12], [13, 14], [14, 18], [17, 19], [18, 19]] := rfl
  have hn0_10 : isNormCNF [[11], [12], [13, 14], [14, 18], [17, 19], [18, 19]] = true := rfl
  have hr1_10 : restrictCNF [[10, 11], [10, 12], [11, 13], [12, 17], [13, 14], [14, 18], [17, 19], [18, 19]] 10 true = [[11, 13], [12, 17], [13, 14], [14, 18], [17, 19], [18, 19]] := rfl
  have hn1_10 : isNormCNF [[11, 13], [12, 17], [13, 14], [14, 18], [17, 19], [18, 19]] = true := rfl
  have hr0_11 : restrictCNF [[10, 11], [10, 12], [11, 13], [12, 17], [13, 14], [14, 18], [17, 19], [18, 19]] 11 false = [[10], [13], [12, 17], [14, 18], [17, 19], [18, 19]] := rfl
  have hn0_11 : isNormCNF [[10], [13], [12, 17], [14, 18], [17, 19], [18, 19]] = true := rfl
  have hr1_11 : restrictCNF [[10, 11], [10, 12], [11, 13], [12, 17], [13, 14], [14, 18], [17, 19], [18, 19]] 11 true = [[10, 12], [12, 17], [13, 14], [14, 18], [17, 19], [18, 19]] := rfl
  have hn1_11 : isNormCNF [[10, 12], [12, 17], [13, 14], [14, 18], [17, 19], [18, 19]] = true := rfl
  have hr0_12 : restrictCNF [[10, 11], [10, 12], [11, 13], [12, 17], [13, 14], [14, 18], [17, 19], [18, 19]] 12 false = [[10], [17], [11, 13], [13, 14], [14, 18], [18, 19]] := rfl
  have hn0_12 : isNormCNF [[10], [17], [11, 13], [13, 14], [14, 18], [18, 19]] = true := rfl
  have hr1_12 : restrictCNF [[10, 11], [10, 12], [11, 13], [12, 17], [13, 14], [14, 18], [17, 19], [18, 19]] 12 true = [[10, 11], [11, 13], [13, 14], [14, 18], [17, 19], [18, 19]] := rfl
  have hn1_12 : isNormCNF [[10, 11], [11, 13], [13, 14], [14, 18], [17, 19], [18, 19]] = true := rfl
  have hr0_13 : restrictCNF [[10, 11], [10, 12], [11, 13], [12, 17], [13, 14], [14, 18], [17, 19], [18, 19]] 13 false = [[11], [14], [10, 12], [12, 17], [17, 19], [18, 19]] := rfl
  have hn0_13 : isNormCNF [[11], [14], [10, 12], [12, 17], [17, 19], [18, 19]] = true := rfl
  have hr1_13 : restrictCNF [[10, 11], [10, 12], [11, 13], [12, 17], [13, 14], [14, 18], [17, 19], [18, 19]] 13 true = [[10, 11], [10, 12], [12, 17], [14, 18], [17, 19], [18, 19]] := rfl
  have hn1_13 : isNormCNF [[10, 11], [10, 12], [12, 17], [14, 18], [17, 19], [18, 19]] = true := rfl
  have hr0_14 : restrictCNF [[10, 11], [10, 12], [11, 13], [12, 17], [13, 14], [14, 18], [17, 19], [18, 19]] 14 false = [[13], [18], [10, 11], [10, 12], [12, 17], [17, 19]] := rfl
  have hn0_14 : isNormCNF [[13], [18], [10, 11], [10, 12], [12, 17], [17, 19]] = true := rfl
  have hr1_14 : restrictCNF [[10, 11], [10, 12], [11, 13], [12, 17], [13, 14], [14, 18], [17, 19], [18, 19]] 14 true = [[10, 11], [10, 12], [11, 13], [12, 17], [17, 19], [18, 19]] := rfl
  have hn1_14 : isNormCNF [[10, 11], [10, 12], [11, 13], [12, 17], [17, 19], [18, 19]] = true := rfl
  have hr0_17 : restrictCNF [[10, 11], [10, 12], [11, 13], [12, 17], [13, 14], [14, 18], [17, 19], [18, 19]] 17 false = [[12], [19], [10, 11], [11, 13], [13, 14], [14, 18]] := rfl
  have hn0_17 : isNormCNF [[12], [19], [10, 11], [11, 13], [13, 14], [14, 18]] = true := rfl
  have hr1_17 : restrictCNF [[10, 11], [10, 12], [11, 13], [12, 17], [13, 14], [14, 18], [17, 19], [18, 19]] 17 true = [[10, 11], [10, 12], [11, 13], [13, 14], [14, 18], [18, 19]] := rfl
  have hn1_17 : isNormCNF [[10, 11], [10, 12], [11, 13], [13, 14], [14, 18], [18, 19]] = true := rfl
  have hr0_18 : restrictCNF [[10, 11], [10, 12], [11, 13], [12, 17], [13, 14], [14, 18], [17, 19], [18, 19]] 18 false = [[14], [19], [10, 11], [10, 12], [11, 13], [12, 17]] := rfl
  have hn0_18 : isNormCNF [[14], [19], [10, 11], [10, 12], [11, 13], [12, 17]] = true := rfl
  have hr1_18 : restrictCNF [[10, 11], [10, 12], [11, 13], [12, 17], [13, 14], [14, 18], [17, 19], [18, 19]] 18 true = [[10, 11], [10, 12], [11, 13], [12, 17], [13, 14], [17, 19]] := rfl
  have hn1_18 : isNormCNF [[10, 11], [10, 12], [11, 13], [12, 17], [13, 14], [17, 19]] = true := rfl
  have hr0_19 : restrictCNF [[10, 11], [10, 12], [11, 13], [12, 17], [13, 14], [14, 18], [17, 19], [18, 19]] 19 false = [[17], [18], [10, 11], [10, 12], [11, 13], [13, 14]] := rfl
  have hn0_19 : isNormCNF [[17], [18], [10, 11], [10, 12], [11, 13], [13, 14]] = true := rfl
  have hr1_19 : restrictCNF [[10, 11], [10, 12], [11, 13], [12, 17], [13, 14], [14, 18], [17, 19], [18, 19]] 19 true = [[10, 11], [10, 12], [11, 13], [12, 17], [13, 14], [14, 18]] := rfl
  cnf_first_gate (vs := [10, 11, 12, 13, 14, 17, 18, 19]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_503 rfl (le_of_ble rfl) s_Grid3x3_rim_p_472) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_472) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_402) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_472)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_732 rfl (le_of_ble rfl) s_Grid3x3_rim_p_429) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_429) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_402) (fg_km2_d2 hn hn1_10 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_429)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_883 rfl (le_of_ble rfl) s_Grid3x3_rim_p_417) (fg_km2_d2 hn hn0_10 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_417) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_402) (fg_km2_d2 hn hn1_10 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_417)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_439 rfl (le_of_ble rfl) s_Grid3x3_rim_p_412) (fg_km2_d2 hn hn0_10 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_412) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_402) (fg_km2_d2 hn hn1_10 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_412)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_881 rfl (le_of_ble rfl) s_Grid3x3_rim_p_407) (fg_km2_d2 hn hn0_10 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_407) (fg_km1_d2 hn hn0_17 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_402) (fg_km2_d2 hn hn1_10 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_407)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_734 rfl (le_of_ble rfl) s_Grid3x3_rim_p_397) (fg_km2_d2 hn hn0_10 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_397) (fg_km1_d2 hn hn0_18 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_402) (fg_km2_d2 hn hn1_10 hr1_10 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_397)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_19 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_513 rfl (le_of_ble rfl) s_Grid3x3_rim_p_477) (fg_km2_d2 hn hn0_10 hr0_10 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_477) (fg_km1_d2 hn hn0_19 hr1_10 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_402) (fg_km2_d2 hn hn1_10 hr1_10 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_477)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_732 rfl (le_of_ble rfl) s_Grid3x3_rim_p_429) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_429) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_472) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_429)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_503 rfl (le_of_ble rfl) s_Grid3x3_rim_p_472) (fg_km2_d2 hn hn0_11 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_417) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_472) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_472)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_503 rfl (le_of_ble rfl) s_Grid3x3_rim_p_472) (fg_km2_d2 hn hn0_11 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_412) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_472) (fg_km1_d2 hn hn1_14 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_472)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_11 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_503 rfl (le_of_ble rfl) s_Grid3x3_rim_p_472) (fg_km2_d2 hn hn0_11 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_407) (fg_km1_d2 hn hn0_17 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_472) (fg_km1_d2 hn hn1_17 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_472)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_734 rfl (le_of_ble rfl) s_Grid3x3_rim_p_397) (fg_km2_d2 hn hn0_11 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_397) (fg_km1_d2 hn hn0_18 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_472) (fg_km2_d2 hn hn1_11 hr1_11 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_397)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_19 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_513 rfl (le_of_ble rfl) s_Grid3x3_rim_p_477) (fg_km2_d2 hn hn0_11 hr0_11 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_477) (fg_km1_d2 hn hn0_19 hr1_11 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_472) (fg_km2_d2 hn hn1_11 hr1_11 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_477)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_732 rfl (le_of_ble rfl) s_Grid3x3_rim_p_429) (fg_km2_d2 hn hn0_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_417) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_429) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_429)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_732 rfl (le_of_ble rfl) s_Grid3x3_rim_p_429) (fg_km2_d2 hn hn0_12 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_412) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_429) (fg_km1_d2 hn hn1_14 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_429)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_732 rfl (le_of_ble rfl) s_Grid3x3_rim_p_429) (fg_km2_d2 hn hn0_12 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_407) (fg_km1_d2 hn hn0_17 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_429) (fg_km1_d2 hn hn1_17 hr1_12 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_429)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_12 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_732 rfl (le_of_ble rfl) s_Grid3x3_rim_p_429) (fg_km2_d2 hn hn0_12 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_397) (fg_km1_d2 hn hn0_18 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_429) (fg_km1_d2 hn hn1_18 hr1_12 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_429)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_19 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_513 rfl (le_of_ble rfl) s_Grid3x3_rim_p_477) (fg_km2_d2 hn hn0_12 hr0_12 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_477) (fg_km1_d2 hn hn0_19 hr1_12 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_429) (fg_km2_d2 hn hn1_12 hr1_12 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_477)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_439 rfl (le_of_ble rfl) s_Grid3x3_rim_p_412) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_412) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_417) (fg_km2_d2 hn hn1_13 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_412)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_881 rfl (le_of_ble rfl) s_Grid3x3_rim_p_407) (fg_km2_d2 hn hn0_13 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_407) (fg_km1_d2 hn hn0_17 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_417) (fg_km2_d2 hn hn1_13 hr1_13 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_407)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_734 rfl (le_of_ble rfl) s_Grid3x3_rim_p_397) (fg_km2_d2 hn hn0_13 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_397) (fg_km1_d2 hn hn0_18 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_417) (fg_km2_d2 hn hn1_13 hr1_13 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_397)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_19 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_513 rfl (le_of_ble rfl) s_Grid3x3_rim_p_477) (fg_km2_d2 hn hn0_13 hr0_13 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_477) (fg_km1_d2 hn hn0_19 hr1_13 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_417) (fg_km2_d2 hn hn1_13 hr1_13 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_477)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_14 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_439 rfl (le_of_ble rfl) s_Grid3x3_rim_p_412) (fg_km2_d2 hn hn0_14 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_407) (fg_km1_d2 hn hn0_17 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_412) (fg_km1_d2 hn hn1_17 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_412)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_14 hr0_14 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_734 rfl (le_of_ble rfl) s_Grid3x3_rim_p_397) (fg_km2_d2 hn hn0_14 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_397) (fg_km1_d2 hn hn0_18 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_412) (fg_km2_d2 hn hn1_14 hr1_14 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_397)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_14 hr0_14 hr0_19 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_513 rfl (le_of_ble rfl) s_Grid3x3_rim_p_477) (fg_km2_d2 hn hn0_14 hr0_14 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_477) (fg_km1_d2 hn hn0_19 hr1_14 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_412) (fg_km2_d2 hn hn1_14 hr1_14 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_477)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_17 hr0_17 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_734 rfl (le_of_ble rfl) s_Grid3x3_rim_p_397) (fg_km2_d2 hn hn0_17 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_397) (fg_km1_d2 hn hn0_18 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_407) (fg_km2_d2 hn hn1_17 hr1_17 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_397)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_17 hr0_17 hr0_19 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_513 rfl (le_of_ble rfl) s_Grid3x3_rim_p_477) (fg_km2_d2 hn hn0_17 hr0_17 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_477) (fg_km1_d2 hn hn0_19 hr1_17 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_407) (fg_km2_d2 hn hn1_17 hr1_17 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_477)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_18 hr0_18 hr0_19 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_513 rfl (le_of_ble rfl) s_Grid3x3_rim_p_477) (fg_km2_d2 hn hn0_18 hr0_18 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_477) (fg_km1_d2 hn hn0_19 hr1_18 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_397) (fg_km2_d2 hn hn1_18 hr1_18 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_477)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_Grid3x3_rim_p_885 : FcLB (evalCNF [[10, 11], [10, 12], [12, 17], [13, 14], [14, 18], [17, 19], [11, 13, 16], [16, 18, 19]]) 12 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_884

theorem s_Grid3x3_rim_p_886 : FcLB (evalCNF [[10, 11], [10, 12], [13, 14], [14, 18], [17, 19], [12, 15, 17], [16, 18, 19], [11, 13, 15, 16]]) 13 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_885

theorem s_Grid3x3_rim_p_887 : FcLB (evalCNF [[10, 11], [10, 12], [14, 18], [17, 19], [12, 15, 17], [16, 18, 19], [11, 13, 15, 16]]) 13 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_607

theorem s_Grid3x3_rim_p_888 : FcLB (evalCNF [[10, 11], [10, 12], [14, 18], [17, 19], [9, 13, 14], [12, 15, 17], [16, 18, 19], [11, 13, 15, 16]]) 15 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_886 s_Grid3x3_rim_p_887

theorem s_Grid3x3_rim_p_889 : FcLB (evalCNF [[10, 11], [10, 12], [17, 19], [6, 14, 18], [9, 13, 14], [12, 15, 17], [16, 18, 19], [11, 13, 15, 16]]) 16 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_888

theorem s_Grid3x3_rim_p_890 : FcLB (evalCNF [[0, 9], [9, 13], [10, 11], [10, 12], [16, 19], [17, 19], [12, 15, 17], [11, 13, 15, 16]]) 13 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_304

theorem s_Grid3x3_rim_p_891 : FcLB (evalCNF [[0, 9], [9, 13], [10, 11], [10, 12], [17, 19], [12, 15, 17], [16, 18, 19], [11, 13, 15, 16]]) 14 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_890

theorem s_Grid3x3_rim_p_892 : FcLB (evalCNF [[0, 9], [10, 11], [10, 12], [17, 19], [9, 13, 14], [12, 15, 17], [16, 18, 19], [11, 13, 15, 16]]) 15 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_891

theorem s_Grid3x3_rim_p_893 : FcLB (evalCNF [[0, 9], [6, 14], [10, 11], [10, 12], [12, 15], [9, 13, 14], [11, 13, 15]]) 11 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 6) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_rim_p_863 s_Grid3x3_rim_p_683 s_Grid3x3_rim_p_865 s_Grid3x3_rim_p_689 s_Grid3x3_rim_p_690

theorem s_Grid3x3_rim_p_894 : FcLB (evalCNF [[0, 9], [6, 14], [10, 11], [10, 12], [12, 15], [9, 13, 14], [11, 13, 15, 16]]) 12 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_893

theorem s_Grid3x3_rim_p_895 : FcLB (evalCNF [[0, 9], [10, 11], [10, 12], [12, 15], [6, 14, 18], [9, 13, 14], [11, 13, 15, 16]]) 13 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_894

theorem s_Grid3x3_rim_p_896 : FcLB (evalCNF [[19], [0, 9], [10, 11], [10, 12], [12, 15], [6, 14, 18], [9, 13, 14], [11, 13, 15, 16]]) 14 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_895

theorem s_Grid3x3_rim_p_897 : FcLB (evalCNF [[10, 11], [10, 12], [13, 14], [17, 19], [6, 14, 18], [12, 15, 17], [16, 18, 19], [11, 13, 15, 16]]) 14 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_886

theorem s_Grid3x3_rim_p_898 : FcLB (evalCNF [[0], [10, 11], [10, 12], [13, 14], [17, 19], [6, 14, 18], [12, 15, 17], [16, 18, 19], [11, 13, 15, 16]]) 15 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_897

theorem s_Grid3x3_rim_p_899 : FcLB (evalCNF [[11], [13, 14], [14, 18], [16, 18]]) 5 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_532

theorem s_Grid3x3_rim_p_900 : FcLB (evalCNF [[13, 14], [14, 18], [16, 18], [11, 13, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_901 : FcLB (evalCNF [[10, 11], [13, 14], [14, 18], [16, 18], [11, 13, 16]]) 7 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_899 s_Grid3x3_rim_p_900

theorem s_Grid3x3_rim_p_902 : FcLB (evalCNF [[10, 11], [16, 18], [11, 13, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_903 : FcLB (evalCNF [[13, 14], [16, 18], [11, 13, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_904 : FcLB (evalCNF [[10, 11]]) 1 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_766

theorem s_Grid3x3_rim_p_905 : FcLB (evalCNF [[16], [10, 11]]) 2 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_904

theorem s_Grid3x3_rim_p_906 : FcLB (evalCNF [[10, 11], [16, 18]]) 3 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_905

theorem s_Grid3x3_rim_p_907 : FcLB (evalCNF [[13], [10, 11], [16, 18]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_906

theorem s_Grid3x3_rim_p_908 : FcLB (evalCNF [[13, 14]]) 1 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_12

theorem s_Grid3x3_rim_p_909 : FcLB (evalCNF [[16], [13, 14]]) 2 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_908

theorem s_Grid3x3_rim_p_910 : FcLB (evalCNF [[13, 14], [16, 18]]) 3 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_909

theorem s_Grid3x3_rim_p_911 : FcLB (evalCNF [[11], [13, 14], [16, 18]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_910

theorem s_Grid3x3_rim_p_912 : FcLB (evalCNF [[16, 18]]) 1 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_7

theorem s_Grid3x3_rim_p_913 : FcLB (evalCNF [[11], [16, 18]]) 2 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_912

theorem s_Grid3x3_rim_p_914 : FcLB (evalCNF [[11], [13], [16, 18]]) 3 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_913

theorem s_Grid3x3_rim_p_915 : FcLB (evalCNF [[10, 11], [13, 14], [16, 18], [11, 13, 16]]) 7 :=
  cnf_f1_pair_cc (v1 := 14) (v2 := 10) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_rim_p_902 s_Grid3x3_rim_p_903 s_Grid3x3_rim_p_907 s_Grid3x3_rim_p_911 s_Grid3x3_rim_p_914

theorem s_Grid3x3_rim_p_916 : FcLB (evalCNF [[10, 11], [13, 14], [16, 18], [6, 14, 18], [11, 13, 16]]) 9 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_901 s_Grid3x3_rim_p_915

theorem s_Grid3x3_rim_p_917 : FcLB (evalCNF [[10, 11], [13, 14], [16, 18], [6, 14, 18], [11, 13, 15, 16]]) 10 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_916

theorem s_Grid3x3_rim_p_918 : FcLB (evalCNF [[10, 11], [16, 18], [6, 14, 18], [9, 13, 14], [11, 13, 15, 16]]) 11 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_917

theorem s_Grid3x3_rim_p_919 : FcLB (evalCNF [[10, 11], [10, 12], [16, 18], [6, 14, 18], [9, 13, 14], [11, 13, 15, 16]]) 12 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_918

theorem s_Grid3x3_rim_p_920 : FcLB (evalCNF [[0, 9], [10, 11], [10, 12], [16, 18], [6, 14, 18], [9, 13, 14], [11, 13, 15, 16]]) 13 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_919

theorem s_Grid3x3_rim_p_921 : FcLB (evalCNF [[17], [0, 9], [10, 11], [10, 12], [16, 18], [6, 14, 18], [9, 13, 14], [11, 13, 15, 16]]) 14 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_920

theorem s_Grid3x3_rim_p_922 : FcLB (evalCNF [[0, 9], [14, 18], [15, 17], [17, 19], [9, 13, 14], [16, 18, 19], [11, 13, 15, 16]]) 13 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_124

theorem s_Grid3x3_rim_p_923 : FcLB (evalCNF [[0, 9], [15, 17], [17, 19], [6, 14, 18], [9, 13, 14], [16, 18, 19], [11, 13, 15, 16]]) 14 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_922

theorem s_Grid3x3_rim_p_924 : FcLB (evalCNF [[10], [0, 9], [15, 17], [17, 19], [6, 14, 18], [9, 13, 14], [16, 18, 19], [11, 13, 15, 16]]) 15 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_923

theorem s_Grid3x3_rim_p_925 : FcLB (evalCNF [[0, 9], [10, 11], [10, 12], [14, 18], [17, 19], [9, 13, 14], [12, 15, 17], [16, 18, 19], [11, 13, 15, 16]]) 16 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_888

theorem s_Grid3x3_rim_p_926 : FcLB (evalCNF [[10, 11], [10, 12], [17, 19], [6, 14, 18], [12, 15, 17], [16, 18, 19], [11, 13, 15, 16]]) 14 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_859

theorem s_Grid3x3_rim_p_927 : FcLB (evalCNF [[9], [10, 11], [10, 12], [17, 19], [6, 14, 18], [12, 15, 17], [16, 18, 19], [11, 13, 15, 16]]) 15 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_926

theorem s_Grid3x3_rim_p_928 : FcLB (evalCNF [[10, 11], [10, 12], [17, 19], [6, 14, 18], [12, 15, 17], [16, 18, 19], [11, 13, 15, 16]]) 14 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_887

set_option maxHeartbeats 4000000 in
theorem s_Grid3x3_rim_p_929 : FcLB (evalCNF [[0, 9], [10, 11], [10, 12], [17, 19], [6, 14, 18], [9, 13, 14], [12, 15, 17], [16, 18, 19], [11, 13, 15, 16]]) 18 :=
  have hn : isNormCNF [[0, 9], [10, 11], [10, 12], [17, 19], [6, 14, 18], [9, 13, 14], [12, 15, 17], [16, 18, 19], [11, 13, 15, 16]] = true := rfl
  have hr0_0 : restrictCNF [[0, 9], [10, 11], [10, 12], [17, 19], [6, 14, 18], [9, 13, 14], [12, 15, 17], [16, 18, 19], [11, 13, 15, 16]] 0 false = [[9], [10, 11], [10, 12], [17, 19], [6, 14, 18], [12, 15, 17], [16, 18, 19], [11, 13, 15, 16]] := rfl
  have hn0_0 : isNormCNF [[9], [10, 11], [10, 12], [17, 19], [6, 14, 18], [12, 15, 17], [16, 18, 19], [11, 13, 15, 16]] = true := rfl
  have hr1_0 : restrictCNF [[0, 9], [10, 11], [10, 12], [17, 19], [6, 14, 18], [9, 13, 14], [12, 15, 17], [16, 18, 19], [11, 13, 15, 16]] 0 true = [[10, 11], [10, 12], [17, 19], [6, 14, 18], [9, 13, 14], [12, 15, 17], [16, 18, 19], [11, 13, 15, 16]] := rfl
  have hn1_0 : isNormCNF [[10, 11], [10, 12], [17, 19], [6, 14, 18], [9, 13, 14], [12, 15, 17], [16, 18, 19], [11, 13, 15, 16]] = true := rfl
  have hr0_6 : restrictCNF [[0, 9], [10, 11], [10, 12], [17, 19], [6, 14, 18], [9, 13, 14], [12, 15, 17], [16, 18, 19], [11, 13, 15, 16]] 6 false = [[0, 9], [10, 11], [10, 12], [14, 18], [17, 19], [9, 13, 14], [12, 15, 17], [16, 18, 19], [11, 13, 15, 16]] := rfl
  have hn0_6 : isNormCNF [[0, 9], [10, 11], [10, 12], [14, 18], [17, 19], [9, 13, 14], [12, 15, 17], [16, 18, 19], [11, 13, 15, 16]] = true := rfl
  have hr1_6 : restrictCNF [[0, 9], [10, 11], [10, 12], [17, 19], [6, 14, 18], [9, 13, 14], [12, 15, 17], [16, 18, 19], [11, 13, 15, 16]] 6 true = [[0, 9], [10, 11], [10, 12], [17, 19], [9, 13, 14], [12, 15, 17], [16, 18, 19], [11, 13, 15, 16]] := rfl
  have hn1_6 : isNormCNF [[0, 9], [10, 11], [10, 12], [17, 19], [9, 13, 14], [12, 15, 17], [16, 18, 19], [11, 13, 15, 16]] = true := rfl
  have hr0_9 : restrictCNF [[0, 9], [10, 11], [10, 12], [17, 19], [6, 14, 18], [9, 13, 14], [12, 15, 17], [16, 18, 19], [11, 13, 15, 16]] 9 false = [[0], [10, 11], [10, 12], [13, 14], [17, 19], [6, 14, 18], [12, 15, 17], [16, 18, 19], [11, 13, 15, 16]] := rfl
  have hn0_9 : isNormCNF [[0], [10, 11], [10, 12], [13, 14], [17, 19], [6, 14, 18], [12, 15, 17], [16, 18, 19], [11, 13, 15, 16]] = true := rfl
  have hr1_9 : restrictCNF [[0, 9], [10, 11], [10, 12], [17, 19], [6, 14, 18], [9, 13, 14], [12, 15, 17], [16, 18, 19], [11, 13, 15, 16]] 9 true = [[10, 11], [10, 12], [17, 19], [6, 14, 18], [12, 15, 17], [16, 18, 19], [11, 13, 15, 16]] := rfl
  have hn1_9 : isNormCNF [[10, 11], [10, 12], [17, 19], [6, 14, 18], [12, 15, 17], [16, 18, 19], [11, 13, 15, 16]] = true := rfl
  have hr0_10 : restrictCNF [[0, 9], [10, 11], [10, 12], [17, 19], [6, 14, 18], [9, 13, 14], [12, 15, 17], [16, 18, 19], [11, 13, 15, 16]] 10 false = [[11], [12], [0, 9], [17, 19], [6, 14, 18], [9, 13, 14], [16, 18, 19]] := rfl
  have hn0_10 : isNormCNF [[11], [12], [0, 9], [17, 19], [6, 14, 18], [9, 13, 14], [16, 18, 19]] = true := rfl
  have hr1_10 : restrictCNF [[0, 9], [10, 11], [10, 12], [17, 19], [6, 14, 18], [9, 13, 14], [12, 15, 17], [16, 18, 19], [11, 13, 15, 16]] 10 true = [[0, 9], [17, 19], [6, 14, 18], [9, 13, 14], [12, 15, 17], [16, 18, 19], [11, 13, 15, 16]] := rfl
  have hn1_10 : isNormCNF [[0, 9], [17, 19], [6, 14, 18], [9, 13, 14], [12, 15, 17], [16, 18, 19], [11, 13, 15, 16]] = true := rfl
  have hr0_11 : restrictCNF [[0, 9], [10, 11], [10, 12], [17, 19], [6, 14, 18], [9, 13, 14], [12, 15, 17], [16, 18, 19], [11, 13, 15, 16]] 11 false = [[10], [0, 9], [17, 19], [6, 14, 18], [9, 13, 14], [12, 15, 17], [13, 15, 16], [16, 18, 19]] := rfl
  have hn0_11 : isNormCNF [[10], [0, 9], [17, 19], [6, 14, 18], [9, 13, 14], [12, 15, 17], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr1_11 : restrictCNF [[0, 9], [10, 11], [10, 12], [17, 19], [6, 14, 18], [9, 13, 14], [12, 15, 17], [16, 18, 19], [11, 13, 15, 16]] 11 true = [[0, 9], [10, 12], [17, 19], [6, 14, 18], [9, 13, 14], [12, 15, 17], [16, 18, 19]] := rfl
  have hn1_11 : isNormCNF [[0, 9], [10, 12], [17, 19], [6, 14, 18], [9, 13, 14], [12, 15, 17], [16, 18, 19]] = true := rfl
  have hr0_12 : restrictCNF [[0, 9], [10, 11], [10, 12], [17, 19], [6, 14, 18], [9, 13, 14], [12, 15, 17], [16, 18, 19], [11, 13, 15, 16]] 12 false = [[10], [0, 9], [15, 17], [17, 19], [6, 14, 18], [9, 13, 14], [16, 18, 19], [11, 13, 15, 16]] := rfl
  have hn0_12 : isNormCNF [[10], [0, 9], [15, 17], [17, 19], [6, 14, 18], [9, 13, 14], [16, 18, 19], [11, 13, 15, 16]] = true := rfl
  have hr1_12 : restrictCNF [[0, 9], [10, 11], [10, 12], [17, 19], [6, 14, 18], [9, 13, 14], [12, 15, 17], [16, 18, 19], [11, 13, 15, 16]] 12 true = [[0, 9], [10, 11], [17, 19], [6, 14, 18], [9, 13, 14], [16, 18, 19], [11, 13, 15, 16]] := rfl
  have hn1_12 : isNormCNF [[0, 9], [10, 11], [17, 19], [6, 14, 18], [9, 13, 14], [16, 18, 19], [11, 13, 15, 16]] = true := rfl
  have hr0_13 : restrictCNF [[0, 9], [10, 11], [10, 12], [17, 19], [6, 14, 18], [9, 13, 14], [12, 15, 17], [16, 18, 19], [11, 13, 15, 16]] 13 false = [[0, 9], [9, 14], [10, 11], [10, 12], [17, 19], [6, 14, 18], [11, 15, 16], [12, 15, 17], [16, 18, 19]] := rfl
  have hn0_13 : isNormCNF [[0, 9], [9, 14], [10, 11], [10, 12], [17, 19], [6, 14, 18], [11, 15, 16], [12, 15, 17], [16, 18, 19]] = true := rfl
  have hr1_13 : restrictCNF [[0, 9], [10, 11], [10, 12], [17, 19], [6, 14, 18], [9, 13, 14], [12, 15, 17], [16, 18, 19], [11, 13, 15, 16]] 13 true = [[0, 9], [10, 11], [10, 12], [17, 19], [6, 14, 18], [12, 15, 17], [16, 18, 19]] := rfl
  have hn1_13 : isNormCNF [[0, 9], [10, 11], [10, 12], [17, 19], [6, 14, 18], [12, 15, 17], [16, 18, 19]] = true := rfl
  have hr0_14 : restrictCNF [[0, 9], [10, 11], [10, 12], [17, 19], [6, 14, 18], [9, 13, 14], [12, 15, 17], [16, 18, 19], [11, 13, 15, 16]] 14 false = [[0, 9], [6, 18], [9, 13], [10, 11], [10, 12], [17, 19], [12, 15, 17], [16, 18, 19], [11, 13, 15, 16]] := rfl
  have hn0_14 : isNormCNF [[0, 9], [6, 18], [9, 13], [10, 11], [10, 12], [17, 19], [12, 15, 17], [16, 18, 19], [11, 13, 15, 16]] = true := rfl
  have hr1_14 : restrictCNF [[0, 9], [10, 11], [10, 12], [17, 19], [6, 14, 18], [9, 13, 14], [12, 15, 17], [16, 18, 19], [11, 13, 15, 16]] 14 true = [[0, 9], [10, 11], [10, 12], [17, 19], [12, 15, 17], [16, 18, 19], [11, 13, 15, 16]] := rfl
  have hn1_14 : isNormCNF [[0, 9], [10, 11], [10, 12], [17, 19], [12, 15, 17], [16, 18, 19], [11, 13, 15, 16]] = true := rfl
  have hr0_15 : restrictCNF [[0, 9], [10, 11], [10, 12], [17, 19], [6, 14, 18], [9, 13, 14], [12, 15, 17], [16, 18, 19], [11, 13, 15, 16]] 15 false = [[0, 9], [10, 11], [10, 12], [12, 17], [17, 19], [6, 14, 18], [9, 13, 14], [11, 13, 16], [16, 18, 19]] := rfl
  have hr1_15 : restrictCNF [[0, 9], [10, 11], [10, 12], [17, 19], [6, 14, 18], [9, 13, 14], [12, 15, 17], [16, 18, 19], [11, 13, 15, 16]] 15 true = [[0, 9], [10, 11], [10, 12], [17, 19], [6, 14, 18], [9, 13, 14], [16, 18, 19]] := rfl
  have hn1_15 : isNormCNF [[0, 9], [10, 11], [10, 12], [17, 19], [6, 14, 18], [9, 13, 14], [16, 18, 19]] = true := rfl
  have hr0_16 : restrictCNF [[0, 9], [10, 11], [10, 12], [17, 19], [6, 14, 18], [9, 13, 14], [12, 15, 17], [16, 18, 19], [11, 13, 15, 16]] 16 false = [[0, 9], [10, 11], [10, 12], [17, 19], [18, 19], [6, 14, 18], [9, 13, 14], [11, 13, 15], [12, 15, 17]] := rfl
  have hn0_16 : isNormCNF [[0, 9], [10, 11], [10, 12], [17, 19], [18, 19], [6, 14, 18], [9, 13, 14], [11, 13, 15], [12, 15, 17]] = true := rfl
  have hr1_16 : restrictCNF [[0, 9], [10, 11], [10, 12], [17, 19], [6, 14, 18], [9, 13, 14], [12, 15, 17], [16, 18, 19], [11, 13, 15, 16]] 16 true = [[0, 9], [10, 11], [10, 12], [17, 19], [6, 14, 18], [9, 13, 14], [12, 15, 17]] := rfl
  have hn1_16 : isNormCNF [[0, 9], [10, 11], [10, 12], [17, 19], [6, 14, 18], [9, 13, 14], [12, 15, 17]] = true := rfl
  have hr0_17 : restrictCNF [[0, 9], [10, 11], [10, 12], [17, 19], [6, 14, 18], [9, 13, 14], [12, 15, 17], [16, 18, 19], [11, 13, 15, 16]] 17 false = [[19], [0, 9], [10, 11], [10, 12], [12, 15], [6, 14, 18], [9, 13, 14], [11, 13, 15, 16]] := rfl
  have hn0_17 : isNormCNF [[19], [0, 9], [10, 11], [10, 12], [12, 15], [6, 14, 18], [9, 13, 14], [11, 13, 15, 16]] = true := rfl
  have hr1_17 : restrictCNF [[0, 9], [10, 11], [10, 12], [17, 19], [6, 14, 18], [9, 13, 14], [12, 15, 17], [16, 18, 19], [11, 13, 15, 16]] 17 true = [[0, 9], [10, 11], [10, 12], [6, 14, 18], [9, 13, 14], [16, 18, 19], [11, 13, 15, 16]] := rfl
  have hn1_17 : isNormCNF [[0, 9], [10, 11], [10, 12], [6, 14, 18], [9, 13, 14], [16, 18, 19], [11, 13, 15, 16]] = true := rfl
  have hr0_18 : restrictCNF [[0, 9], [10, 11], [10, 12], [17, 19], [6, 14, 18], [9, 13, 14], [12, 15, 17], [16, 18, 19], [11, 13, 15, 16]] 18 false = [[0, 9], [6, 14], [10, 11], [10, 12], [16, 19], [17, 19], [9, 13, 14], [12, 15, 17], [11, 13, 15, 16]] := rfl
  have hn0_18 : isNormCNF [[0, 9], [6, 14], [10, 11], [10, 12], [16, 19], [17, 19], [9, 13, 14], [12, 15, 17], [11, 13, 15, 16]] = true := rfl
  have hr1_18 : restrictCNF [[0, 9], [10, 11], [10, 12], [17, 19], [6, 14, 18], [9, 13, 14], [12, 15, 17], [16, 18, 19], [11, 13, 15, 16]] 18 true = [[0, 9], [10, 11], [10, 12], [17, 19], [9, 13, 14], [12, 15, 17], [11, 13, 15, 16]] := rfl
  have hn1_18 : isNormCNF [[0, 9], [10, 11], [10, 12], [17, 19], [9, 13, 14], [12, 15, 17], [11, 13, 15, 16]] = true := rfl
  have hr0_19 : restrictCNF [[0, 9], [10, 11], [10, 12], [17, 19], [6, 14, 18], [9, 13, 14], [12, 15, 17], [16, 18, 19], [11, 13, 15, 16]] 19 false = [[17], [0, 9], [10, 11], [10, 12], [16, 18], [6, 14, 18], [9, 13, 14], [11, 13, 15, 16]] := rfl
  have hn0_19 : isNormCNF [[17], [0, 9], [10, 11], [10, 12], [16, 18], [6, 14, 18], [9, 13, 14], [11, 13, 15, 16]] = true := rfl
  have hr1_19 : restrictCNF [[0, 9], [10, 11], [10, 12], [17, 19], [6, 14, 18], [9, 13, 14], [12, 15, 17], [16, 18, 19], [11, 13, 15, 16]] 19 true = [[0, 9], [10, 11], [10, 12], [6, 14, 18], [9, 13, 14], [12, 15, 17], [11, 13, 15, 16]] := rfl
  have hn1_19 : isNormCNF [[0, 9], [10, 11], [10, 12], [6, 14, 18], [9, 13, 14], [12, 15, 17], [11, 13, 15, 16]] = true := rfl
  cnf_first_gate (vs := [0, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_927) (fg_km1_d2 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_927) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_889) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_889)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_927) (fg_km6 hn hn0_0 hr0_0 hr1_9 hr0_9 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_928 rfl (le_of_ble rfl) s_Grid3x3_rim_p_898) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_889) (fg_km1_d1 hn hr1_0 rfl (le_of_ble rfl) s_Grid3x3_rim_p_889)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_927) (fg_km2_d2 hn hn0_0 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_274) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_889) (fg_km2_d2 hn hn1_0 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_274)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_927) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_927) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_889) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_889)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_924) (fg_km2_d2 hn hn0_0 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_665) (fg_km2_d2 hn hn1_0 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_924) (fg_km2_d2 hn hn1_0 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_665)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_927) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_927) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_889) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_889)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_927) (fg_km1_d2 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_927) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_889) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_889)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_551) (fg_km1_d2 hn hn1_15 hr0_0 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_927) (fg_km2_d2 hn hn1_0 hr1_0 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_551) (fg_km1_d2 hn hn1_15 hr1_0 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_889)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_0 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_927) (fg_km1_d2 hn hn1_16 hr0_0 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_927) (fg_km1_d2 hn hn0_16 hr1_0 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_889) (fg_km1_d2 hn hn1_16 hr1_0 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_889)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_0 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_927) (fg_km1_d2 hn hn1_17 hr0_0 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_927) (fg_km1_d2 hn hn0_17 hr1_0 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_889) (fg_km1_d2 hn hn1_17 hr1_0 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_889)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_0 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_927) (fg_km1_d2 hn hn1_18 hr0_0 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_927) (fg_km1_d2 hn hn0_18 hr1_0 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_889) (fg_km1_d2 hn hn1_18 hr1_0 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_889)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_0 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_927) (fg_km1_d2 hn hn1_19 hr0_0 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_927) (fg_km1_d2 hn hn0_19 hr1_0 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_889) (fg_km1_d2 hn hn1_19 hr1_0 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_889)) forall_mem_nil)))))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_898) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_925) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_898) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_892)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_925) (fg_km2_d2 hn hn0_6 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_274) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_892) (fg_km2_d2 hn hn1_6 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_274)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_879) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_925) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_879) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_892)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_924) (fg_km2_d2 hn hn0_6 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_665) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_924) (fg_km2_d2 hn hn1_6 hr1_6 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_665)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_611) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_925) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_611) (fg_km1_d2 hn hn1_13 hr1_6 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_892)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_862) (fg_km1_d1 hn hr0_6 rfl (le_of_ble rfl) s_Grid3x3_rim_p_925) (fg_km2_d2 hn hn1_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_862) (fg_km4 hn hn1_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_862)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_551) (fg_km1_d2 hn hn1_15 hr0_6 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_925) (fg_km2_d2 hn hn1_6 hr1_6 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_551) (fg_km1_d2 hn hn1_15 hr1_6 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_892)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_821) (fg_km1_d2 hn hn1_16 hr0_6 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_925) (fg_km2_d2 hn hn1_6 hr1_6 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_821) (fg_km1_d2 hn hn1_16 hr1_6 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_892)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_6 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_925) (fg_km2_d2 hn hn0_6 hr0_6 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_333) (fg_km1_d2 hn hn0_17 hr1_6 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_892) (fg_km2_d2 hn hn1_6 hr1_6 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_333)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_327) (fg_km1_d1 hn hr0_6 rfl (le_of_ble rfl) s_Grid3x3_rim_p_925) (fg_km2_d2 hn hn1_6 hr1_6 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_327) (fg_km4 hn hn1_6 hr1_6 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_327)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_6 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_925) (fg_km2_d2 hn hn0_6 hr0_6 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_878) (fg_km1_d2 hn hn0_19 hr1_6 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_892) (fg_km2_d2 hn hn1_6 hr1_6 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_878)) forall_mem_nil))))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_898) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_274) (fg_km4 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_274) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_274)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_879) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_898) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_879) (fg_km4 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_879)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_924) (fg_km2_d2 hn hn0_9 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_665) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_924) (fg_km2_d2 hn hn1_9 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_665)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_898) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_898) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_611) (fg_km4 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_611)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_898) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_898) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_862) (fg_km4 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_862)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_551) (fg_km1_d2 hn hn1_15 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_898) (fg_km2_d2 hn hn1_9 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_551) (fg_km4 hn hn1_9 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_551)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_898) (fg_km1_d2 hn hn1_16 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_898) (fg_km2_d2 hn hn1_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_821) (fg_km4 hn hn1_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_821)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_898) (fg_km2_d2 hn hn0_9 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_333) (fg_km6 hn hn1_9 hr1_9 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_896 rfl (le_of_ble rfl) s_Grid3x3_rim_p_333) (fg_km2_d2 hn hn1_9 hr1_9 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_333)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_9 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_898) (fg_km1_d2 hn hn1_18 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_898) (fg_km2_d2 hn hn1_9 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_327) (fg_km4 hn hn1_9 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_327)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_9 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_898) (fg_km2_d2 hn hn0_9 hr0_9 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_878) (fg_km6 hn hn1_9 hr1_9 hr0_19 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_921 rfl (le_of_ble rfl) s_Grid3x3_rim_p_878) (fg_km2_d2 hn hn1_9 hr1_9 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_878)) forall_mem_nil)))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_879) (fg_km3 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_274) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_274) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_274)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_924) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_665) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_274) (fg_km1_d2 hn hn1_12 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_274)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_611) (fg_km3 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_274) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_274) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_274)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_862) (fg_km3 hn hn1_14 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_274) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_274) (fg_km1_d2 hn hn1_14 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_274)) (forall_mem_cons (forall_bool2 (fg_km2_d1 hn hr0_15 rfl (le_of_ble rfl) s_Grid3x3_rim_p_551) (fg_km3 hn hn1_15 hr1_10 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_274) (fg_km2_d2 hn hn1_10 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_551) (fg_km1_d2 hn hn1_15 hr1_10 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_274)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_821) (fg_km3 hn hn1_16 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_274) (fg_km1_d2 hn hn0_16 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_274) (fg_km1_d2 hn hn1_16 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_274)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_17 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_274) (fg_km2_d2 hn hn0_10 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_333) (fg_km1_d2 hn hn0_17 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_274) (fg_km1_d2 hn hn1_17 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_274)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_327) (fg_km3 hn hn1_18 hr1_10 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_274) (fg_km1_d2 hn hn0_18 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_274) (fg_km1_d2 hn hn1_18 hr1_10 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_274)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_19 hr1_10 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_274) (fg_km2_d2 hn hn0_10 hr0_10 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_878) (fg_km1_d2 hn hn0_19 hr1_10 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_274) (fg_km1_d2 hn hn1_19 hr1_10 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_274)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_924) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_665) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_924) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_665)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_879) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_879) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_611) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_879)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_879) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_879) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_862) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_879)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_551) (fg_km1_d2 hn hn1_15 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_879) (fg_km2_d2 hn hn1_11 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_551) (fg_km4 hn hn1_11 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_551)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_11 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_879) (fg_km1_d2 hn hn1_16 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_879) (fg_km2_d2 hn hn1_11 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_821) (fg_km3 hn hn1_16 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_879)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_11 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_879) (fg_km2_d2 hn hn0_11 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_333) (fg_km3 hn hn0_17 hr0_11 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_879) (fg_km2_d2 hn hn1_11 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_333)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_11 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_879) (fg_km1_d2 hn hn1_18 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_879) (fg_km2_d2 hn hn1_11 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_327) (fg_km3 hn hn1_18 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_879)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_11 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_879) (fg_km1_d2 hn hn1_19 hr0_11 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_879) (fg_km3 hn hn0_19 hr0_11 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_879) (fg_km2_d2 hn hn1_11 hr1_11 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_878)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_924) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_924) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_665) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_665)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_924) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_924) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_665) (fg_km1_d2 hn hn1_14 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_665)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_551) (fg_km1_d2 hn hn1_15 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_924) (fg_km2_d2 hn hn1_12 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_551) (fg_km1_d2 hn hn1_15 hr1_12 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_665)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_12 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_924) (fg_km1_d2 hn hn1_16 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_924) (fg_km1_d2 hn hn0_16 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_665) (fg_km1_d2 hn hn1_16 hr1_12 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_665)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_12 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_924) (fg_km1_d2 hn hn1_17 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_924) (fg_km1_d2 hn hn0_17 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_665) (fg_km1_d2 hn hn1_17 hr1_12 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_665)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_12 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_924) (fg_km1_d2 hn hn1_18 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_924) (fg_km1_d2 hn hn0_18 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_665) (fg_km1_d2 hn hn1_18 hr1_12 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_665)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_12 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_924) (fg_km1_d2 hn hn1_19 hr0_12 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_924) (fg_km1_d2 hn hn0_19 hr1_12 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_665) (fg_km1_d2 hn hn1_19 hr1_12 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_665)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_862) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_611) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_862) (fg_km4 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_862)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_551) (fg_km1_d2 hn hn1_15 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_611) (fg_km2_d2 hn hn1_13 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_551) (fg_km4 hn hn1_13 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_551)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_821) (fg_km1_d2 hn hn1_16 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_611) (fg_km2_d2 hn hn1_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_821) (fg_km4 hn hn1_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_821)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_611) (fg_km2_d2 hn hn0_13 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_333) (fg_km3 hn hn0_17 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_611) (fg_km2_d2 hn hn1_13 hr1_13 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_333)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_13 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_611) (fg_km1_d2 hn hn1_18 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_611) (fg_km2_d2 hn hn1_13 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_327) (fg_km3 hn hn1_18 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_611)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_13 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_611) (fg_km2_d2 hn hn0_13 hr0_13 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_878) (fg_km3 hn hn0_19 hr0_13 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_611) (fg_km2_d2 hn hn1_13 hr1_13 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_878)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_551) (fg_km1_d2 hn hn1_15 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_862) (fg_km2_d2 hn hn1_14 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_551) (fg_km4 hn hn1_14 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_551)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_862) (fg_km1_d2 hn hn1_16 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_862) (fg_km2_d2 hn hn1_14 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_821) (fg_km3 hn hn1_16 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_862)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_862) (fg_km2_d2 hn hn0_14 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_333) (fg_km3 hn hn0_17 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_862) (fg_km2_d2 hn hn1_14 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_333)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_14 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_862) (fg_km1_d2 hn hn1_18 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_862) (fg_km2_d2 hn hn1_14 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_327) (fg_km3 hn hn1_18 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_862)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_14 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_862) (fg_km2_d2 hn hn0_14 hr0_14 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_878) (fg_km3 hn hn0_19 hr0_14 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_862) (fg_km2_d2 hn hn1_14 hr1_14 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_878)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_551) (fg_km1_d2 hn hn1_16 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_551) (fg_km2_d2 hn hn1_15 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_821) (fg_km3 hn hn1_16 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_551)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_15 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_551) (fg_km1_d2 hn hn1_17 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_551) (fg_km3 hn hn0_17 hr0_15 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_551) (fg_km2_d2 hn hn1_15 hr1_15 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_333)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_15 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_551) (fg_km1_d2 hn hn1_18 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_551) (fg_km2_d2 hn hn1_15 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_327) (fg_km3 hn hn1_18 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_551)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_15 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_551) (fg_km1_d2 hn hn1_19 hr0_15 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_551) (fg_km3 hn hn0_19 hr0_15 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_551) (fg_km2_d2 hn hn1_15 hr1_15 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_878)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_821) (fg_km2_d2 hn hn0_16 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_333) (fg_km3 hn hn0_17 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_821) (fg_km2_d2 hn hn1_16 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_333)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_16 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_821) (fg_km1_d2 hn hn1_18 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_821) (fg_km2_d2 hn hn1_16 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_327) (fg_km3 hn hn1_18 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_821)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_16 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_821) (fg_km2_d2 hn hn0_16 hr0_16 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_878) (fg_km3 hn hn0_19 hr0_16 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_821) (fg_km2_d2 hn hn1_16 hr1_16 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_878)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_17 hr0_17 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_327) (fg_km4 hn hn0_17 hr0_17 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_327) (fg_km1_d2 hn hn0_18 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_333) (fg_km1_d2 hn hn1_18 hr1_17 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_333)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_19 hr0_17 hr1_17 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_896 rfl (le_of_ble rfl) s_Grid3x3_rim_p_333) (fg_km2_d2 hn hn0_17 hr0_17 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_878) (fg_km1_d2 hn hn0_19 hr1_17 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_333) (fg_km1_d2 hn hn1_19 hr1_17 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_333)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_18 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_327) (fg_km2_d2 hn hn0_18 hr0_18 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_878) (fg_km3 hn hn0_19 hr0_18 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_327) (fg_km2_d2 hn hn1_18 hr1_18 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_878)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_Grid3x3_rim_p_930 : FcLB (evalCNF [[0, 9], [10, 11], [10, 12], [17, 19], [6, 14, 18], [9, 13, 14], [12, 15, 17], [7, 16, 18, 19], [11, 13, 15, 16]]) 19 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_929

theorem s_Grid3x3_rim_p_931 : FcLB (evalCNF [[0, 9], [10, 11], [10, 12], [6, 14, 18], [8, 17, 19], [9, 13, 14], [12, 15, 17], [7, 16, 18, 19], [11, 13, 15, 16]]) 20 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_930

theorem s_Grid3x3_rim_p_932 : FcLB (evalCNF [[0, 9], [6, 14], [8, 19], [13, 16], [16, 19], [9, 13, 14]]) 10 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_626 s_Grid3x3_rim_p_627

theorem s_Grid3x3_rim_p_933 : FcLB (evalCNF [[0, 9], [6, 14], [8, 19], [16, 19], [9, 13, 14], [13, 15, 16]]) 11 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_932

theorem s_Grid3x3_rim_p_934 : FcLB (evalCNF [[0, 9], [8, 19], [13, 15], [14, 18], [18, 19], [9, 13, 14]]) 10 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_173 s_Grid3x3_rim_p_174

theorem s_Grid3x3_rim_p_935 : FcLB (evalCNF [[0, 9], [8, 19], [13, 15], [18, 19], [6, 14, 18], [9, 13, 14]]) 11 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_934

theorem s_Grid3x3_rim_p_936 : FcLB (evalCNF [[8, 19], [14, 18], [16, 18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_937 : FcLB (evalCNF [[8, 19], [15, 16], [16, 18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_938 : FcLB (evalCNF [[8, 19], [14, 18]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_146

theorem s_Grid3x3_rim_p_939 : FcLB (evalCNF [[16], [8, 19], [14, 18]]) 4 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_938

theorem s_Grid3x3_rim_p_940 : FcLB (evalCNF [[8, 19], [15, 16]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_151

theorem s_Grid3x3_rim_p_941 : FcLB (evalCNF [[18], [8, 19], [15, 16]]) 4 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_940

theorem s_Grid3x3_rim_p_942 : FcLB (evalCNF [[8, 19]]) 1 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_154

theorem s_Grid3x3_rim_p_943 : FcLB (evalCNF [[18], [8, 19]]) 2 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_942

theorem s_Grid3x3_rim_p_944 : FcLB (evalCNF [[16], [18], [8, 19]]) 3 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_943

theorem s_Grid3x3_rim_p_945 : FcLB (evalCNF [[8, 19], [14, 18], [15, 16], [16, 18, 19]]) 7 :=
  cnf_f1_pair_cc (v1 := 15) (v2 := 14) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_rim_p_936 s_Grid3x3_rim_p_937 s_Grid3x3_rim_p_939 s_Grid3x3_rim_p_941 s_Grid3x3_rim_p_944

theorem s_Grid3x3_rim_p_946 : FcLB (evalCNF [[9], [8, 19], [14, 18], [15, 16], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_945

theorem s_Grid3x3_rim_p_947 : FcLB (evalCNF [[8, 19], [9, 14], [14, 18], [15, 16], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_945

theorem s_Grid3x3_rim_p_948 : FcLB (evalCNF [[0, 9], [8, 19], [9, 14], [14, 18], [15, 16], [16, 18, 19]]) 10 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_946 s_Grid3x3_rim_p_947

theorem s_Grid3x3_rim_p_949 : FcLB (evalCNF [[0, 9], [8, 19], [9, 14], [15, 16], [6, 14, 18], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_948

theorem s_Grid3x3_rim_p_950 : FcLB (evalCNF [[8, 19], [13, 16], [16, 18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_951 : FcLB (evalCNF [[6, 18], [8, 19], [16, 18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_952 : FcLB (evalCNF [[8, 19], [13, 16]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_248

theorem s_Grid3x3_rim_p_953 : FcLB (evalCNF [[18], [8, 19], [13, 16]]) 4 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_952

theorem s_Grid3x3_rim_p_954 : FcLB (evalCNF [[6, 18], [8, 19]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_252

theorem s_Grid3x3_rim_p_955 : FcLB (evalCNF [[16], [6, 18], [8, 19]]) 4 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_954

theorem s_Grid3x3_rim_p_956 : FcLB (evalCNF [[16], [8, 19]]) 2 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_942

theorem s_Grid3x3_rim_p_957 : FcLB (evalCNF [[16], [18], [8, 19]]) 3 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_956

theorem s_Grid3x3_rim_p_958 : FcLB (evalCNF [[6, 18], [8, 19], [13, 16], [16, 18, 19]]) 7 :=
  cnf_f1_pair_cc (v1 := 6) (v2 := 13) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_rim_p_950 s_Grid3x3_rim_p_951 s_Grid3x3_rim_p_953 s_Grid3x3_rim_p_955 s_Grid3x3_rim_p_957

theorem s_Grid3x3_rim_p_959 : FcLB (evalCNF [[9], [6, 18], [8, 19], [13, 16], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_958

theorem s_Grid3x3_rim_p_960 : FcLB (evalCNF [[6, 18], [8, 19], [9, 13], [13, 16], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_958

theorem s_Grid3x3_rim_p_961 : FcLB (evalCNF [[0, 9], [6, 18], [8, 19], [9, 13], [13, 16], [16, 18, 19]]) 10 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_959 s_Grid3x3_rim_p_960

theorem s_Grid3x3_rim_p_962 : FcLB (evalCNF [[0, 9], [6, 18], [8, 19], [9, 13], [13, 15, 16], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_961

theorem s_Grid3x3_rim_p_963 : FcLB (evalCNF [[8, 19], [15, 16]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_634

theorem s_Grid3x3_rim_p_964 : FcLB (evalCNF [[18], [8, 19], [15, 16]]) 4 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_963

theorem s_Grid3x3_rim_p_965 : FcLB (evalCNF [[6, 18], [8, 19], [15, 16], [16, 18, 19]]) 7 :=
  cnf_f1_pair_cc (v1 := 6) (v2 := 15) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_rim_p_937 s_Grid3x3_rim_p_951 s_Grid3x3_rim_p_964 s_Grid3x3_rim_p_955 s_Grid3x3_rim_p_957

theorem s_Grid3x3_rim_p_966 : FcLB (evalCNF [[8, 19], [15, 16], [6, 14, 18], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_965

theorem s_Grid3x3_rim_p_967 : FcLB (evalCNF [[8, 19], [6, 14, 18], [13, 15, 16], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_966

theorem s_Grid3x3_rim_p_968 : FcLB (evalCNF [[8, 19], [13, 14], [6, 14, 18], [13, 15, 16], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_243

theorem s_Grid3x3_rim_p_969 : FcLB (evalCNF [[0], [8, 19], [13, 14], [6, 14, 18], [13, 15, 16], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_968

theorem s_Grid3x3_rim_p_970 : FcLB (evalCNF [[0, 9], [8, 19], [9, 14], [14, 18], [18, 19]]) 7 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_65 s_Grid3x3_rim_p_66

theorem s_Grid3x3_rim_p_971 : FcLB (evalCNF [[0, 9], [8, 19], [9, 14], [14, 18], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_970

theorem s_Grid3x3_rim_p_972 : FcLB (evalCNF [[0, 9], [8, 19], [14, 18], [9, 13, 14], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_971

theorem s_Grid3x3_rim_p_973 : FcLB (evalCNF [[0, 9], [8, 19], [6, 14, 18], [9, 13, 14], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_972

theorem s_Grid3x3_rim_p_974 : FcLB (evalCNF [[8, 19], [13, 14], [13, 16], [14, 18], [16, 18, 19]]) 7 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_225 s_Grid3x3_rim_p_226

theorem s_Grid3x3_rim_p_975 : FcLB (evalCNF [[8, 19], [14, 18], [16, 18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_976 : FcLB (evalCNF [[8, 19], [14, 18]]) 3 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_943

theorem s_Grid3x3_rim_p_977 : FcLB (evalCNF [[16], [8, 19], [14, 18]]) 4 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_976

theorem s_Grid3x3_rim_p_978 : FcLB (evalCNF [[8, 19], [13, 16], [14, 18], [16, 18, 19]]) 7 :=
  cnf_f1_pair_cc (v1 := 13) (v2 := 8) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_rim_p_975 s_Grid3x3_rim_p_229 s_Grid3x3_rim_p_977 s_Grid3x3_rim_p_234 s_Grid3x3_rim_p_235

theorem s_Grid3x3_rim_p_979 : FcLB (evalCNF [[8, 19], [13, 16], [14, 18], [9, 13, 14], [16, 18, 19]]) 9 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_974 s_Grid3x3_rim_p_978

theorem s_Grid3x3_rim_p_980 : FcLB (evalCNF [[8, 19], [13, 16], [6, 14, 18], [9, 13, 14], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_979

theorem s_Grid3x3_rim_p_981 : FcLB (evalCNF [[8, 19], [6, 14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_980

theorem s_Grid3x3_rim_p_982 : FcLB (evalCNF [[8, 19], [13, 16], [16, 19]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_983 : FcLB (evalCNF [[9], [8, 19], [13, 16], [16, 19]]) 5 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_982

theorem s_Grid3x3_rim_p_984 : FcLB (evalCNF [[8, 19], [9, 13], [13, 16], [16, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_985 : FcLB (evalCNF [[0, 9], [8, 19], [9, 13], [13, 16], [16, 19]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_983 s_Grid3x3_rim_p_984

theorem s_Grid3x3_rim_p_986 : FcLB (evalCNF [[0, 9], [8, 19], [13, 16], [16, 19], [9, 13, 14]]) 8 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_985

theorem s_Grid3x3_rim_p_987 : FcLB (evalCNF [[0, 9], [8, 19], [13, 16], [9, 13, 14], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_986

theorem s_Grid3x3_rim_p_988 : FcLB (evalCNF [[0, 9], [8, 19], [9, 13, 14], [13, 15, 16], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_987

theorem s_Grid3x3_rim_p_989 : FcLB (evalCNF [[8], [0, 9], [16, 18], [6, 14, 18], [9, 13, 14], [13, 15, 16]]) 10 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_202

theorem s_Grid3x3_rim_p_990 : FcLB (evalCNF [[8, 19], [13, 16]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_651

theorem s_Grid3x3_rim_p_991 : FcLB (evalCNF [[18], [8, 19], [13, 16]]) 4 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_990

theorem s_Grid3x3_rim_p_992 : FcLB (evalCNF [[8, 19], [13, 16], [14, 18], [16, 18, 19]]) 7 :=
  cnf_f1_pair_cc (v1 := 13) (v2 := 14) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_rim_p_936 s_Grid3x3_rim_p_950 s_Grid3x3_rim_p_939 s_Grid3x3_rim_p_991 s_Grid3x3_rim_p_944

theorem s_Grid3x3_rim_p_993 : FcLB (evalCNF [[8, 19], [14, 18], [13, 15, 16], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_992

theorem s_Grid3x3_rim_p_994 : FcLB (evalCNF [[8, 19], [6, 14, 18], [13, 15, 16], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_993

theorem s_Grid3x3_rim_p_995 : FcLB (evalCNF [[9], [8, 19], [6, 14, 18], [13, 15, 16], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_994

theorem s_Grid3x3_rim_p_996 : FcLB (evalCNF [[0, 9], [8, 19], [13, 16], [6, 14, 18], [9, 13, 14], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_215

theorem s_Grid3x3_rim_p_997 : FcLB (evalCNF [[8, 19], [13, 14], [13, 16], [14, 18], [16, 18, 19]]) 7 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_363 s_Grid3x3_rim_p_364

theorem s_Grid3x3_rim_p_998 : FcLB (evalCNF [[8, 19], [13, 16], [16, 18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_999 : FcLB (evalCNF [[8, 19], [13, 16]]) 3 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_956

end FcKernel.Certs
