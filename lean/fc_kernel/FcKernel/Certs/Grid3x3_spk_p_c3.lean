import FcKernel.CertHelpers
import FcKernel.Certs.Grid3x3_spk_p_c0
import FcKernel.Certs.Grid3x3_spk_p_c1
import FcKernel.Certs.Grid3x3_spk_p_c2

namespace FcKernel.Certs

theorem s_Grid3x3_spk_p_750 : FcLB (evalCNF [[15], [17], [11, 12]]) 3 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_97

theorem s_Grid3x3_spk_p_751 : FcLB (evalCNF [[8, 17], [11, 12], [15, 16], [12, 15, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 8) (v2 := 16) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_spk_p_742 s_Grid3x3_spk_p_743 s_Grid3x3_spk_p_745 s_Grid3x3_spk_p_749 s_Grid3x3_spk_p_750

theorem s_Grid3x3_spk_p_752 : FcLB (evalCNF [[11, 12], [15, 16], [8, 17, 19], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 19) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_751

theorem s_Grid3x3_spk_p_753 : FcLB (evalCNF [[11, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16]]) 9 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_752

theorem s_Grid3x3_spk_p_754 : FcLB (evalCNF [[18], [11, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16]]) 10 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_753

theorem s_Grid3x3_spk_p_755 : FcLB (evalCNF [[18], [15, 16]]) 2 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_104

theorem s_Grid3x3_spk_p_756 : FcLB (evalCNF [[6, 18], [15, 16]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_755

theorem s_Grid3x3_spk_p_757 : FcLB (evalCNF [[19], [6, 18], [15, 16]]) 4 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_756

theorem s_Grid3x3_spk_p_758 : FcLB (evalCNF [[6, 18], [15, 16], [17, 19], [16, 18, 19]]) 7 :=
  cnf_f1_pair_cc (v1 := 15) (v2 := 17) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_spk_p_675 s_Grid3x3_spk_p_689 s_Grid3x3_spk_p_678 s_Grid3x3_spk_p_757 s_Grid3x3_spk_p_683

theorem s_Grid3x3_spk_p_759 : FcLB (evalCNF [[6, 18], [17, 19], [13, 15, 16], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_758

theorem s_Grid3x3_spk_p_760 : FcLB (evalCNF [[6, 18], [8, 17, 19], [13, 15, 16], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_759

theorem s_Grid3x3_spk_p_761 : FcLB (evalCNF [[12], [6, 18], [8, 17, 19], [13, 15, 16], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_760

theorem s_Grid3x3_spk_p_762 : FcLB (evalCNF [[6, 18], [11, 12], [15, 16], [8, 17, 19], [12, 15, 17], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_735

theorem s_Grid3x3_spk_p_763 : FcLB (evalCNF [[6, 18], [15, 16], [15, 17], [17, 19], [16, 18, 19]]) 7 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_177 s_Grid3x3_spk_p_178

theorem s_Grid3x3_spk_p_764 : FcLB (evalCNF [[6, 18], [15, 16], [16, 18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_765 : FcLB (evalCNF [[6, 18], [15, 16]]) 3 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_698

theorem s_Grid3x3_spk_p_766 : FcLB (evalCNF [[19], [6, 18], [15, 16]]) 4 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_765

theorem s_Grid3x3_spk_p_767 : FcLB (evalCNF [[6, 18], [15, 16], [17, 19], [16, 18, 19]]) 7 :=
  cnf_f1_pair_cc (v1 := 17) (v2 := 6) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_spk_p_764 s_Grid3x3_spk_p_181 s_Grid3x3_spk_p_766 s_Grid3x3_spk_p_189 s_Grid3x3_spk_p_192

theorem s_Grid3x3_spk_p_768 : FcLB (evalCNF [[6, 18], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]]) 9 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_763 s_Grid3x3_spk_p_767

theorem s_Grid3x3_spk_p_769 : FcLB (evalCNF [[6, 18], [17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_768

theorem s_Grid3x3_spk_p_770 : FcLB (evalCNF [[6, 18], [11, 12], [17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_769

theorem s_Grid3x3_spk_p_771 : FcLB (evalCNF [[11, 12], [17, 19], [12, 15, 17], [13, 15, 16]]) 8 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_670

theorem s_Grid3x3_spk_p_772 : FcLB (evalCNF [[11, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_771

set_option maxHeartbeats 4000000 in
theorem s_Grid3x3_spk_p_773 : FcLB (evalCNF [[6, 18], [11, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]]) 13 :=
  have hn : isNormCNF [[6, 18], [11, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr0_6 : restrictCNF [[6, 18], [11, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 6 false = [[18], [11, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16]] := rfl
  have hn0_6 : isNormCNF [[18], [11, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16]] = true := rfl
  have hr1_6 : restrictCNF [[6, 18], [11, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 6 true = [[11, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] := rfl
  have hn1_6 : isNormCNF [[11, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr0_8 : restrictCNF [[6, 18], [11, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 8 false = [[6, 18], [11, 12], [17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] := rfl
  have hn0_8 : isNormCNF [[6, 18], [11, 12], [17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr1_8 : restrictCNF [[6, 18], [11, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 8 true = [[6, 18], [11, 12], [12, 15, 17], [13, 15, 16], [16, 18, 19]] := rfl
  have hn1_8 : isNormCNF [[6, 18], [11, 12], [12, 15, 17], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr0_11 : restrictCNF [[6, 18], [11, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 11 false = [[12], [6, 18], [8, 17, 19], [13, 15, 16], [16, 18, 19]] := rfl
  have hn0_11 : isNormCNF [[12], [6, 18], [8, 17, 19], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr1_11 : restrictCNF [[6, 18], [11, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 11 true = [[6, 18], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] := rfl
  have hr0_12 : restrictCNF [[6, 18], [11, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 12 false = [[11], [6, 18], [15, 17], [8, 17, 19], [13, 15, 16], [16, 18, 19]] := rfl
  have hn0_12 : isNormCNF [[11], [6, 18], [15, 17], [8, 17, 19], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr1_12 : restrictCNF [[6, 18], [11, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 12 true = [[6, 18], [8, 17, 19], [13, 15, 16], [16, 18, 19]] := rfl
  have hn1_12 : isNormCNF [[6, 18], [8, 17, 19], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr0_13 : restrictCNF [[6, 18], [11, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 13 false = [[6, 18], [11, 12], [15, 16], [8, 17, 19], [12, 15, 17], [16, 18, 19]] := rfl
  have hn0_13 : isNormCNF [[6, 18], [11, 12], [15, 16], [8, 17, 19], [12, 15, 17], [16, 18, 19]] = true := rfl
  have hr1_13 : restrictCNF [[6, 18], [11, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 13 true = [[6, 18], [11, 12], [8, 17, 19], [12, 15, 17], [16, 18, 19]] := rfl
  have hn1_13 : isNormCNF [[6, 18], [11, 12], [8, 17, 19], [12, 15, 17], [16, 18, 19]] = true := rfl
  have hr0_15 : restrictCNF [[6, 18], [11, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 15 false = [[6, 18], [11, 12], [12, 17], [13, 16], [8, 17, 19], [16, 18, 19]] := rfl
  have hn0_15 : isNormCNF [[6, 18], [11, 12], [12, 17], [13, 16], [8, 17, 19], [16, 18, 19]] = true := rfl
  have hr1_15 : restrictCNF [[6, 18], [11, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 15 true = [[6, 18], [11, 12], [8, 17, 19], [16, 18, 19]] := rfl
  have hn1_15 : isNormCNF [[6, 18], [11, 12], [8, 17, 19], [16, 18, 19]] = true := rfl
  have hr0_16 : restrictCNF [[6, 18], [11, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 16 false = [[6, 18], [11, 12], [13, 15], [18, 19], [8, 17, 19], [12, 15, 17]] := rfl
  have hn0_16 : isNormCNF [[6, 18], [11, 12], [13, 15], [18, 19], [8, 17, 19], [12, 15, 17]] = true := rfl
  have hr1_16 : restrictCNF [[6, 18], [11, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 16 true = [[6, 18], [11, 12], [8, 17, 19], [12, 15, 17]] := rfl
  have hn1_16 : isNormCNF [[6, 18], [11, 12], [8, 17, 19], [12, 15, 17]] = true := rfl
  have hr0_17 : restrictCNF [[6, 18], [11, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 17 false = [[6, 18], [8, 19], [11, 12], [12, 15], [13, 15, 16], [16, 18, 19]] := rfl
  have hn0_17 : isNormCNF [[6, 18], [8, 19], [11, 12], [12, 15], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr1_17 : restrictCNF [[6, 18], [11, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 17 true = [[6, 18], [11, 12], [13, 15, 16], [16, 18, 19]] := rfl
  have hn1_17 : isNormCNF [[6, 18], [11, 12], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr0_18 : restrictCNF [[6, 18], [11, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 18 false = [[6], [11, 12], [16, 19], [8, 17, 19], [12, 15, 17], [13, 15, 16]] := rfl
  have hn0_18 : isNormCNF [[6], [11, 12], [16, 19], [8, 17, 19], [12, 15, 17], [13, 15, 16]] = true := rfl
  have hr1_18 : restrictCNF [[6, 18], [11, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 18 true = [[11, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16]] := rfl
  have hn1_18 : isNormCNF [[11, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16]] = true := rfl
  have hr0_19 : restrictCNF [[6, 18], [11, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 19 false = [[6, 18], [8, 17], [11, 12], [16, 18], [12, 15, 17], [13, 15, 16]] := rfl
  have hn0_19 : isNormCNF [[6, 18], [8, 17], [11, 12], [16, 18], [12, 15, 17], [13, 15, 16]] = true := rfl
  have hr1_19 : restrictCNF [[6, 18], [11, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 19 true = [[6, 18], [11, 12], [12, 15, 17], [13, 15, 16]] := rfl
  have hn1_19 : isNormCNF [[6, 18], [11, 12], [12, 15, 17], [13, 15, 16]] = true := rfl
  cnf_first_gate (vs := [6, 8, 11, 12, 13, 15, 16, 17, 18, 19]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_754) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_754) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_736) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_736)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_761) (fg_km2_d2 hn hn0_6 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_727) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_761) (fg_km2_d2 hn hn1_6 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_727)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_754) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_754) (fg_km1_d2 hn hn0_12 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_736) (fg_km1_d2 hn hn1_12 hr1_6 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_736)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_762) (fg_km2_d2 hn hn0_6 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_719) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_762) (fg_km2_d2 hn hn1_6 hr1_6 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_719)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_688) (fg_km1_d2 hn hn1_15 hr0_6 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_754) (fg_km2_d2 hn hn1_6 hr1_6 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_688) (fg_km1_d2 hn hn1_15 hr1_6 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_736)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_674) (fg_km1_d2 hn hn1_16 hr0_6 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_754) (fg_km2_d2 hn hn1_6 hr1_6 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_674) (fg_km1_d2 hn hn1_16 hr1_6 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_736)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_6 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_754) (fg_km1_d2 hn hn1_17 hr0_6 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_754) (fg_km1_d2 hn hn0_17 hr1_6 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_736) (fg_km1_d2 hn hn1_17 hr1_6 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_736)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_6 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_754) (fg_km6 hn hn0_6 hr0_6 hr1_18 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_772 rfl (le_of_ble rfl) s_Grid3x3_spk_p_741) (fg_km1_d2 hn hn0_18 hr1_6 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_736) (fg_km1_d1 hn hr1_6 rfl (le_of_ble rfl) s_Grid3x3_spk_p_736)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_661) (fg_km1_d2 hn hn1_19 hr0_6 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_754) (fg_km2_d2 hn hn1_6 hr1_6 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_661) (fg_km1_d2 hn hn1_19 hr1_6 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_736)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_761) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_727) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_761) (fg_km2_d2 hn hn1_8 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_727)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_770) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_770) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_734) (fg_km1_d2 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_734)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_762) (fg_km2_d2 hn hn0_8 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_719) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_762) (fg_km2_d2 hn hn1_8 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_719)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_688) (fg_km1_d2 hn hn1_15 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_770) (fg_km2_d2 hn hn1_8 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_688) (fg_km1_d2 hn hn1_15 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_734)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_674) (fg_km1_d2 hn hn1_16 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_770) (fg_km2_d2 hn hn1_8 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_674) (fg_km1_d2 hn hn1_16 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_734)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_8 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_770) (fg_km1_d1 hn hr0_8 rfl (le_of_ble rfl) s_Grid3x3_spk_p_770) (fg_km1_d2 hn hn0_17 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_734) (fg_km4 hn hn1_8 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_704)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_8 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_770) (fg_km1_d2 hn hn1_18 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_770) (fg_km1_d2 hn hn0_18 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_734) (fg_km1_d2 hn hn1_18 hr1_8 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_734)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_661) (fg_km1_d1 hn hr0_8 rfl (le_of_ble rfl) s_Grid3x3_spk_p_770) (fg_km2_d2 hn hn1_8 hr1_8 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_661) (fg_km4 hn hn1_8 hr1_8 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_661)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_761) (fg_km6 hn hn0_11 hr0_11 hr1_12 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_710 rfl (le_of_ble rfl) s_Grid3x3_spk_p_715) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_727) (fg_km1_d1 hn hr1_11 rfl (le_of_ble rfl) s_Grid3x3_spk_p_727)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_761) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_761) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_727) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_727)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_11 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_761) (fg_km1_d2 hn hn1_15 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_761) (fg_km1_d2 hn hn0_15 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_727) (fg_km1_d2 hn hn1_15 hr1_11 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_727)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_11 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_761) (fg_km1_d2 hn hn1_16 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_761) (fg_km1_d2 hn hn0_16 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_727) (fg_km1_d2 hn hn1_16 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_727)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_11 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_761) (fg_km1_d2 hn hn1_17 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_761) (fg_km1_d2 hn hn0_17 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_727) (fg_km1_d2 hn hn1_17 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_727)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_11 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_761) (fg_km1_d2 hn hn1_18 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_761) (fg_km1_d2 hn hn0_18 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_727) (fg_km1_d2 hn hn1_18 hr1_11 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_727)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_11 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_761) (fg_km1_d2 hn hn1_19 hr0_11 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_761) (fg_km1_d2 hn hn0_19 hr1_11 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_727) (fg_km1_d2 hn hn1_19 hr1_11 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_727)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_762) (fg_km2_d2 hn hn0_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_719) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_762) (fg_km2_d2 hn hn1_12 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_719)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_688) (fg_km1_d2 hn hn1_15 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_715) (fg_km2_d2 hn hn1_12 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_688) (fg_km4 hn hn1_12 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_688)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_674) (fg_km1_d2 hn hn1_16 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_715) (fg_km2_d2 hn hn1_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_674) (fg_km4 hn hn1_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_674)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_12 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_715) (fg_km1_d2 hn hn1_17 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_715) (fg_km2_d2 hn hn1_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_704) (fg_km4 hn hn1_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_704)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_12 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_715) (fg_km1_d2 hn hn1_18 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_715) (fg_km2_d2 hn hn1_12 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_741) (fg_km5 hn hn1_18 hr1_12 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_710 rfl (le_of_ble rfl) s_Grid3x3_spk_p_715)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_661) (fg_km1_d2 hn hn1_19 hr0_12 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_715) (fg_km2_d2 hn hn1_12 hr1_12 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_661) (fg_km4 hn hn1_12 hr1_12 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_661)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_13 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_762) (fg_km1_d1 hn hr0_13 rfl (le_of_ble rfl) s_Grid3x3_spk_p_762) (fg_km1_d2 hn hn0_15 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_719) (fg_km4 hn hn1_13 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_688)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_13 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_762) (fg_km1_d1 hn hr0_13 rfl (le_of_ble rfl) s_Grid3x3_spk_p_762) (fg_km1_d2 hn hn0_16 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_719) (fg_km4 hn hn1_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_674)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_762) (fg_km1_d2 hn hn1_17 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_762) (fg_km1_d2 hn hn0_17 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_719) (fg_km1_d2 hn hn1_17 hr1_13 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_719)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_13 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_762) (fg_km1_d2 hn hn1_18 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_762) (fg_km1_d2 hn hn0_18 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_719) (fg_km1_d2 hn hn1_18 hr1_13 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_719)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_13 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_762) (fg_km1_d2 hn hn1_19 hr0_13 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_762) (fg_km1_d2 hn hn0_19 hr1_13 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_719) (fg_km1_d2 hn hn1_19 hr1_13 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_719)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_688) (fg_km1_d2 hn hn1_16 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_688) (fg_km2_d2 hn hn1_15 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_674) (fg_km3 hn hn1_16 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_688)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_15 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_688) (fg_km1_d2 hn hn1_17 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_688) (fg_km2_d2 hn hn1_15 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_704) (fg_km3 hn hn1_17 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_688)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_15 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_688) (fg_km1_d2 hn hn1_18 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_688) (fg_km2_d2 hn hn1_15 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_741) (fg_km3 hn hn1_18 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_688)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_15 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_688) (fg_km1_d2 hn hn1_19 hr0_15 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_688) (fg_km2_d2 hn hn1_15 hr1_15 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_661) (fg_km3 hn hn1_19 hr0_15 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_688)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_674) (fg_km1_d2 hn hn1_17 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_674) (fg_km2_d2 hn hn1_16 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_704) (fg_km3 hn hn1_17 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_674)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_16 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_674) (fg_km1_d2 hn hn1_18 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_674) (fg_km2_d2 hn hn1_16 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_741) (fg_km3 hn hn1_18 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_674)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_16 hr0_16 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_661) (fg_km1_d2 hn hn1_19 hr0_16 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_674) (fg_km2_d2 hn hn1_16 hr1_16 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_661) (fg_km4 hn hn1_16 hr1_16 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_661)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_17 hr0_17 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_741) (fg_km1_d2 hn hn1_18 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_704) (fg_km2_d2 hn hn1_17 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_741) (fg_km3 hn hn1_18 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_704)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_17 hr0_17 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_661) (fg_km1_d2 hn hn1_19 hr0_17 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_704) (fg_km2_d2 hn hn1_17 hr1_17 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_661) (fg_km4 hn hn1_17 hr1_17 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_661)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_18 hr0_18 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_661) (fg_km1_d2 hn hn1_19 hr0_18 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_741) (fg_km2_d2 hn hn1_18 hr1_18 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_661) (fg_km4 hn hn1_18 hr1_18 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_661)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_Grid3x3_spk_p_774 : FcLB (evalCNF [[10], [6, 18], [11, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]]) 14 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_773

theorem s_Grid3x3_spk_p_775 : FcLB (evalCNF [[6, 18], [13, 16], [16, 18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_776 : FcLB (evalCNF [[6]]) 0 :=
  cnf_triv [[6]]

theorem s_Grid3x3_spk_p_777 : FcLB (evalCNF [[6, 18]]) 1 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_776

theorem s_Grid3x3_spk_p_778 : FcLB (evalCNF [[16], [6, 18]]) 2 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_777

theorem s_Grid3x3_spk_p_779 : FcLB (evalCNF [[6, 18], [13, 16]]) 3 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_778

theorem s_Grid3x3_spk_p_780 : FcLB (evalCNF [[19], [6, 18], [13, 16]]) 4 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_779

theorem s_Grid3x3_spk_p_781 : FcLB (evalCNF [[6, 18], [13, 16], [17, 19], [16, 18, 19]]) 7 :=
  cnf_f1_pair_cc (v1 := 6) (v2 := 17) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_spk_p_50 s_Grid3x3_spk_p_775 s_Grid3x3_spk_p_56 s_Grid3x3_spk_p_780 s_Grid3x3_spk_p_65

theorem s_Grid3x3_spk_p_782 : FcLB (evalCNF [[12], [6, 18], [13, 16], [17, 19], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_781

theorem s_Grid3x3_spk_p_783 : FcLB (evalCNF [[6, 18], [12, 17], [13, 16], [17, 19], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_781

theorem s_Grid3x3_spk_p_784 : FcLB (evalCNF [[6, 18], [11, 12], [12, 17], [13, 16], [17, 19], [16, 18, 19]]) 10 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_782 s_Grid3x3_spk_p_783

theorem s_Grid3x3_spk_p_785 : FcLB (evalCNF [[6, 18], [11, 12], [12, 17], [13, 16], [8, 17, 19], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_784

theorem s_Grid3x3_spk_p_786 : FcLB (evalCNF [[18], [8, 17], [11, 12], [15, 16], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_751

theorem s_Grid3x3_spk_p_787 : FcLB (evalCNF [[8, 17], [11, 12], [15, 16], [16, 18], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_751

theorem s_Grid3x3_spk_p_788 : FcLB (evalCNF [[6, 18], [8, 17], [11, 12], [15, 16], [16, 18], [12, 15, 17]]) 10 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_786 s_Grid3x3_spk_p_787

theorem s_Grid3x3_spk_p_789 : FcLB (evalCNF [[6, 18], [8, 17], [11, 12], [16, 18], [12, 15, 17], [13, 15, 16]]) 11 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_788

theorem s_Grid3x3_spk_p_790 : FcLB (evalCNF [[12], [8, 17]]) 2 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_654

theorem s_Grid3x3_spk_p_791 : FcLB (evalCNF [[8, 17], [11, 12]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_790

theorem s_Grid3x3_spk_p_792 : FcLB (evalCNF [[15], [8, 17], [11, 12]]) 4 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_791

theorem s_Grid3x3_spk_p_793 : FcLB (evalCNF [[8, 17], [11, 12], [13, 15], [12, 15, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 13) (v2 := 8) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_spk_p_743 s_Grid3x3_spk_p_663 s_Grid3x3_spk_p_792 s_Grid3x3_spk_p_668 s_Grid3x3_spk_p_669

theorem s_Grid3x3_spk_p_794 : FcLB (evalCNF [[8, 17], [11, 12], [12, 15, 17], [13, 15, 16]]) 8 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_793

theorem s_Grid3x3_spk_p_795 : FcLB (evalCNF [[11, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16]]) 9 :=
  cnf_pin1 (v := 19) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_794

theorem s_Grid3x3_spk_p_796 : FcLB (evalCNF [[15, 16], [15, 17], [16, 19], [8, 17, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_797 : FcLB (evalCNF [[15, 17], [16, 19], [8, 17, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_798 : FcLB (evalCNF [[15, 17], [16, 19], [8, 17, 19], [13, 15, 16]]) 7 :=
  cnf_split2 (v := 13) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_796 s_Grid3x3_spk_p_797

theorem s_Grid3x3_spk_p_799 : FcLB (evalCNF [[16, 19], [8, 17, 19], [12, 15, 17], [13, 15, 16]]) 8 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_798

theorem s_Grid3x3_spk_p_800 : FcLB (evalCNF [[11, 12], [16, 19], [8, 17, 19], [12, 15, 17], [13, 15, 16]]) 9 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_799

theorem s_Grid3x3_spk_p_801 : FcLB (evalCNF [[6], [11, 12], [16, 19], [8, 17, 19], [12, 15, 17], [13, 15, 16]]) 10 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_800

theorem s_Grid3x3_spk_p_802 : FcLB (evalCNF [[11, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_536

theorem s_Grid3x3_spk_p_803 : FcLB (evalCNF [[6, 18], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_769

theorem s_Grid3x3_spk_p_804 : FcLB (evalCNF [[15, 16], [15, 17], [16, 19], [8, 17, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_805 : FcLB (evalCNF [[15, 17], [16, 19], [8, 17, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_806 : FcLB (evalCNF [[15, 17], [16, 19], [8, 17, 19], [13, 15, 16]]) 7 :=
  cnf_split2 (v := 13) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_804 s_Grid3x3_spk_p_805

theorem s_Grid3x3_spk_p_807 : FcLB (evalCNF [[15, 17], [8, 17, 19], [13, 15, 16], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_806

theorem s_Grid3x3_spk_p_808 : FcLB (evalCNF [[6, 18], [15, 17], [8, 17, 19], [13, 15, 16], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_807

theorem s_Grid3x3_spk_p_809 : FcLB (evalCNF [[11], [6, 18], [15, 17], [8, 17, 19], [13, 15, 16], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_808

theorem s_Grid3x3_spk_p_810 : FcLB (evalCNF [[6, 18], [17, 19], [13, 15, 16], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_684

theorem s_Grid3x3_spk_p_811 : FcLB (evalCNF [[6, 18], [8, 17, 19], [13, 15, 16], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_810

theorem s_Grid3x3_spk_p_812 : FcLB (evalCNF [[12], [6, 18], [8, 17, 19], [13, 15, 16], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_811

theorem s_Grid3x3_spk_p_813 : FcLB (evalCNF [[12], [17, 19]]) 2 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_53

theorem s_Grid3x3_spk_p_814 : FcLB (evalCNF [[11, 12], [17, 19]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_813

theorem s_Grid3x3_spk_p_815 : FcLB (evalCNF [[15], [11, 12], [17, 19]]) 4 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_814

theorem s_Grid3x3_spk_p_816 : FcLB (evalCNF [[11, 12], [15, 16], [17, 19], [12, 15, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 19) (v2 := 16) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_spk_p_742 s_Grid3x3_spk_p_662 s_Grid3x3_spk_p_745 s_Grid3x3_spk_p_815 s_Grid3x3_spk_p_750

theorem s_Grid3x3_spk_p_817 : FcLB (evalCNF [[11, 12], [15, 16], [8, 17, 19], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_816

theorem s_Grid3x3_spk_p_818 : FcLB (evalCNF [[11, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16]]) 9 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_817

theorem s_Grid3x3_spk_p_819 : FcLB (evalCNF [[18], [11, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16]]) 10 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_818

theorem s_Grid3x3_spk_p_820 : FcLB (evalCNF [[6, 18], [15, 16], [8, 17, 19], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_700

theorem s_Grid3x3_spk_p_821 : FcLB (evalCNF [[6, 18], [8, 17, 19], [13, 15, 16], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_820

set_option maxHeartbeats 4000000 in
theorem s_Grid3x3_spk_p_822 : FcLB (evalCNF [[6, 18], [11, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]]) 13 :=
  have hn : isNormCNF [[6, 18], [11, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr0_6 : restrictCNF [[6, 18], [11, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 6 false = [[18], [11, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16]] := rfl
  have hn0_6 : isNormCNF [[18], [11, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16]] = true := rfl
  have hr1_6 : restrictCNF [[6, 18], [11, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 6 true = [[11, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] := rfl
  have hr0_8 : restrictCNF [[6, 18], [11, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 8 false = [[6, 18], [11, 12], [17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] := rfl
  have hn0_8 : isNormCNF [[6, 18], [11, 12], [17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr1_8 : restrictCNF [[6, 18], [11, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 8 true = [[6, 18], [11, 12], [12, 15, 17], [13, 15, 16], [16, 18, 19]] := rfl
  have hn1_8 : isNormCNF [[6, 18], [11, 12], [12, 15, 17], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr0_11 : restrictCNF [[6, 18], [11, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 11 false = [[12], [6, 18], [8, 17, 19], [13, 15, 16], [16, 18, 19]] := rfl
  have hn0_11 : isNormCNF [[12], [6, 18], [8, 17, 19], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr1_11 : restrictCNF [[6, 18], [11, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 11 true = [[6, 18], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] := rfl
  have hn1_11 : isNormCNF [[6, 18], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr0_12 : restrictCNF [[6, 18], [11, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 12 false = [[11], [6, 18], [15, 17], [8, 17, 19], [13, 15, 16], [16, 18, 19]] := rfl
  have hn0_12 : isNormCNF [[11], [6, 18], [15, 17], [8, 17, 19], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr1_12 : restrictCNF [[6, 18], [11, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 12 true = [[6, 18], [8, 17, 19], [13, 15, 16], [16, 18, 19]] := rfl
  have hn1_12 : isNormCNF [[6, 18], [8, 17, 19], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr0_13 : restrictCNF [[6, 18], [11, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 13 false = [[6, 18], [11, 12], [15, 16], [8, 17, 19], [12, 15, 17], [16, 18, 19]] := rfl
  have hn0_13 : isNormCNF [[6, 18], [11, 12], [15, 16], [8, 17, 19], [12, 15, 17], [16, 18, 19]] = true := rfl
  have hr1_13 : restrictCNF [[6, 18], [11, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 13 true = [[6, 18], [11, 12], [8, 17, 19], [12, 15, 17], [16, 18, 19]] := rfl
  have hn1_13 : isNormCNF [[6, 18], [11, 12], [8, 17, 19], [12, 15, 17], [16, 18, 19]] = true := rfl
  have hr0_15 : restrictCNF [[6, 18], [11, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 15 false = [[6, 18], [11, 12], [12, 17], [13, 16], [8, 17, 19], [16, 18, 19]] := rfl
  have hn0_15 : isNormCNF [[6, 18], [11, 12], [12, 17], [13, 16], [8, 17, 19], [16, 18, 19]] = true := rfl
  have hr1_15 : restrictCNF [[6, 18], [11, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 15 true = [[6, 18], [11, 12], [8, 17, 19], [16, 18, 19]] := rfl
  have hn1_15 : isNormCNF [[6, 18], [11, 12], [8, 17, 19], [16, 18, 19]] = true := rfl
  have hr0_16 : restrictCNF [[6, 18], [11, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 16 false = [[6, 18], [11, 12], [13, 15], [18, 19], [8, 17, 19], [12, 15, 17]] := rfl
  have hn0_16 : isNormCNF [[6, 18], [11, 12], [13, 15], [18, 19], [8, 17, 19], [12, 15, 17]] = true := rfl
  have hr1_16 : restrictCNF [[6, 18], [11, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 16 true = [[6, 18], [11, 12], [8, 17, 19], [12, 15, 17]] := rfl
  have hn1_16 : isNormCNF [[6, 18], [11, 12], [8, 17, 19], [12, 15, 17]] = true := rfl
  have hr0_17 : restrictCNF [[6, 18], [11, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 17 false = [[6, 18], [8, 19], [11, 12], [12, 15], [13, 15, 16], [16, 18, 19]] := rfl
  have hn0_17 : isNormCNF [[6, 18], [8, 19], [11, 12], [12, 15], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr1_17 : restrictCNF [[6, 18], [11, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 17 true = [[6, 18], [11, 12], [13, 15, 16], [16, 18, 19]] := rfl
  have hn1_17 : isNormCNF [[6, 18], [11, 12], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr0_18 : restrictCNF [[6, 18], [11, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 18 false = [[6], [11, 12], [16, 19], [8, 17, 19], [12, 15, 17], [13, 15, 16]] := rfl
  have hn0_18 : isNormCNF [[6], [11, 12], [16, 19], [8, 17, 19], [12, 15, 17], [13, 15, 16]] = true := rfl
  have hr1_18 : restrictCNF [[6, 18], [11, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 18 true = [[11, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16]] := rfl
  have hn1_18 : isNormCNF [[11, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16]] = true := rfl
  have hr0_19 : restrictCNF [[6, 18], [11, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 19 false = [[6, 18], [8, 17], [11, 12], [16, 18], [12, 15, 17], [13, 15, 16]] := rfl
  have hn0_19 : isNormCNF [[6, 18], [8, 17], [11, 12], [16, 18], [12, 15, 17], [13, 15, 16]] = true := rfl
  have hr1_19 : restrictCNF [[6, 18], [11, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 19 true = [[6, 18], [11, 12], [12, 15, 17], [13, 15, 16]] := rfl
  have hn1_19 : isNormCNF [[6, 18], [11, 12], [12, 15, 17], [13, 15, 16]] = true := rfl
  cnf_first_gate (vs := [6, 8, 11, 12, 13, 15, 16, 17, 18, 19]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_819) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_819) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_802) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_802)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_819) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_819) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_802) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_802)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_819) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_819) (fg_km1_d2 hn hn0_12 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_802) (fg_km1_d2 hn hn1_12 hr1_6 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_802)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_819) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_819) (fg_km1_d2 hn hn0_13 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_802) (fg_km1_d2 hn hn1_13 hr1_6 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_802)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_6 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_819) (fg_km1_d2 hn hn1_15 hr0_6 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_819) (fg_km1_d2 hn hn0_15 hr1_6 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_802) (fg_km1_d2 hn hn1_15 hr1_6 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_802)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_6 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_819) (fg_km1_d2 hn hn1_16 hr0_6 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_819) (fg_km1_d2 hn hn0_16 hr1_6 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_802) (fg_km1_d2 hn hn1_16 hr1_6 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_802)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_6 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_819) (fg_km1_d2 hn hn1_17 hr0_6 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_819) (fg_km1_d2 hn hn0_17 hr1_6 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_802) (fg_km1_d2 hn hn1_17 hr1_6 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_802)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_6 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_819) (fg_km6 hn hn0_6 hr0_6 hr1_18 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_795 rfl (le_of_ble rfl) s_Grid3x3_spk_p_801) (fg_km1_d2 hn hn0_18 hr1_6 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_802) (fg_km1_d1 hn hr1_6 rfl (le_of_ble rfl) s_Grid3x3_spk_p_802)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_6 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_819) (fg_km1_d2 hn hn1_19 hr0_6 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_819) (fg_km1_d2 hn hn0_19 hr1_6 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_802) (fg_km1_d2 hn hn1_19 hr1_6 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_802)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_770) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_770) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_734) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_734)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_770) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_770) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_734) (fg_km1_d2 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_734)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_770) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_770) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_734) (fg_km1_d2 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_734)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_8 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_770) (fg_km1_d2 hn hn1_15 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_770) (fg_km1_d2 hn hn0_15 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_734) (fg_km1_d2 hn hn1_15 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_734)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_8 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_770) (fg_km1_d2 hn hn1_16 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_770) (fg_km1_d2 hn hn0_16 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_734) (fg_km1_d2 hn hn1_16 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_734)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_8 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_770) (fg_km1_d1 hn hr0_8 rfl (le_of_ble rfl) s_Grid3x3_spk_p_770) (fg_km1_d2 hn hn0_17 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_734) (fg_km4 hn hn1_8 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_704)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_8 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_770) (fg_km1_d2 hn hn1_18 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_770) (fg_km1_d2 hn hn0_18 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_734) (fg_km1_d2 hn hn1_18 hr1_8 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_734)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_8 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_770) (fg_km1_d1 hn hr0_8 rfl (le_of_ble rfl) s_Grid3x3_spk_p_770) (fg_km1_d2 hn hn0_19 hr1_8 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_734) (fg_km4 hn hn1_8 hr1_8 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_789)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_812) (fg_km6 hn hn0_11 hr0_11 hr1_12 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_821 rfl (le_of_ble rfl) s_Grid3x3_spk_p_809) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_803) (fg_km1_d1 hn hr1_11 rfl (le_of_ble rfl) s_Grid3x3_spk_p_803)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_812) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_812) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_803) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_803)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_785) (fg_km1_d2 hn hn1_15 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_812) (fg_km2_d2 hn hn1_11 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_785) (fg_km1_d2 hn hn1_15 hr1_11 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_803)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_11 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_812) (fg_km1_d2 hn hn1_16 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_812) (fg_km1_d2 hn hn0_16 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_803) (fg_km1_d2 hn hn1_16 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_803)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_704) (fg_km1_d2 hn hn1_17 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_812) (fg_km2_d2 hn hn1_11 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_704) (fg_km1_d2 hn hn1_17 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_803)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_11 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_812) (fg_km1_d2 hn hn1_18 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_812) (fg_km1_d2 hn hn0_18 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_803) (fg_km1_d2 hn hn1_18 hr1_11 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_803)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_789) (fg_km1_d2 hn hn1_19 hr0_11 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_812) (fg_km2_d2 hn hn1_11 hr1_11 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_789) (fg_km1_d2 hn hn1_19 hr1_11 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_803)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_762) (fg_km2_d2 hn hn0_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_719) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_762) (fg_km2_d2 hn hn1_12 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_719)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_785) (fg_km1_d2 hn hn1_15 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_809) (fg_km2_d2 hn hn1_12 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_785) (fg_km4 hn hn1_12 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_785)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_12 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_809) (fg_km1_d2 hn hn1_16 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_809) (fg_km2_d2 hn hn1_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_674) (fg_km4 hn hn1_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_674)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_704) (fg_km1_d2 hn hn1_17 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_809) (fg_km2_d2 hn hn1_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_704) (fg_km4 hn hn1_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_704)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_801) (fg_km1_d2 hn hn1_18 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_809) (fg_km2_d2 hn hn1_12 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_801) (fg_km6 hn hn1_12 hr1_12 hr1_18 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_795 rfl (le_of_ble rfl) s_Grid3x3_spk_p_801)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_789) (fg_km1_d2 hn hn1_19 hr0_12 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_809) (fg_km2_d2 hn hn1_12 hr1_12 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_789) (fg_km4 hn hn1_12 hr1_12 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_789)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_785) (fg_km1_d1 hn hr0_13 rfl (le_of_ble rfl) s_Grid3x3_spk_p_762) (fg_km2_d2 hn hn1_13 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_785) (fg_km4 hn hn1_13 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_785)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_13 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_762) (fg_km1_d1 hn hr0_13 rfl (le_of_ble rfl) s_Grid3x3_spk_p_762) (fg_km1_d2 hn hn0_16 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_719) (fg_km4 hn hn1_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_674)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_704) (fg_km1_d2 hn hn1_17 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_762) (fg_km2_d2 hn hn1_13 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_704) (fg_km1_d2 hn hn1_17 hr1_13 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_719)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_13 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_762) (fg_km1_d2 hn hn1_18 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_762) (fg_km1_d2 hn hn0_18 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_719) (fg_km1_d2 hn hn1_18 hr1_13 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_719)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_789) (fg_km1_d2 hn hn1_19 hr0_13 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_762) (fg_km2_d2 hn hn1_13 hr1_13 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_789) (fg_km1_d2 hn hn1_19 hr1_13 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_719)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_785) (fg_km1_d2 hn hn1_16 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_785) (fg_km2_d2 hn hn1_15 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_674) (fg_km3 hn hn1_16 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_785)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_15 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_785) (fg_km1_d2 hn hn1_17 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_785) (fg_km2_d2 hn hn1_15 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_704) (fg_km3 hn hn1_17 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_785)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_15 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_785) (fg_km1_d2 hn hn1_18 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_785) (fg_km2_d2 hn hn1_15 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_801) (fg_km3 hn hn1_18 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_785)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_789) (fg_km1_d2 hn hn1_19 hr0_15 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_785) (fg_km2_d2 hn hn1_15 hr1_15 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_789) (fg_km4 hn hn1_15 hr1_15 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_789)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_16 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_704) (fg_km1_d2 hn hn1_17 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_674) (fg_km2_d2 hn hn1_16 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_704) (fg_km4 hn hn1_16 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_704)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_16 hr0_16 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_801) (fg_km1_d2 hn hn1_18 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_674) (fg_km2_d2 hn hn1_16 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_801) (fg_km3 hn hn1_18 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_674)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_16 hr0_16 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_789) (fg_km1_d2 hn hn1_19 hr0_16 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_674) (fg_km2_d2 hn hn1_16 hr1_16 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_789) (fg_km4 hn hn1_16 hr1_16 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_789)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_17 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_704) (fg_km1_d2 hn hn1_18 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_704) (fg_km2_d2 hn hn1_17 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_801) (fg_km3 hn hn1_18 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_704)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_17 hr0_17 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_789) (fg_km1_d2 hn hn1_19 hr0_17 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_704) (fg_km2_d2 hn hn1_17 hr1_17 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_789) (fg_km4 hn hn1_17 hr1_17 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_789)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_18 hr0_18 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_789) (fg_km1_d2 hn hn1_19 hr0_18 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_801) (fg_km2_d2 hn hn1_18 hr1_18 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_789) (fg_km4 hn hn1_18 hr1_18 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_789)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_Grid3x3_spk_p_823 : FcLB (evalCNF [[6, 18], [10, 13], [11, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]]) 14 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_822

theorem s_Grid3x3_spk_p_824 : FcLB (evalCNF [[6, 18], [9, 10], [10, 13], [11, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]]) 16 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_774 s_Grid3x3_spk_p_823

theorem s_Grid3x3_spk_p_825 : FcLB (evalCNF [[6, 18], [9, 10], [10, 13], [11, 12], [8, 17, 19], [12, 15, 17], [16, 18, 19], [4, 13, 15, 16]]) 17 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_824

theorem s_Grid3x3_spk_p_826 : FcLB (evalCNF [[6, 18], [9, 10], [10, 13], [11, 12], [8, 17, 19], [12, 15, 17], [4, 13, 15, 16], [7, 16, 18, 19]]) 18 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_825

theorem s_Grid3x3_spk_p_827 : FcLB (evalCNF [[6, 14], [13, 16], [10, 13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_828 : FcLB (evalCNF [[6, 14], [9, 10], [10, 13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_829 : FcLB (evalCNF [[14], [13, 16]]) 2 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_78

theorem s_Grid3x3_spk_p_830 : FcLB (evalCNF [[6, 14], [13, 16]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_829

theorem s_Grid3x3_spk_p_831 : FcLB (evalCNF [[10], [6, 14], [13, 16]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_830

theorem s_Grid3x3_spk_p_832 : FcLB (evalCNF [[14], [9, 10]]) 2 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_278

theorem s_Grid3x3_spk_p_833 : FcLB (evalCNF [[6, 14], [9, 10]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_832

theorem s_Grid3x3_spk_p_834 : FcLB (evalCNF [[13], [6, 14], [9, 10]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_833

theorem s_Grid3x3_spk_p_835 : FcLB (evalCNF [[6, 14]]) 1 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_57

theorem s_Grid3x3_spk_p_836 : FcLB (evalCNF [[13], [6, 14]]) 2 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_835

theorem s_Grid3x3_spk_p_837 : FcLB (evalCNF [[10], [13], [6, 14]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_836

theorem s_Grid3x3_spk_p_838 : FcLB (evalCNF [[6, 14], [9, 10], [13, 16], [10, 13, 14]]) 7 :=
  cnf_f1_pair_cc (v1 := 9) (v2 := 16) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_spk_p_827 s_Grid3x3_spk_p_828 s_Grid3x3_spk_p_831 s_Grid3x3_spk_p_834 s_Grid3x3_spk_p_837

theorem s_Grid3x3_spk_p_839 : FcLB (evalCNF [[19], [6, 14], [9, 10], [13, 16], [10, 13, 14]]) 8 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_838

theorem s_Grid3x3_spk_p_840 : FcLB (evalCNF [[6, 14], [9, 10], [13, 16], [16, 19], [10, 13, 14]]) 8 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_838

theorem s_Grid3x3_spk_p_841 : FcLB (evalCNF [[6, 14], [8, 19], [9, 10], [13, 16], [16, 19], [10, 13, 14]]) 10 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_839 s_Grid3x3_spk_p_840

theorem s_Grid3x3_spk_p_842 : FcLB (evalCNF [[6, 14], [8, 19], [9, 10], [16, 19], [10, 13, 14], [13, 15, 16]]) 11 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_841

theorem s_Grid3x3_spk_p_843 : FcLB (evalCNF [[9, 10], [14, 18], [10, 13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_844 : FcLB (evalCNF [[9, 10], [13, 15], [10, 13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_845 : FcLB (evalCNF [[9, 10], [14, 18]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_351

theorem s_Grid3x3_spk_p_846 : FcLB (evalCNF [[13], [9, 10], [14, 18]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_845

theorem s_Grid3x3_spk_p_847 : FcLB (evalCNF [[10], [13, 15]]) 2 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_143

theorem s_Grid3x3_spk_p_848 : FcLB (evalCNF [[9, 10], [13, 15]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_847

theorem s_Grid3x3_spk_p_849 : FcLB (evalCNF [[14], [9, 10], [13, 15]]) 4 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_848

theorem s_Grid3x3_spk_p_850 : FcLB (evalCNF [[13], [14], [9, 10]]) 3 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_345

theorem s_Grid3x3_spk_p_851 : FcLB (evalCNF [[9, 10], [13, 15], [14, 18], [10, 13, 14]]) 7 :=
  cnf_f1_pair_cc (v1 := 15) (v2 := 18) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_spk_p_843 s_Grid3x3_spk_p_844 s_Grid3x3_spk_p_846 s_Grid3x3_spk_p_849 s_Grid3x3_spk_p_850

theorem s_Grid3x3_spk_p_852 : FcLB (evalCNF [[19], [9, 10], [13, 15], [14, 18], [10, 13, 14]]) 8 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_851

theorem s_Grid3x3_spk_p_853 : FcLB (evalCNF [[9, 10], [13, 15], [14, 18], [18, 19], [10, 13, 14]]) 8 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_851

theorem s_Grid3x3_spk_p_854 : FcLB (evalCNF [[8, 19], [9, 10], [13, 15], [14, 18], [18, 19], [10, 13, 14]]) 10 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_852 s_Grid3x3_spk_p_853

theorem s_Grid3x3_spk_p_855 : FcLB (evalCNF [[8, 19], [9, 10], [13, 15], [18, 19], [6, 14, 18], [10, 13, 14]]) 11 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_854

theorem s_Grid3x3_spk_p_856 : FcLB (evalCNF [[8, 19], [14, 18], [16, 18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_857 : FcLB (evalCNF [[8, 19], [15, 16], [16, 18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_858 : FcLB (evalCNF [[8, 19], [14, 18]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_82

theorem s_Grid3x3_spk_p_859 : FcLB (evalCNF [[16], [8, 19], [14, 18]]) 4 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_858

theorem s_Grid3x3_spk_p_860 : FcLB (evalCNF [[8, 19], [15, 16]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_225

theorem s_Grid3x3_spk_p_861 : FcLB (evalCNF [[18], [8, 19], [15, 16]]) 4 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_860

theorem s_Grid3x3_spk_p_862 : FcLB (evalCNF [[8, 19]]) 1 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_52

theorem s_Grid3x3_spk_p_863 : FcLB (evalCNF [[18], [8, 19]]) 2 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_862

theorem s_Grid3x3_spk_p_864 : FcLB (evalCNF [[16], [18], [8, 19]]) 3 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_863

theorem s_Grid3x3_spk_p_865 : FcLB (evalCNF [[8, 19], [14, 18], [15, 16], [16, 18, 19]]) 7 :=
  cnf_f1_pair_cc (v1 := 15) (v2 := 14) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_spk_p_856 s_Grid3x3_spk_p_857 s_Grid3x3_spk_p_859 s_Grid3x3_spk_p_861 s_Grid3x3_spk_p_864

theorem s_Grid3x3_spk_p_866 : FcLB (evalCNF [[10], [8, 19], [14, 18], [15, 16], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_865

theorem s_Grid3x3_spk_p_867 : FcLB (evalCNF [[8, 19], [10, 14], [14, 18], [15, 16], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_865

theorem s_Grid3x3_spk_p_868 : FcLB (evalCNF [[8, 19], [9, 10], [10, 14], [14, 18], [15, 16], [16, 18, 19]]) 10 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_866 s_Grid3x3_spk_p_867

theorem s_Grid3x3_spk_p_869 : FcLB (evalCNF [[8, 19], [9, 10], [10, 14], [15, 16], [6, 14, 18], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_868

theorem s_Grid3x3_spk_p_870 : FcLB (evalCNF [[8, 19], [13, 16], [16, 18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_871 : FcLB (evalCNF [[6, 18], [8, 19], [16, 18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_872 : FcLB (evalCNF [[8, 19], [13, 16]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_64

theorem s_Grid3x3_spk_p_873 : FcLB (evalCNF [[18], [8, 19], [13, 16]]) 4 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_872

theorem s_Grid3x3_spk_p_874 : FcLB (evalCNF [[19], [6, 18]]) 2 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_777

theorem s_Grid3x3_spk_p_875 : FcLB (evalCNF [[6, 18], [8, 19]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_874

theorem s_Grid3x3_spk_p_876 : FcLB (evalCNF [[16], [6, 18], [8, 19]]) 4 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_875

theorem s_Grid3x3_spk_p_877 : FcLB (evalCNF [[16], [8, 19]]) 2 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_862

theorem s_Grid3x3_spk_p_878 : FcLB (evalCNF [[16], [18], [8, 19]]) 3 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_877

theorem s_Grid3x3_spk_p_879 : FcLB (evalCNF [[6, 18], [8, 19], [13, 16], [16, 18, 19]]) 7 :=
  cnf_f1_pair_cc (v1 := 6) (v2 := 13) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_spk_p_870 s_Grid3x3_spk_p_871 s_Grid3x3_spk_p_873 s_Grid3x3_spk_p_876 s_Grid3x3_spk_p_878

theorem s_Grid3x3_spk_p_880 : FcLB (evalCNF [[10], [6, 18], [8, 19], [13, 16], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_879

theorem s_Grid3x3_spk_p_881 : FcLB (evalCNF [[6, 18], [8, 19], [10, 13], [13, 16], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_879

theorem s_Grid3x3_spk_p_882 : FcLB (evalCNF [[6, 18], [8, 19], [9, 10], [10, 13], [13, 16], [16, 18, 19]]) 10 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_880 s_Grid3x3_spk_p_881

theorem s_Grid3x3_spk_p_883 : FcLB (evalCNF [[6, 18], [8, 19], [9, 10], [10, 13], [13, 15, 16], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_882

theorem s_Grid3x3_spk_p_884 : FcLB (evalCNF [[19], [15, 16]]) 2 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_190

theorem s_Grid3x3_spk_p_885 : FcLB (evalCNF [[8, 19], [15, 16]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_884

theorem s_Grid3x3_spk_p_886 : FcLB (evalCNF [[18], [8, 19], [15, 16]]) 4 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_885

theorem s_Grid3x3_spk_p_887 : FcLB (evalCNF [[6, 18], [8, 19], [15, 16], [16, 18, 19]]) 7 :=
  cnf_f1_pair_cc (v1 := 6) (v2 := 15) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_spk_p_857 s_Grid3x3_spk_p_871 s_Grid3x3_spk_p_886 s_Grid3x3_spk_p_876 s_Grid3x3_spk_p_878

theorem s_Grid3x3_spk_p_888 : FcLB (evalCNF [[8, 19], [15, 16], [6, 14, 18], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_887

theorem s_Grid3x3_spk_p_889 : FcLB (evalCNF [[8, 19], [6, 14, 18], [13, 15, 16], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_888

theorem s_Grid3x3_spk_p_890 : FcLB (evalCNF [[13, 14], [16, 18], [13, 15, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_891 : FcLB (evalCNF [[13, 14], [16, 18], [6, 14, 18], [13, 15, 16]]) 7 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_544 s_Grid3x3_spk_p_890

theorem s_Grid3x3_spk_p_892 : FcLB (evalCNF [[13, 14], [6, 14, 18], [13, 15, 16], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 19) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_891

theorem s_Grid3x3_spk_p_893 : FcLB (evalCNF [[8, 19], [13, 14], [6, 14, 18], [13, 15, 16], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_892

theorem s_Grid3x3_spk_p_894 : FcLB (evalCNF [[9], [8, 19], [13, 14], [6, 14, 18], [13, 15, 16], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_893

theorem s_Grid3x3_spk_p_895 : FcLB (evalCNF [[8, 19], [9, 10], [10, 14], [14, 18], [18, 19]]) 7 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_584 s_Grid3x3_spk_p_585

theorem s_Grid3x3_spk_p_896 : FcLB (evalCNF [[8, 19], [9, 10], [10, 14], [14, 18], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_895

theorem s_Grid3x3_spk_p_897 : FcLB (evalCNF [[8, 19], [9, 10], [14, 18], [10, 13, 14], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_896

theorem s_Grid3x3_spk_p_898 : FcLB (evalCNF [[8, 19], [9, 10], [6, 14, 18], [10, 13, 14], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_897

theorem s_Grid3x3_spk_p_899 : FcLB (evalCNF [[8, 19], [13, 14], [13, 16], [14, 18], [16, 18, 19]]) 7 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_70 s_Grid3x3_spk_p_71

theorem s_Grid3x3_spk_p_900 : FcLB (evalCNF [[8, 19], [14, 18], [16, 18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_901 : FcLB (evalCNF [[8, 19], [14, 18]]) 3 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_863

theorem s_Grid3x3_spk_p_902 : FcLB (evalCNF [[16], [8, 19], [14, 18]]) 4 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_901

theorem s_Grid3x3_spk_p_903 : FcLB (evalCNF [[8, 19], [13, 16], [14, 18], [16, 18, 19]]) 7 :=
  cnf_f1_pair_cc (v1 := 13) (v2 := 8) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_spk_p_900 s_Grid3x3_spk_p_74 s_Grid3x3_spk_p_902 s_Grid3x3_spk_p_81 s_Grid3x3_spk_p_83

theorem s_Grid3x3_spk_p_904 : FcLB (evalCNF [[8, 19], [13, 16], [14, 18], [10, 13, 14], [16, 18, 19]]) 9 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_899 s_Grid3x3_spk_p_903

theorem s_Grid3x3_spk_p_905 : FcLB (evalCNF [[8, 19], [13, 16], [6, 14, 18], [10, 13, 14], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_904

theorem s_Grid3x3_spk_p_906 : FcLB (evalCNF [[8, 19], [6, 14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_905

theorem s_Grid3x3_spk_p_907 : FcLB (evalCNF [[8, 19], [13, 16], [16, 19]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_908 : FcLB (evalCNF [[10], [8, 19], [13, 16], [16, 19]]) 5 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_907

theorem s_Grid3x3_spk_p_909 : FcLB (evalCNF [[8, 19], [10, 13], [13, 16], [16, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_910 : FcLB (evalCNF [[8, 19], [9, 10], [10, 13], [13, 16], [16, 19]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_908 s_Grid3x3_spk_p_909

theorem s_Grid3x3_spk_p_911 : FcLB (evalCNF [[8, 19], [9, 10], [13, 16], [16, 19], [10, 13, 14]]) 8 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_910

theorem s_Grid3x3_spk_p_912 : FcLB (evalCNF [[8, 19], [9, 10], [13, 16], [10, 13, 14], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_911

theorem s_Grid3x3_spk_p_913 : FcLB (evalCNF [[8, 19], [9, 10], [10, 13, 14], [13, 15, 16], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_912

theorem s_Grid3x3_spk_p_914 : FcLB (evalCNF [[9, 10], [13, 16], [6, 14, 18], [10, 13, 14], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_354

theorem s_Grid3x3_spk_p_915 : FcLB (evalCNF [[9, 10], [6, 14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_914

theorem s_Grid3x3_spk_p_916 : FcLB (evalCNF [[13, 14], [16, 18], [13, 15, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_917 : FcLB (evalCNF [[13, 14], [16, 18], [6, 14, 18], [13, 15, 16]]) 7 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_600 s_Grid3x3_spk_p_916

theorem s_Grid3x3_spk_p_918 : FcLB (evalCNF [[16, 18], [6, 14, 18], [10, 13, 14], [13, 15, 16]]) 8 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_917

theorem s_Grid3x3_spk_p_919 : FcLB (evalCNF [[9, 10], [16, 18], [6, 14, 18], [10, 13, 14], [13, 15, 16]]) 9 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_918

theorem s_Grid3x3_spk_p_920 : FcLB (evalCNF [[8], [9, 10], [16, 18], [6, 14, 18], [10, 13, 14], [13, 15, 16]]) 10 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_919

theorem s_Grid3x3_spk_p_921 : FcLB (evalCNF [[9, 10], [13, 16], [10, 13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_922 : FcLB (evalCNF [[6, 14], [9, 10], [10, 13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_923 : FcLB (evalCNF [[9, 10], [13, 16]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_208

theorem s_Grid3x3_spk_p_924 : FcLB (evalCNF [[14], [9, 10], [13, 16]]) 4 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_923

theorem s_Grid3x3_spk_p_925 : FcLB (evalCNF [[6, 14]]) 1 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_776

theorem s_Grid3x3_spk_p_926 : FcLB (evalCNF [[10], [6, 14]]) 2 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_925

theorem s_Grid3x3_spk_p_927 : FcLB (evalCNF [[6, 14], [9, 10]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_926

theorem s_Grid3x3_spk_p_928 : FcLB (evalCNF [[13], [6, 14], [9, 10]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_927

theorem s_Grid3x3_spk_p_929 : FcLB (evalCNF [[13], [14], [9, 10]]) 3 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_28

theorem s_Grid3x3_spk_p_930 : FcLB (evalCNF [[6, 14], [9, 10], [13, 16], [10, 13, 14]]) 7 :=
  cnf_f1_pair_cc (v1 := 6) (v2 := 16) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_spk_p_921 s_Grid3x3_spk_p_922 s_Grid3x3_spk_p_924 s_Grid3x3_spk_p_928 s_Grid3x3_spk_p_929

theorem s_Grid3x3_spk_p_931 : FcLB (evalCNF [[9, 10], [13, 16], [6, 14, 18], [10, 13, 14]]) 8 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_930

theorem s_Grid3x3_spk_p_932 : FcLB (evalCNF [[9, 10], [6, 14, 18], [10, 13, 14], [13, 15, 16]]) 9 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_931

theorem s_Grid3x3_spk_p_933 : FcLB (evalCNF [[19], [9, 10], [6, 14, 18], [10, 13, 14], [13, 15, 16]]) 10 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_932

theorem s_Grid3x3_spk_p_934 : FcLB (evalCNF [[19], [13, 16]]) 2 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_78

theorem s_Grid3x3_spk_p_935 : FcLB (evalCNF [[8, 19], [13, 16]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_934

theorem s_Grid3x3_spk_p_936 : FcLB (evalCNF [[18], [8, 19], [13, 16]]) 4 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_935

theorem s_Grid3x3_spk_p_937 : FcLB (evalCNF [[8, 19], [13, 16], [14, 18], [16, 18, 19]]) 7 :=
  cnf_f1_pair_cc (v1 := 13) (v2 := 14) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_spk_p_856 s_Grid3x3_spk_p_870 s_Grid3x3_spk_p_859 s_Grid3x3_spk_p_936 s_Grid3x3_spk_p_864

theorem s_Grid3x3_spk_p_938 : FcLB (evalCNF [[8, 19], [14, 18], [13, 15, 16], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_937

theorem s_Grid3x3_spk_p_939 : FcLB (evalCNF [[8, 19], [6, 14, 18], [13, 15, 16], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_938

theorem s_Grid3x3_spk_p_940 : FcLB (evalCNF [[10], [8, 19], [6, 14, 18], [13, 15, 16], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_939

theorem s_Grid3x3_spk_p_941 : FcLB (evalCNF [[8, 19], [9, 10], [13, 16], [6, 14, 18], [10, 13, 14], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_914

theorem s_Grid3x3_spk_p_942 : FcLB (evalCNF [[8, 19], [13, 14], [13, 16], [14, 18], [16, 18, 19]]) 7 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_47 s_Grid3x3_spk_p_48

theorem s_Grid3x3_spk_p_943 : FcLB (evalCNF [[8, 19], [13, 16], [16, 18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_944 : FcLB (evalCNF [[8, 19], [13, 16]]) 3 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_877

theorem s_Grid3x3_spk_p_945 : FcLB (evalCNF [[18], [8, 19], [13, 16]]) 4 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_944

theorem s_Grid3x3_spk_p_946 : FcLB (evalCNF [[8, 19], [13, 16], [14, 18], [16, 18, 19]]) 7 :=
  cnf_f1_pair_cc (v1 := 14) (v2 := 8) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_spk_p_943 s_Grid3x3_spk_p_51 s_Grid3x3_spk_p_945 s_Grid3x3_spk_p_61 s_Grid3x3_spk_p_65

theorem s_Grid3x3_spk_p_947 : FcLB (evalCNF [[8, 19], [13, 16], [14, 18], [10, 13, 14], [16, 18, 19]]) 9 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_942 s_Grid3x3_spk_p_946

theorem s_Grid3x3_spk_p_948 : FcLB (evalCNF [[8, 19], [14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_947

theorem s_Grid3x3_spk_p_949 : FcLB (evalCNF [[8, 19], [9, 10], [14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_948

theorem s_Grid3x3_spk_p_950 : FcLB (evalCNF [[9, 10], [14, 18], [10, 13, 14], [13, 15, 16]]) 8 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_851

theorem s_Grid3x3_spk_p_951 : FcLB (evalCNF [[9, 10], [6, 14, 18], [10, 13, 14], [13, 15, 16]]) 9 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_950

set_option maxHeartbeats 4000000 in
theorem s_Grid3x3_spk_p_952 : FcLB (evalCNF [[8, 19], [9, 10], [6, 14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]]) 13 :=
  have hn : isNormCNF [[8, 19], [9, 10], [6, 14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr0_6 : restrictCNF [[8, 19], [9, 10], [6, 14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]] 6 false = [[8, 19], [9, 10], [14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]] := rfl
  have hn0_6 : isNormCNF [[8, 19], [9, 10], [14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr1_6 : restrictCNF [[8, 19], [9, 10], [6, 14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]] 6 true = [[8, 19], [9, 10], [10, 13, 14], [13, 15, 16], [16, 18, 19]] := rfl
  have hn1_6 : isNormCNF [[8, 19], [9, 10], [10, 13, 14], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr0_8 : restrictCNF [[8, 19], [9, 10], [6, 14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]] 8 false = [[19], [9, 10], [6, 14, 18], [10, 13, 14], [13, 15, 16]] := rfl
  have hn0_8 : isNormCNF [[19], [9, 10], [6, 14, 18], [10, 13, 14], [13, 15, 16]] = true := rfl
  have hr1_8 : restrictCNF [[8, 19], [9, 10], [6, 14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]] 8 true = [[9, 10], [6, 14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]] := rfl
  have hn1_8 : isNormCNF [[9, 10], [6, 14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr0_9 : restrictCNF [[8, 19], [9, 10], [6, 14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]] 9 false = [[10], [8, 19], [6, 14, 18], [13, 15, 16], [16, 18, 19]] := rfl
  have hn0_9 : isNormCNF [[10], [8, 19], [6, 14, 18], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr1_9 : restrictCNF [[8, 19], [9, 10], [6, 14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]] 9 true = [[8, 19], [6, 14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]] := rfl
  have hr0_10 : restrictCNF [[8, 19], [9, 10], [6, 14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]] 10 false = [[9], [8, 19], [13, 14], [6, 14, 18], [13, 15, 16], [16, 18, 19]] := rfl
  have hn0_10 : isNormCNF [[9], [8, 19], [13, 14], [6, 14, 18], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr1_10 : restrictCNF [[8, 19], [9, 10], [6, 14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]] 10 true = [[8, 19], [6, 14, 18], [13, 15, 16], [16, 18, 19]] := rfl
  have hn1_10 : isNormCNF [[8, 19], [6, 14, 18], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr0_13 : restrictCNF [[8, 19], [9, 10], [6, 14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]] 13 false = [[8, 19], [9, 10], [10, 14], [15, 16], [6, 14, 18], [16, 18, 19]] := rfl
  have hn0_13 : isNormCNF [[8, 19], [9, 10], [10, 14], [15, 16], [6, 14, 18], [16, 18, 19]] = true := rfl
  have hr1_13 : restrictCNF [[8, 19], [9, 10], [6, 14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]] 13 true = [[8, 19], [9, 10], [6, 14, 18], [16, 18, 19]] := rfl
  have hn1_13 : isNormCNF [[8, 19], [9, 10], [6, 14, 18], [16, 18, 19]] = true := rfl
  have hr0_14 : restrictCNF [[8, 19], [9, 10], [6, 14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]] 14 false = [[6, 18], [8, 19], [9, 10], [10, 13], [13, 15, 16], [16, 18, 19]] := rfl
  have hn0_14 : isNormCNF [[6, 18], [8, 19], [9, 10], [10, 13], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr1_14 : restrictCNF [[8, 19], [9, 10], [6, 14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]] 14 true = [[8, 19], [9, 10], [13, 15, 16], [16, 18, 19]] := rfl
  have hn1_14 : isNormCNF [[8, 19], [9, 10], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr0_15 : restrictCNF [[8, 19], [9, 10], [6, 14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]] 15 false = [[8, 19], [9, 10], [13, 16], [6, 14, 18], [10, 13, 14], [16, 18, 19]] := rfl
  have hn0_15 : isNormCNF [[8, 19], [9, 10], [13, 16], [6, 14, 18], [10, 13, 14], [16, 18, 19]] = true := rfl
  have hr1_15 : restrictCNF [[8, 19], [9, 10], [6, 14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]] 15 true = [[8, 19], [9, 10], [6, 14, 18], [10, 13, 14], [16, 18, 19]] := rfl
  have hn1_15 : isNormCNF [[8, 19], [9, 10], [6, 14, 18], [10, 13, 14], [16, 18, 19]] = true := rfl
  have hr0_16 : restrictCNF [[8, 19], [9, 10], [6, 14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]] 16 false = [[8, 19], [9, 10], [13, 15], [18, 19], [6, 14, 18], [10, 13, 14]] := rfl
  have hn0_16 : isNormCNF [[8, 19], [9, 10], [13, 15], [18, 19], [6, 14, 18], [10, 13, 14]] = true := rfl
  have hr1_16 : restrictCNF [[8, 19], [9, 10], [6, 14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]] 16 true = [[8, 19], [9, 10], [6, 14, 18], [10, 13, 14]] := rfl
  have hn1_16 : isNormCNF [[8, 19], [9, 10], [6, 14, 18], [10, 13, 14]] = true := rfl
  have hr0_18 : restrictCNF [[8, 19], [9, 10], [6, 14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]] 18 false = [[6, 14], [8, 19], [9, 10], [16, 19], [10, 13, 14], [13, 15, 16]] := rfl
  have hn0_18 : isNormCNF [[6, 14], [8, 19], [9, 10], [16, 19], [10, 13, 14], [13, 15, 16]] = true := rfl
  have hr1_18 : restrictCNF [[8, 19], [9, 10], [6, 14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]] 18 true = [[8, 19], [9, 10], [10, 13, 14], [13, 15, 16]] := rfl
  have hn1_18 : isNormCNF [[8, 19], [9, 10], [10, 13, 14], [13, 15, 16]] = true := rfl
  have hr0_19 : restrictCNF [[8, 19], [9, 10], [6, 14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]] 19 false = [[8], [9, 10], [16, 18], [6, 14, 18], [10, 13, 14], [13, 15, 16]] := rfl
  have hn0_19 : isNormCNF [[8], [9, 10], [16, 18], [6, 14, 18], [10, 13, 14], [13, 15, 16]] = true := rfl
  have hr1_19 : restrictCNF [[8, 19], [9, 10], [6, 14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]] 19 true = [[9, 10], [6, 14, 18], [10, 13, 14], [13, 15, 16]] := rfl
  have hn1_19 : isNormCNF [[9, 10], [6, 14, 18], [10, 13, 14], [13, 15, 16]] = true := rfl
  cnf_first_gate (vs := [6, 8, 9, 10, 13, 14, 15, 16, 18, 19]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_933) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_915) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_933) (fg_km2_d2 hn hn1_6 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_915)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_940) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_906) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_940) (fg_km2_d2 hn hn1_6 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_906)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_949) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_949) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_913) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_913)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_869) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_949) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_869) (fg_km1_d2 hn hn1_13 hr1_6 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_913)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_949) (fg_km1_d1 hn hr0_6 rfl (le_of_ble rfl) s_Grid3x3_spk_p_949) (fg_km1_d2 hn hn0_14 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_913) (fg_km4 hn hn1_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_883)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_941) (fg_km2_d2 hn hn0_6 hr0_6 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_898) (fg_km2_d2 hn hn1_6 hr1_6 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_941) (fg_km2_d2 hn hn1_6 hr1_6 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_898)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_855) (fg_km1_d2 hn hn1_16 hr0_6 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_949) (fg_km2_d2 hn hn1_6 hr1_6 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_855) (fg_km1_d2 hn hn1_16 hr1_6 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_913)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_842) (fg_km1_d1 hn hr0_6 rfl (le_of_ble rfl) s_Grid3x3_spk_p_949) (fg_km2_d2 hn hn1_6 hr1_6 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_842) (fg_km4 hn hn1_6 hr1_6 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_842)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_6 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_949) (fg_km1_d2 hn hn1_19 hr0_6 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_949) (fg_km1_d2 hn hn0_19 hr1_6 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_913) (fg_km1_d2 hn hn1_19 hr1_6 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_913)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_940) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_906) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_940) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_906)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_933) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_933) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_915) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_915)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_869) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_933) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_869) (fg_km1_d2 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_915)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_933) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_933) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_915) (fg_km1_d2 hn hn1_14 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_915)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_941) (fg_km2_d2 hn hn0_8 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_898) (fg_km2_d2 hn hn1_8 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_941) (fg_km2_d2 hn hn1_8 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_898)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_855) (fg_km1_d2 hn hn1_16 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_933) (fg_km2_d2 hn hn1_8 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_855) (fg_km1_d2 hn hn1_16 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_915)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_842) (fg_km1_d2 hn hn1_18 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_933) (fg_km2_d2 hn hn1_8 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_842) (fg_km1_d2 hn hn1_18 hr1_8 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_915)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_8 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_933) (fg_km6 hn hn0_8 hr0_8 hr1_19 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_951 rfl (le_of_ble rfl) s_Grid3x3_spk_p_920) (fg_km1_d2 hn hn0_19 hr1_8 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_915) (fg_km1_d1 hn hr1_8 rfl (le_of_ble rfl) s_Grid3x3_spk_p_915)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_940) (fg_km6 hn hn0_9 hr0_9 hr1_10 hr0_10 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_889 rfl (le_of_ble rfl) s_Grid3x3_spk_p_894) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_906) (fg_km1_d1 hn hr1_9 rfl (le_of_ble rfl) s_Grid3x3_spk_p_906)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_940) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_940) (fg_km1_d2 hn hn0_13 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_906) (fg_km1_d2 hn hn1_13 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_906)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_940) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_940) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_906) (fg_km1_d2 hn hn1_14 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_906)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_9 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_940) (fg_km1_d2 hn hn1_15 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_940) (fg_km1_d2 hn hn0_15 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_906) (fg_km1_d2 hn hn1_15 hr1_9 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_906)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_940) (fg_km1_d2 hn hn1_16 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_940) (fg_km1_d2 hn hn0_16 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_906) (fg_km1_d2 hn hn1_16 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_906)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_9 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_940) (fg_km1_d2 hn hn1_18 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_940) (fg_km1_d2 hn hn0_18 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_906) (fg_km1_d2 hn hn1_18 hr1_9 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_906)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_9 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_940) (fg_km1_d2 hn hn1_19 hr0_9 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_940) (fg_km1_d2 hn hn0_19 hr1_9 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_906) (fg_km1_d2 hn hn1_19 hr1_9 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_906)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_869) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_894) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_869) (fg_km4 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_869)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_894) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_894) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_883) (fg_km4 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_883)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_941) (fg_km2_d2 hn hn0_10 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_898) (fg_km2_d2 hn hn1_10 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_941) (fg_km2_d2 hn hn1_10 hr1_10 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_898)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_855) (fg_km1_d2 hn hn1_16 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_894) (fg_km2_d2 hn hn1_10 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_855) (fg_km4 hn hn1_10 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_855)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_842) (fg_km1_d2 hn hn1_18 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_894) (fg_km2_d2 hn hn1_10 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_842) (fg_km4 hn hn1_10 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_842)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_10 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_894) (fg_km1_d2 hn hn1_19 hr0_10 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_894) (fg_km2_d2 hn hn1_10 hr1_10 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_920) (fg_km5 hn hn1_19 hr1_10 hr0_10 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_889 rfl (le_of_ble rfl) s_Grid3x3_spk_p_894)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_869) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_869) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_883) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_869)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_941) (fg_km2_d2 hn hn0_13 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_898) (fg_km2_d1 hn hr0_15 rfl (le_of_ble rfl) s_Grid3x3_spk_p_941) (fg_km3 hn hn1_15 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_869)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_13 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_869) (fg_km1_d2 hn hn1_16 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_869) (fg_km2_d2 hn hn1_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_855) (fg_km3 hn hn1_16 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_869)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_13 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_869) (fg_km1_d2 hn hn1_18 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_869) (fg_km2_d2 hn hn1_13 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_842) (fg_km3 hn hn1_18 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_869)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_13 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_869) (fg_km1_d2 hn hn1_19 hr0_13 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_869) (fg_km2_d2 hn hn1_13 hr1_13 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_920) (fg_km3 hn hn1_19 hr0_13 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_869)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_941) (fg_km2_d2 hn hn0_14 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_898) (fg_km2_d2 hn hn1_14 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_941) (fg_km2_d2 hn hn1_14 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_898)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_855) (fg_km1_d2 hn hn1_16 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_883) (fg_km2_d2 hn hn1_14 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_855) (fg_km4 hn hn1_14 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_855)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_842) (fg_km1_d2 hn hn1_18 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_883) (fg_km2_d2 hn hn1_14 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_842) (fg_km4 hn hn1_14 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_842)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_920) (fg_km1_d2 hn hn1_19 hr0_14 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_883) (fg_km2_d2 hn hn1_14 hr1_14 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_920) (fg_km3 hn hn1_19 hr0_14 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_883)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_941) (fg_km1_d1 hn hr0_15 rfl (le_of_ble rfl) s_Grid3x3_spk_p_941) (fg_km1_d2 hn hn0_16 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_898) (fg_km4 hn hn1_15 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_855)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_15 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_941) (fg_km1_d2 hn hn1_18 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_941) (fg_km1_d2 hn hn0_18 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_898) (fg_km1_d2 hn hn1_18 hr1_15 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_898)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_15 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_941) (fg_km1_d2 hn hn1_19 hr0_15 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_941) (fg_km1_d2 hn hn0_19 hr1_15 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_898) (fg_km1_d2 hn hn1_19 hr1_15 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_898)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_16 hr0_16 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_842) (fg_km1_d2 hn hn1_18 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_855) (fg_km2_d2 hn hn1_16 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_842) (fg_km4 hn hn1_16 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_842)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_16 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_855) (fg_km1_d2 hn hn1_19 hr0_16 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_855) (fg_km2_d2 hn hn1_16 hr1_16 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_920) (fg_km3 hn hn1_19 hr0_16 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_855)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_18 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_842) (fg_km1_d2 hn hn1_19 hr0_18 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_842) (fg_km2_d2 hn hn1_18 hr1_18 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_920) (fg_km3 hn hn1_19 hr0_18 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_842)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_Grid3x3_spk_p_953 : FcLB (evalCNF [[12], [8, 19], [9, 10], [6, 14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]]) 14 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_952

theorem s_Grid3x3_spk_p_954 : FcLB (evalCNF [[8, 19], [15, 16], [16, 18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_955 : FcLB (evalCNF [[16], [8, 19]]) 2 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_694

theorem s_Grid3x3_spk_p_956 : FcLB (evalCNF [[8, 19], [15, 16]]) 3 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_955

theorem s_Grid3x3_spk_p_957 : FcLB (evalCNF [[18], [8, 19], [15, 16]]) 4 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_956

theorem s_Grid3x3_spk_p_958 : FcLB (evalCNF [[8, 19], [14, 18], [15, 16], [16, 18, 19]]) 7 :=
  cnf_f1_pair_cc (v1 := 8) (v2 := 14) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_spk_p_180 s_Grid3x3_spk_p_954 s_Grid3x3_spk_p_184 s_Grid3x3_spk_p_957 s_Grid3x3_spk_p_192

theorem s_Grid3x3_spk_p_959 : FcLB (evalCNF [[10], [8, 19], [14, 18], [15, 16], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_958

theorem s_Grid3x3_spk_p_960 : FcLB (evalCNF [[8, 19], [10, 14], [14, 18], [15, 16], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_958

theorem s_Grid3x3_spk_p_961 : FcLB (evalCNF [[8, 19], [9, 10], [10, 14], [14, 18], [15, 16], [16, 18, 19]]) 10 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_959 s_Grid3x3_spk_p_960

theorem s_Grid3x3_spk_p_962 : FcLB (evalCNF [[8, 19], [9, 10], [10, 14], [15, 16], [6, 14, 18], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_961

theorem s_Grid3x3_spk_p_963 : FcLB (evalCNF [[19], [6, 14], [9, 10], [13, 16], [10, 13, 14]]) 8 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_930

theorem s_Grid3x3_spk_p_964 : FcLB (evalCNF [[6, 14], [9, 10], [13, 16], [16, 19], [10, 13, 14]]) 8 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_930

theorem s_Grid3x3_spk_p_965 : FcLB (evalCNF [[6, 14], [8, 19], [9, 10], [13, 16], [16, 19], [10, 13, 14]]) 10 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_963 s_Grid3x3_spk_p_964

theorem s_Grid3x3_spk_p_966 : FcLB (evalCNF [[6, 14], [8, 19], [9, 10], [16, 19], [10, 13, 14], [13, 15, 16]]) 11 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_965

theorem s_Grid3x3_spk_p_967 : FcLB (evalCNF [[10], [6, 14]]) 2 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_835

theorem s_Grid3x3_spk_p_968 : FcLB (evalCNF [[6, 14], [9, 10]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_967

theorem s_Grid3x3_spk_p_969 : FcLB (evalCNF [[13], [6, 14], [9, 10]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_968

theorem s_Grid3x3_spk_p_970 : FcLB (evalCNF [[6, 14], [9, 10], [13, 15], [10, 13, 14]]) 7 :=
  cnf_f1_pair_cc (v1 := 15) (v2 := 6) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_spk_p_922 s_Grid3x3_spk_p_844 s_Grid3x3_spk_p_969 s_Grid3x3_spk_p_849 s_Grid3x3_spk_p_850

theorem s_Grid3x3_spk_p_971 : FcLB (evalCNF [[6, 14], [9, 10], [10, 13, 14], [13, 15, 16]]) 8 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_970

theorem s_Grid3x3_spk_p_972 : FcLB (evalCNF [[9, 10], [6, 14, 18], [10, 13, 14], [13, 15, 16]]) 9 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_971

theorem s_Grid3x3_spk_p_973 : FcLB (evalCNF [[13, 14], [13, 16], [16, 18], [6, 14, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_974 : FcLB (evalCNF [[13, 14], [16, 18], [6, 14, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_975 : FcLB (evalCNF [[13, 14], [16, 18], [6, 14, 18], [13, 15, 16]]) 7 :=
  cnf_split2 (v := 15) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_973 s_Grid3x3_spk_p_974

theorem s_Grid3x3_spk_p_976 : FcLB (evalCNF [[16, 18], [6, 14, 18], [10, 13, 14], [13, 15, 16]]) 8 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_975

theorem s_Grid3x3_spk_p_977 : FcLB (evalCNF [[9, 10], [16, 18], [6, 14, 18], [10, 13, 14], [13, 15, 16]]) 9 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_976

theorem s_Grid3x3_spk_p_978 : FcLB (evalCNF [[8], [9, 10], [16, 18], [6, 14, 18], [10, 13, 14], [13, 15, 16]]) 10 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_977

theorem s_Grid3x3_spk_p_979 : FcLB (evalCNF [[9, 10], [6, 14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_581

theorem s_Grid3x3_spk_p_980 : FcLB (evalCNF [[8, 19], [6, 14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_948

theorem s_Grid3x3_spk_p_981 : FcLB (evalCNF [[13, 14], [13, 16], [16, 18], [6, 14, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_982 : FcLB (evalCNF [[13, 14], [16, 18], [6, 14, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_983 : FcLB (evalCNF [[13, 14], [16, 18], [6, 14, 18], [13, 15, 16]]) 7 :=
  cnf_split2 (v := 15) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_981 s_Grid3x3_spk_p_982

theorem s_Grid3x3_spk_p_984 : FcLB (evalCNF [[13, 14], [6, 14, 18], [13, 15, 16], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 19) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_983

theorem s_Grid3x3_spk_p_985 : FcLB (evalCNF [[8, 19], [13, 14], [6, 14, 18], [13, 15, 16], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_984

theorem s_Grid3x3_spk_p_986 : FcLB (evalCNF [[9], [8, 19], [13, 14], [6, 14, 18], [13, 15, 16], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_985

theorem s_Grid3x3_spk_p_987 : FcLB (evalCNF [[8, 19], [14, 18], [13, 15, 16], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_865

theorem s_Grid3x3_spk_p_988 : FcLB (evalCNF [[8, 19], [6, 14, 18], [13, 15, 16], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_987

theorem s_Grid3x3_spk_p_989 : FcLB (evalCNF [[10], [8, 19], [6, 14, 18], [13, 15, 16], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_988

theorem s_Grid3x3_spk_p_990 : FcLB (evalCNF [[10], [14, 18]]) 2 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_32

theorem s_Grid3x3_spk_p_991 : FcLB (evalCNF [[9, 10], [14, 18]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_990

theorem s_Grid3x3_spk_p_992 : FcLB (evalCNF [[13], [9, 10], [14, 18]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_991

theorem s_Grid3x3_spk_p_993 : FcLB (evalCNF [[9, 10], [13, 16], [14, 18], [10, 13, 14]]) 7 :=
  cnf_f1_pair_cc (v1 := 18) (v2 := 16) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_spk_p_921 s_Grid3x3_spk_p_843 s_Grid3x3_spk_p_924 s_Grid3x3_spk_p_992 s_Grid3x3_spk_p_929

theorem s_Grid3x3_spk_p_994 : FcLB (evalCNF [[9, 10], [13, 16], [6, 14, 18], [10, 13, 14]]) 8 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_993

theorem s_Grid3x3_spk_p_995 : FcLB (evalCNF [[9, 10], [6, 14, 18], [10, 13, 14], [13, 15, 16]]) 9 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_994

theorem s_Grid3x3_spk_p_996 : FcLB (evalCNF [[19], [9, 10], [6, 14, 18], [10, 13, 14], [13, 15, 16]]) 10 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_995

theorem s_Grid3x3_spk_p_997 : FcLB (evalCNF [[8, 19], [13, 16], [6, 14, 18], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_879

theorem s_Grid3x3_spk_p_998 : FcLB (evalCNF [[8, 19], [6, 14, 18], [13, 15, 16], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_997

set_option maxHeartbeats 4000000 in
theorem s_Grid3x3_spk_p_999 : FcLB (evalCNF [[8, 19], [9, 10], [6, 14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]]) 13 :=
  have hn : isNormCNF [[8, 19], [9, 10], [6, 14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr0_6 : restrictCNF [[8, 19], [9, 10], [6, 14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]] 6 false = [[8, 19], [9, 10], [14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]] := rfl
  have hn0_6 : isNormCNF [[8, 19], [9, 10], [14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr1_6 : restrictCNF [[8, 19], [9, 10], [6, 14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]] 6 true = [[8, 19], [9, 10], [10, 13, 14], [13, 15, 16], [16, 18, 19]] := rfl
  have hn1_6 : isNormCNF [[8, 19], [9, 10], [10, 13, 14], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr0_8 : restrictCNF [[8, 19], [9, 10], [6, 14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]] 8 false = [[19], [9, 10], [6, 14, 18], [10, 13, 14], [13, 15, 16]] := rfl
  have hn0_8 : isNormCNF [[19], [9, 10], [6, 14, 18], [10, 13, 14], [13, 15, 16]] = true := rfl
  have hr1_8 : restrictCNF [[8, 19], [9, 10], [6, 14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]] 8 true = [[9, 10], [6, 14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]] := rfl
  have hr0_9 : restrictCNF [[8, 19], [9, 10], [6, 14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]] 9 false = [[10], [8, 19], [6, 14, 18], [13, 15, 16], [16, 18, 19]] := rfl
  have hn0_9 : isNormCNF [[10], [8, 19], [6, 14, 18], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr1_9 : restrictCNF [[8, 19], [9, 10], [6, 14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]] 9 true = [[8, 19], [6, 14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]] := rfl
  have hn1_9 : isNormCNF [[8, 19], [6, 14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr0_10 : restrictCNF [[8, 19], [9, 10], [6, 14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]] 10 false = [[9], [8, 19], [13, 14], [6, 14, 18], [13, 15, 16], [16, 18, 19]] := rfl
  have hn0_10 : isNormCNF [[9], [8, 19], [13, 14], [6, 14, 18], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr1_10 : restrictCNF [[8, 19], [9, 10], [6, 14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]] 10 true = [[8, 19], [6, 14, 18], [13, 15, 16], [16, 18, 19]] := rfl
  have hn1_10 : isNormCNF [[8, 19], [6, 14, 18], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr0_13 : restrictCNF [[8, 19], [9, 10], [6, 14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]] 13 false = [[8, 19], [9, 10], [10, 14], [15, 16], [6, 14, 18], [16, 18, 19]] := rfl
  have hn0_13 : isNormCNF [[8, 19], [9, 10], [10, 14], [15, 16], [6, 14, 18], [16, 18, 19]] = true := rfl
  have hr1_13 : restrictCNF [[8, 19], [9, 10], [6, 14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]] 13 true = [[8, 19], [9, 10], [6, 14, 18], [16, 18, 19]] := rfl
  have hn1_13 : isNormCNF [[8, 19], [9, 10], [6, 14, 18], [16, 18, 19]] = true := rfl
  have hr0_14 : restrictCNF [[8, 19], [9, 10], [6, 14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]] 14 false = [[6, 18], [8, 19], [9, 10], [10, 13], [13, 15, 16], [16, 18, 19]] := rfl
  have hn0_14 : isNormCNF [[6, 18], [8, 19], [9, 10], [10, 13], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr1_14 : restrictCNF [[8, 19], [9, 10], [6, 14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]] 14 true = [[8, 19], [9, 10], [13, 15, 16], [16, 18, 19]] := rfl
  have hn1_14 : isNormCNF [[8, 19], [9, 10], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr0_15 : restrictCNF [[8, 19], [9, 10], [6, 14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]] 15 false = [[8, 19], [9, 10], [13, 16], [6, 14, 18], [10, 13, 14], [16, 18, 19]] := rfl
  have hn0_15 : isNormCNF [[8, 19], [9, 10], [13, 16], [6, 14, 18], [10, 13, 14], [16, 18, 19]] = true := rfl
  have hr1_15 : restrictCNF [[8, 19], [9, 10], [6, 14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]] 15 true = [[8, 19], [9, 10], [6, 14, 18], [10, 13, 14], [16, 18, 19]] := rfl
  have hn1_15 : isNormCNF [[8, 19], [9, 10], [6, 14, 18], [10, 13, 14], [16, 18, 19]] = true := rfl
  have hr0_16 : restrictCNF [[8, 19], [9, 10], [6, 14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]] 16 false = [[8, 19], [9, 10], [13, 15], [18, 19], [6, 14, 18], [10, 13, 14]] := rfl
  have hn0_16 : isNormCNF [[8, 19], [9, 10], [13, 15], [18, 19], [6, 14, 18], [10, 13, 14]] = true := rfl
  have hr1_16 : restrictCNF [[8, 19], [9, 10], [6, 14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]] 16 true = [[8, 19], [9, 10], [6, 14, 18], [10, 13, 14]] := rfl
  have hn1_16 : isNormCNF [[8, 19], [9, 10], [6, 14, 18], [10, 13, 14]] = true := rfl
  have hr0_18 : restrictCNF [[8, 19], [9, 10], [6, 14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]] 18 false = [[6, 14], [8, 19], [9, 10], [16, 19], [10, 13, 14], [13, 15, 16]] := rfl
  have hn0_18 : isNormCNF [[6, 14], [8, 19], [9, 10], [16, 19], [10, 13, 14], [13, 15, 16]] = true := rfl
  have hr1_18 : restrictCNF [[8, 19], [9, 10], [6, 14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]] 18 true = [[8, 19], [9, 10], [10, 13, 14], [13, 15, 16]] := rfl
  have hn1_18 : isNormCNF [[8, 19], [9, 10], [10, 13, 14], [13, 15, 16]] = true := rfl
  have hr0_19 : restrictCNF [[8, 19], [9, 10], [6, 14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]] 19 false = [[8], [9, 10], [16, 18], [6, 14, 18], [10, 13, 14], [13, 15, 16]] := rfl
  have hn0_19 : isNormCNF [[8], [9, 10], [16, 18], [6, 14, 18], [10, 13, 14], [13, 15, 16]] = true := rfl
  have hr1_19 : restrictCNF [[8, 19], [9, 10], [6, 14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]] 19 true = [[9, 10], [6, 14, 18], [10, 13, 14], [13, 15, 16]] := rfl
  have hn1_19 : isNormCNF [[9, 10], [6, 14, 18], [10, 13, 14], [13, 15, 16]] = true := rfl
  cnf_first_gate (vs := [6, 8, 9, 10, 13, 14, 15, 16, 18, 19]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_996) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_979) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_996) (fg_km2_d2 hn hn1_6 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_979)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_949) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_949) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_913) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_913)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_949) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_949) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_913) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_913)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_949) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_949) (fg_km1_d2 hn hn0_13 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_913) (fg_km1_d2 hn hn1_13 hr1_6 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_913)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_949) (fg_km1_d1 hn hr0_6 rfl (le_of_ble rfl) s_Grid3x3_spk_p_949) (fg_km1_d2 hn hn0_14 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_913) (fg_km4 hn hn1_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_883)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_6 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_949) (fg_km1_d2 hn hn1_15 hr0_6 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_949) (fg_km1_d2 hn hn0_15 hr1_6 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_913) (fg_km1_d2 hn hn1_15 hr1_6 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_913)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_6 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_949) (fg_km1_d2 hn hn1_16 hr0_6 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_949) (fg_km1_d2 hn hn0_16 hr1_6 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_913) (fg_km1_d2 hn hn1_16 hr1_6 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_913)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_6 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_949) (fg_km1_d1 hn hr0_6 rfl (le_of_ble rfl) s_Grid3x3_spk_p_949) (fg_km1_d2 hn hn0_18 hr1_6 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_913) (fg_km4 hn hn1_6 hr1_6 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_966)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_6 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_949) (fg_km1_d2 hn hn1_19 hr0_6 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_949) (fg_km1_d2 hn hn0_19 hr1_6 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_913) (fg_km1_d2 hn hn1_19 hr1_6 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_913)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_996) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_996) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_979) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_979)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_996) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_996) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_979) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_979)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_996) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_996) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_979) (fg_km1_d2 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_979)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_996) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_996) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_979) (fg_km1_d2 hn hn1_14 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_979)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_8 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_996) (fg_km1_d2 hn hn1_15 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_996) (fg_km1_d2 hn hn0_15 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_979) (fg_km1_d2 hn hn1_15 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_979)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_8 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_996) (fg_km1_d2 hn hn1_16 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_996) (fg_km1_d2 hn hn0_16 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_979) (fg_km1_d2 hn hn1_16 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_979)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_8 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_996) (fg_km1_d2 hn hn1_18 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_996) (fg_km1_d2 hn hn0_18 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_979) (fg_km1_d2 hn hn1_18 hr1_8 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_979)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_8 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_996) (fg_km6 hn hn0_8 hr0_8 hr1_19 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_972 rfl (le_of_ble rfl) s_Grid3x3_spk_p_978) (fg_km1_d2 hn hn0_19 hr1_8 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_979) (fg_km1_d1 hn hr1_8 rfl (le_of_ble rfl) s_Grid3x3_spk_p_979)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_989) (fg_km6 hn hn0_9 hr0_9 hr1_10 hr0_10 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_998 rfl (le_of_ble rfl) s_Grid3x3_spk_p_986) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_980) (fg_km1_d1 hn hr1_9 rfl (le_of_ble rfl) s_Grid3x3_spk_p_980)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_962) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_989) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_962) (fg_km1_d2 hn hn1_13 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_980)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_883) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_989) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_883) (fg_km1_d2 hn hn1_14 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_980)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_9 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_989) (fg_km1_d2 hn hn1_15 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_989) (fg_km1_d2 hn hn0_15 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_980) (fg_km1_d2 hn hn1_15 hr1_9 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_980)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_989) (fg_km1_d2 hn hn1_16 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_989) (fg_km1_d2 hn hn0_16 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_980) (fg_km1_d2 hn hn1_16 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_980)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_966) (fg_km1_d2 hn hn1_18 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_989) (fg_km2_d2 hn hn1_9 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_966) (fg_km1_d2 hn hn1_18 hr1_9 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_980)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_9 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_989) (fg_km1_d2 hn hn1_19 hr0_9 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_989) (fg_km1_d2 hn hn0_19 hr1_9 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_980) (fg_km1_d2 hn hn1_19 hr1_9 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_980)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_962) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_986) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_962) (fg_km4 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_962)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_883) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_986) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_883) (fg_km4 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_883)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_941) (fg_km2_d2 hn hn0_10 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_898) (fg_km2_d2 hn hn1_10 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_941) (fg_km2_d2 hn hn1_10 hr1_10 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_898)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_986) (fg_km1_d2 hn hn1_16 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_986) (fg_km2_d2 hn hn1_10 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_855) (fg_km4 hn hn1_10 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_855)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_966) (fg_km1_d2 hn hn1_18 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_986) (fg_km2_d2 hn hn1_10 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_966) (fg_km4 hn hn1_10 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_966)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_978) (fg_km1_d2 hn hn1_19 hr0_10 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_986) (fg_km2_d2 hn hn1_10 hr1_10 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_978) (fg_km6 hn hn1_10 hr1_10 hr1_19 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_972 rfl (le_of_ble rfl) s_Grid3x3_spk_p_978)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_962) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_962) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_883) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_962)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_13 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_962) (fg_km1_d2 hn hn1_15 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_962) (fg_km2_d1 hn hr0_15 rfl (le_of_ble rfl) s_Grid3x3_spk_p_941) (fg_km3 hn hn1_15 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_962)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_13 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_962) (fg_km1_d2 hn hn1_16 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_962) (fg_km2_d2 hn hn1_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_855) (fg_km3 hn hn1_16 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_962)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_966) (fg_km1_d2 hn hn1_18 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_962) (fg_km2_d2 hn hn1_13 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_966) (fg_km4 hn hn1_13 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_966)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_13 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_962) (fg_km1_d2 hn hn1_19 hr0_13 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_962) (fg_km2_d2 hn hn1_13 hr1_13 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_978) (fg_km3 hn hn1_19 hr0_13 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_962)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_14 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_883) (fg_km1_d2 hn hn1_15 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_883) (fg_km2_d2 hn hn1_14 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_941) (fg_km2_d2 hn hn1_14 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_898)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_883) (fg_km1_d2 hn hn1_16 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_883) (fg_km2_d2 hn hn1_14 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_855) (fg_km3 hn hn1_16 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_883)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_966) (fg_km1_d2 hn hn1_18 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_883) (fg_km2_d2 hn hn1_14 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_966) (fg_km4 hn hn1_14 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_966)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_14 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_883) (fg_km1_d2 hn hn1_19 hr0_14 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_883) (fg_km2_d2 hn hn1_14 hr1_14 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_978) (fg_km3 hn hn1_19 hr0_14 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_883)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_941) (fg_km1_d1 hn hr0_15 rfl (le_of_ble rfl) s_Grid3x3_spk_p_941) (fg_km1_d2 hn hn0_16 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_898) (fg_km4 hn hn1_15 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_855)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_966) (fg_km1_d2 hn hn1_18 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_941) (fg_km2_d2 hn hn1_15 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_966) (fg_km1_d2 hn hn1_18 hr1_15 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_898)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_15 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_941) (fg_km1_d2 hn hn1_19 hr0_15 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_941) (fg_km1_d2 hn hn0_19 hr1_15 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_898) (fg_km1_d2 hn hn1_19 hr1_15 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_898)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_16 hr0_16 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_966) (fg_km1_d2 hn hn1_18 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_855) (fg_km2_d2 hn hn1_16 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_966) (fg_km4 hn hn1_16 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_966)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_16 hr0_16 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_978) (fg_km1_d2 hn hn1_19 hr0_16 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_855) (fg_km2_d2 hn hn1_16 hr1_16 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_978) (fg_km3 hn hn1_19 hr0_16 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_855)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_18 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_966) (fg_km1_d2 hn hn1_19 hr0_18 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_966) (fg_km2_d2 hn hn1_18 hr1_18 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_978) (fg_km3 hn hn1_19 hr0_18 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_966)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

end FcKernel.Certs
