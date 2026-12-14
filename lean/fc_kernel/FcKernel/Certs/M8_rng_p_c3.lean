import FcKernel.CertHelpers
import FcKernel.Certs.M8_rng_p_c0
import FcKernel.Certs.M8_rng_p_c1
import FcKernel.Certs.M8_rng_p_c2

namespace FcKernel.Certs

theorem s_M8_rng_p_750 : FcLB (evalCNF [[13, 14], [13, 16], [0, 8, 15], [8, 9, 16], [14, 15, 18]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_528

theorem s_M8_rng_p_751 : FcLB (evalCNF [[2, 9], [13, 14], [13, 16], [0, 8, 15], [8, 9, 16], [14, 15, 18]]) 11 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_750

theorem s_M8_rng_p_752 : FcLB (evalCNF [[2, 9], [11, 18], [15, 18], [0, 8, 15], [8, 9, 16]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_674

theorem s_M8_rng_p_753 : FcLB (evalCNF [[13], [2, 9], [11, 18], [15, 18], [0, 8, 15], [8, 9, 16]]) 10 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_752

theorem s_M8_rng_p_754 : FcLB (evalCNF [[8, 16]]) 1 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_121

theorem s_M8_rng_p_755 : FcLB (evalCNF [[13], [8, 16]]) 2 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_754

theorem s_M8_rng_p_756 : FcLB (evalCNF [[13], [15], [8, 16]]) 3 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_755

theorem s_M8_rng_p_757 : FcLB (evalCNF [[8], [14], [13, 16]]) 3 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_664

theorem s_M8_rng_p_758 : FcLB (evalCNF [[8, 15], [8, 16], [13, 14], [13, 16], [14, 15]]) 7 :=
  have hn : isNormCNF [[8, 15], [8, 16], [13, 14], [13, 16], [14, 15]] = true := rfl
  have hr0_8 : restrictCNF [[8, 15], [8, 16], [13, 14], [13, 16], [14, 15]] 8 false = [[15], [16], [13, 14]] := rfl
  have hn0_8 : isNormCNF [[15], [16], [13, 14]] = true := rfl
  have hr1_8 : restrictCNF [[8, 15], [8, 16], [13, 14], [13, 16], [14, 15]] 8 true = [[13, 14], [13, 16], [14, 15]] := rfl
  have hn1_8 : isNormCNF [[13, 14], [13, 16], [14, 15]] = true := rfl
  have hr0_13 : restrictCNF [[8, 15], [8, 16], [13, 14], [13, 16], [14, 15]] 13 false = [[14], [16], [8, 15]] := rfl
  have hn0_13 : isNormCNF [[14], [16], [8, 15]] = true := rfl
  have hr1_13 : restrictCNF [[8, 15], [8, 16], [13, 14], [13, 16], [14, 15]] 13 true = [[8, 15], [8, 16], [14, 15]] := rfl
  have hn1_13 : isNormCNF [[8, 15], [8, 16], [14, 15]] = true := rfl
  have hr0_14 : restrictCNF [[8, 15], [8, 16], [13, 14], [13, 16], [14, 15]] 14 false = [[13], [15], [8, 16]] := rfl
  have hn0_14 : isNormCNF [[13], [15], [8, 16]] = true := rfl
  have hr1_14 : restrictCNF [[8, 15], [8, 16], [13, 14], [13, 16], [14, 15]] 14 true = [[8, 15], [8, 16], [13, 16]] := rfl
  have hn1_14 : isNormCNF [[8, 15], [8, 16], [13, 16]] = true := rfl
  have hr0_15 : restrictCNF [[8, 15], [8, 16], [13, 14], [13, 16], [14, 15]] 15 false = [[8], [14], [13, 16]] := rfl
  have hn0_15 : isNormCNF [[8], [14], [13, 16]] = true := rfl
  have hr1_15 : restrictCNF [[8, 15], [8, 16], [13, 14], [13, 16], [14, 15]] 15 true = [[8, 16], [13, 14], [13, 16]] := rfl
  have hr0_16 : restrictCNF [[8, 15], [8, 16], [13, 14], [13, 16], [14, 15]] 16 false = [[8], [13], [14, 15]] := rfl
  have hn0_16 : isNormCNF [[8], [13], [14, 15]] = true := rfl
  have hr1_16 : restrictCNF [[8, 15], [8, 16], [13, 14], [13, 16], [14, 15]] 16 true = [[8, 15], [13, 14], [14, 15]] := rfl
  have hn1_16 : isNormCNF [[8, 15], [13, 14], [14, 15]] = true := rfl
  cnf_first_gate (vs := [8, 13, 14, 15, 16]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_738 rfl (le_of_ble rfl) s_M8_rng_p_733) (fg_km2_d2 hn hn0_8 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_733) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_707) (fg_km2_d2 hn hn1_8 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_733)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_756 rfl (le_of_ble rfl) s_M8_rng_p_734) (fg_km2_d2 hn hn0_8 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_734) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_707) (fg_km2_d2 hn hn1_8 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_734)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_757 rfl (le_of_ble rfl) s_M8_rng_p_708) (fg_km2_d2 hn hn0_8 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_708) (fg_km1_d2 hn hn0_15 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_707) (fg_km2_d2 hn hn1_8 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_708)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_737 rfl (le_of_ble rfl) s_M8_rng_p_469) (fg_km2_d2 hn hn0_8 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_469) (fg_km1_d2 hn hn0_16 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_707) (fg_km2_d2 hn hn1_8 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_469)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_756 rfl (le_of_ble rfl) s_M8_rng_p_734) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_734) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_733) (fg_km2_d2 hn hn1_13 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_734)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_757 rfl (le_of_ble rfl) s_M8_rng_p_708) (fg_km2_d2 hn hn0_13 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_708) (fg_km1_d2 hn hn0_15 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_733) (fg_km2_d2 hn hn1_13 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_708)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_737 rfl (le_of_ble rfl) s_M8_rng_p_469) (fg_km2_d2 hn hn0_13 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_469) (fg_km1_d2 hn hn0_16 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_733) (fg_km2_d2 hn hn1_13 hr1_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_469)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_14 hr0_14 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_757 rfl (le_of_ble rfl) s_M8_rng_p_708) (fg_km2_d2 hn hn0_14 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_708) (fg_km1_d2 hn hn0_15 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_734) (fg_km2_d2 hn hn1_14 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_708)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_14 hr0_14 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_737 rfl (le_of_ble rfl) s_M8_rng_p_469) (fg_km2_d2 hn hn0_14 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_469) (fg_km1_d2 hn hn0_16 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_734) (fg_km2_d2 hn hn1_14 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_469)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_15 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_757 rfl (le_of_ble rfl) s_M8_rng_p_708) (fg_km2_d2 hn hn0_15 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_469) (fg_km1_d2 hn hn0_16 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_708) (fg_km1_d2 hn hn1_16 hr1_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_708)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_M8_rng_p_759 : FcLB (evalCNF [[8, 15], [13, 14], [13, 16], [14, 15], [8, 9, 16]]) 8 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_758

theorem s_M8_rng_p_760 : FcLB (evalCNF [[13, 14], [13, 16], [14, 15], [0, 8, 15], [8, 9, 16]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_759

theorem s_M8_rng_p_761 : FcLB (evalCNF [[2, 9], [13, 14], [13, 16], [14, 15], [0, 8, 15], [8, 9, 16]]) 10 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_760

theorem s_M8_rng_p_762 : FcLB (evalCNF [[11], [2, 9], [13, 14], [13, 16], [14, 15], [0, 8, 15], [8, 9, 16]]) 11 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_761

theorem s_M8_rng_p_763 : FcLB (evalCNF [[2, 9], [8, 9], [8, 15]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_764 : FcLB (evalCNF [[18], [2, 9], [8, 9], [8, 15]]) 5 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_763

theorem s_M8_rng_p_765 : FcLB (evalCNF [[2, 9], [8, 9], [8, 15], [15, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_766 : FcLB (evalCNF [[2, 9], [8, 9], [8, 15], [11, 18], [15, 18]]) 7 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_764 s_M8_rng_p_765

theorem s_M8_rng_p_767 : FcLB (evalCNF [[2, 9], [8, 9], [8, 15], [11, 18], [14, 15, 18]]) 8 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_766

theorem s_M8_rng_p_768 : FcLB (evalCNF [[2, 9], [8, 9], [11, 18], [0, 8, 15], [14, 15, 18]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_767

theorem s_M8_rng_p_769 : FcLB (evalCNF [[13], [2, 9], [8, 9], [11, 18], [0, 8, 15], [14, 15, 18]]) 10 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_768

theorem s_M8_rng_p_770 : FcLB (evalCNF [[2, 9], [13, 16], [8, 9, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_771 : FcLB (evalCNF [[0, 8], [2, 9], [8, 9, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_772 : FcLB (evalCNF [[9], [13, 16]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_663

theorem s_M8_rng_p_773 : FcLB (evalCNF [[2, 9], [13, 16]]) 3 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_772

theorem s_M8_rng_p_774 : FcLB (evalCNF [[8], [2, 9], [13, 16]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_773

theorem s_M8_rng_p_775 : FcLB (evalCNF [[0, 8]]) 1 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_694

theorem s_M8_rng_p_776 : FcLB (evalCNF [[9], [0, 8]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_775

theorem s_M8_rng_p_777 : FcLB (evalCNF [[0, 8], [2, 9]]) 3 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_776

theorem s_M8_rng_p_778 : FcLB (evalCNF [[16], [0, 8], [2, 9]]) 4 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_777

theorem s_M8_rng_p_779 : FcLB (evalCNF [[2, 9]]) 1 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_79

theorem s_M8_rng_p_780 : FcLB (evalCNF [[16], [2, 9]]) 2 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_779

theorem s_M8_rng_p_781 : FcLB (evalCNF [[8], [16], [2, 9]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_780

theorem s_M8_rng_p_782 : FcLB (evalCNF [[0, 8], [2, 9], [13, 16], [8, 9, 16]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 13) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_770 s_M8_rng_p_771 s_M8_rng_p_774 s_M8_rng_p_778 s_M8_rng_p_781

theorem s_M8_rng_p_783 : FcLB (evalCNF [[0, 8], [2, 9], [13, 14], [13, 16], [8, 9, 16]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_782

theorem s_M8_rng_p_784 : FcLB (evalCNF [[2, 9], [13, 14], [13, 16], [0, 8, 15], [8, 9, 16]]) 9 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_783

theorem s_M8_rng_p_785 : FcLB (evalCNF [[18], [2, 9], [13, 14], [13, 16], [0, 8, 15], [8, 9, 16]]) 10 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_784

theorem s_M8_rng_p_786 : FcLB (evalCNF [[11, 18], [13, 14], [13, 16], [0, 8, 15], [14, 15, 18]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_704

theorem s_M8_rng_p_787 : FcLB (evalCNF [[9], [11, 18], [13, 14], [13, 16], [0, 8, 15], [14, 15, 18]]) 10 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_786

theorem s_M8_rng_p_788 : FcLB (evalCNF [[2, 9], [8, 15], [13, 14], [13, 16], [8, 9, 16], [14, 15, 18]]) 10 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_528

theorem s_M8_rng_p_789 : FcLB (evalCNF [[2, 9], [8, 15], [11, 18], [13, 14], [13, 16], [8, 9, 16], [14, 15, 18]]) 11 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_788

set_option maxHeartbeats 4000000 in
theorem s_M8_rng_p_790 : FcLB (evalCNF [[2, 9], [11, 18], [13, 14], [13, 16], [0, 8, 15], [8, 9, 16], [14, 15, 18]]) 13 :=
  have hn : isNormCNF [[2, 9], [11, 18], [13, 14], [13, 16], [0, 8, 15], [8, 9, 16], [14, 15, 18]] = true := rfl
  have hr0_0 : restrictCNF [[2, 9], [11, 18], [13, 14], [13, 16], [0, 8, 15], [8, 9, 16], [14, 15, 18]] 0 false = [[2, 9], [8, 15], [11, 18], [13, 14], [13, 16], [8, 9, 16], [14, 15, 18]] := rfl
  have hn0_0 : isNormCNF [[2, 9], [8, 15], [11, 18], [13, 14], [13, 16], [8, 9, 16], [14, 15, 18]] = true := rfl
  have hr1_0 : restrictCNF [[2, 9], [11, 18], [13, 14], [13, 16], [0, 8, 15], [8, 9, 16], [14, 15, 18]] 0 true = [[2, 9], [11, 18], [13, 14], [13, 16], [8, 9, 16], [14, 15, 18]] := rfl
  have hn1_0 : isNormCNF [[2, 9], [11, 18], [13, 14], [13, 16], [8, 9, 16], [14, 15, 18]] = true := rfl
  have hr0_2 : restrictCNF [[2, 9], [11, 18], [13, 14], [13, 16], [0, 8, 15], [8, 9, 16], [14, 15, 18]] 2 false = [[9], [11, 18], [13, 14], [13, 16], [0, 8, 15], [14, 15, 18]] := rfl
  have hn0_2 : isNormCNF [[9], [11, 18], [13, 14], [13, 16], [0, 8, 15], [14, 15, 18]] = true := rfl
  have hr1_2 : restrictCNF [[2, 9], [11, 18], [13, 14], [13, 16], [0, 8, 15], [8, 9, 16], [14, 15, 18]] 2 true = [[11, 18], [13, 14], [13, 16], [0, 8, 15], [8, 9, 16], [14, 15, 18]] := rfl
  have hn1_2 : isNormCNF [[11, 18], [13, 14], [13, 16], [0, 8, 15], [8, 9, 16], [14, 15, 18]] = true := rfl
  have hr0_8 : restrictCNF [[2, 9], [11, 18], [13, 14], [13, 16], [0, 8, 15], [8, 9, 16], [14, 15, 18]] 8 false = [[0, 15], [2, 9], [9, 16], [11, 18], [13, 14], [13, 16], [14, 15, 18]] := rfl
  have hn0_8 : isNormCNF [[0, 15], [2, 9], [9, 16], [11, 18], [13, 14], [13, 16], [14, 15, 18]] = true := rfl
  have hr1_8 : restrictCNF [[2, 9], [11, 18], [13, 14], [13, 16], [0, 8, 15], [8, 9, 16], [14, 15, 18]] 8 true = [[2, 9], [11, 18], [13, 14], [13, 16], [14, 15, 18]] := rfl
  have hn1_8 : isNormCNF [[2, 9], [11, 18], [13, 14], [13, 16], [14, 15, 18]] = true := rfl
  have hr0_9 : restrictCNF [[2, 9], [11, 18], [13, 14], [13, 16], [0, 8, 15], [8, 9, 16], [14, 15, 18]] 9 false = [[2], [8, 16], [11, 18], [13, 14], [13, 16], [0, 8, 15], [14, 15, 18]] := rfl
  have hn0_9 : isNormCNF [[2], [8, 16], [11, 18], [13, 14], [13, 16], [0, 8, 15], [14, 15, 18]] = true := rfl
  have hr1_9 : restrictCNF [[2, 9], [11, 18], [13, 14], [13, 16], [0, 8, 15], [8, 9, 16], [14, 15, 18]] 9 true = [[11, 18], [13, 14], [13, 16], [0, 8, 15], [14, 15, 18]] := rfl
  have hn1_9 : isNormCNF [[11, 18], [13, 14], [13, 16], [0, 8, 15], [14, 15, 18]] = true := rfl
  have hr0_11 : restrictCNF [[2, 9], [11, 18], [13, 14], [13, 16], [0, 8, 15], [8, 9, 16], [14, 15, 18]] 11 false = [[18], [2, 9], [13, 14], [13, 16], [0, 8, 15], [8, 9, 16]] := rfl
  have hn0_11 : isNormCNF [[18], [2, 9], [13, 14], [13, 16], [0, 8, 15], [8, 9, 16]] = true := rfl
  have hr1_11 : restrictCNF [[2, 9], [11, 18], [13, 14], [13, 16], [0, 8, 15], [8, 9, 16], [14, 15, 18]] 11 true = [[2, 9], [13, 14], [13, 16], [0, 8, 15], [8, 9, 16], [14, 15, 18]] := rfl
  have hn1_11 : isNormCNF [[2, 9], [13, 14], [13, 16], [0, 8, 15], [8, 9, 16], [14, 15, 18]] = true := rfl
  have hr0_13 : restrictCNF [[2, 9], [11, 18], [13, 14], [13, 16], [0, 8, 15], [8, 9, 16], [14, 15, 18]] 13 false = [[14], [16], [2, 9], [11, 18], [0, 8, 15]] := rfl
  have hn0_13 : isNormCNF [[14], [16], [2, 9], [11, 18], [0, 8, 15]] = true := rfl
  have hr1_13 : restrictCNF [[2, 9], [11, 18], [13, 14], [13, 16], [0, 8, 15], [8, 9, 16], [14, 15, 18]] 13 true = [[2, 9], [11, 18], [0, 8, 15], [8, 9, 16], [14, 15, 18]] := rfl
  have hn1_13 : isNormCNF [[2, 9], [11, 18], [0, 8, 15], [8, 9, 16], [14, 15, 18]] = true := rfl
  have hr0_14 : restrictCNF [[2, 9], [11, 18], [13, 14], [13, 16], [0, 8, 15], [8, 9, 16], [14, 15, 18]] 14 false = [[13], [2, 9], [11, 18], [15, 18], [0, 8, 15], [8, 9, 16]] := rfl
  have hn0_14 : isNormCNF [[13], [2, 9], [11, 18], [15, 18], [0, 8, 15], [8, 9, 16]] = true := rfl
  have hr1_14 : restrictCNF [[2, 9], [11, 18], [13, 14], [13, 16], [0, 8, 15], [8, 9, 16], [14, 15, 18]] 14 true = [[2, 9], [11, 18], [13, 16], [0, 8, 15], [8, 9, 16]] := rfl
  have hn1_14 : isNormCNF [[2, 9], [11, 18], [13, 16], [0, 8, 15], [8, 9, 16]] = true := rfl
  have hr0_15 : restrictCNF [[2, 9], [11, 18], [13, 14], [13, 16], [0, 8, 15], [8, 9, 16], [14, 15, 18]] 15 false = [[0, 8], [2, 9], [11, 18], [13, 14], [13, 16], [14, 18], [8, 9, 16]] := rfl
  have hn0_15 : isNormCNF [[0, 8], [2, 9], [11, 18], [13, 14], [13, 16], [14, 18], [8, 9, 16]] = true := rfl
  have hr1_15 : restrictCNF [[2, 9], [11, 18], [13, 14], [13, 16], [0, 8, 15], [8, 9, 16], [14, 15, 18]] 15 true = [[2, 9], [11, 18], [13, 14], [13, 16], [8, 9, 16]] := rfl
  have hn1_15 : isNormCNF [[2, 9], [11, 18], [13, 14], [13, 16], [8, 9, 16]] = true := rfl
  have hr0_16 : restrictCNF [[2, 9], [11, 18], [13, 14], [13, 16], [0, 8, 15], [8, 9, 16], [14, 15, 18]] 16 false = [[13], [2, 9], [8, 9], [11, 18], [0, 8, 15], [14, 15, 18]] := rfl
  have hr1_16 : restrictCNF [[2, 9], [11, 18], [13, 14], [13, 16], [0, 8, 15], [8, 9, 16], [14, 15, 18]] 16 true = [[2, 9], [11, 18], [13, 14], [0, 8, 15], [14, 15, 18]] := rfl
  have hr0_18 : restrictCNF [[2, 9], [11, 18], [13, 14], [13, 16], [0, 8, 15], [8, 9, 16], [14, 15, 18]] 18 false = [[11], [2, 9], [13, 14], [13, 16], [14, 15], [0, 8, 15], [8, 9, 16]] := rfl
  have hn0_18 : isNormCNF [[11], [2, 9], [13, 14], [13, 16], [14, 15], [0, 8, 15], [8, 9, 16]] = true := rfl
  have hr1_18 : restrictCNF [[2, 9], [11, 18], [13, 14], [13, 16], [0, 8, 15], [8, 9, 16], [14, 15, 18]] 18 true = [[2, 9], [13, 14], [13, 16], [0, 8, 15], [8, 9, 16]] := rfl
  have hn1_18 : isNormCNF [[2, 9], [13, 14], [13, 16], [0, 8, 15], [8, 9, 16]] = true := rfl
  cnf_first_gate (vs := [0, 2, 8, 9, 11, 13, 14, 15, 16, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_M8_rng_p_787) (fg_km2_d2 hn hn0_0 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_M8_rng_p_743) (fg_km2_d2 hn hn1_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_M8_rng_p_787) (fg_km2_d2 hn hn1_0 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_M8_rng_p_743)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rng_p_789) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_M8_rng_p_789) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rng_p_749) (fg_km4 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rng_p_706)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_717) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_789) (fg_km2_d2 hn hn1_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_717) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_749)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_789) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_789) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_749) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_749)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_789) (fg_km2_d2 hn hn0_0 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_676) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_749) (fg_km2_d2 hn hn1_0 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_676)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_789) (fg_km1_d2 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_789) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_749) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_749)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_0 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_789) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_M8_rng_p_789) (fg_km1_d2 hn hn0_15 hr1_0 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_749) (fg_km4 hn hn1_0 hr1_0 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_732)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_769) (fg_km2_d2 hn hn0_0 hr0_0 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_689) (fg_km2_d2 hn hn1_0 hr1_0 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_769) (fg_km2_d2 hn hn1_0 hr1_0 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_689)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_0 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_789) (fg_km1_d2 hn hn1_18 hr0_0 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_789) (fg_km1_d2 hn hn0_18 hr1_0 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_749) (fg_km1_d2 hn hn1_18 hr1_0 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_749)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rng_p_787) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_M8_rng_p_787) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rng_p_743) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_M8_rng_p_743)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_717) (fg_km4 hn hn0_2 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_717) (fg_km2_d2 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_717) (fg_km1_d1 hn hr1_2 rfl (le_of_ble rfl) s_M8_rng_p_743)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_787) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_787) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_743) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_743)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_787) (fg_km2_d2 hn hn0_2 hr0_2 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_676) (fg_km1_d2 hn hn0_13 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_743) (fg_km2_d2 hn hn1_2 hr1_2 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_676)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_787) (fg_km1_d2 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_787) (fg_km1_d2 hn hn0_14 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_743) (fg_km1_d2 hn hn1_14 hr1_2 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_743)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_2 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_787) (fg_km1_d2 hn hn1_15 hr0_2 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_787) (fg_km1_d2 hn hn0_15 hr1_2 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_743) (fg_km1_d2 hn hn1_15 hr1_2 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_743)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_769) (fg_km2_d2 hn hn0_2 hr0_2 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_689) (fg_km2_d2 hn hn1_2 hr1_2 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_769) (fg_km2_d2 hn hn1_2 hr1_2 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_689)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_2 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_787) (fg_km1_d2 hn hn1_18 hr0_2 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_787) (fg_km1_d2 hn hn0_18 hr1_2 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_743) (fg_km1_d2 hn hn1_18 hr1_2 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_743)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_717) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_706) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_717) (fg_km4 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_717)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_706) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_706) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_785) (fg_km2_d2 hn hn1_8 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_751)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_706) (fg_km2_d2 hn hn0_8 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_676) (fg_km3 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_706) (fg_km2_d2 hn hn1_8 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_676)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_706) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_706) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_753) (fg_km2_d2 hn hn1_8 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_669)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_706) (fg_km1_d2 hn hn1_15 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_706) (fg_km2_d2 hn hn1_8 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_732) (fg_km3 hn hn1_15 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_706)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_769) (fg_km2_d2 hn hn0_8 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_689) (fg_km2_d2 hn hn1_8 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_769) (fg_km2_d2 hn hn1_8 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_689)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_706) (fg_km1_d2 hn hn1_18 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_706) (fg_km2_d2 hn hn1_8 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_762) (fg_km3 hn hn1_18 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_706)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_717) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_717) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_785) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_751)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_717) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_717) (fg_km3 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_717) (fg_km2_d2 hn hn1_9 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_676)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_717) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_717) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_753) (fg_km2_d2 hn hn1_9 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_669)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_717) (fg_km1_d2 hn hn1_15 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_717) (fg_km2_d2 hn hn1_9 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_732) (fg_km3 hn hn1_15 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_717)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_769) (fg_km2_d2 hn hn0_9 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_689) (fg_km2_d2 hn hn1_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_769) (fg_km2_d2 hn hn1_9 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_689)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_717) (fg_km1_d2 hn hn1_18 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_717) (fg_km2_d2 hn hn1_9 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_762) (fg_km3 hn hn1_18 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_717)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_785) (fg_km2_d2 hn hn0_11 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_676) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_751) (fg_km2_d2 hn hn1_11 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_676)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_785) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_785) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_751) (fg_km1_d2 hn hn1_14 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_751)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_732) (fg_km1_d2 hn hn1_15 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_785) (fg_km2_d2 hn hn1_11 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_732) (fg_km1_d2 hn hn1_15 hr1_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_751)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_769) (fg_km2_d2 hn hn0_11 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_689) (fg_km2_d2 hn hn1_11 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_769) (fg_km2_d2 hn hn1_11 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_689)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_785) (fg_km4 hn hn0_11 hr0_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_762) (fg_km1_d2 hn hn0_18 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_751) (fg_km1_d1 hn hr1_11 rfl (le_of_ble rfl) s_M8_rng_p_751)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_753) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_669) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_676) (fg_km1_d2 hn hn1_14 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_676)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_732) (fg_km4 hn hn0_13 hr0_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_732) (fg_km1_d2 hn hn0_15 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_676) (fg_km1_d2 hn hn1_15 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_676)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_769) (fg_km2_d2 hn hn0_13 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_689) (fg_km2_d2 hn hn1_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_769) (fg_km2_d2 hn hn1_13 hr1_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_689)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_762) (fg_km4 hn hn0_13 hr0_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_762) (fg_km1_d2 hn hn0_18 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_676) (fg_km1_d2 hn hn1_18 hr1_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_676)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_732) (fg_km1_d2 hn hn1_15 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_753) (fg_km2_d2 hn hn1_14 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_732) (fg_km1_d2 hn hn1_15 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_669)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_769) (fg_km2_d2 hn hn0_14 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_689) (fg_km2_d2 hn hn1_14 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_769) (fg_km2_d2 hn hn1_14 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_689)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_762) (fg_km1_d2 hn hn1_18 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_753) (fg_km2_d2 hn hn1_14 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_762) (fg_km1_d2 hn hn1_18 hr1_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_669)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_769) (fg_km2_d2 hn hn0_15 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_689) (fg_km2_d2 hn hn1_15 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_769) (fg_km2_d2 hn hn1_15 hr1_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_689)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_732) (fg_km1_d2 hn hn1_18 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_732) (fg_km2_d2 hn hn1_15 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_762) (fg_km3 hn hn1_18 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_732)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_769) (fg_km1_d2 hn hn1_18 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_769) (fg_km1_d2 hn hn0_18 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_689) (fg_km1_d2 hn hn1_18 hr1_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_689)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rng_p_791 : FcLB (evalCNF [[9, 10], [9, 16], [10, 18], [13, 14], [13, 16], [14, 18]]) 8 :=
  have hn : isNormCNF [[9, 10], [9, 16], [10, 18], [13, 14], [13, 16], [14, 18]] = true := rfl
  have hr0_9 : restrictCNF [[9, 10], [9, 16], [10, 18], [13, 14], [13, 16], [14, 18]] 9 false = [[10], [16], [13, 14], [14, 18]] := rfl
  have hn0_9 : isNormCNF [[10], [16], [13, 14], [14, 18]] = true := rfl
  have hr1_9 : restrictCNF [[9, 10], [9, 16], [10, 18], [13, 14], [13, 16], [14, 18]] 9 true = [[10, 18], [13, 14], [13, 16], [14, 18]] := rfl
  have hn1_9 : isNormCNF [[10, 18], [13, 14], [13, 16], [14, 18]] = true := rfl
  have hr0_10 : restrictCNF [[9, 10], [9, 16], [10, 18], [13, 14], [13, 16], [14, 18]] 10 false = [[9], [18], [13, 14], [13, 16]] := rfl
  have hn0_10 : isNormCNF [[9], [18], [13, 14], [13, 16]] = true := rfl
  have hr1_10 : restrictCNF [[9, 10], [9, 16], [10, 18], [13, 14], [13, 16], [14, 18]] 10 true = [[9, 16], [13, 14], [13, 16], [14, 18]] := rfl
  have hr0_13 : restrictCNF [[9, 10], [9, 16], [10, 18], [13, 14], [13, 16], [14, 18]] 13 false = [[14], [16], [9, 10], [10, 18]] := rfl
  have hn0_13 : isNormCNF [[14], [16], [9, 10], [10, 18]] = true := rfl
  have hr1_13 : restrictCNF [[9, 10], [9, 16], [10, 18], [13, 14], [13, 16], [14, 18]] 13 true = [[9, 10], [9, 16], [10, 18], [14, 18]] := rfl
  have hn1_13 : isNormCNF [[9, 10], [9, 16], [10, 18], [14, 18]] = true := rfl
  have hr0_14 : restrictCNF [[9, 10], [9, 16], [10, 18], [13, 14], [13, 16], [14, 18]] 14 false = [[13], [18], [9, 10], [9, 16]] := rfl
  have hn0_14 : isNormCNF [[13], [18], [9, 10], [9, 16]] = true := rfl
  have hr1_14 : restrictCNF [[9, 10], [9, 16], [10, 18], [13, 14], [13, 16], [14, 18]] 14 true = [[9, 10], [9, 16], [10, 18], [13, 16]] := rfl
  have hn1_14 : isNormCNF [[9, 10], [9, 16], [10, 18], [13, 16]] = true := rfl
  have hr0_16 : restrictCNF [[9, 10], [9, 16], [10, 18], [13, 14], [13, 16], [14, 18]] 16 false = [[9], [13], [10, 18], [14, 18]] := rfl
  have hn0_16 : isNormCNF [[9], [13], [10, 18], [14, 18]] = true := rfl
  have hr1_16 : restrictCNF [[9, 10], [9, 16], [10, 18], [13, 14], [13, 16], [14, 18]] 16 true = [[9, 10], [10, 18], [13, 14], [14, 18]] := rfl
  have hn1_16 : isNormCNF [[9, 10], [10, 18], [13, 14], [14, 18]] = true := rfl
  have hr0_18 : restrictCNF [[9, 10], [9, 16], [10, 18], [13, 14], [13, 16], [14, 18]] 18 false = [[10], [14], [9, 16], [13, 16]] := rfl
  have hn0_18 : isNormCNF [[10], [14], [9, 16], [13, 16]] = true := rfl
  have hr1_18 : restrictCNF [[9, 10], [9, 16], [10, 18], [13, 14], [13, 16], [14, 18]] 18 true = [[9, 10], [9, 16], [13, 14], [13, 16]] := rfl
  have hn1_18 : isNormCNF [[9, 10], [9, 16], [13, 14], [13, 16]] = true := rfl
  cnf_first_gate (vs := [9, 10, 13, 14, 16, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_223 rfl (le_of_ble rfl) s_M8_rng_p_213) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_213) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_151) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_213)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_217 rfl (le_of_ble rfl) s_M8_rng_p_211) (fg_km2_d2 hn hn0_9 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_211) (fg_km1_d2 hn hn0_13 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_151) (fg_km2_d2 hn hn1_9 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_211)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_220 rfl (le_of_ble rfl) s_M8_rng_p_153) (fg_km2_d2 hn hn0_9 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_153) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_151) (fg_km2_d2 hn hn1_9 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_153)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_165 rfl (le_of_ble rfl) s_M8_rng_p_152) (fg_km2_d2 hn hn0_9 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_152) (fg_km1_d2 hn hn0_16 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_151) (fg_km2_d2 hn hn1_9 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_152)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_9 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_168 rfl (le_of_ble rfl) s_M8_rng_p_151) (fg_km2_d2 hn hn0_9 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_150) (fg_km1_d2 hn hn0_18 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_151) (fg_km1_d2 hn hn1_18 hr1_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_151)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_223 rfl (le_of_ble rfl) s_M8_rng_p_213) (fg_km2_d2 hn hn0_10 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_211) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_213) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_213)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_223 rfl (le_of_ble rfl) s_M8_rng_p_213) (fg_km2_d2 hn hn0_10 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_153) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_213) (fg_km1_d2 hn hn1_14 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_213)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_10 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_223 rfl (le_of_ble rfl) s_M8_rng_p_213) (fg_km2_d2 hn hn0_10 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_152) (fg_km1_d2 hn hn0_16 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_213) (fg_km1_d2 hn hn1_16 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_213)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_10 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_223 rfl (le_of_ble rfl) s_M8_rng_p_213) (fg_km2_d2 hn hn0_10 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_150) (fg_km1_d2 hn hn0_18 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_213) (fg_km1_d2 hn hn1_18 hr1_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_213)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_217 rfl (le_of_ble rfl) s_M8_rng_p_211) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_153) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_211) (fg_km1_d2 hn hn1_14 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_211)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_217 rfl (le_of_ble rfl) s_M8_rng_p_211) (fg_km2_d2 hn hn0_13 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_152) (fg_km1_d2 hn hn0_16 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_211) (fg_km1_d2 hn hn1_16 hr1_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_211)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_13 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_217 rfl (le_of_ble rfl) s_M8_rng_p_211) (fg_km2_d2 hn hn0_13 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_150) (fg_km1_d2 hn hn0_18 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_211) (fg_km1_d2 hn hn1_18 hr1_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_211)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_14 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_220 rfl (le_of_ble rfl) s_M8_rng_p_153) (fg_km2_d2 hn hn0_14 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_152) (fg_km1_d2 hn hn0_16 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_153) (fg_km1_d2 hn hn1_16 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_153)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_14 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_220 rfl (le_of_ble rfl) s_M8_rng_p_153) (fg_km2_d2 hn hn0_14 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_150) (fg_km1_d2 hn hn0_18 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_153) (fg_km1_d2 hn hn1_18 hr1_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_153)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_16 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_165 rfl (le_of_ble rfl) s_M8_rng_p_152) (fg_km2_d2 hn hn0_16 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_150) (fg_km1_d2 hn hn0_18 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_152) (fg_km1_d2 hn hn1_18 hr1_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_152)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_M8_rng_p_792 : FcLB (evalCNF [[9, 10], [9, 16], [10, 18], [13, 14], [13, 16], [14, 15, 18]]) 9 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_791

theorem s_M8_rng_p_793 : FcLB (evalCNF [[0, 15], [9, 10], [9, 16], [10, 18], [13, 14], [13, 16], [14, 15, 18]]) 10 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_792

theorem s_M8_rng_p_794 : FcLB (evalCNF [[10, 18], [13, 14], [14, 15, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_795 : FcLB (evalCNF [[0, 15], [10, 18], [14, 15, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_796 : FcLB (evalCNF [[10, 18], [13, 14]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_482

theorem s_M8_rng_p_797 : FcLB (evalCNF [[15], [10, 18], [13, 14]]) 4 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_796

theorem s_M8_rng_p_798 : FcLB (evalCNF [[0, 15], [10, 18]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_696

theorem s_M8_rng_p_799 : FcLB (evalCNF [[14], [0, 15], [10, 18]]) 4 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_798

theorem s_M8_rng_p_800 : FcLB (evalCNF [[14], [10, 18]]) 2 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_240

theorem s_M8_rng_p_801 : FcLB (evalCNF [[14], [15], [10, 18]]) 3 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_800

theorem s_M8_rng_p_802 : FcLB (evalCNF [[0, 15], [10, 18], [13, 14], [14, 15, 18]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 13) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_794 s_M8_rng_p_795 s_M8_rng_p_797 s_M8_rng_p_799 s_M8_rng_p_801

theorem s_M8_rng_p_803 : FcLB (evalCNF [[16], [0, 15], [10, 18], [13, 14], [14, 15, 18]]) 8 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_802

theorem s_M8_rng_p_804 : FcLB (evalCNF [[0, 15], [10, 18], [13, 14], [13, 16], [14, 15, 18]]) 8 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_802

theorem s_M8_rng_p_805 : FcLB (evalCNF [[0, 15], [9, 16], [10, 18], [13, 14], [13, 16], [14, 15, 18]]) 10 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_803 s_M8_rng_p_804

theorem s_M8_rng_p_806 : FcLB (evalCNF [[0, 15], [9, 16], [10, 18], [13, 14], [13, 16], [2, 9, 10], [14, 15, 18]]) 12 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_793 s_M8_rng_p_805

theorem s_M8_rng_p_807 : FcLB (evalCNF [[0, 15], [9, 16], [13, 14], [13, 16], [2, 9, 10], [10, 11, 18], [14, 15, 18]]) 13 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_806

theorem s_M8_rng_p_808 : FcLB (evalCNF [[10], [8, 15], [13, 14], [13, 16], [14, 15], [8, 9, 16]]) 9 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_759

theorem s_M8_rng_p_809 : FcLB (evalCNF [[8, 15], [9, 10], [13, 14], [13, 16], [14, 15], [8, 9, 16]]) 9 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_759

theorem s_M8_rng_p_810 : FcLB (evalCNF [[8, 15], [9, 10], [10, 11], [13, 14], [13, 16], [14, 15], [8, 9, 16]]) 11 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_808 s_M8_rng_p_809

theorem s_M8_rng_p_811 : FcLB (evalCNF [[9, 10], [10, 11], [13, 14], [13, 16], [14, 15], [0, 8, 15], [8, 9, 16]]) 12 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_810

theorem s_M8_rng_p_812 : FcLB (evalCNF [[10, 11], [13, 14], [13, 16], [14, 15], [0, 8, 15], [2, 9, 10], [8, 9, 16]]) 13 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_811

theorem s_M8_rng_p_813 : FcLB (evalCNF [[10], [8, 15], [8, 16], [13, 14], [13, 16], [14, 15, 18]]) 9 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_714

theorem s_M8_rng_p_814 : FcLB (evalCNF [[8, 15], [8, 16], [10, 18], [13, 14], [13, 16], [14, 15, 18]]) 9 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_714

theorem s_M8_rng_p_815 : FcLB (evalCNF [[2, 10], [8, 15], [8, 16], [10, 18], [13, 14], [13, 16], [14, 15, 18]]) 11 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_813 s_M8_rng_p_814

theorem s_M8_rng_p_816 : FcLB (evalCNF [[2, 10], [8, 16], [10, 18], [13, 14], [13, 16], [0, 8, 15], [14, 15, 18]]) 12 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_815

theorem s_M8_rng_p_817 : FcLB (evalCNF [[2, 10], [8, 16], [13, 14], [13, 16], [0, 8, 15], [10, 11, 18], [14, 15, 18]]) 13 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_816

theorem s_M8_rng_p_818 : FcLB (evalCNF [[9, 10], [9, 16], [10, 18], [13, 14], [13, 16], [14, 18]]) 8 :=
  have hn : isNormCNF [[9, 10], [9, 16], [10, 18], [13, 14], [13, 16], [14, 18]] = true := rfl
  have hr0_9 : restrictCNF [[9, 10], [9, 16], [10, 18], [13, 14], [13, 16], [14, 18]] 9 false = [[10], [16], [13, 14], [14, 18]] := rfl
  have hn0_9 : isNormCNF [[10], [16], [13, 14], [14, 18]] = true := rfl
  have hr1_9 : restrictCNF [[9, 10], [9, 16], [10, 18], [13, 14], [13, 16], [14, 18]] 9 true = [[10, 18], [13, 14], [13, 16], [14, 18]] := rfl
  have hn1_9 : isNormCNF [[10, 18], [13, 14], [13, 16], [14, 18]] = true := rfl
  have hr0_10 : restrictCNF [[9, 10], [9, 16], [10, 18], [13, 14], [13, 16], [14, 18]] 10 false = [[9], [18], [13, 14], [13, 16]] := rfl
  have hn0_10 : isNormCNF [[9], [18], [13, 14], [13, 16]] = true := rfl
  have hr1_10 : restrictCNF [[9, 10], [9, 16], [10, 18], [13, 14], [13, 16], [14, 18]] 10 true = [[9, 16], [13, 14], [13, 16], [14, 18]] := rfl
  have hr0_13 : restrictCNF [[9, 10], [9, 16], [10, 18], [13, 14], [13, 16], [14, 18]] 13 false = [[14], [16], [9, 10], [10, 18]] := rfl
  have hn0_13 : isNormCNF [[14], [16], [9, 10], [10, 18]] = true := rfl
  have hr1_13 : restrictCNF [[9, 10], [9, 16], [10, 18], [13, 14], [13, 16], [14, 18]] 13 true = [[9, 10], [9, 16], [10, 18], [14, 18]] := rfl
  have hn1_13 : isNormCNF [[9, 10], [9, 16], [10, 18], [14, 18]] = true := rfl
  have hr0_14 : restrictCNF [[9, 10], [9, 16], [10, 18], [13, 14], [13, 16], [14, 18]] 14 false = [[13], [18], [9, 10], [9, 16]] := rfl
  have hn0_14 : isNormCNF [[13], [18], [9, 10], [9, 16]] = true := rfl
  have hr1_14 : restrictCNF [[9, 10], [9, 16], [10, 18], [13, 14], [13, 16], [14, 18]] 14 true = [[9, 10], [9, 16], [10, 18], [13, 16]] := rfl
  have hn1_14 : isNormCNF [[9, 10], [9, 16], [10, 18], [13, 16]] = true := rfl
  have hr0_16 : restrictCNF [[9, 10], [9, 16], [10, 18], [13, 14], [13, 16], [14, 18]] 16 false = [[9], [13], [10, 18], [14, 18]] := rfl
  have hn0_16 : isNormCNF [[9], [13], [10, 18], [14, 18]] = true := rfl
  have hr1_16 : restrictCNF [[9, 10], [9, 16], [10, 18], [13, 14], [13, 16], [14, 18]] 16 true = [[9, 10], [10, 18], [13, 14], [14, 18]] := rfl
  have hn1_16 : isNormCNF [[9, 10], [10, 18], [13, 14], [14, 18]] = true := rfl
  have hr0_18 : restrictCNF [[9, 10], [9, 16], [10, 18], [13, 14], [13, 16], [14, 18]] 18 false = [[10], [14], [9, 16], [13, 16]] := rfl
  have hn0_18 : isNormCNF [[10], [14], [9, 16], [13, 16]] = true := rfl
  have hr1_18 : restrictCNF [[9, 10], [9, 16], [10, 18], [13, 14], [13, 16], [14, 18]] 18 true = [[9, 10], [9, 16], [13, 14], [13, 16]] := rfl
  have hn1_18 : isNormCNF [[9, 10], [9, 16], [13, 14], [13, 16]] = true := rfl
  cnf_first_gate (vs := [9, 10, 13, 14, 16, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_162 rfl (le_of_ble rfl) s_M8_rng_p_149) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_149) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_151) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_149)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_159 rfl (le_of_ble rfl) s_M8_rng_p_148) (fg_km2_d2 hn hn0_9 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_148) (fg_km1_d2 hn hn0_13 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_151) (fg_km2_d2 hn hn1_9 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_148)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_220 rfl (le_of_ble rfl) s_M8_rng_p_153) (fg_km2_d2 hn hn0_9 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_153) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_151) (fg_km2_d2 hn hn1_9 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_153)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_165 rfl (le_of_ble rfl) s_M8_rng_p_152) (fg_km2_d2 hn hn0_9 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_152) (fg_km1_d2 hn hn0_16 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_151) (fg_km2_d2 hn hn1_9 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_152)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_156 rfl (le_of_ble rfl) s_M8_rng_p_150) (fg_km2_d2 hn hn0_9 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_150) (fg_km1_d2 hn hn0_18 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_151) (fg_km2_d2 hn hn1_9 hr1_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_150)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_162 rfl (le_of_ble rfl) s_M8_rng_p_149) (fg_km2_d2 hn hn0_10 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_148) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_149) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_149)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_162 rfl (le_of_ble rfl) s_M8_rng_p_149) (fg_km2_d2 hn hn0_10 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_153) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_149) (fg_km1_d2 hn hn1_14 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_149)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_10 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_162 rfl (le_of_ble rfl) s_M8_rng_p_149) (fg_km2_d2 hn hn0_10 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_152) (fg_km1_d2 hn hn0_16 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_149) (fg_km1_d2 hn hn1_16 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_149)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_10 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_162 rfl (le_of_ble rfl) s_M8_rng_p_149) (fg_km2_d2 hn hn0_10 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_150) (fg_km1_d2 hn hn0_18 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_149) (fg_km1_d2 hn hn1_18 hr1_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_149)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_159 rfl (le_of_ble rfl) s_M8_rng_p_148) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_153) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_148) (fg_km1_d2 hn hn1_14 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_148)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_159 rfl (le_of_ble rfl) s_M8_rng_p_148) (fg_km2_d2 hn hn0_13 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_152) (fg_km1_d2 hn hn0_16 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_148) (fg_km1_d2 hn hn1_16 hr1_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_148)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_13 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_159 rfl (le_of_ble rfl) s_M8_rng_p_148) (fg_km2_d2 hn hn0_13 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_150) (fg_km1_d2 hn hn0_18 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_148) (fg_km1_d2 hn hn1_18 hr1_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_148)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_14 hr0_14 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_165 rfl (le_of_ble rfl) s_M8_rng_p_152) (fg_km2_d2 hn hn0_14 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_152) (fg_km1_d2 hn hn0_16 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_153) (fg_km2_d2 hn hn1_14 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_152)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_14 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_220 rfl (le_of_ble rfl) s_M8_rng_p_153) (fg_km2_d2 hn hn0_14 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_150) (fg_km1_d2 hn hn0_18 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_153) (fg_km1_d2 hn hn1_18 hr1_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_153)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_16 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_165 rfl (le_of_ble rfl) s_M8_rng_p_152) (fg_km2_d2 hn hn0_16 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_150) (fg_km1_d2 hn hn0_18 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_152) (fg_km1_d2 hn hn1_18 hr1_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_152)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_M8_rng_p_819 : FcLB (evalCNF [[9, 10], [10, 18], [13, 14], [13, 16], [14, 18], [8, 9, 16]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_818

theorem s_M8_rng_p_820 : FcLB (evalCNF [[0, 8], [9, 10], [10, 18], [13, 14], [13, 16], [14, 18], [8, 9, 16]]) 10 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_819

theorem s_M8_rng_p_821 : FcLB (evalCNF [[9, 10], [13, 16], [8, 9, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_822 : FcLB (evalCNF [[0, 8], [9, 10], [8, 9, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_823 : FcLB (evalCNF [[9, 10], [13, 16]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_772

theorem s_M8_rng_p_824 : FcLB (evalCNF [[8], [9, 10], [13, 16]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_823

theorem s_M8_rng_p_825 : FcLB (evalCNF [[0, 8], [9, 10]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_776

theorem s_M8_rng_p_826 : FcLB (evalCNF [[16], [0, 8], [9, 10]]) 4 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_825

theorem s_M8_rng_p_827 : FcLB (evalCNF [[8], [16], [9, 10]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_422

theorem s_M8_rng_p_828 : FcLB (evalCNF [[0, 8], [9, 10], [13, 16], [8, 9, 16]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 13) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_821 s_M8_rng_p_822 s_M8_rng_p_824 s_M8_rng_p_826 s_M8_rng_p_827

theorem s_M8_rng_p_829 : FcLB (evalCNF [[14], [0, 8], [9, 10], [13, 16], [8, 9, 16]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_828

theorem s_M8_rng_p_830 : FcLB (evalCNF [[0, 8], [9, 10], [13, 14], [13, 16], [8, 9, 16]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_828

theorem s_M8_rng_p_831 : FcLB (evalCNF [[0, 8], [9, 10], [13, 14], [13, 16], [14, 18], [8, 9, 16]]) 10 :=
  cnf_split2 (v := 18) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_829 s_M8_rng_p_830

theorem s_M8_rng_p_832 : FcLB (evalCNF [[0, 8], [9, 10], [13, 14], [13, 16], [14, 18], [8, 9, 16], [10, 11, 18]]) 12 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_820 s_M8_rng_p_831

theorem s_M8_rng_p_833 : FcLB (evalCNF [[0, 8], [13, 14], [13, 16], [14, 18], [2, 9, 10], [8, 9, 16], [10, 11, 18]]) 13 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_832

theorem s_M8_rng_p_834 : FcLB (evalCNF [[0, 15], [13, 14], [14, 15, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_835 : FcLB (evalCNF [[0, 15], [11, 18], [14, 15, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_836 : FcLB (evalCNF [[0, 15], [13, 14]]) 3 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_684

theorem s_M8_rng_p_837 : FcLB (evalCNF [[18], [0, 15], [13, 14]]) 4 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_836

theorem s_M8_rng_p_838 : FcLB (evalCNF [[15], [11, 18]]) 2 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_486

theorem s_M8_rng_p_839 : FcLB (evalCNF [[0, 15], [11, 18]]) 3 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_838

theorem s_M8_rng_p_840 : FcLB (evalCNF [[14], [0, 15], [11, 18]]) 4 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_839

theorem s_M8_rng_p_841 : FcLB (evalCNF [[0, 15]]) 1 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_61

theorem s_M8_rng_p_842 : FcLB (evalCNF [[14], [0, 15]]) 2 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_841

theorem s_M8_rng_p_843 : FcLB (evalCNF [[14], [18], [0, 15]]) 3 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_842

theorem s_M8_rng_p_844 : FcLB (evalCNF [[0, 15], [11, 18], [13, 14], [14, 15, 18]]) 7 :=
  cnf_f1_pair_cc (v1 := 11) (v2 := 13) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_834 s_M8_rng_p_835 s_M8_rng_p_837 s_M8_rng_p_840 s_M8_rng_p_843

theorem s_M8_rng_p_845 : FcLB (evalCNF [[0, 15], [13, 14], [10, 11, 18], [14, 15, 18]]) 8 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_844

theorem s_M8_rng_p_846 : FcLB (evalCNF [[0, 15], [2, 10], [13, 14], [10, 11, 18], [14, 15, 18]]) 9 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_845

theorem s_M8_rng_p_847 : FcLB (evalCNF [[0, 15], [13, 14], [2, 9, 10], [10, 11, 18], [14, 15, 18]]) 10 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_846

theorem s_M8_rng_p_848 : FcLB (evalCNF [[13, 14], [0, 8, 15], [2, 9, 10], [10, 11, 18], [14, 15, 18]]) 11 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_847

theorem s_M8_rng_p_849 : FcLB (evalCNF [[13], [8, 9], [0, 8, 15], [2, 9, 10], [10, 11, 18], [14, 15, 18]]) 12 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_652

theorem s_M8_rng_p_850 : FcLB (evalCNF [[9, 10], [9, 16], [10, 18], [13, 14], [13, 16], [14, 18]]) 8 :=
  have hn : isNormCNF [[9, 10], [9, 16], [10, 18], [13, 14], [13, 16], [14, 18]] = true := rfl
  have hr0_9 : restrictCNF [[9, 10], [9, 16], [10, 18], [13, 14], [13, 16], [14, 18]] 9 false = [[10], [16], [13, 14], [14, 18]] := rfl
  have hn0_9 : isNormCNF [[10], [16], [13, 14], [14, 18]] = true := rfl
  have hr1_9 : restrictCNF [[9, 10], [9, 16], [10, 18], [13, 14], [13, 16], [14, 18]] 9 true = [[10, 18], [13, 14], [13, 16], [14, 18]] := rfl
  have hn1_9 : isNormCNF [[10, 18], [13, 14], [13, 16], [14, 18]] = true := rfl
  have hr0_10 : restrictCNF [[9, 10], [9, 16], [10, 18], [13, 14], [13, 16], [14, 18]] 10 false = [[9], [18], [13, 14], [13, 16]] := rfl
  have hn0_10 : isNormCNF [[9], [18], [13, 14], [13, 16]] = true := rfl
  have hr1_10 : restrictCNF [[9, 10], [9, 16], [10, 18], [13, 14], [13, 16], [14, 18]] 10 true = [[9, 16], [13, 14], [13, 16], [14, 18]] := rfl
  have hn1_10 : isNormCNF [[9, 16], [13, 14], [13, 16], [14, 18]] = true := rfl
  have hr0_13 : restrictCNF [[9, 10], [9, 16], [10, 18], [13, 14], [13, 16], [14, 18]] 13 false = [[14], [16], [9, 10], [10, 18]] := rfl
  have hn0_13 : isNormCNF [[14], [16], [9, 10], [10, 18]] = true := rfl
  have hr1_13 : restrictCNF [[9, 10], [9, 16], [10, 18], [13, 14], [13, 16], [14, 18]] 13 true = [[9, 10], [9, 16], [10, 18], [14, 18]] := rfl
  have hr0_14 : restrictCNF [[9, 10], [9, 16], [10, 18], [13, 14], [13, 16], [14, 18]] 14 false = [[13], [18], [9, 10], [9, 16]] := rfl
  have hn0_14 : isNormCNF [[13], [18], [9, 10], [9, 16]] = true := rfl
  have hr1_14 : restrictCNF [[9, 10], [9, 16], [10, 18], [13, 14], [13, 16], [14, 18]] 14 true = [[9, 10], [9, 16], [10, 18], [13, 16]] := rfl
  have hn1_14 : isNormCNF [[9, 10], [9, 16], [10, 18], [13, 16]] = true := rfl
  have hr0_16 : restrictCNF [[9, 10], [9, 16], [10, 18], [13, 14], [13, 16], [14, 18]] 16 false = [[9], [13], [10, 18], [14, 18]] := rfl
  have hn0_16 : isNormCNF [[9], [13], [10, 18], [14, 18]] = true := rfl
  have hr1_16 : restrictCNF [[9, 10], [9, 16], [10, 18], [13, 14], [13, 16], [14, 18]] 16 true = [[9, 10], [10, 18], [13, 14], [14, 18]] := rfl
  have hn1_16 : isNormCNF [[9, 10], [10, 18], [13, 14], [14, 18]] = true := rfl
  have hr0_18 : restrictCNF [[9, 10], [9, 16], [10, 18], [13, 14], [13, 16], [14, 18]] 18 false = [[10], [14], [9, 16], [13, 16]] := rfl
  have hn0_18 : isNormCNF [[10], [14], [9, 16], [13, 16]] = true := rfl
  have hr1_18 : restrictCNF [[9, 10], [9, 16], [10, 18], [13, 14], [13, 16], [14, 18]] 18 true = [[9, 10], [9, 16], [13, 14], [13, 16]] := rfl
  have hn1_18 : isNormCNF [[9, 10], [9, 16], [13, 14], [13, 16]] = true := rfl
  cnf_first_gate (vs := [9, 10, 13, 14, 16, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_223 rfl (le_of_ble rfl) s_M8_rng_p_213) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_213) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_151) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_213)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_217 rfl (le_of_ble rfl) s_M8_rng_p_211) (fg_km2_d2 hn hn0_9 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_211) (fg_km1_d2 hn hn0_13 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_151) (fg_km2_d2 hn hn1_9 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_211)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_168 rfl (le_of_ble rfl) s_M8_rng_p_151) (fg_km2_d2 hn hn0_9 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_153) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_151) (fg_km1_d2 hn hn1_14 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_151)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_168 rfl (le_of_ble rfl) s_M8_rng_p_151) (fg_km2_d2 hn hn0_9 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_152) (fg_km1_d2 hn hn0_16 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_151) (fg_km1_d2 hn hn1_16 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_151)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_9 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_168 rfl (le_of_ble rfl) s_M8_rng_p_151) (fg_km2_d2 hn hn0_9 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_150) (fg_km1_d2 hn hn0_18 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_151) (fg_km1_d2 hn hn1_18 hr1_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_151)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_217 rfl (le_of_ble rfl) s_M8_rng_p_211) (fg_km2_d2 hn hn0_10 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_211) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_213) (fg_km2_d2 hn hn1_10 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_211)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_223 rfl (le_of_ble rfl) s_M8_rng_p_213) (fg_km2_d2 hn hn0_10 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_153) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_213) (fg_km1_d2 hn hn1_14 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_213)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_10 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_223 rfl (le_of_ble rfl) s_M8_rng_p_213) (fg_km2_d2 hn hn0_10 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_152) (fg_km1_d2 hn hn0_16 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_213) (fg_km1_d2 hn hn1_16 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_213)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_10 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_223 rfl (le_of_ble rfl) s_M8_rng_p_213) (fg_km2_d2 hn hn0_10 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_150) (fg_km1_d2 hn hn0_18 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_213) (fg_km1_d2 hn hn1_18 hr1_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_213)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_217 rfl (le_of_ble rfl) s_M8_rng_p_211) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_153) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_211) (fg_km1_d2 hn hn1_14 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_211)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_217 rfl (le_of_ble rfl) s_M8_rng_p_211) (fg_km2_d2 hn hn0_13 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_152) (fg_km1_d2 hn hn0_16 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_211) (fg_km1_d2 hn hn1_16 hr1_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_211)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_13 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_217 rfl (le_of_ble rfl) s_M8_rng_p_211) (fg_km2_d2 hn hn0_13 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_150) (fg_km1_d2 hn hn0_18 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_211) (fg_km1_d2 hn hn1_18 hr1_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_211)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_14 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_220 rfl (le_of_ble rfl) s_M8_rng_p_153) (fg_km2_d2 hn hn0_14 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_152) (fg_km1_d2 hn hn0_16 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_153) (fg_km1_d2 hn hn1_16 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_153)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_14 hr0_14 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_156 rfl (le_of_ble rfl) s_M8_rng_p_150) (fg_km2_d2 hn hn0_14 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_150) (fg_km1_d2 hn hn0_18 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_153) (fg_km2_d2 hn hn1_14 hr1_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_150)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_16 hr0_16 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_156 rfl (le_of_ble rfl) s_M8_rng_p_150) (fg_km2_d2 hn hn0_16 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_150) (fg_km1_d2 hn hn0_18 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_152) (fg_km2_d2 hn hn1_16 hr1_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_150)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_M8_rng_p_851 : FcLB (evalCNF [[9, 10], [10, 18], [13, 14], [13, 16], [14, 18], [8, 9, 16]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_850

theorem s_M8_rng_p_852 : FcLB (evalCNF [[9, 10], [10, 18], [13, 14], [13, 16], [8, 9, 16], [14, 15, 18]]) 10 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_851

theorem s_M8_rng_p_853 : FcLB (evalCNF [[9, 10], [13, 14], [13, 16], [8, 9, 16], [10, 11, 18], [14, 15, 18]]) 11 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_852

theorem s_M8_rng_p_854 : FcLB (evalCNF [[13, 14], [13, 16], [2, 9, 10], [8, 9, 16], [10, 11, 18], [14, 15, 18]]) 12 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_853

theorem s_M8_rng_p_855 : FcLB (evalCNF [[13, 14], [13, 16], [0, 8, 15], [2, 9, 10], [8, 9, 16], [14, 15, 18]]) 12 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_751

theorem s_M8_rng_p_856 : FcLB (evalCNF [[10, 18], [13, 14], [13, 16], [0, 8, 15], [8, 9, 16], [14, 15, 18]]) 11 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_742

theorem s_M8_rng_p_857 : FcLB (evalCNF [[13, 14], [13, 16], [0, 8, 15], [8, 9, 16], [10, 11, 18], [14, 15, 18]]) 12 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_856

theorem s_M8_rng_p_858 : FcLB (evalCNF [[8, 9], [9, 10], [10, 18]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_859 : FcLB (evalCNF [[8], [9, 10]]) 2 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_421

theorem s_M8_rng_p_860 : FcLB (evalCNF [[8], [18], [9, 10]]) 3 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_859

theorem s_M8_rng_p_861 : FcLB (evalCNF [[10], [15], [8, 9]]) 3 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_81

theorem s_M8_rng_p_862 : FcLB (evalCNF [[8, 9], [8, 15], [9, 10], [10, 18], [15, 18]]) 7 :=
  have hn : isNormCNF [[8, 9], [8, 15], [9, 10], [10, 18], [15, 18]] = true := rfl
  have hr0_8 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 18], [15, 18]] 8 false = [[9], [15], [10, 18]] := rfl
  have hn0_8 : isNormCNF [[9], [15], [10, 18]] = true := rfl
  have hr1_8 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 18], [15, 18]] 8 true = [[9, 10], [10, 18], [15, 18]] := rfl
  have hn1_8 : isNormCNF [[9, 10], [10, 18], [15, 18]] = true := rfl
  have hr0_9 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 18], [15, 18]] 9 false = [[8], [10], [15, 18]] := rfl
  have hn0_9 : isNormCNF [[8], [10], [15, 18]] = true := rfl
  have hr1_9 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 18], [15, 18]] 9 true = [[8, 15], [10, 18], [15, 18]] := rfl
  have hr0_10 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 18], [15, 18]] 10 false = [[9], [18], [8, 15]] := rfl
  have hn0_10 : isNormCNF [[9], [18], [8, 15]] = true := rfl
  have hr1_10 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 18], [15, 18]] 10 true = [[8, 9], [8, 15], [15, 18]] := rfl
  have hn1_10 : isNormCNF [[8, 9], [8, 15], [15, 18]] = true := rfl
  have hr0_15 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 18], [15, 18]] 15 false = [[8], [18], [9, 10]] := rfl
  have hn0_15 : isNormCNF [[8], [18], [9, 10]] = true := rfl
  have hr1_15 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 18], [15, 18]] 15 true = [[8, 9], [9, 10], [10, 18]] := rfl
  have hn1_15 : isNormCNF [[8, 9], [9, 10], [10, 18]] = true := rfl
  have hr0_18 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 18], [15, 18]] 18 false = [[10], [15], [8, 9]] := rfl
  have hn0_18 : isNormCNF [[10], [15], [8, 9]] = true := rfl
  have hr1_18 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 18], [15, 18]] 18 true = [[8, 9], [8, 15], [9, 10]] := rfl
  have hn1_18 : isNormCNF [[8, 9], [8, 15], [9, 10]] = true := rfl
  cnf_first_gate (vs := [8, 9, 10, 15, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_379 rfl (le_of_ble rfl) s_M8_rng_p_0) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_0) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_373) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_0)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_381 rfl (le_of_ble rfl) s_M8_rng_p_374) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_374) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_373) (fg_km2_d2 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_374)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_860 rfl (le_of_ble rfl) s_M8_rng_p_858) (fg_km2_d2 hn hn0_8 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_858) (fg_km1_d2 hn hn0_15 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_373) (fg_km2_d2 hn hn1_8 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_858)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_861 rfl (le_of_ble rfl) s_M8_rng_p_376) (fg_km2_d2 hn hn0_8 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_376) (fg_km1_d2 hn hn0_18 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_373) (fg_km2_d2 hn hn1_8 hr1_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_376)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_379 rfl (le_of_ble rfl) s_M8_rng_p_0) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_374) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_0) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_0)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_9 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_379 rfl (le_of_ble rfl) s_M8_rng_p_0) (fg_km2_d2 hn hn0_9 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_858) (fg_km1_d2 hn hn0_15 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_0) (fg_km1_d2 hn hn1_15 hr1_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_0)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_9 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_379 rfl (le_of_ble rfl) s_M8_rng_p_0) (fg_km2_d2 hn hn0_9 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_376) (fg_km1_d2 hn hn0_18 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_0) (fg_km1_d2 hn hn1_18 hr1_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_0)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_860 rfl (le_of_ble rfl) s_M8_rng_p_858) (fg_km2_d2 hn hn0_10 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_858) (fg_km1_d2 hn hn0_15 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_374) (fg_km2_d2 hn hn1_10 hr1_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_858)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_10 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_381 rfl (le_of_ble rfl) s_M8_rng_p_374) (fg_km2_d2 hn hn0_10 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_376) (fg_km1_d2 hn hn0_18 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_374) (fg_km1_d2 hn hn1_18 hr1_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_374)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_15 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_860 rfl (le_of_ble rfl) s_M8_rng_p_858) (fg_km2_d2 hn hn0_15 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_376) (fg_km1_d2 hn hn0_18 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_858) (fg_km1_d2 hn hn1_18 hr1_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_858)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_M8_rng_p_863 : FcLB (evalCNF [[8, 9], [9, 10], [10, 18], [15, 18], [0, 8, 15]]) 8 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_862

theorem s_M8_rng_p_864 : FcLB (evalCNF [[9, 10], [10, 18], [15, 18], [0, 8, 15], [8, 9, 16]]) 9 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_863

theorem s_M8_rng_p_865 : FcLB (evalCNF [[9, 10], [15, 18], [0, 8, 15], [8, 9, 16], [10, 11, 18]]) 10 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_864

theorem s_M8_rng_p_866 : FcLB (evalCNF [[15, 18], [0, 8, 15], [2, 9, 10], [8, 9, 16], [10, 11, 18]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_865

theorem s_M8_rng_p_867 : FcLB (evalCNF [[13], [15, 18], [0, 8, 15], [2, 9, 10], [8, 9, 16], [10, 11, 18]]) 12 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_866

theorem s_M8_rng_p_868 : FcLB (evalCNF [[0, 8], [13, 16], [2, 9, 10], [8, 9, 16]]) 8 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_728

theorem s_M8_rng_p_869 : FcLB (evalCNF [[0, 8], [10, 18], [13, 16], [2, 9, 10], [8, 9, 16]]) 9 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_868

theorem s_M8_rng_p_870 : FcLB (evalCNF [[0, 8], [13, 16], [2, 9, 10], [8, 9, 16], [10, 11, 18]]) 10 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_869

theorem s_M8_rng_p_871 : FcLB (evalCNF [[13, 16], [0, 8, 15], [2, 9, 10], [8, 9, 16], [10, 11, 18]]) 11 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_870

theorem s_M8_rng_p_872 : FcLB (evalCNF [[10], [8, 15], [8, 16], [13, 14], [13, 16], [14, 15, 18]]) 9 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_740

theorem s_M8_rng_p_873 : FcLB (evalCNF [[13], [8, 9], [8, 15], [9, 10], [10, 18], [14, 15, 18]]) 9 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_387

theorem s_M8_rng_p_874 : FcLB (evalCNF [[8, 15], [13, 14], [14, 15, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_875 : FcLB (evalCNF [[8, 15], [13, 14]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_684

theorem s_M8_rng_p_876 : FcLB (evalCNF [[18], [8, 15], [13, 14]]) 4 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_875

theorem s_M8_rng_p_877 : FcLB (evalCNF [[8, 15], [10, 18], [13, 14], [14, 15, 18]]) 7 :=
  cnf_f1_pair_cc (v1 := 10) (v2 := 13) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_874 s_M8_rng_p_50 s_M8_rng_p_876 s_M8_rng_p_60 s_M8_rng_p_64

theorem s_M8_rng_p_878 : FcLB (evalCNF [[8, 15], [10, 18], [13, 14], [13, 16], [14, 15, 18]]) 8 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_877

theorem s_M8_rng_p_879 : FcLB (evalCNF [[8, 15], [10, 18]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_643

theorem s_M8_rng_p_880 : FcLB (evalCNF [[14], [8, 15], [10, 18]]) 4 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_879

theorem s_M8_rng_p_881 : FcLB (evalCNF [[15], [13, 14]]) 2 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_289

theorem s_M8_rng_p_882 : FcLB (evalCNF [[8, 15], [13, 14]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_881

theorem s_M8_rng_p_883 : FcLB (evalCNF [[18], [8, 15], [13, 14]]) 4 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_882

theorem s_M8_rng_p_884 : FcLB (evalCNF [[14], [18], [8, 15]]) 3 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_380

theorem s_M8_rng_p_885 : FcLB (evalCNF [[8, 15], [10, 18], [13, 14], [14, 15, 18]]) 7 :=
  cnf_f1_pair_cc (v1 := 13) (v2 := 10) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_50 s_M8_rng_p_874 s_M8_rng_p_880 s_M8_rng_p_883 s_M8_rng_p_884

theorem s_M8_rng_p_886 : FcLB (evalCNF [[8, 15], [9, 10], [10, 18], [13, 14], [14, 15, 18]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_885

theorem s_M8_rng_p_887 : FcLB (evalCNF [[10, 18], [13, 14], [14, 15, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_888 : FcLB (evalCNF [[10, 18], [13, 14]]) 3 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_800

theorem s_M8_rng_p_889 : FcLB (evalCNF [[15], [10, 18], [13, 14]]) 4 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_888

theorem s_M8_rng_p_890 : FcLB (evalCNF [[14], [8, 15]]) 2 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_397

theorem s_M8_rng_p_891 : FcLB (evalCNF [[8, 15], [13, 14]]) 3 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_890

theorem s_M8_rng_p_892 : FcLB (evalCNF [[18], [8, 15], [13, 14]]) 4 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_891

theorem s_M8_rng_p_893 : FcLB (evalCNF [[15], [18], [13, 14]]) 3 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_482

theorem s_M8_rng_p_894 : FcLB (evalCNF [[8, 15], [10, 18], [13, 14], [14, 15, 18]]) 7 :=
  cnf_f1_pair_cc (v1 := 8) (v2 := 10) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_887 s_M8_rng_p_677 s_M8_rng_p_889 s_M8_rng_p_892 s_M8_rng_p_893

theorem s_M8_rng_p_895 : FcLB (evalCNF [[8, 15], [9, 10], [10, 18], [13, 14], [13, 16], [8, 9, 16], [14, 15, 18]]) 11 :=
  cnf_f1_pair_cc (v1 := 9) (v2 := 16) (a1 := true) (a2 := true)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_872 s_M8_rng_p_873 s_M8_rng_p_878 s_M8_rng_p_886 s_M8_rng_p_894

theorem s_M8_rng_p_896 : FcLB (evalCNF [[8, 15], [9, 10], [13, 14], [13, 16], [8, 9, 16], [10, 11, 18], [14, 15, 18]]) 12 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_895

theorem s_M8_rng_p_897 : FcLB (evalCNF [[8, 15], [13, 14], [13, 16], [2, 9, 10], [8, 9, 16], [10, 11, 18], [14, 15, 18]]) 13 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_896

theorem s_M8_rng_p_898 : FcLB (evalCNF [[8, 9], [8, 15], [9, 10], [10, 18], [15, 18]]) 7 :=
  have hn : isNormCNF [[8, 9], [8, 15], [9, 10], [10, 18], [15, 18]] = true := rfl
  have hr0_8 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 18], [15, 18]] 8 false = [[9], [15], [10, 18]] := rfl
  have hn0_8 : isNormCNF [[9], [15], [10, 18]] = true := rfl
  have hr1_8 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 18], [15, 18]] 8 true = [[9, 10], [10, 18], [15, 18]] := rfl
  have hn1_8 : isNormCNF [[9, 10], [10, 18], [15, 18]] = true := rfl
  have hr0_9 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 18], [15, 18]] 9 false = [[8], [10], [15, 18]] := rfl
  have hn0_9 : isNormCNF [[8], [10], [15, 18]] = true := rfl
  have hr1_9 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 18], [15, 18]] 9 true = [[8, 15], [10, 18], [15, 18]] := rfl
  have hn1_9 : isNormCNF [[8, 15], [10, 18], [15, 18]] = true := rfl
  have hr0_10 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 18], [15, 18]] 10 false = [[9], [18], [8, 15]] := rfl
  have hn0_10 : isNormCNF [[9], [18], [8, 15]] = true := rfl
  have hr1_10 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 18], [15, 18]] 10 true = [[8, 9], [8, 15], [15, 18]] := rfl
  have hr0_15 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 18], [15, 18]] 15 false = [[8], [18], [9, 10]] := rfl
  have hn0_15 : isNormCNF [[8], [18], [9, 10]] = true := rfl
  have hr1_15 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 18], [15, 18]] 15 true = [[8, 9], [9, 10], [10, 18]] := rfl
  have hn1_15 : isNormCNF [[8, 9], [9, 10], [10, 18]] = true := rfl
  have hr0_18 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 18], [15, 18]] 18 false = [[10], [15], [8, 9]] := rfl
  have hn0_18 : isNormCNF [[10], [15], [8, 9]] = true := rfl
  have hr1_18 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 18], [15, 18]] 18 true = [[8, 9], [8, 15], [9, 10]] := rfl
  have hn1_18 : isNormCNF [[8, 9], [8, 15], [9, 10]] = true := rfl
  cnf_first_gate (vs := [8, 9, 10, 15, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_385 rfl (le_of_ble rfl) s_M8_rng_p_373) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_24) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_373) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_373)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_640 rfl (le_of_ble rfl) s_M8_rng_p_638) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_638) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_373) (fg_km2_d2 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_638)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_8 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_385 rfl (le_of_ble rfl) s_M8_rng_p_373) (fg_km2_d2 hn hn0_8 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_375) (fg_km1_d2 hn hn0_15 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_373) (fg_km1_d2 hn hn1_15 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_373)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_8 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_385 rfl (le_of_ble rfl) s_M8_rng_p_373) (fg_km2_d2 hn hn0_8 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_463) (fg_km1_d2 hn hn0_18 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_373) (fg_km1_d2 hn hn1_18 hr1_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_373)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_640 rfl (le_of_ble rfl) s_M8_rng_p_638) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_638) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_24) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_638)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_384 rfl (le_of_ble rfl) s_M8_rng_p_375) (fg_km2_d2 hn hn0_9 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_375) (fg_km1_d2 hn hn0_15 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_24) (fg_km2_d2 hn hn1_9 hr1_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_375)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_642 rfl (le_of_ble rfl) s_M8_rng_p_463) (fg_km2_d2 hn hn0_9 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_463) (fg_km1_d2 hn hn0_18 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_24) (fg_km2_d2 hn hn1_9 hr1_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_463)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_10 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_640 rfl (le_of_ble rfl) s_M8_rng_p_638) (fg_km2_d2 hn hn0_10 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_375) (fg_km1_d2 hn hn0_15 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_638) (fg_km1_d2 hn hn1_15 hr1_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_638)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_10 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_640 rfl (le_of_ble rfl) s_M8_rng_p_638) (fg_km2_d2 hn hn0_10 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_463) (fg_km1_d2 hn hn0_18 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_638) (fg_km1_d2 hn hn1_18 hr1_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_638)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_15 hr0_15 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_642 rfl (le_of_ble rfl) s_M8_rng_p_463) (fg_km2_d2 hn hn0_15 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_463) (fg_km1_d2 hn hn0_18 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_375) (fg_km2_d2 hn hn1_15 hr1_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_463)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_M8_rng_p_899 : FcLB (evalCNF [[8, 15], [9, 10], [10, 18], [15, 18], [8, 9, 16]]) 8 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_898

theorem s_M8_rng_p_900 : FcLB (evalCNF [[13], [8, 15], [9, 10], [10, 18], [15, 18], [8, 9, 16]]) 9 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_899

theorem s_M8_rng_p_901 : FcLB (evalCNF [[10], [8, 15], [13, 14], [13, 16], [14, 15], [8, 9, 16]]) 9 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_406

theorem s_M8_rng_p_902 : FcLB (evalCNF [[8, 15], [9, 10], [8, 9, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_903 : FcLB (evalCNF [[8, 15], [13, 16], [8, 9, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_904 : FcLB (evalCNF [[8, 15], [9, 10]]) 3 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_859

theorem s_M8_rng_p_905 : FcLB (evalCNF [[16], [8, 15], [9, 10]]) 4 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_904

theorem s_M8_rng_p_906 : FcLB (evalCNF [[8], [13, 16]]) 2 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_402

theorem s_M8_rng_p_907 : FcLB (evalCNF [[8, 15], [13, 16]]) 3 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_906

theorem s_M8_rng_p_908 : FcLB (evalCNF [[9], [8, 15], [13, 16]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_907

theorem s_M8_rng_p_909 : FcLB (evalCNF [[9], [16], [8, 15]]) 3 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_639

theorem s_M8_rng_p_910 : FcLB (evalCNF [[8, 15], [9, 10], [13, 16], [8, 9, 16]]) 7 :=
  cnf_f1_pair_cc (v1 := 13) (v2 := 10) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_902 s_M8_rng_p_903 s_M8_rng_p_905 s_M8_rng_p_908 s_M8_rng_p_909

theorem s_M8_rng_p_911 : FcLB (evalCNF [[8, 15], [9, 10], [10, 18], [13, 16], [8, 9, 16]]) 8 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_910

theorem s_M8_rng_p_912 : FcLB (evalCNF [[8, 15], [13, 16]]) 3 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_664

theorem s_M8_rng_p_913 : FcLB (evalCNF [[9], [8, 15], [13, 16]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_912

theorem s_M8_rng_p_914 : FcLB (evalCNF [[8], [9, 10]]) 2 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_382

theorem s_M8_rng_p_915 : FcLB (evalCNF [[8, 15], [9, 10]]) 3 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_914

theorem s_M8_rng_p_916 : FcLB (evalCNF [[16], [8, 15], [9, 10]]) 4 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_915

theorem s_M8_rng_p_917 : FcLB (evalCNF [[9], [16], [8, 15]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_398

theorem s_M8_rng_p_918 : FcLB (evalCNF [[8, 15], [9, 10], [13, 16], [8, 9, 16]]) 7 :=
  cnf_f1_pair_cc (v1 := 10) (v2 := 13) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_903 s_M8_rng_p_902 s_M8_rng_p_913 s_M8_rng_p_916 s_M8_rng_p_917

theorem s_M8_rng_p_919 : FcLB (evalCNF [[8, 15], [9, 10], [13, 14], [13, 16], [8, 9, 16]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_918

theorem s_M8_rng_p_920 : FcLB (evalCNF [[8, 15], [9, 10], [8, 9, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_921 : FcLB (evalCNF [[9], [8, 15]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_62

theorem s_M8_rng_p_922 : FcLB (evalCNF [[8, 15], [9, 10]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_921

theorem s_M8_rng_p_923 : FcLB (evalCNF [[16], [8, 15], [9, 10]]) 4 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_922

theorem s_M8_rng_p_924 : FcLB (evalCNF [[8, 15], [9, 10], [13, 16], [8, 9, 16]]) 7 :=
  cnf_f1_pair_cc (v1 := 15) (v2 := 13) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_821 s_M8_rng_p_920 s_M8_rng_p_824 s_M8_rng_p_923 s_M8_rng_p_827

theorem s_M8_rng_p_925 : FcLB (evalCNF [[8, 15], [9, 10], [10, 18], [13, 14], [13, 16], [8, 9, 16], [14, 15, 18]]) 11 :=
  cnf_f1_pair_cc (v1 := 14) (v2 := 18) (a1 := true) (a2 := true)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_900 s_M8_rng_p_901 s_M8_rng_p_911 s_M8_rng_p_919 s_M8_rng_p_924

theorem s_M8_rng_p_926 : FcLB (evalCNF [[9, 10], [10, 18], [13, 14], [13, 16], [0, 8, 15], [8, 9, 16], [14, 15, 18]]) 12 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_925

theorem s_M8_rng_p_927 : FcLB (evalCNF [[10, 18], [13, 14], [13, 16], [0, 8, 15], [2, 9, 10], [8, 9, 16], [14, 15, 18]]) 13 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_926

theorem s_M8_rng_p_928 : FcLB (evalCNF [[8, 15], [10, 18], [14, 15, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_929 : FcLB (evalCNF [[18], [8, 15]]) 2 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_397

theorem s_M8_rng_p_930 : FcLB (evalCNF [[8, 15], [10, 18]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_929

theorem s_M8_rng_p_931 : FcLB (evalCNF [[14], [8, 15], [10, 18]]) 4 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_930

theorem s_M8_rng_p_932 : FcLB (evalCNF [[8, 15], [10, 18], [13, 14], [14, 15, 18]]) 7 :=
  cnf_f1_pair_cc (v1 := 8) (v2 := 13) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_794 s_M8_rng_p_928 s_M8_rng_p_797 s_M8_rng_p_931 s_M8_rng_p_801

theorem s_M8_rng_p_933 : FcLB (evalCNF [[8, 15], [9, 10], [10, 18], [13, 14], [13, 16], [8, 9, 16], [14, 15, 18]]) 11 :=
  cnf_f1_pair_cc (v1 := 16) (v2 := 9) (a1 := true) (a2 := true)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_873 s_M8_rng_p_872 s_M8_rng_p_886 s_M8_rng_p_878 s_M8_rng_p_932

theorem s_M8_rng_p_934 : FcLB (evalCNF [[9, 10], [10, 18], [13, 14], [13, 16], [0, 8, 15], [8, 9, 16], [14, 15, 18]]) 12 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_933

theorem s_M8_rng_p_935 : FcLB (evalCNF [[9, 10], [13, 14], [13, 16], [0, 8, 15], [8, 9, 16], [10, 11, 18], [14, 15, 18]]) 13 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_934

set_option maxHeartbeats 4000000 in
theorem s_M8_rng_p_936 : FcLB (evalCNF [[13, 14], [13, 16], [0, 8, 15], [2, 9, 10], [8, 9, 16], [10, 11, 18], [14, 15, 18]]) 15 :=
  have hn : isNormCNF [[13, 14], [13, 16], [0, 8, 15], [2, 9, 10], [8, 9, 16], [10, 11, 18], [14, 15, 18]] = true := rfl
  have hr0_0 : restrictCNF [[13, 14], [13, 16], [0, 8, 15], [2, 9, 10], [8, 9, 16], [10, 11, 18], [14, 15, 18]] 0 false = [[8, 15], [13, 14], [13, 16], [2, 9, 10], [8, 9, 16], [10, 11, 18], [14, 15, 18]] := rfl
  have hn0_0 : isNormCNF [[8, 15], [13, 14], [13, 16], [2, 9, 10], [8, 9, 16], [10, 11, 18], [14, 15, 18]] = true := rfl
  have hr1_0 : restrictCNF [[13, 14], [13, 16], [0, 8, 15], [2, 9, 10], [8, 9, 16], [10, 11, 18], [14, 15, 18]] 0 true = [[13, 14], [13, 16], [2, 9, 10], [8, 9, 16], [10, 11, 18], [14, 15, 18]] := rfl
  have hn1_0 : isNormCNF [[13, 14], [13, 16], [2, 9, 10], [8, 9, 16], [10, 11, 18], [14, 15, 18]] = true := rfl
  have hr0_2 : restrictCNF [[13, 14], [13, 16], [0, 8, 15], [2, 9, 10], [8, 9, 16], [10, 11, 18], [14, 15, 18]] 2 false = [[9, 10], [13, 14], [13, 16], [0, 8, 15], [8, 9, 16], [10, 11, 18], [14, 15, 18]] := rfl
  have hn0_2 : isNormCNF [[9, 10], [13, 14], [13, 16], [0, 8, 15], [8, 9, 16], [10, 11, 18], [14, 15, 18]] = true := rfl
  have hr1_2 : restrictCNF [[13, 14], [13, 16], [0, 8, 15], [2, 9, 10], [8, 9, 16], [10, 11, 18], [14, 15, 18]] 2 true = [[13, 14], [13, 16], [0, 8, 15], [8, 9, 16], [10, 11, 18], [14, 15, 18]] := rfl
  have hn1_2 : isNormCNF [[13, 14], [13, 16], [0, 8, 15], [8, 9, 16], [10, 11, 18], [14, 15, 18]] = true := rfl
  have hr0_8 : restrictCNF [[13, 14], [13, 16], [0, 8, 15], [2, 9, 10], [8, 9, 16], [10, 11, 18], [14, 15, 18]] 8 false = [[0, 15], [9, 16], [13, 14], [13, 16], [2, 9, 10], [10, 11, 18], [14, 15, 18]] := rfl
  have hn0_8 : isNormCNF [[0, 15], [9, 16], [13, 14], [13, 16], [2, 9, 10], [10, 11, 18], [14, 15, 18]] = true := rfl
  have hr1_8 : restrictCNF [[13, 14], [13, 16], [0, 8, 15], [2, 9, 10], [8, 9, 16], [10, 11, 18], [14, 15, 18]] 8 true = [[13, 14], [13, 16], [2, 9, 10], [10, 11, 18], [14, 15, 18]] := rfl
  have hn1_8 : isNormCNF [[13, 14], [13, 16], [2, 9, 10], [10, 11, 18], [14, 15, 18]] = true := rfl
  have hr0_9 : restrictCNF [[13, 14], [13, 16], [0, 8, 15], [2, 9, 10], [8, 9, 16], [10, 11, 18], [14, 15, 18]] 9 false = [[2, 10], [8, 16], [13, 14], [13, 16], [0, 8, 15], [10, 11, 18], [14, 15, 18]] := rfl
  have hn0_9 : isNormCNF [[2, 10], [8, 16], [13, 14], [13, 16], [0, 8, 15], [10, 11, 18], [14, 15, 18]] = true := rfl
  have hr1_9 : restrictCNF [[13, 14], [13, 16], [0, 8, 15], [2, 9, 10], [8, 9, 16], [10, 11, 18], [14, 15, 18]] 9 true = [[13, 14], [13, 16], [0, 8, 15], [10, 11, 18], [14, 15, 18]] := rfl
  have hn1_9 : isNormCNF [[13, 14], [13, 16], [0, 8, 15], [10, 11, 18], [14, 15, 18]] = true := rfl
  have hr0_10 : restrictCNF [[13, 14], [13, 16], [0, 8, 15], [2, 9, 10], [8, 9, 16], [10, 11, 18], [14, 15, 18]] 10 false = [[2, 9], [11, 18], [13, 14], [13, 16], [0, 8, 15], [8, 9, 16], [14, 15, 18]] := rfl
  have hn0_10 : isNormCNF [[2, 9], [11, 18], [13, 14], [13, 16], [0, 8, 15], [8, 9, 16], [14, 15, 18]] = true := rfl
  have hr1_10 : restrictCNF [[13, 14], [13, 16], [0, 8, 15], [2, 9, 10], [8, 9, 16], [10, 11, 18], [14, 15, 18]] 10 true = [[13, 14], [13, 16], [0, 8, 15], [8, 9, 16], [14, 15, 18]] := rfl
  have hn1_10 : isNormCNF [[13, 14], [13, 16], [0, 8, 15], [8, 9, 16], [14, 15, 18]] = true := rfl
  have hr0_11 : restrictCNF [[13, 14], [13, 16], [0, 8, 15], [2, 9, 10], [8, 9, 16], [10, 11, 18], [14, 15, 18]] 11 false = [[10, 18], [13, 14], [13, 16], [0, 8, 15], [2, 9, 10], [8, 9, 16], [14, 15, 18]] := rfl
  have hn0_11 : isNormCNF [[10, 18], [13, 14], [13, 16], [0, 8, 15], [2, 9, 10], [8, 9, 16], [14, 15, 18]] = true := rfl
  have hr1_11 : restrictCNF [[13, 14], [13, 16], [0, 8, 15], [2, 9, 10], [8, 9, 16], [10, 11, 18], [14, 15, 18]] 11 true = [[13, 14], [13, 16], [0, 8, 15], [2, 9, 10], [8, 9, 16], [14, 15, 18]] := rfl
  have hn1_11 : isNormCNF [[13, 14], [13, 16], [0, 8, 15], [2, 9, 10], [8, 9, 16], [14, 15, 18]] = true := rfl
  have hr0_13 : restrictCNF [[13, 14], [13, 16], [0, 8, 15], [2, 9, 10], [8, 9, 16], [10, 11, 18], [14, 15, 18]] 13 false = [[14], [16], [0, 8, 15], [2, 9, 10], [10, 11, 18]] := rfl
  have hn0_13 : isNormCNF [[14], [16], [0, 8, 15], [2, 9, 10], [10, 11, 18]] = true := rfl
  have hr1_13 : restrictCNF [[13, 14], [13, 16], [0, 8, 15], [2, 9, 10], [8, 9, 16], [10, 11, 18], [14, 15, 18]] 13 true = [[0, 8, 15], [2, 9, 10], [8, 9, 16], [10, 11, 18], [14, 15, 18]] := rfl
  have hn1_13 : isNormCNF [[0, 8, 15], [2, 9, 10], [8, 9, 16], [10, 11, 18], [14, 15, 18]] = true := rfl
  have hr0_14 : restrictCNF [[13, 14], [13, 16], [0, 8, 15], [2, 9, 10], [8, 9, 16], [10, 11, 18], [14, 15, 18]] 14 false = [[13], [15, 18], [0, 8, 15], [2, 9, 10], [8, 9, 16], [10, 11, 18]] := rfl
  have hn0_14 : isNormCNF [[13], [15, 18], [0, 8, 15], [2, 9, 10], [8, 9, 16], [10, 11, 18]] = true := rfl
  have hr1_14 : restrictCNF [[13, 14], [13, 16], [0, 8, 15], [2, 9, 10], [8, 9, 16], [10, 11, 18], [14, 15, 18]] 14 true = [[13, 16], [0, 8, 15], [2, 9, 10], [8, 9, 16], [10, 11, 18]] := rfl
  have hn1_14 : isNormCNF [[13, 16], [0, 8, 15], [2, 9, 10], [8, 9, 16], [10, 11, 18]] = true := rfl
  have hr0_15 : restrictCNF [[13, 14], [13, 16], [0, 8, 15], [2, 9, 10], [8, 9, 16], [10, 11, 18], [14, 15, 18]] 15 false = [[0, 8], [13, 14], [13, 16], [14, 18], [2, 9, 10], [8, 9, 16], [10, 11, 18]] := rfl
  have hr1_15 : restrictCNF [[13, 14], [13, 16], [0, 8, 15], [2, 9, 10], [8, 9, 16], [10, 11, 18], [14, 15, 18]] 15 true = [[13, 14], [13, 16], [2, 9, 10], [8, 9, 16], [10, 11, 18]] := rfl
  have hn1_15 : isNormCNF [[13, 14], [13, 16], [2, 9, 10], [8, 9, 16], [10, 11, 18]] = true := rfl
  have hr0_16 : restrictCNF [[13, 14], [13, 16], [0, 8, 15], [2, 9, 10], [8, 9, 16], [10, 11, 18], [14, 15, 18]] 16 false = [[13], [8, 9], [0, 8, 15], [2, 9, 10], [10, 11, 18], [14, 15, 18]] := rfl
  have hn0_16 : isNormCNF [[13], [8, 9], [0, 8, 15], [2, 9, 10], [10, 11, 18], [14, 15, 18]] = true := rfl
  have hr1_16 : restrictCNF [[13, 14], [13, 16], [0, 8, 15], [2, 9, 10], [8, 9, 16], [10, 11, 18], [14, 15, 18]] 16 true = [[13, 14], [0, 8, 15], [2, 9, 10], [10, 11, 18], [14, 15, 18]] := rfl
  have hn1_16 : isNormCNF [[13, 14], [0, 8, 15], [2, 9, 10], [10, 11, 18], [14, 15, 18]] = true := rfl
  have hr0_18 : restrictCNF [[13, 14], [13, 16], [0, 8, 15], [2, 9, 10], [8, 9, 16], [10, 11, 18], [14, 15, 18]] 18 false = [[10, 11], [13, 14], [13, 16], [14, 15], [0, 8, 15], [2, 9, 10], [8, 9, 16]] := rfl
  have hn0_18 : isNormCNF [[10, 11], [13, 14], [13, 16], [14, 15], [0, 8, 15], [2, 9, 10], [8, 9, 16]] = true := rfl
  have hr1_18 : restrictCNF [[13, 14], [13, 16], [0, 8, 15], [2, 9, 10], [8, 9, 16], [10, 11, 18], [14, 15, 18]] 18 true = [[13, 14], [13, 16], [0, 8, 15], [2, 9, 10], [8, 9, 16]] := rfl
  have hn1_18 : isNormCNF [[13, 14], [13, 16], [0, 8, 15], [2, 9, 10], [8, 9, 16]] = true := rfl
  cnf_first_gate (vs := [0, 2, 8, 9, 10, 11, 13, 14, 15, 16, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_M8_rng_p_897) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_M8_rng_p_897) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_M8_rng_p_854) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_M8_rng_p_854)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rng_p_807) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_M8_rng_p_897) (fg_km2_d2 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rng_p_807) (fg_km4 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rng_p_807)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_817) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_897) (fg_km2_d2 hn hn1_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_817) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_854)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_790) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_897) (fg_km2_d2 hn hn1_0 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_790) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_854)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_927) (fg_km2_d2 hn hn0_0 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_855) (fg_km2_d2 hn hn1_0 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_927) (fg_km2_d2 hn hn1_0 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_855)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_897) (fg_km2_d2 hn hn0_0 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_653) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_854) (fg_km2_d2 hn hn1_0 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_653)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_867) (fg_km1_d2 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_897) (fg_km2_d2 hn hn1_0 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_867) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_854)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_833) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_M8_rng_p_897) (fg_km2_d2 hn hn1_0 hr1_0 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_833) (fg_km4 hn hn1_0 hr1_0 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_833)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_849) (fg_km1_d2 hn hn1_16 hr0_0 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_897) (fg_km2_d2 hn hn1_0 hr1_0 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_849) (fg_km1_d2 hn hn1_16 hr1_0 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_854)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_812) (fg_km1_d2 hn hn1_18 hr0_0 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_897) (fg_km2_d2 hn hn1_0 hr1_0 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_812) (fg_km1_d2 hn hn1_18 hr1_0 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_854)) forall_mem_nil)))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rng_p_807) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_M8_rng_p_935) (fg_km2_d2 hn hn1_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rng_p_807) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_M8_rng_p_857)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_817) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_M8_rng_p_935) (fg_km2_d2 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_817) (fg_km4 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_817)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_790) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_M8_rng_p_935) (fg_km2_d2 hn hn1_2 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_790) (fg_km4 hn hn1_2 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_790)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_927) (fg_km2_d2 hn hn0_2 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_855) (fg_km2_d2 hn hn1_2 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_927) (fg_km2_d2 hn hn1_2 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_855)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_935) (fg_km2_d2 hn hn0_2 hr0_2 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_653) (fg_km1_d2 hn hn0_13 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_857) (fg_km2_d2 hn hn1_2 hr1_2 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_653)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_867) (fg_km1_d2 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_935) (fg_km2_d2 hn hn1_2 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_867) (fg_km1_d2 hn hn1_14 hr1_2 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_857)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_833) (fg_km1_d2 hn hn1_15 hr0_2 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_935) (fg_km2_d2 hn hn1_2 hr1_2 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_833) (fg_km1_d2 hn hn1_15 hr1_2 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_857)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_849) (fg_km1_d2 hn hn1_16 hr0_2 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_935) (fg_km2_d2 hn hn1_2 hr1_2 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_849) (fg_km1_d2 hn hn1_16 hr1_2 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_857)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_812) (fg_km1_d2 hn hn1_18 hr0_2 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_935) (fg_km2_d2 hn hn1_2 hr1_2 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_812) (fg_km1_d2 hn hn1_18 hr1_2 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_857)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_817) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_807) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_817) (fg_km4 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_817)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_807) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_807) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_790) (fg_km3 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_807)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_807) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_807) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_927) (fg_km2_d2 hn hn1_8 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_855)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_807) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_807) (fg_km3 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_807) (fg_km2_d2 hn hn1_8 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_653)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_807) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_807) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_867) (fg_km3 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_807)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_833) (fg_km1_d2 hn hn1_15 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_807) (fg_km2_d2 hn hn1_8 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_833) (fg_km4 hn hn1_8 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_833)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_807) (fg_km1_d2 hn hn1_16 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_807) (fg_km2_d2 hn hn1_8 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_849) (fg_km3 hn hn1_16 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_807)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_807) (fg_km1_d2 hn hn1_18 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_807) (fg_km2_d2 hn hn1_8 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_812) (fg_km3 hn hn1_18 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_807)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_817) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_817) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_790) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_817)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_817) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_817) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_927) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_855)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_817) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_817) (fg_km3 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_817) (fg_km2_d2 hn hn1_9 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_653)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_817) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_817) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_867) (fg_km3 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_817)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_833) (fg_km1_d2 hn hn1_15 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_817) (fg_km2_d2 hn hn1_9 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_833) (fg_km4 hn hn1_9 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_833)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_817) (fg_km1_d2 hn hn1_16 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_817) (fg_km2_d2 hn hn1_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_849) (fg_km3 hn hn1_16 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_817)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_817) (fg_km1_d2 hn hn1_18 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_817) (fg_km2_d2 hn hn1_9 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_812) (fg_km3 hn hn1_18 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_817)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_927) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_855) (fg_km2_d1 hn hr0_11 rfl (le_of_ble rfl) s_M8_rng_p_927) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_790)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_790) (fg_km2_d2 hn hn0_10 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_653) (fg_km3 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_790) (fg_km2_d2 hn hn1_10 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_653)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_867) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_790) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_867) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_790)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_833) (fg_km1_d2 hn hn1_15 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_790) (fg_km2_d2 hn hn1_10 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_833) (fg_km4 hn hn1_10 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_833)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_849) (fg_km1_d2 hn hn1_16 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_790) (fg_km2_d2 hn hn1_10 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_849) (fg_km3 hn hn1_16 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_790)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_812) (fg_km1_d2 hn hn1_18 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_790) (fg_km2_d2 hn hn1_10 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_812) (fg_km4 hn hn1_10 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_812)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_927) (fg_km2_d2 hn hn0_11 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_653) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_855) (fg_km2_d2 hn hn1_11 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_653)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_867) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_927) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_867) (fg_km1_d2 hn hn1_14 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_855)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_833) (fg_km1_d2 hn hn1_15 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_927) (fg_km2_d2 hn hn1_11 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_833) (fg_km1_d2 hn hn1_15 hr1_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_855)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_849) (fg_km1_d2 hn hn1_16 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_927) (fg_km2_d2 hn hn1_11 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_849) (fg_km1_d2 hn hn1_16 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_855)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_927) (fg_km1_d1 hn hr0_11 rfl (le_of_ble rfl) s_M8_rng_p_927) (fg_km1_d2 hn hn0_18 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_855) (fg_km4 hn hn1_11 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_812)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_867) (fg_km6 hn hn0_13 hr0_13 hr1_14 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_871 rfl (le_of_ble rfl) s_M8_rng_p_867) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_653) (fg_km1_d2 hn hn1_14 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_653)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_833) (fg_km4 hn hn0_13 hr0_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_833) (fg_km2_d2 hn hn1_13 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_833) (fg_km1_d2 hn hn1_15 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_653)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_849) (fg_km6 hn hn0_13 hr0_13 hr1_16 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_848 rfl (le_of_ble rfl) s_M8_rng_p_849) (fg_km2_d2 hn hn1_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_849) (fg_km1_d2 hn hn1_16 hr1_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_653)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_812) (fg_km4 hn hn0_13 hr0_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_812) (fg_km1_d2 hn hn0_18 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_653) (fg_km1_d2 hn hn1_18 hr1_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_653)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_833) (fg_km1_d2 hn hn1_15 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_867) (fg_km2_d2 hn hn1_14 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_833) (fg_km4 hn hn1_14 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_833)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_849) (fg_km1_d2 hn hn1_16 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_867) (fg_km2_d2 hn hn1_14 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_849) (fg_km6 hn hn1_14 hr1_14 hr1_16 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_848 rfl (le_of_ble rfl) s_M8_rng_p_849)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_867) (fg_km1_d2 hn hn1_18 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_867) (fg_km2_d2 hn hn1_14 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_812) (fg_km4 hn hn1_14 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_812)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_833) (fg_km1_d2 hn hn1_16 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_833) (fg_km2_d2 hn hn1_15 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_849) (fg_km3 hn hn1_16 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_833)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_833) (fg_km1_d2 hn hn1_18 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_833) (fg_km2_d2 hn hn1_15 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_812) (fg_km3 hn hn1_18 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_833)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_849) (fg_km1_d2 hn hn1_18 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_849) (fg_km2_d2 hn hn1_16 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_812) (fg_km4 hn hn1_16 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_812)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rng_p_937 : FcLB (evalCNF [[13, 14], [0, 8, 15], [2, 9, 10], [8, 9, 16], [10, 11, 18], [12, 13, 16], [14, 15, 18]]) 16 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_936

theorem s_M8_rng_p_938 : FcLB (evalCNF [[13, 14], [0, 8, 15], [2, 9, 10], [4, 11, 12], [8, 9, 16], [10, 11, 18], [12, 13, 16], [14, 15, 18]]) 18 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_636 s_M8_rng_p_937

theorem s_M8_rng_p_939 : FcLB (evalCNF [[0, 8, 15], [2, 9, 10], [4, 11, 12], [6, 13, 14], [8, 9, 16], [10, 11, 18], [12, 13, 16], [14, 15, 18]]) 19 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_938

theorem s_M8_rng_p_940 : FcLB (evalCNF [[10, 17], [10, 18], [13, 16], [13, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_941 : FcLB (evalCNF [[8, 16], [10, 17], [10, 18], [13, 16], [13, 17]]) 7 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_33 s_M8_rng_p_940

theorem s_M8_rng_p_942 : FcLB (evalCNF [[8, 15], [8, 16], [15, 18]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_943 : FcLB (evalCNF [[13], [8, 15], [8, 16], [15, 18]]) 5 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_942

theorem s_M8_rng_p_944 : FcLB (evalCNF [[8, 15], [8, 16], [13, 16], [15, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_945 : FcLB (evalCNF [[8, 15], [8, 16], [13, 16], [13, 17], [15, 18]]) 7 :=
  cnf_split2 (v := 17) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_943 s_M8_rng_p_944

theorem s_M8_rng_p_946 : FcLB (evalCNF [[10, 17], [10, 18], [13, 17], [15, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_947 : FcLB (evalCNF [[10, 17], [10, 18], [13, 16], [13, 17], [15, 18]]) 7 :=
  cnf_split2 (v := 16) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_38 s_M8_rng_p_946

theorem s_M8_rng_p_948 : FcLB (evalCNF [[10, 17], [10, 18], [15, 18]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_949 : FcLB (evalCNF [[8], [10, 17], [10, 18], [15, 18]]) 5 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_948

theorem s_M8_rng_p_950 : FcLB (evalCNF [[8, 15], [10, 17], [10, 18], [15, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_951 : FcLB (evalCNF [[8, 15], [8, 16], [10, 17], [10, 18], [15, 18]]) 7 :=
  cnf_split2 (v := 16) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_949 s_M8_rng_p_950

theorem s_M8_rng_p_952 : FcLB (evalCNF [[18], [8, 15], [8, 16], [13, 16]]) 5 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_734

theorem s_M8_rng_p_953 : FcLB (evalCNF [[8, 15], [8, 16], [13, 16], [15, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_954 : FcLB (evalCNF [[8, 15], [8, 16], [10, 18], [13, 16], [15, 18]]) 7 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_952 s_M8_rng_p_953

theorem s_M8_rng_p_955 : FcLB (evalCNF [[16], [8, 15], [10, 18], [15, 18]]) 5 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_0

theorem s_M8_rng_p_956 : FcLB (evalCNF [[16], [17], [8, 15], [10, 18], [15, 18]]) 6 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_955

theorem s_M8_rng_p_957 : FcLB (evalCNF [[13], [10, 17], [10, 18], [15, 18]]) 5 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_948

theorem s_M8_rng_p_958 : FcLB (evalCNF [[8], [13], [10, 17], [10, 18], [15, 18]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_957

theorem s_M8_rng_p_959 : FcLB (evalCNF [[17], [18], [8, 15], [8, 16], [13, 16]]) 6 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_952

theorem s_M8_rng_p_960 : FcLB (evalCNF [[10], [15], [8, 16], [13, 16], [13, 17]]) 6 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_17

theorem s_M8_rng_p_961 : FcLB (evalCNF [[8, 15], [8, 16], [10, 17], [10, 18], [13, 16], [13, 17], [15, 18]]) 10 :=
  have hn : isNormCNF [[8, 15], [8, 16], [10, 17], [10, 18], [13, 16], [13, 17], [15, 18]] = true := rfl
  have hr0_8 : restrictCNF [[8, 15], [8, 16], [10, 17], [10, 18], [13, 16], [13, 17], [15, 18]] 8 false = [[15], [16], [10, 17], [10, 18], [13, 17]] := rfl
  have hn0_8 : isNormCNF [[15], [16], [10, 17], [10, 18], [13, 17]] = true := rfl
  have hr1_8 : restrictCNF [[8, 15], [8, 16], [10, 17], [10, 18], [13, 16], [13, 17], [15, 18]] 8 true = [[10, 17], [10, 18], [13, 16], [13, 17], [15, 18]] := rfl
  have hn1_8 : isNormCNF [[10, 17], [10, 18], [13, 16], [13, 17], [15, 18]] = true := rfl
  have hr0_10 : restrictCNF [[8, 15], [8, 16], [10, 17], [10, 18], [13, 16], [13, 17], [15, 18]] 10 false = [[17], [18], [8, 15], [8, 16], [13, 16]] := rfl
  have hn0_10 : isNormCNF [[17], [18], [8, 15], [8, 16], [13, 16]] = true := rfl
  have hr1_10 : restrictCNF [[8, 15], [8, 16], [10, 17], [10, 18], [13, 16], [13, 17], [15, 18]] 10 true = [[8, 15], [8, 16], [13, 16], [13, 17], [15, 18]] := rfl
  have hr0_13 : restrictCNF [[8, 15], [8, 16], [10, 17], [10, 18], [13, 16], [13, 17], [15, 18]] 13 false = [[16], [17], [8, 15], [10, 18], [15, 18]] := rfl
  have hn0_13 : isNormCNF [[16], [17], [8, 15], [10, 18], [15, 18]] = true := rfl
  have hr1_13 : restrictCNF [[8, 15], [8, 16], [10, 17], [10, 18], [13, 16], [13, 17], [15, 18]] 13 true = [[8, 15], [8, 16], [10, 17], [10, 18], [15, 18]] := rfl
  have hn1_13 : isNormCNF [[8, 15], [8, 16], [10, 17], [10, 18], [15, 18]] = true := rfl
  have hr0_15 : restrictCNF [[8, 15], [8, 16], [10, 17], [10, 18], [13, 16], [13, 17], [15, 18]] 15 false = [[8], [18], [10, 17], [13, 16], [13, 17]] := rfl
  have hn0_15 : isNormCNF [[8], [18], [10, 17], [13, 16], [13, 17]] = true := rfl
  have hr1_15 : restrictCNF [[8, 15], [8, 16], [10, 17], [10, 18], [13, 16], [13, 17], [15, 18]] 15 true = [[8, 16], [10, 17], [10, 18], [13, 16], [13, 17]] := rfl
  have hn1_15 : isNormCNF [[8, 16], [10, 17], [10, 18], [13, 16], [13, 17]] = true := rfl
  have hr0_16 : restrictCNF [[8, 15], [8, 16], [10, 17], [10, 18], [13, 16], [13, 17], [15, 18]] 16 false = [[8], [13], [10, 17], [10, 18], [15, 18]] := rfl
  have hn0_16 : isNormCNF [[8], [13], [10, 17], [10, 18], [15, 18]] = true := rfl
  have hr1_16 : restrictCNF [[8, 15], [8, 16], [10, 17], [10, 18], [13, 16], [13, 17], [15, 18]] 16 true = [[8, 15], [10, 17], [10, 18], [13, 17], [15, 18]] := rfl
  have hn1_16 : isNormCNF [[8, 15], [10, 17], [10, 18], [13, 17], [15, 18]] = true := rfl
  have hr0_17 : restrictCNF [[8, 15], [8, 16], [10, 17], [10, 18], [13, 16], [13, 17], [15, 18]] 17 false = [[10], [13], [8, 15], [8, 16], [15, 18]] := rfl
  have hn0_17 : isNormCNF [[10], [13], [8, 15], [8, 16], [15, 18]] = true := rfl
  have hr1_17 : restrictCNF [[8, 15], [8, 16], [10, 17], [10, 18], [13, 16], [13, 17], [15, 18]] 17 true = [[8, 15], [8, 16], [10, 18], [13, 16], [15, 18]] := rfl
  have hn1_17 : isNormCNF [[8, 15], [8, 16], [10, 18], [13, 16], [15, 18]] = true := rfl
  have hr0_18 : restrictCNF [[8, 15], [8, 16], [10, 17], [10, 18], [13, 16], [13, 17], [15, 18]] 18 false = [[10], [15], [8, 16], [13, 16], [13, 17]] := rfl
  have hn0_18 : isNormCNF [[10], [15], [8, 16], [13, 16], [13, 17]] = true := rfl
  have hr1_18 : restrictCNF [[8, 15], [8, 16], [10, 17], [10, 18], [13, 16], [13, 17], [15, 18]] 18 true = [[8, 15], [8, 16], [10, 17], [13, 16], [13, 17]] := rfl
  have hn1_18 : isNormCNF [[8, 15], [8, 16], [10, 17], [13, 16], [13, 17]] = true := rfl
  cnf_first_gate (vs := [8, 10, 13, 15, 16, 17, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_959 rfl (le_of_ble rfl) s_M8_rng_p_945) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_945) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_947) (fg_km2_d2 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_945)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_956 rfl (le_of_ble rfl) s_M8_rng_p_951) (fg_km2_d2 hn hn0_8 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_951) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_947) (fg_km2_d2 hn hn1_8 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_951)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_36 rfl (le_of_ble rfl) s_M8_rng_p_941) (fg_km2_d2 hn hn0_8 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_941) (fg_km1_d2 hn hn0_15 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_947) (fg_km2_d2 hn hn1_8 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_941)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_958 rfl (le_of_ble rfl) s_M8_rng_p_3) (fg_km2_d2 hn hn0_8 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_3) (fg_km1_d2 hn hn0_16 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_947) (fg_km2_d2 hn hn1_8 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_3)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_8 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_34 rfl (le_of_ble rfl) s_M8_rng_p_947) (fg_km2_d2 hn hn0_8 hr0_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_954) (fg_km1_d2 hn hn0_17 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_947) (fg_km1_d2 hn hn1_17 hr1_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_947)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_960 rfl (le_of_ble rfl) s_M8_rng_p_7) (fg_km2_d2 hn hn0_8 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_7) (fg_km1_d2 hn hn0_18 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_947) (fg_km2_d2 hn hn1_8 hr1_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_7)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_959 rfl (le_of_ble rfl) s_M8_rng_p_945) (fg_km2_d2 hn hn0_10 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_951) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_945) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_945)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_10 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_959 rfl (le_of_ble rfl) s_M8_rng_p_945) (fg_km2_d2 hn hn0_10 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_941) (fg_km1_d2 hn hn0_15 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_945) (fg_km1_d2 hn hn1_15 hr1_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_945)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_10 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_959 rfl (le_of_ble rfl) s_M8_rng_p_945) (fg_km2_d2 hn hn0_10 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_3) (fg_km1_d2 hn hn0_16 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_945) (fg_km1_d2 hn hn1_16 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_945)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_10 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_959 rfl (le_of_ble rfl) s_M8_rng_p_945) (fg_km2_d2 hn hn0_10 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_954) (fg_km1_d2 hn hn0_17 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_945) (fg_km1_d2 hn hn1_17 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_945)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_10 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_959 rfl (le_of_ble rfl) s_M8_rng_p_945) (fg_km2_d2 hn hn0_10 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_7) (fg_km1_d2 hn hn0_18 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_945) (fg_km1_d2 hn hn1_18 hr1_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_945)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_36 rfl (le_of_ble rfl) s_M8_rng_p_941) (fg_km2_d2 hn hn0_13 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_941) (fg_km1_d2 hn hn0_15 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_951) (fg_km2_d2 hn hn1_13 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_941)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_958 rfl (le_of_ble rfl) s_M8_rng_p_3) (fg_km2_d2 hn hn0_13 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_3) (fg_km1_d2 hn hn0_16 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_951) (fg_km2_d2 hn hn1_13 hr1_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_3)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_13 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_956 rfl (le_of_ble rfl) s_M8_rng_p_951) (fg_km2_d2 hn hn0_13 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_954) (fg_km1_d2 hn hn0_17 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_951) (fg_km1_d2 hn hn1_17 hr1_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_951)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_960 rfl (le_of_ble rfl) s_M8_rng_p_7) (fg_km2_d2 hn hn0_13 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_7) (fg_km1_d2 hn hn0_18 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_951) (fg_km2_d2 hn hn1_13 hr1_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_7)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_15 hr0_15 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_958 rfl (le_of_ble rfl) s_M8_rng_p_3) (fg_km2_d2 hn hn0_15 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_3) (fg_km1_d2 hn hn0_16 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_941) (fg_km2_d2 hn hn1_15 hr1_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_3)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_15 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_36 rfl (le_of_ble rfl) s_M8_rng_p_941) (fg_km2_d2 hn hn0_15 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_954) (fg_km1_d2 hn hn0_17 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_941) (fg_km1_d2 hn hn1_17 hr1_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_941)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_15 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_36 rfl (le_of_ble rfl) s_M8_rng_p_941) (fg_km2_d2 hn hn0_15 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_7) (fg_km1_d2 hn hn0_18 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_941) (fg_km1_d2 hn hn1_18 hr1_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_941)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_16 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_958 rfl (le_of_ble rfl) s_M8_rng_p_3) (fg_km2_d2 hn hn0_16 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_954) (fg_km1_d2 hn hn0_17 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_3) (fg_km1_d2 hn hn1_17 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_3)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_16 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_958 rfl (le_of_ble rfl) s_M8_rng_p_3) (fg_km2_d2 hn hn0_16 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_7) (fg_km1_d2 hn hn0_18 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_3) (fg_km1_d2 hn hn1_18 hr1_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_3)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_17 hr0_17 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_960 rfl (le_of_ble rfl) s_M8_rng_p_7) (fg_km2_d2 hn hn0_17 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_7) (fg_km1_d2 hn hn0_18 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_954) (fg_km2_d2 hn hn1_17 hr1_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_7)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rng_p_962 : FcLB (evalCNF [[8, 15], [10, 18], [13, 16], [13, 17], [15, 18], [8, 9, 16], [9, 10, 17]]) 11 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_961

theorem s_M8_rng_p_963 : FcLB (evalCNF [[8, 15], [10, 18], [13, 16], [8, 9, 16], [9, 10, 17], [13, 14, 17], [14, 15, 18]]) 12 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_962

theorem s_M8_rng_p_964 : FcLB (evalCNF [[8, 15], [9, 17], [14, 15], [8, 9, 16]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_965 : FcLB (evalCNF [[9, 17], [13, 16], [13, 17], [8, 9, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_966 : FcLB (evalCNF [[9, 17], [13, 16], [8, 9, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_967 : FcLB (evalCNF [[9, 17], [13, 16], [8, 9, 16], [13, 14, 17]]) 7 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_965 s_M8_rng_p_966

theorem s_M8_rng_p_968 : FcLB (evalCNF [[8, 15], [13, 16], [14, 15], [8, 9, 16]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_969 : FcLB (evalCNF [[8, 15], [9, 17], [14, 15], [13, 14, 17]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_970 : FcLB (evalCNF [[8, 15], [9, 17], [8, 9, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_971 : FcLB (evalCNF [[9, 17]]) 1 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_79

theorem s_M8_rng_p_972 : FcLB (evalCNF [[8], [9, 17]]) 2 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_971

theorem s_M8_rng_p_973 : FcLB (evalCNF [[8, 15], [9, 17]]) 3 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_972

theorem s_M8_rng_p_974 : FcLB (evalCNF [[16], [8, 15], [9, 17]]) 4 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_973

theorem s_M8_rng_p_975 : FcLB (evalCNF [[8, 15], [9, 17], [13, 16], [8, 9, 16]]) 7 :=
  cnf_f1_pair_cc (v1 := 13) (v2 := 17) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_970 s_M8_rng_p_903 s_M8_rng_p_974 s_M8_rng_p_908 s_M8_rng_p_909

theorem s_M8_rng_p_976 : FcLB (evalCNF [[8, 15], [13, 16], [14, 15], [13, 14, 17]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_977 : FcLB (evalCNF [[8, 15], [13, 14], [13, 16], [14, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_978 : FcLB (evalCNF [[9], [8, 15], [13, 14], [13, 16], [14, 15]]) 6 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_977

theorem s_M8_rng_p_979 : FcLB (evalCNF [[8, 15], [9, 17], [14, 15], [14, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_980 : FcLB (evalCNF [[16], [8, 15], [9, 17], [14, 15], [14, 17]]) 6 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_979

theorem s_M8_rng_p_981 : FcLB (evalCNF [[9, 17], [13, 16], [13, 17], [8, 9, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_982 : FcLB (evalCNF [[15], [9, 17], [13, 16], [13, 17], [8, 9, 16]]) 6 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_981

theorem s_M8_rng_p_983 : FcLB (evalCNF [[8, 15], [8, 16], [13, 16], [14, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_984 : FcLB (evalCNF [[17], [8, 15], [8, 16], [13, 16], [14, 15]]) 6 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_983

theorem s_M8_rng_p_985 : FcLB (evalCNF [[8, 9], [8, 15], [9, 17], [14, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_986 : FcLB (evalCNF [[13], [8, 9], [8, 15], [9, 17], [14, 15]]) 6 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_985

theorem s_M8_rng_p_987 : FcLB (evalCNF [[13, 16], [14, 15], [13, 14, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_988 : FcLB (evalCNF [[13, 16], [14, 15]]) 3 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_710

theorem s_M8_rng_p_989 : FcLB (evalCNF [[17], [13, 16], [14, 15]]) 4 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_988

theorem s_M8_rng_p_990 : FcLB (evalCNF [[13], [9, 17]]) 2 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_971

theorem s_M8_rng_p_991 : FcLB (evalCNF [[9, 17], [13, 16]]) 3 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_990

theorem s_M8_rng_p_992 : FcLB (evalCNF [[14], [9, 17], [13, 16]]) 4 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_991

theorem s_M8_rng_p_993 : FcLB (evalCNF [[14], [17], [13, 16]]) 3 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_403

theorem s_M8_rng_p_994 : FcLB (evalCNF [[9, 17], [13, 16], [14, 15], [13, 14, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 9) (v2 := 15) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_987 s_M8_rng_p_338 s_M8_rng_p_989 s_M8_rng_p_992 s_M8_rng_p_993

theorem s_M8_rng_p_995 : FcLB (evalCNF [[15], [9, 16], [9, 17], [13, 16], [13, 14, 17]]) 6 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_198

theorem s_M8_rng_p_996 : FcLB (evalCNF [[8, 15], [9, 17], [13, 16], [14, 15], [8, 9, 16], [13, 14, 17]]) 9 :=
  have hn : isNormCNF [[8, 15], [9, 17], [13, 16], [14, 15], [8, 9, 16], [13, 14, 17]] = true := rfl
  have hr0_8 : restrictCNF [[8, 15], [9, 17], [13, 16], [14, 15], [8, 9, 16], [13, 14, 17]] 8 false = [[15], [9, 16], [9, 17], [13, 16], [13, 14, 17]] := rfl
  have hn0_8 : isNormCNF [[15], [9, 16], [9, 17], [13, 16], [13, 14, 17]] = true := rfl
  have hr1_8 : restrictCNF [[8, 15], [9, 17], [13, 16], [14, 15], [8, 9, 16], [13, 14, 17]] 8 true = [[9, 17], [13, 16], [14, 15], [13, 14, 17]] := rfl
  have hn1_8 : isNormCNF [[9, 17], [13, 16], [14, 15], [13, 14, 17]] = true := rfl
  have hr0_9 : restrictCNF [[8, 15], [9, 17], [13, 16], [14, 15], [8, 9, 16], [13, 14, 17]] 9 false = [[17], [8, 15], [8, 16], [13, 16], [14, 15]] := rfl
  have hn0_9 : isNormCNF [[17], [8, 15], [8, 16], [13, 16], [14, 15]] = true := rfl
  have hr1_9 : restrictCNF [[8, 15], [9, 17], [13, 16], [14, 15], [8, 9, 16], [13, 14, 17]] 9 true = [[8, 15], [13, 16], [14, 15], [13, 14, 17]] := rfl
  have hn1_9 : isNormCNF [[8, 15], [13, 16], [14, 15], [13, 14, 17]] = true := rfl
  have hr0_13 : restrictCNF [[8, 15], [9, 17], [13, 16], [14, 15], [8, 9, 16], [13, 14, 17]] 13 false = [[16], [8, 15], [9, 17], [14, 15], [14, 17]] := rfl
  have hn0_13 : isNormCNF [[16], [8, 15], [9, 17], [14, 15], [14, 17]] = true := rfl
  have hr1_13 : restrictCNF [[8, 15], [9, 17], [13, 16], [14, 15], [8, 9, 16], [13, 14, 17]] 13 true = [[8, 15], [9, 17], [14, 15], [8, 9, 16]] := rfl
  have hn1_13 : isNormCNF [[8, 15], [9, 17], [14, 15], [8, 9, 16]] = true := rfl
  have hr0_14 : restrictCNF [[8, 15], [9, 17], [13, 16], [14, 15], [8, 9, 16], [13, 14, 17]] 14 false = [[15], [9, 17], [13, 16], [13, 17], [8, 9, 16]] := rfl
  have hn0_14 : isNormCNF [[15], [9, 17], [13, 16], [13, 17], [8, 9, 16]] = true := rfl
  have hr1_14 : restrictCNF [[8, 15], [9, 17], [13, 16], [14, 15], [8, 9, 16], [13, 14, 17]] 14 true = [[8, 15], [9, 17], [13, 16], [8, 9, 16]] := rfl
  have hn1_14 : isNormCNF [[8, 15], [9, 17], [13, 16], [8, 9, 16]] = true := rfl
  have hr0_15 : restrictCNF [[8, 15], [9, 17], [13, 16], [14, 15], [8, 9, 16], [13, 14, 17]] 15 false = [[8], [14], [9, 17], [13, 16]] := rfl
  have hn0_15 : isNormCNF [[8], [14], [9, 17], [13, 16]] = true := rfl
  have hr1_15 : restrictCNF [[8, 15], [9, 17], [13, 16], [14, 15], [8, 9, 16], [13, 14, 17]] 15 true = [[9, 17], [13, 16], [8, 9, 16], [13, 14, 17]] := rfl
  have hn1_15 : isNormCNF [[9, 17], [13, 16], [8, 9, 16], [13, 14, 17]] = true := rfl
  have hr0_16 : restrictCNF [[8, 15], [9, 17], [13, 16], [14, 15], [8, 9, 16], [13, 14, 17]] 16 false = [[13], [8, 9], [8, 15], [9, 17], [14, 15]] := rfl
  have hr1_16 : restrictCNF [[8, 15], [9, 17], [13, 16], [14, 15], [8, 9, 16], [13, 14, 17]] 16 true = [[8, 15], [9, 17], [14, 15], [13, 14, 17]] := rfl
  have hr0_17 : restrictCNF [[8, 15], [9, 17], [13, 16], [14, 15], [8, 9, 16], [13, 14, 17]] 17 false = [[9], [8, 15], [13, 14], [13, 16], [14, 15]] := rfl
  have hn0_17 : isNormCNF [[9], [8, 15], [13, 14], [13, 16], [14, 15]] = true := rfl
  have hr1_17 : restrictCNF [[8, 15], [9, 17], [13, 16], [14, 15], [8, 9, 16], [13, 14, 17]] 17 true = [[8, 15], [13, 16], [14, 15], [8, 9, 16]] := rfl
  have hn1_17 : isNormCNF [[8, 15], [13, 16], [14, 15], [8, 9, 16]] = true := rfl
  cnf_first_gate (vs := [8, 9, 13, 14, 15, 16, 17]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_984) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_976) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_984) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_976)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_980) (fg_km2_d2 hn hn0_8 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_964) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_980) (fg_km2_d2 hn hn1_8 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_964)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_982) (fg_km2_d2 hn hn0_8 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_975) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_982) (fg_km2_d2 hn hn1_8 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_975)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_995) (fg_km2_d2 hn hn0_8 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_967) (fg_km1_d2 hn hn0_15 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_994) (fg_km2_d2 hn hn1_8 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_967)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_986) (fg_km2_d2 hn hn0_8 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_969) (fg_km2_d2 hn hn1_8 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_986) (fg_km2_d2 hn hn1_8 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_969)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_978) (fg_km2_d2 hn hn0_8 hr0_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_968) (fg_km2_d2 hn hn1_8 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_978) (fg_km2_d2 hn hn1_8 hr1_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_968)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_980) (fg_km2_d2 hn hn0_9 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_964) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_980) (fg_km2_d2 hn hn1_9 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_964)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_984) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_984) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_976) (fg_km1_d2 hn hn1_14 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_976)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_984) (fg_km2_d2 hn hn0_9 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_967) (fg_km1_d2 hn hn0_15 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_976) (fg_km2_d2 hn hn1_9 hr1_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_967)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_986) (fg_km2_d2 hn hn0_9 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_969) (fg_km2_d2 hn hn1_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_986) (fg_km2_d2 hn hn1_9 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_969)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_978) (fg_km2_d2 hn hn0_9 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_968) (fg_km2_d2 hn hn1_9 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_978) (fg_km2_d2 hn hn1_9 hr1_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_968)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_980) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_980) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_964) (fg_km1_d2 hn hn1_14 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_964)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_980) (fg_km2_d2 hn hn0_13 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_967) (fg_km1_d2 hn hn0_15 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_964) (fg_km2_d2 hn hn1_13 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_967)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_986) (fg_km2_d2 hn hn0_13 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_969) (fg_km2_d2 hn hn1_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_986) (fg_km2_d2 hn hn1_13 hr1_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_969)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_978) (fg_km2_d2 hn hn0_13 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_968) (fg_km2_d2 hn hn1_13 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_978) (fg_km2_d2 hn hn1_13 hr1_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_968)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_982) (fg_km2_d2 hn hn0_14 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_967) (fg_km1_d2 hn hn0_15 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_975) (fg_km2_d2 hn hn1_14 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_967)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_986) (fg_km2_d2 hn hn0_14 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_969) (fg_km2_d2 hn hn1_14 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_986) (fg_km2_d2 hn hn1_14 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_969)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_978) (fg_km2_d2 hn hn0_14 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_968) (fg_km2_d2 hn hn1_14 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_978) (fg_km2_d2 hn hn1_14 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_968)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_986) (fg_km2_d2 hn hn0_15 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_969) (fg_km2_d2 hn hn1_15 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_986) (fg_km2_d2 hn hn1_15 hr1_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_969)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_978) (fg_km2_d2 hn hn0_15 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_968) (fg_km1_d2 hn hn0_17 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_967) (fg_km1_d2 hn hn1_17 hr1_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_967)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_986) (fg_km1_d2 hn hn1_17 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_986) (fg_km1_d2 hn hn0_17 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_969) (fg_km1_d2 hn hn1_17 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_969)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rng_p_997 : FcLB (evalCNF [[9, 17], [13, 16], [13, 17]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_998 : FcLB (evalCNF [[8], [9, 17], [13, 16], [13, 17]]) 5 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_997

theorem s_M8_rng_p_999 : FcLB (evalCNF [[8, 15], [9, 17], [13, 16], [13, 17], [8, 9, 16]]) 7 :=
  cnf_split2 (v := 15) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_998 s_M8_rng_p_981

end FcKernel.Certs
