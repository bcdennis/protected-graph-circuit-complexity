import FcKernel.CertHelpers
import FcKernel.Certs.Q3_adj_p_c0
import FcKernel.Certs.Q3_adj_p_c1
import FcKernel.Certs.Q3_adj_p_c2

namespace FcKernel.Certs

theorem s_Q3_adj_p_750 : FcLB (evalCNF [[15], [7, 17], [11, 12]]) 4 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_749

theorem s_Q3_adj_p_751 : FcLB (evalCNF [[4]]) 0 :=
  cnf_triv [[4]]

theorem s_Q3_adj_p_752 : FcLB (evalCNF [[4, 15]]) 1 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_751

theorem s_Q3_adj_p_753 : FcLB (evalCNF [[11], [4, 15]]) 2 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_752

theorem s_Q3_adj_p_754 : FcLB (evalCNF [[4, 15], [11, 12]]) 3 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_753

theorem s_Q3_adj_p_755 : FcLB (evalCNF [[17], [4, 15], [11, 12]]) 4 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_754

theorem s_Q3_adj_p_756 : FcLB (evalCNF [[11]]) 0 :=
  cnf_triv [[11]]

theorem s_Q3_adj_p_757 : FcLB (evalCNF [[11, 12]]) 1 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_756

theorem s_Q3_adj_p_758 : FcLB (evalCNF [[17], [11, 12]]) 2 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_757

theorem s_Q3_adj_p_759 : FcLB (evalCNF [[15], [17], [11, 12]]) 3 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_758

theorem s_Q3_adj_p_760 : FcLB (evalCNF [[4, 15], [7, 17], [11, 12], [12, 15, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 4) (v2 := 7) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Q3_adj_p_746 s_Q3_adj_p_747 s_Q3_adj_p_750 s_Q3_adj_p_755 s_Q3_adj_p_759

theorem s_Q3_adj_p_761 : FcLB (evalCNF [[4, 15], [11, 12], [7, 16, 17], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_760

theorem s_Q3_adj_p_762 : FcLB (evalCNF [[11, 12], [4, 14, 15], [7, 16, 17], [12, 15, 17]]) 9 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_761

theorem s_Q3_adj_p_763 : FcLB (evalCNF [[10], [11, 12], [4, 14, 15], [7, 16, 17], [12, 15, 17]]) 10 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_762

theorem s_Q3_adj_p_764 : FcLB (evalCNF [[11, 12], [14, 15], [14, 16], [7, 16, 17], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_9

theorem s_Q3_adj_p_765 : FcLB (evalCNF [[11, 12], [14, 16], [4, 14, 15], [7, 16, 17], [12, 15, 17]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_764

theorem s_Q3_adj_p_766 : FcLB (evalCNF [[9], [11, 12], [14, 16], [4, 14, 15], [7, 16, 17], [12, 15, 17]]) 10 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_765

theorem s_Q3_adj_p_767 : FcLB (evalCNF [[11, 12], [14, 15], [7, 16, 17], [10, 14, 16], [12, 15, 17]]) 10 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_23

theorem s_Q3_adj_p_768 : FcLB (evalCNF [[11, 12], [4, 14, 15], [7, 16, 17], [10, 14, 16], [12, 15, 17]]) 11 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_767

theorem s_Q3_adj_p_769 : FcLB (evalCNF [[7, 16], [9, 10], [10, 14, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_adj_p_770 : FcLB (evalCNF [[4, 14], [9, 10], [10, 14, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_adj_p_771 : FcLB (evalCNF [[9], [7, 16]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_656

theorem s_Q3_adj_p_772 : FcLB (evalCNF [[7, 16], [9, 10]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_771

theorem s_Q3_adj_p_773 : FcLB (evalCNF [[14], [7, 16], [9, 10]]) 4 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_772

theorem s_Q3_adj_p_774 : FcLB (evalCNF [[4]]) 0 :=
  cnf_triv [[4]]

theorem s_Q3_adj_p_775 : FcLB (evalCNF [[4, 14]]) 1 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_774

theorem s_Q3_adj_p_776 : FcLB (evalCNF [[9], [4, 14]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_775

theorem s_Q3_adj_p_777 : FcLB (evalCNF [[4, 14], [9, 10]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_776

theorem s_Q3_adj_p_778 : FcLB (evalCNF [[16], [4, 14], [9, 10]]) 4 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_777

theorem s_Q3_adj_p_779 : FcLB (evalCNF [[9]]) 0 :=
  cnf_triv [[9]]

theorem s_Q3_adj_p_780 : FcLB (evalCNF [[9, 10]]) 1 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_779

theorem s_Q3_adj_p_781 : FcLB (evalCNF [[16], [9, 10]]) 2 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_780

theorem s_Q3_adj_p_782 : FcLB (evalCNF [[14], [16], [9, 10]]) 3 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_781

theorem s_Q3_adj_p_783 : FcLB (evalCNF [[4, 14], [7, 16], [9, 10], [10, 14, 16]]) 7 :=
  cnf_f1_pair_cc (v1 := 4) (v2 := 7) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Q3_adj_p_769 s_Q3_adj_p_770 s_Q3_adj_p_773 s_Q3_adj_p_778 s_Q3_adj_p_782

theorem s_Q3_adj_p_784 : FcLB (evalCNF [[4, 14], [9, 10], [7, 16, 17], [10, 14, 16]]) 8 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_783

theorem s_Q3_adj_p_785 : FcLB (evalCNF [[9, 10], [4, 14, 15], [7, 16, 17], [10, 14, 16]]) 9 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_784

theorem s_Q3_adj_p_786 : FcLB (evalCNF [[12], [9, 10], [4, 14, 15], [7, 16, 17], [10, 14, 16]]) 10 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_785

theorem s_Q3_adj_p_787 : FcLB (evalCNF [[9, 10], [14, 15], [7, 16, 17], [10, 14, 16], [12, 15, 17]]) 10 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_58

theorem s_Q3_adj_p_788 : FcLB (evalCNF [[9, 10], [4, 14, 15], [7, 16, 17], [10, 14, 16], [12, 15, 17]]) 11 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_787

theorem s_Q3_adj_p_789 : FcLB (evalCNF [[9, 10], [14, 15], [15, 17], [7, 16, 17], [10, 14, 16]]) 8 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_49

theorem s_Q3_adj_p_790 : FcLB (evalCNF [[9, 10], [15, 17], [4, 14, 15], [7, 16, 17], [10, 14, 16]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_789

theorem s_Q3_adj_p_791 : FcLB (evalCNF [[11], [9, 10], [15, 17], [4, 14, 15], [7, 16, 17], [10, 14, 16]]) 10 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_790

theorem s_Q3_adj_p_792 : FcLB (evalCNF [[9, 10], [11, 12], [4, 14, 15], [7, 16, 17], [10, 14, 16], [12, 15, 17]]) 13 :=
  have hn : isNormCNF [[9, 10], [11, 12], [4, 14, 15], [7, 16, 17], [10, 14, 16], [12, 15, 17]] = true := rfl
  have hr0_4 : restrictCNF [[9, 10], [11, 12], [4, 14, 15], [7, 16, 17], [10, 14, 16], [12, 15, 17]] 4 false = [[9, 10], [11, 12], [14, 15], [7, 16, 17], [10, 14, 16], [12, 15, 17]] := rfl
  have hr1_4 : restrictCNF [[9, 10], [11, 12], [4, 14, 15], [7, 16, 17], [10, 14, 16], [12, 15, 17]] 4 true = [[9, 10], [11, 12], [7, 16, 17], [10, 14, 16], [12, 15, 17]] := rfl
  have hn1_4 : isNormCNF [[9, 10], [11, 12], [7, 16, 17], [10, 14, 16], [12, 15, 17]] = true := rfl
  have hr0_7 : restrictCNF [[9, 10], [11, 12], [4, 14, 15], [7, 16, 17], [10, 14, 16], [12, 15, 17]] 7 false = [[9, 10], [11, 12], [16, 17], [4, 14, 15], [10, 14, 16], [12, 15, 17]] := rfl
  have hn0_7 : isNormCNF [[9, 10], [11, 12], [16, 17], [4, 14, 15], [10, 14, 16], [12, 15, 17]] = true := rfl
  have hr1_7 : restrictCNF [[9, 10], [11, 12], [4, 14, 15], [7, 16, 17], [10, 14, 16], [12, 15, 17]] 7 true = [[9, 10], [11, 12], [4, 14, 15], [10, 14, 16], [12, 15, 17]] := rfl
  have hn1_7 : isNormCNF [[9, 10], [11, 12], [4, 14, 15], [10, 14, 16], [12, 15, 17]] = true := rfl
  have hr0_9 : restrictCNF [[9, 10], [11, 12], [4, 14, 15], [7, 16, 17], [10, 14, 16], [12, 15, 17]] 9 false = [[10], [11, 12], [4, 14, 15], [7, 16, 17], [12, 15, 17]] := rfl
  have hn0_9 : isNormCNF [[10], [11, 12], [4, 14, 15], [7, 16, 17], [12, 15, 17]] = true := rfl
  have hr1_9 : restrictCNF [[9, 10], [11, 12], [4, 14, 15], [7, 16, 17], [10, 14, 16], [12, 15, 17]] 9 true = [[11, 12], [4, 14, 15], [7, 16, 17], [10, 14, 16], [12, 15, 17]] := rfl
  have hn1_9 : isNormCNF [[11, 12], [4, 14, 15], [7, 16, 17], [10, 14, 16], [12, 15, 17]] = true := rfl
  have hr0_10 : restrictCNF [[9, 10], [11, 12], [4, 14, 15], [7, 16, 17], [10, 14, 16], [12, 15, 17]] 10 false = [[9], [11, 12], [14, 16], [4, 14, 15], [7, 16, 17], [12, 15, 17]] := rfl
  have hn0_10 : isNormCNF [[9], [11, 12], [14, 16], [4, 14, 15], [7, 16, 17], [12, 15, 17]] = true := rfl
  have hr1_10 : restrictCNF [[9, 10], [11, 12], [4, 14, 15], [7, 16, 17], [10, 14, 16], [12, 15, 17]] 10 true = [[11, 12], [4, 14, 15], [7, 16, 17], [12, 15, 17]] := rfl
  have hn1_10 : isNormCNF [[11, 12], [4, 14, 15], [7, 16, 17], [12, 15, 17]] = true := rfl
  have hr0_11 : restrictCNF [[9, 10], [11, 12], [4, 14, 15], [7, 16, 17], [10, 14, 16], [12, 15, 17]] 11 false = [[12], [9, 10], [4, 14, 15], [7, 16, 17], [10, 14, 16]] := rfl
  have hn0_11 : isNormCNF [[12], [9, 10], [4, 14, 15], [7, 16, 17], [10, 14, 16]] = true := rfl
  have hr1_11 : restrictCNF [[9, 10], [11, 12], [4, 14, 15], [7, 16, 17], [10, 14, 16], [12, 15, 17]] 11 true = [[9, 10], [4, 14, 15], [7, 16, 17], [10, 14, 16], [12, 15, 17]] := rfl
  have hn1_11 : isNormCNF [[9, 10], [4, 14, 15], [7, 16, 17], [10, 14, 16], [12, 15, 17]] = true := rfl
  have hr0_12 : restrictCNF [[9, 10], [11, 12], [4, 14, 15], [7, 16, 17], [10, 14, 16], [12, 15, 17]] 12 false = [[11], [9, 10], [15, 17], [4, 14, 15], [7, 16, 17], [10, 14, 16]] := rfl
  have hn0_12 : isNormCNF [[11], [9, 10], [15, 17], [4, 14, 15], [7, 16, 17], [10, 14, 16]] = true := rfl
  have hr1_12 : restrictCNF [[9, 10], [11, 12], [4, 14, 15], [7, 16, 17], [10, 14, 16], [12, 15, 17]] 12 true = [[9, 10], [4, 14, 15], [7, 16, 17], [10, 14, 16]] := rfl
  have hn1_12 : isNormCNF [[9, 10], [4, 14, 15], [7, 16, 17], [10, 14, 16]] = true := rfl
  have hr0_14 : restrictCNF [[9, 10], [11, 12], [4, 14, 15], [7, 16, 17], [10, 14, 16], [12, 15, 17]] 14 false = [[4, 15], [9, 10], [10, 16], [11, 12], [7, 16, 17], [12, 15, 17]] := rfl
  have hn0_14 : isNormCNF [[4, 15], [9, 10], [10, 16], [11, 12], [7, 16, 17], [12, 15, 17]] = true := rfl
  have hr1_14 : restrictCNF [[9, 10], [11, 12], [4, 14, 15], [7, 16, 17], [10, 14, 16], [12, 15, 17]] 14 true = [[9, 10], [11, 12], [7, 16, 17], [12, 15, 17]] := rfl
  have hn1_14 : isNormCNF [[9, 10], [11, 12], [7, 16, 17], [12, 15, 17]] = true := rfl
  have hr0_15 : restrictCNF [[9, 10], [11, 12], [4, 14, 15], [7, 16, 17], [10, 14, 16], [12, 15, 17]] 15 false = [[4, 14], [9, 10], [11, 12], [12, 17], [7, 16, 17], [10, 14, 16]] := rfl
  have hn0_15 : isNormCNF [[4, 14], [9, 10], [11, 12], [12, 17], [7, 16, 17], [10, 14, 16]] = true := rfl
  have hr1_15 : restrictCNF [[9, 10], [11, 12], [4, 14, 15], [7, 16, 17], [10, 14, 16], [12, 15, 17]] 15 true = [[9, 10], [11, 12], [7, 16, 17], [10, 14, 16]] := rfl
  have hn1_15 : isNormCNF [[9, 10], [11, 12], [7, 16, 17], [10, 14, 16]] = true := rfl
  have hr0_16 : restrictCNF [[9, 10], [11, 12], [4, 14, 15], [7, 16, 17], [10, 14, 16], [12, 15, 17]] 16 false = [[7, 17], [9, 10], [10, 14], [11, 12], [4, 14, 15], [12, 15, 17]] := rfl
  have hn0_16 : isNormCNF [[7, 17], [9, 10], [10, 14], [11, 12], [4, 14, 15], [12, 15, 17]] = true := rfl
  have hr1_16 : restrictCNF [[9, 10], [11, 12], [4, 14, 15], [7, 16, 17], [10, 14, 16], [12, 15, 17]] 16 true = [[9, 10], [11, 12], [4, 14, 15], [12, 15, 17]] := rfl
  have hn1_16 : isNormCNF [[9, 10], [11, 12], [4, 14, 15], [12, 15, 17]] = true := rfl
  have hr0_17 : restrictCNF [[9, 10], [11, 12], [4, 14, 15], [7, 16, 17], [10, 14, 16], [12, 15, 17]] 17 false = [[7, 16], [9, 10], [11, 12], [12, 15], [4, 14, 15], [10, 14, 16]] := rfl
  have hn0_17 : isNormCNF [[7, 16], [9, 10], [11, 12], [12, 15], [4, 14, 15], [10, 14, 16]] = true := rfl
  have hr1_17 : restrictCNF [[9, 10], [11, 12], [4, 14, 15], [7, 16, 17], [10, 14, 16], [12, 15, 17]] 17 true = [[9, 10], [11, 12], [4, 14, 15], [10, 14, 16]] := rfl
  have hn1_17 : isNormCNF [[9, 10], [11, 12], [4, 14, 15], [10, 14, 16]] = true := rfl
  cnf_first_gate (vs := [4, 7, 9, 10, 11, 12, 14, 15, 16, 17]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_Q3_adj_p_724) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_Q3_adj_p_724) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_Q3_adj_p_728) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_Q3_adj_p_728)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_724) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_724) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_728) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_728)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_724) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_724) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_728) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_728)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_724) (fg_km1_d2 hn hn1_11 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_724) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_728) (fg_km1_d2 hn hn1_11 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_728)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_724) (fg_km1_d2 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_724) (fg_km1_d2 hn hn0_12 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_728) (fg_km1_d2 hn hn1_12 hr1_4 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_728)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_4 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_724) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_Q3_adj_p_724) (fg_km1_d2 hn hn0_14 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_728) (fg_km4 hn hn1_4 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_730)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_4 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_724) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_Q3_adj_p_724) (fg_km1_d2 hn hn0_15 hr1_4 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_728) (fg_km4 hn hn1_4 hr1_4 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_732)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_4 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_724) (fg_km1_d2 hn hn1_16 hr0_4 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_724) (fg_km1_d2 hn hn0_16 hr1_4 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_728) (fg_km1_d2 hn hn1_16 hr1_4 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_728)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_4 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_724) (fg_km1_d2 hn hn1_17 hr0_4 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_724) (fg_km1_d2 hn hn0_17 hr1_4 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_728) (fg_km1_d2 hn hn1_17 hr1_4 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_728)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_733) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_733) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_735) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_735)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_733) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_733) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_735) (fg_km1_d2 hn hn1_10 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_735)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_733) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_733) (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_735) (fg_km1_d2 hn hn1_11 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_735)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_733) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_733) (fg_km1_d2 hn hn0_12 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_735) (fg_km1_d2 hn hn1_12 hr1_7 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_735)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_733) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_733) (fg_km1_d2 hn hn0_14 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_735) (fg_km1_d2 hn hn1_14 hr1_7 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_735)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_7 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_733) (fg_km1_d2 hn hn1_15 hr0_7 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_733) (fg_km1_d2 hn hn0_15 hr1_7 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_735) (fg_km1_d2 hn hn1_15 hr1_7 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_735)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_7 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_733) (fg_km1_d1 hn hr0_7 rfl (le_of_ble rfl) s_Q3_adj_p_733) (fg_km1_d2 hn hn0_16 hr1_7 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_735) (fg_km4 hn hn1_7 hr1_7 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_740)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_7 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_733) (fg_km1_d1 hn hr0_7 rfl (le_of_ble rfl) s_Q3_adj_p_733) (fg_km1_d2 hn hn0_17 hr1_7 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_735) (fg_km4 hn hn1_7 hr1_7 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_745)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_763) (fg_km6 hn hn0_9 hr0_9 hr1_10 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_762 rfl (le_of_ble rfl) s_Q3_adj_p_766) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_768) (fg_km1_d1 hn hr1_9 rfl (le_of_ble rfl) s_Q3_adj_p_768)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_763) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_763) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_768) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_768)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_763) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_763) (fg_km1_d2 hn hn0_12 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_768) (fg_km1_d2 hn hn1_12 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_768)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_763) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_763) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_768) (fg_km1_d2 hn hn1_14 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_768)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_9 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_763) (fg_km1_d2 hn hn1_15 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_763) (fg_km1_d2 hn hn0_15 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_768) (fg_km1_d2 hn hn1_15 hr1_9 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_768)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_763) (fg_km1_d2 hn hn1_16 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_763) (fg_km1_d2 hn hn0_16 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_768) (fg_km1_d2 hn hn1_16 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_768)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_763) (fg_km1_d2 hn hn1_17 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_763) (fg_km1_d2 hn hn0_17 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_768) (fg_km1_d2 hn hn1_17 hr1_9 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_768)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_766) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_766) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_786) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_788)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_766) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_766) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_791) (fg_km5 hn hn1_12 hr1_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_762 rfl (le_of_ble rfl) s_Q3_adj_p_766)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_766) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_766) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_730) (fg_km4 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_730)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_10 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_766) (fg_km1_d2 hn hn1_15 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_766) (fg_km2_d2 hn hn1_10 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_732) (fg_km4 hn hn1_10 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_732)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_766) (fg_km1_d2 hn hn1_16 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_766) (fg_km2_d2 hn hn1_10 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_740) (fg_km4 hn hn1_10 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_740)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_10 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_766) (fg_km1_d2 hn hn1_17 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_766) (fg_km2_d2 hn hn1_10 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_745) (fg_km4 hn hn1_10 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_745)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_786) (fg_km6 hn hn0_11 hr0_11 hr1_12 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_785 rfl (le_of_ble rfl) s_Q3_adj_p_791) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_788) (fg_km1_d1 hn hr1_11 rfl (le_of_ble rfl) s_Q3_adj_p_788)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_786) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_786) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_788) (fg_km1_d2 hn hn1_14 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_788)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_11 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_786) (fg_km1_d2 hn hn1_15 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_786) (fg_km1_d2 hn hn0_15 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_788) (fg_km1_d2 hn hn1_15 hr1_11 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_788)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_11 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_786) (fg_km1_d2 hn hn1_16 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_786) (fg_km1_d2 hn hn0_16 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_788) (fg_km1_d2 hn hn1_16 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_788)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_11 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_786) (fg_km1_d2 hn hn1_17 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_786) (fg_km1_d2 hn hn0_17 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_788) (fg_km1_d2 hn hn1_17 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_788)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_791) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_791) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_730) (fg_km4 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_730)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_12 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_791) (fg_km1_d2 hn hn1_15 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_791) (fg_km2_d2 hn hn1_12 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_732) (fg_km4 hn hn1_12 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_732)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_12 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_791) (fg_km1_d2 hn hn1_16 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_791) (fg_km2_d2 hn hn1_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_740) (fg_km4 hn hn1_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_740)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_12 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_791) (fg_km1_d2 hn hn1_17 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_791) (fg_km2_d2 hn hn1_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_745) (fg_km4 hn hn1_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_745)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_14 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_730) (fg_km1_d2 hn hn1_15 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_730) (fg_km2_d2 hn hn1_14 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_732) (fg_km3 hn hn1_15 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_730)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_730) (fg_km1_d2 hn hn1_16 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_730) (fg_km2_d2 hn hn1_14 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_740) (fg_km3 hn hn1_16 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_730)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_730) (fg_km1_d2 hn hn1_17 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_730) (fg_km2_d2 hn hn1_14 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_745) (fg_km3 hn hn1_17 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_730)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_732) (fg_km1_d2 hn hn1_16 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_732) (fg_km2_d2 hn hn1_15 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_740) (fg_km3 hn hn1_16 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_732)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_15 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_732) (fg_km1_d2 hn hn1_17 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_732) (fg_km2_d2 hn hn1_15 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_745) (fg_km3 hn hn1_17 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_732)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_740) (fg_km1_d2 hn hn1_17 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_740) (fg_km2_d2 hn hn1_16 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_745) (fg_km3 hn hn1_17 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_740)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_Q3_adj_p_793 : FcLB (evalCNF [[9, 10], [11, 12], [3, 9, 11], [4, 14, 15], [7, 16, 17], [10, 14, 16], [12, 15, 17]]) 15 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_722 s_Q3_adj_p_792

theorem s_Q3_adj_p_794 : FcLB (evalCNF [[9, 10], [11, 12], [3, 9, 11], [4, 14, 15], [7, 16, 17], [10, 14, 16], [6, 12, 15, 17]]) 16 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_793

theorem s_Q3_adj_p_795 : FcLB (evalCNF [[9, 10], [11, 12], [3, 9, 11], [4, 14, 15], [7, 16, 17], [5, 10, 14, 16], [6, 12, 15, 17]]) 17 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_794

theorem s_Q3_adj_p_796 : FcLB (evalCNF [[9, 10], [2, 11, 12], [3, 9, 11], [4, 14, 15], [7, 16, 17], [5, 10, 14, 16], [6, 12, 15, 17]]) 18 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_795

theorem s_Q3_adj_p_797 : FcLB (evalCNF [[1, 9, 10], [2, 11, 12], [3, 9, 11], [4, 14, 15], [7, 16, 17], [5, 10, 14, 16], [6, 12, 15, 17]]) 19 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_796

theorem s_Q3_adj_p_798 : FcLB (evalCNF [[9, 10], [11, 12], [14, 15], [3, 9, 11, 13], [5, 10, 14, 16], [6, 12, 15, 17], [7, 13, 16, 17]]) 17 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_202

theorem s_Q3_adj_p_799 : FcLB (evalCNF [[9, 10], [14, 15], [2, 11, 12], [3, 9, 11, 13], [5, 10, 14, 16], [6, 12, 15, 17], [7, 13, 16, 17]]) 18 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_798

theorem s_Q3_adj_p_800 : FcLB (evalCNF [[14, 15], [1, 9, 10], [2, 11, 12], [3, 9, 11, 13], [5, 10, 14, 16], [6, 12, 15, 17], [7, 13, 16, 17]]) 19 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_799

theorem s_Q3_adj_p_801 : FcLB (evalCNF [[12, 17], [16, 17]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Q3_adj_p_802 : FcLB (evalCNF [[11], [12, 17], [16, 17]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_801

theorem s_Q3_adj_p_803 : FcLB (evalCNF [[10], [11], [12, 17], [16, 17]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_802

theorem s_Q3_adj_p_804 : FcLB (evalCNF [[9, 10], [9, 11], [11, 12], [12, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_adj_p_805 : FcLB (evalCNF [[9, 10], [9, 11], [10, 16], [11, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_adj_p_806 : FcLB (evalCNF [[11, 12], [12, 17]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Q3_adj_p_807 : FcLB (evalCNF [[16], [11, 12], [12, 17]]) 3 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_806

theorem s_Q3_adj_p_808 : FcLB (evalCNF [[9], [16], [11, 12], [12, 17]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_807

theorem s_Q3_adj_p_809 : FcLB (evalCNF [[10, 16], [16, 17]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Q3_adj_p_810 : FcLB (evalCNF [[12], [10, 16], [16, 17]]) 3 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_809

theorem s_Q3_adj_p_811 : FcLB (evalCNF [[9], [12], [10, 16], [16, 17]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_810

theorem s_Q3_adj_p_812 : FcLB (evalCNF [[9, 10], [10, 16]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Q3_adj_p_813 : FcLB (evalCNF [[17], [9, 10], [10, 16]]) 3 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_812

theorem s_Q3_adj_p_814 : FcLB (evalCNF [[11], [17], [9, 10], [10, 16]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_813

theorem s_Q3_adj_p_815 : FcLB (evalCNF [[9, 11], [11, 12]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Q3_adj_p_816 : FcLB (evalCNF [[17], [9, 11], [11, 12]]) 3 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_815

theorem s_Q3_adj_p_817 : FcLB (evalCNF [[10], [17], [9, 11], [11, 12]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_816

theorem s_Q3_adj_p_818 : FcLB (evalCNF [[9, 10], [9, 11], [10, 16], [11, 12], [12, 17], [16, 17]]) 8 :=
  have hn : isNormCNF [[9, 10], [9, 11], [10, 16], [11, 12], [12, 17], [16, 17]] = true := rfl
  have hr0_9 : restrictCNF [[9, 10], [9, 11], [10, 16], [11, 12], [12, 17], [16, 17]] 9 false = [[10], [11], [12, 17], [16, 17]] := rfl
  have hn0_9 : isNormCNF [[10], [11], [12, 17], [16, 17]] = true := rfl
  have hr1_9 : restrictCNF [[9, 10], [9, 11], [10, 16], [11, 12], [12, 17], [16, 17]] 9 true = [[10, 16], [11, 12], [12, 17], [16, 17]] := rfl
  have hr0_10 : restrictCNF [[9, 10], [9, 11], [10, 16], [11, 12], [12, 17], [16, 17]] 10 false = [[9], [16], [11, 12], [12, 17]] := rfl
  have hn0_10 : isNormCNF [[9], [16], [11, 12], [12, 17]] = true := rfl
  have hr1_10 : restrictCNF [[9, 10], [9, 11], [10, 16], [11, 12], [12, 17], [16, 17]] 10 true = [[9, 11], [11, 12], [12, 17], [16, 17]] := rfl
  have hn1_10 : isNormCNF [[9, 11], [11, 12], [12, 17], [16, 17]] = true := rfl
  have hr0_11 : restrictCNF [[9, 10], [9, 11], [10, 16], [11, 12], [12, 17], [16, 17]] 11 false = [[9], [12], [10, 16], [16, 17]] := rfl
  have hn0_11 : isNormCNF [[9], [12], [10, 16], [16, 17]] = true := rfl
  have hr1_11 : restrictCNF [[9, 10], [9, 11], [10, 16], [11, 12], [12, 17], [16, 17]] 11 true = [[9, 10], [10, 16], [12, 17], [16, 17]] := rfl
  have hn1_11 : isNormCNF [[9, 10], [10, 16], [12, 17], [16, 17]] = true := rfl
  have hr0_12 : restrictCNF [[9, 10], [9, 11], [10, 16], [11, 12], [12, 17], [16, 17]] 12 false = [[11], [17], [9, 10], [10, 16]] := rfl
  have hn0_12 : isNormCNF [[11], [17], [9, 10], [10, 16]] = true := rfl
  have hr1_12 : restrictCNF [[9, 10], [9, 11], [10, 16], [11, 12], [12, 17], [16, 17]] 12 true = [[9, 10], [9, 11], [10, 16], [16, 17]] := rfl
  have hn1_12 : isNormCNF [[9, 10], [9, 11], [10, 16], [16, 17]] = true := rfl
  have hr0_16 : restrictCNF [[9, 10], [9, 11], [10, 16], [11, 12], [12, 17], [16, 17]] 16 false = [[10], [17], [9, 11], [11, 12]] := rfl
  have hn0_16 : isNormCNF [[10], [17], [9, 11], [11, 12]] = true := rfl
  have hr1_16 : restrictCNF [[9, 10], [9, 11], [10, 16], [11, 12], [12, 17], [16, 17]] 16 true = [[9, 10], [9, 11], [11, 12], [12, 17]] := rfl
  have hn1_16 : isNormCNF [[9, 10], [9, 11], [11, 12], [12, 17]] = true := rfl
  have hr0_17 : restrictCNF [[9, 10], [9, 11], [10, 16], [11, 12], [12, 17], [16, 17]] 17 false = [[12], [16], [9, 10], [9, 11]] := rfl
  have hn0_17 : isNormCNF [[12], [16], [9, 10], [9, 11]] = true := rfl
  have hr1_17 : restrictCNF [[9, 10], [9, 11], [10, 16], [11, 12], [12, 17], [16, 17]] 17 true = [[9, 10], [9, 11], [10, 16], [11, 12]] := rfl
  have hn1_17 : isNormCNF [[9, 10], [9, 11], [10, 16], [11, 12]] = true := rfl
  cnf_first_gate (vs := [9, 10, 11, 12, 16, 17]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_803 rfl (le_of_ble rfl) s_Q3_adj_p_291) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_90) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_291) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_291)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_803 rfl (le_of_ble rfl) s_Q3_adj_p_291) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_517) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_291) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_291)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_803 rfl (le_of_ble rfl) s_Q3_adj_p_291) (fg_km2_d2 hn hn0_9 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_85) (fg_km1_d2 hn hn0_12 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_291) (fg_km1_d2 hn hn1_12 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_291)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_803 rfl (le_of_ble rfl) s_Q3_adj_p_291) (fg_km2_d2 hn hn0_9 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_804) (fg_km1_d2 hn hn0_16 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_291) (fg_km1_d2 hn hn1_16 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_291)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_9 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_803 rfl (le_of_ble rfl) s_Q3_adj_p_291) (fg_km2_d2 hn hn0_9 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_805) (fg_km1_d2 hn hn0_17 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_291) (fg_km1_d2 hn hn1_17 hr1_9 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_291)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_808 rfl (le_of_ble rfl) s_Q3_adj_p_90) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_517) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_90) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_90)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_808 rfl (le_of_ble rfl) s_Q3_adj_p_90) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_85) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_90) (fg_km1_d2 hn hn1_12 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_90)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_10 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_808 rfl (le_of_ble rfl) s_Q3_adj_p_90) (fg_km2_d2 hn hn0_10 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_804) (fg_km1_d2 hn hn0_16 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_90) (fg_km1_d2 hn hn1_16 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_90)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_10 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_808 rfl (le_of_ble rfl) s_Q3_adj_p_90) (fg_km2_d2 hn hn0_10 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_805) (fg_km1_d2 hn hn0_17 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_90) (fg_km1_d2 hn hn1_17 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_90)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_811 rfl (le_of_ble rfl) s_Q3_adj_p_517) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_85) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_517) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_517)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_11 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_811 rfl (le_of_ble rfl) s_Q3_adj_p_517) (fg_km2_d2 hn hn0_11 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_804) (fg_km1_d2 hn hn0_16 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_517) (fg_km1_d2 hn hn1_16 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_517)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_11 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_811 rfl (le_of_ble rfl) s_Q3_adj_p_517) (fg_km2_d2 hn hn0_11 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_805) (fg_km1_d2 hn hn0_17 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_517) (fg_km1_d2 hn hn1_17 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_517)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_814 rfl (le_of_ble rfl) s_Q3_adj_p_85) (fg_km2_d2 hn hn0_12 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_804) (fg_km1_d2 hn hn0_16 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_85) (fg_km1_d2 hn hn1_16 hr1_12 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_85)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_814 rfl (le_of_ble rfl) s_Q3_adj_p_85) (fg_km2_d2 hn hn0_12 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_805) (fg_km1_d2 hn hn0_17 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_85) (fg_km1_d2 hn hn1_17 hr1_12 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_85)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_16 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_817 rfl (le_of_ble rfl) s_Q3_adj_p_804) (fg_km2_d2 hn hn0_16 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_805) (fg_km1_d2 hn hn0_17 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_804) (fg_km1_d2 hn hn1_17 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_804)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_Q3_adj_p_819 : FcLB (evalCNF [[9, 10], [10, 16], [11, 12], [12, 17], [9, 11, 13], [13, 16, 17]]) 9 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_818

theorem s_Q3_adj_p_820 : FcLB (evalCNF [[9, 10], [10, 16], [11, 12], [6, 12, 17], [9, 11, 13], [13, 16, 17]]) 10 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_819

theorem s_Q3_adj_p_821 : FcLB (evalCNF [[9, 10], [11, 12], [13, 17], [6, 12, 17], [9, 11, 13]]) 9 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_111 s_Q3_adj_p_121

theorem s_Q3_adj_p_822 : FcLB (evalCNF [[9, 10], [11, 12], [6, 12, 17], [9, 11, 13], [13, 16, 17]]) 10 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_821

theorem s_Q3_adj_p_823 : FcLB (evalCNF [[9, 10], [11, 12], [5, 10, 16], [6, 12, 17], [9, 11, 13], [13, 16, 17]]) 12 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_820 s_Q3_adj_p_822

theorem s_Q3_adj_p_824 : FcLB (evalCNF [[9, 10], [11, 12], [5, 10, 16], [6, 12, 17], [9, 11, 13], [7, 13, 16, 17]]) 13 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_823

theorem s_Q3_adj_p_825 : FcLB (evalCNF [[9, 10], [11, 12], [5, 10, 16], [6, 12, 17], [3, 9, 11, 13], [7, 13, 16, 17]]) 14 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_824

theorem s_Q3_adj_p_826 : FcLB (evalCNF [[9, 10], [2, 11, 12], [5, 10, 16], [6, 12, 17], [3, 9, 11, 13], [7, 13, 16, 17]]) 15 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_825

theorem s_Q3_adj_p_827 : FcLB (evalCNF [[1, 9, 10], [2, 11, 12], [5, 10, 16], [6, 12, 17], [3, 9, 11, 13], [7, 13, 16, 17]]) 16 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_826

theorem s_Q3_adj_p_828 : FcLB (evalCNF [[1, 9, 10], [2, 11, 12], [5, 10, 16], [3, 9, 11, 13], [6, 12, 15, 17], [7, 13, 16, 17]]) 17 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_827

theorem s_Q3_adj_p_829 : FcLB (evalCNF [[1, 9, 10], [2, 11, 12], [3, 9, 11, 13], [5, 10, 14, 16], [6, 12, 15, 17], [7, 13, 16, 17]]) 18 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_828

theorem s_Q3_adj_p_830 : FcLB (evalCNF [[9, 10], [9, 11], [10, 16], [11, 12], [16, 17], [12, 15, 17]]) 9 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_818

theorem s_Q3_adj_p_831 : FcLB (evalCNF [[9, 10], [10, 16], [11, 12], [9, 11, 13], [12, 15, 17], [13, 16, 17]]) 10 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_830

theorem s_Q3_adj_p_832 : FcLB (evalCNF [[4], [9, 10], [10, 16], [11, 12], [12, 17], [9, 11, 13], [13, 16, 17]]) 10 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_819

theorem s_Q3_adj_p_833 : FcLB (evalCNF [[4, 15], [11, 12], [11, 13], [12, 15, 17], [13, 16, 17]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_3

theorem s_Q3_adj_p_834 : FcLB (evalCNF [[10], [4, 15], [11, 12], [11, 13], [12, 15, 17], [13, 16, 17]]) 9 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_833

theorem s_Q3_adj_p_835 : FcLB (evalCNF [[4, 15], [10, 16], [11, 12], [12, 15, 17], [13, 16, 17]]) 9 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_283

theorem s_Q3_adj_p_836 : FcLB (evalCNF [[4, 15], [11, 12], [11, 13], [13, 17], [12, 15, 17]]) 7 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_26 s_Q3_adj_p_27

theorem s_Q3_adj_p_837 : FcLB (evalCNF [[4, 15], [11, 12], [13, 17], [9, 11, 13], [12, 15, 17]]) 9 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_836 s_Q3_adj_p_282

theorem s_Q3_adj_p_838 : FcLB (evalCNF [[4, 15], [11, 12], [9, 11, 13], [12, 15, 17], [13, 16, 17]]) 10 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_837

theorem s_Q3_adj_p_839 : FcLB (evalCNF [[15], [9, 10], [10, 16], [16, 17]]) 5 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_83

theorem s_Q3_adj_p_840 : FcLB (evalCNF [[9, 10], [10, 16], [15, 17], [16, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_adj_p_841 : FcLB (evalCNF [[4, 15], [9, 10], [10, 16], [15, 17], [16, 17]]) 7 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_839 s_Q3_adj_p_840

theorem s_Q3_adj_p_842 : FcLB (evalCNF [[4, 15], [9, 10], [10, 16], [15, 17], [13, 16, 17]]) 8 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_841

theorem s_Q3_adj_p_843 : FcLB (evalCNF [[4, 15], [9, 10], [10, 16], [12, 15, 17], [13, 16, 17]]) 9 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_842

theorem s_Q3_adj_p_844 : FcLB (evalCNF [[11], [4, 15], [9, 10], [10, 16], [15, 17], [13, 16, 17]]) 9 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_842

theorem s_Q3_adj_p_845 : FcLB (evalCNF [[4], [9, 10], [10, 16], [9, 11, 13], [13, 16, 17]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_196

theorem s_Q3_adj_p_846 : FcLB (evalCNF [[4, 15], [9, 10], [10, 16], [9, 11, 13], [13, 16, 17]]) 9 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_845

theorem s_Q3_adj_p_847 : FcLB (evalCNF [[4, 15], [9, 10], [9, 11], [10, 16], [11, 12], [16, 17], [12, 15, 17]]) 10 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_830

theorem s_Q3_adj_p_848 : FcLB (evalCNF [[10], [4, 15], [11, 12], [13, 17], [9, 11, 13], [12, 15, 17]]) 10 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_837

theorem s_Q3_adj_p_849 : FcLB (evalCNF [[9, 10], [9, 11], [11, 12]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_adj_p_850 : FcLB (evalCNF [[15], [9, 10], [9, 11], [11, 12]]) 5 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_849

theorem s_Q3_adj_p_851 : FcLB (evalCNF [[9, 10], [9, 11], [11, 12], [12, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_adj_p_852 : FcLB (evalCNF [[4, 15], [9, 10], [9, 11], [11, 12], [12, 15]]) 7 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_850 s_Q3_adj_p_851

theorem s_Q3_adj_p_853 : FcLB (evalCNF [[4, 15], [9, 10], [9, 11], [11, 12], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_852

theorem s_Q3_adj_p_854 : FcLB (evalCNF [[4, 15], [9, 10], [11, 12], [9, 11, 13], [12, 15, 17]]) 9 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_853

theorem s_Q3_adj_p_855 : FcLB (evalCNF [[9, 10], [10, 16], [11, 12], [12, 15], [13, 16], [9, 11, 13]]) 8 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_127

theorem s_Q3_adj_p_856 : FcLB (evalCNF [[4, 15], [9, 10], [10, 16], [11, 12], [12, 15], [13, 16], [9, 11, 13]]) 10 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_177 s_Q3_adj_p_855

theorem s_Q3_adj_p_857 : FcLB (evalCNF [[4, 15], [9, 10], [10, 16], [11, 12], [9, 11, 13], [12, 15, 17], [13, 16, 17]]) 12 :=
  have hn : isNormCNF [[4, 15], [9, 10], [10, 16], [11, 12], [9, 11, 13], [12, 15, 17], [13, 16, 17]] = true := rfl
  have hr0_4 : restrictCNF [[4, 15], [9, 10], [10, 16], [11, 12], [9, 11, 13], [12, 15, 17], [13, 16, 17]] 4 false = [[15], [9, 10], [10, 16], [11, 12], [9, 11, 13], [13, 16, 17]] := rfl
  have hn0_4 : isNormCNF [[15], [9, 10], [10, 16], [11, 12], [9, 11, 13], [13, 16, 17]] = true := rfl
  have hr1_4 : restrictCNF [[4, 15], [9, 10], [10, 16], [11, 12], [9, 11, 13], [12, 15, 17], [13, 16, 17]] 4 true = [[9, 10], [10, 16], [11, 12], [9, 11, 13], [12, 15, 17], [13, 16, 17]] := rfl
  have hr0_9 : restrictCNF [[4, 15], [9, 10], [10, 16], [11, 12], [9, 11, 13], [12, 15, 17], [13, 16, 17]] 9 false = [[10], [4, 15], [11, 12], [11, 13], [12, 15, 17], [13, 16, 17]] := rfl
  have hn0_9 : isNormCNF [[10], [4, 15], [11, 12], [11, 13], [12, 15, 17], [13, 16, 17]] = true := rfl
  have hr1_9 : restrictCNF [[4, 15], [9, 10], [10, 16], [11, 12], [9, 11, 13], [12, 15, 17], [13, 16, 17]] 9 true = [[4, 15], [10, 16], [11, 12], [12, 15, 17], [13, 16, 17]] := rfl
  have hn1_9 : isNormCNF [[4, 15], [10, 16], [11, 12], [12, 15, 17], [13, 16, 17]] = true := rfl
  have hr0_10 : restrictCNF [[4, 15], [9, 10], [10, 16], [11, 12], [9, 11, 13], [12, 15, 17], [13, 16, 17]] 10 false = [[9], [16], [4, 15], [11, 12], [12, 15, 17]] := rfl
  have hn0_10 : isNormCNF [[9], [16], [4, 15], [11, 12], [12, 15, 17]] = true := rfl
  have hr1_10 : restrictCNF [[4, 15], [9, 10], [10, 16], [11, 12], [9, 11, 13], [12, 15, 17], [13, 16, 17]] 10 true = [[4, 15], [11, 12], [9, 11, 13], [12, 15, 17], [13, 16, 17]] := rfl
  have hn1_10 : isNormCNF [[4, 15], [11, 12], [9, 11, 13], [12, 15, 17], [13, 16, 17]] = true := rfl
  have hr0_11 : restrictCNF [[4, 15], [9, 10], [10, 16], [11, 12], [9, 11, 13], [12, 15, 17], [13, 16, 17]] 11 false = [[12], [4, 15], [9, 10], [9, 13], [10, 16], [13, 16, 17]] := rfl
  have hn0_11 : isNormCNF [[12], [4, 15], [9, 10], [9, 13], [10, 16], [13, 16, 17]] = true := rfl
  have hr1_11 : restrictCNF [[4, 15], [9, 10], [10, 16], [11, 12], [9, 11, 13], [12, 15, 17], [13, 16, 17]] 11 true = [[4, 15], [9, 10], [10, 16], [12, 15, 17], [13, 16, 17]] := rfl
  have hn1_11 : isNormCNF [[4, 15], [9, 10], [10, 16], [12, 15, 17], [13, 16, 17]] = true := rfl
  have hr0_12 : restrictCNF [[4, 15], [9, 10], [10, 16], [11, 12], [9, 11, 13], [12, 15, 17], [13, 16, 17]] 12 false = [[11], [4, 15], [9, 10], [10, 16], [15, 17], [13, 16, 17]] := rfl
  have hn0_12 : isNormCNF [[11], [4, 15], [9, 10], [10, 16], [15, 17], [13, 16, 17]] = true := rfl
  have hr1_12 : restrictCNF [[4, 15], [9, 10], [10, 16], [11, 12], [9, 11, 13], [12, 15, 17], [13, 16, 17]] 12 true = [[4, 15], [9, 10], [10, 16], [9, 11, 13], [13, 16, 17]] := rfl
  have hn1_12 : isNormCNF [[4, 15], [9, 10], [10, 16], [9, 11, 13], [13, 16, 17]] = true := rfl
  have hr0_13 : restrictCNF [[4, 15], [9, 10], [10, 16], [11, 12], [9, 11, 13], [12, 15, 17], [13, 16, 17]] 13 false = [[4, 15], [9, 10], [9, 11], [10, 16], [11, 12], [16, 17], [12, 15, 17]] := rfl
  have hn0_13 : isNormCNF [[4, 15], [9, 10], [9, 11], [10, 16], [11, 12], [16, 17], [12, 15, 17]] = true := rfl
  have hr1_13 : restrictCNF [[4, 15], [9, 10], [10, 16], [11, 12], [9, 11, 13], [12, 15, 17], [13, 16, 17]] 13 true = [[4, 15], [9, 10], [10, 16], [11, 12], [12, 15, 17]] := rfl
  have hn1_13 : isNormCNF [[4, 15], [9, 10], [10, 16], [11, 12], [12, 15, 17]] = true := rfl
  have hr0_15 : restrictCNF [[4, 15], [9, 10], [10, 16], [11, 12], [9, 11, 13], [12, 15, 17], [13, 16, 17]] 15 false = [[4], [9, 10], [10, 16], [11, 12], [12, 17], [9, 11, 13], [13, 16, 17]] := rfl
  have hn0_15 : isNormCNF [[4], [9, 10], [10, 16], [11, 12], [12, 17], [9, 11, 13], [13, 16, 17]] = true := rfl
  have hr1_15 : restrictCNF [[4, 15], [9, 10], [10, 16], [11, 12], [9, 11, 13], [12, 15, 17], [13, 16, 17]] 15 true = [[9, 10], [10, 16], [11, 12], [9, 11, 13], [13, 16, 17]] := rfl
  have hn1_15 : isNormCNF [[9, 10], [10, 16], [11, 12], [9, 11, 13], [13, 16, 17]] = true := rfl
  have hr0_16 : restrictCNF [[4, 15], [9, 10], [10, 16], [11, 12], [9, 11, 13], [12, 15, 17], [13, 16, 17]] 16 false = [[10], [4, 15], [11, 12], [13, 17], [9, 11, 13], [12, 15, 17]] := rfl
  have hn0_16 : isNormCNF [[10], [4, 15], [11, 12], [13, 17], [9, 11, 13], [12, 15, 17]] = true := rfl
  have hr1_16 : restrictCNF [[4, 15], [9, 10], [10, 16], [11, 12], [9, 11, 13], [12, 15, 17], [13, 16, 17]] 16 true = [[4, 15], [9, 10], [11, 12], [9, 11, 13], [12, 15, 17]] := rfl
  have hn1_16 : isNormCNF [[4, 15], [9, 10], [11, 12], [9, 11, 13], [12, 15, 17]] = true := rfl
  have hr0_17 : restrictCNF [[4, 15], [9, 10], [10, 16], [11, 12], [9, 11, 13], [12, 15, 17], [13, 16, 17]] 17 false = [[4, 15], [9, 10], [10, 16], [11, 12], [12, 15], [13, 16], [9, 11, 13]] := rfl
  have hn0_17 : isNormCNF [[4, 15], [9, 10], [10, 16], [11, 12], [12, 15], [13, 16], [9, 11, 13]] = true := rfl
  have hr1_17 : restrictCNF [[4, 15], [9, 10], [10, 16], [11, 12], [9, 11, 13], [12, 15, 17], [13, 16, 17]] 17 true = [[4, 15], [9, 10], [10, 16], [11, 12], [9, 11, 13]] := rfl
  have hn1_17 : isNormCNF [[4, 15], [9, 10], [10, 16], [11, 12], [9, 11, 13]] = true := rfl
  cnf_first_gate (vs := [4, 9, 10, 11, 12, 13, 15, 16, 17]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_198) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_198) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_831) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_831)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_198) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_198) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_831) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_831)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_198) (fg_km1_d2 hn hn1_11 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_198) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_831) (fg_km1_d2 hn hn1_11 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_831)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_198) (fg_km1_d2 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_198) (fg_km1_d2 hn hn0_12 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_831) (fg_km1_d2 hn hn1_12 hr1_4 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_831)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_198) (fg_km1_d2 hn hn1_13 hr0_4 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_198) (fg_km1_d2 hn hn0_13 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_831) (fg_km1_d2 hn hn1_13 hr1_4 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_831)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_4 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_198) (fg_km4 hn hn0_4 hr0_4 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_832) (fg_km1_d2 hn hn0_15 hr1_4 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_831) (fg_km1_d1 hn hr1_4 rfl (le_of_ble rfl) s_Q3_adj_p_831)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_4 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_198) (fg_km1_d2 hn hn1_16 hr0_4 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_198) (fg_km1_d2 hn hn0_16 hr1_4 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_831) (fg_km1_d2 hn hn1_16 hr1_4 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_831)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_4 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_198) (fg_km1_d2 hn hn1_17 hr0_4 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_198) (fg_km1_d2 hn hn0_17 hr1_4 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_831) (fg_km1_d2 hn hn1_17 hr1_4 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_831)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_834) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_834) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_835) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_835)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_834) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_834) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_835) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_835)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_834) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_834) (fg_km1_d2 hn hn0_12 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_835) (fg_km1_d2 hn hn1_12 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_835)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_834) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_834) (fg_km1_d2 hn hn0_13 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_835) (fg_km1_d2 hn hn1_13 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_835)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_9 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_834) (fg_km1_d2 hn hn1_15 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_834) (fg_km1_d2 hn hn0_15 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_835) (fg_km1_d2 hn hn1_15 hr1_9 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_835)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_834) (fg_km1_d2 hn hn1_16 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_834) (fg_km1_d2 hn hn0_16 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_835) (fg_km1_d2 hn hn1_16 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_835)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_834) (fg_km1_d2 hn hn1_17 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_834) (fg_km1_d2 hn hn0_17 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_835) (fg_km1_d2 hn hn1_17 hr1_9 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_835)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km3 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_838) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_843) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_838) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_838)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_844) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_846) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_838) (fg_km1_d2 hn hn1_12 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_838)) (forall_mem_cons (forall_bool2 (fg_km2_d1 hn hr0_13 rfl (le_of_ble rfl) s_Q3_adj_p_847) (fg_km3 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_838) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_838) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_838)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_832) (fg_km3 hn hn1_15 hr1_10 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_838) (fg_km1_d2 hn hn0_15 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_838) (fg_km1_d2 hn hn1_15 hr1_10 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_838)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_848) (fg_km2_d2 hn hn0_10 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_854) (fg_km1_d2 hn hn0_16 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_838) (fg_km1_d2 hn hn1_16 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_838)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_856) (fg_km3 hn hn1_17 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_838) (fg_km1_d2 hn hn0_17 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_838) (fg_km1_d2 hn hn1_17 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_838)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_844) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_846) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_843) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_843)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_847) (fg_km4 hn hn0_11 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_847) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_843) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_843)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_832) (fg_km4 hn hn0_11 hr0_11 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_832) (fg_km1_d2 hn hn0_15 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_843) (fg_km1_d2 hn hn1_15 hr1_11 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_843)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_848) (fg_km2_d2 hn hn0_11 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_854) (fg_km1_d2 hn hn0_16 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_843) (fg_km1_d2 hn hn1_16 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_843)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_856) (fg_km4 hn hn0_11 hr0_11 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_856) (fg_km1_d2 hn hn0_17 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_843) (fg_km1_d2 hn hn1_17 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_843)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_844) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_844) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_846) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_846)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_12 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_844) (fg_km1_d2 hn hn1_15 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_844) (fg_km1_d2 hn hn0_15 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_846) (fg_km1_d2 hn hn1_15 hr1_12 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_846)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_12 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_844) (fg_km1_d2 hn hn1_16 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_844) (fg_km1_d2 hn hn0_16 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_846) (fg_km1_d2 hn hn1_16 hr1_12 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_846)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_12 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_844) (fg_km1_d2 hn hn1_17 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_844) (fg_km1_d2 hn hn0_17 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_846) (fg_km1_d2 hn hn1_17 hr1_12 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_846)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_13 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_847) (fg_km1_d2 hn hn1_15 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_847) (fg_km2_d2 hn hn1_13 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_832) (fg_km3 hn hn1_15 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_847)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_13 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_847) (fg_km1_d2 hn hn1_16 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_847) (fg_km2_d2 hn hn1_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_848) (fg_km2_d2 hn hn1_13 hr1_13 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_854)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_847) (fg_km1_d2 hn hn1_17 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_847) (fg_km2_d2 hn hn1_13 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_856) (fg_km3 hn hn1_17 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_847)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_832) (fg_km1_d2 hn hn1_16 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_832) (fg_km2_d2 hn hn1_15 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_848) (fg_km2_d2 hn hn1_15 hr1_15 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_854)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_15 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_832) (fg_km1_d2 hn hn1_17 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_832) (fg_km2_d2 hn hn1_15 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_856) (fg_km3 hn hn1_17 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_832)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_848) (fg_km1_d2 hn hn1_17 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_848) (fg_km1_d2 hn hn0_17 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_854) (fg_km1_d2 hn hn1_17 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_854)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_Q3_adj_p_858 : FcLB (evalCNF [[4, 15], [9, 10], [10, 16], [2, 11, 12], [9, 11, 13], [12, 15, 17], [13, 16, 17]]) 13 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_857

theorem s_Q3_adj_p_859 : FcLB (evalCNF [[4, 15], [9, 10], [11, 12], [9, 11, 13], [12, 15, 17], [13, 16, 17]]) 11 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_123

theorem s_Q3_adj_p_860 : FcLB (evalCNF [[15], [9, 10], [9, 13], [13, 17]]) 5 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_142

theorem s_Q3_adj_p_861 : FcLB (evalCNF [[4, 15], [9, 10], [9, 13], [13, 17], [15, 17]]) 7 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_860 s_Q3_adj_p_447

theorem s_Q3_adj_p_862 : FcLB (evalCNF [[4, 15], [9, 10], [9, 13], [15, 17], [13, 16, 17]]) 8 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_861

theorem s_Q3_adj_p_863 : FcLB (evalCNF [[4, 15], [9, 10], [9, 13], [12, 15, 17], [13, 16, 17]]) 9 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_862

theorem s_Q3_adj_p_864 : FcLB (evalCNF [[4, 15], [9, 10], [9, 11, 13], [12, 15, 17], [13, 16, 17]]) 10 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_863

theorem s_Q3_adj_p_865 : FcLB (evalCNF [[9], [2, 12], [4, 15], [13, 17], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_535

theorem s_Q3_adj_p_866 : FcLB (evalCNF [[2, 12], [4, 15], [9, 13], [13, 17], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_535

theorem s_Q3_adj_p_867 : FcLB (evalCNF [[2, 12], [4, 15], [9, 10], [9, 13], [13, 17], [12, 15, 17]]) 10 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_865 s_Q3_adj_p_866

theorem s_Q3_adj_p_868 : FcLB (evalCNF [[2, 12], [4, 15], [9, 10], [9, 13], [12, 15, 17], [13, 16, 17]]) 11 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_867

theorem s_Q3_adj_p_869 : FcLB (evalCNF [[15], [2, 11], [9, 10], [13, 17], [9, 11, 13]]) 8 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_613

theorem s_Q3_adj_p_870 : FcLB (evalCNF [[2, 11], [9, 10], [13, 17], [15, 17], [9, 11, 13]]) 8 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_613

theorem s_Q3_adj_p_871 : FcLB (evalCNF [[2, 11], [4, 15], [9, 10], [13, 17], [15, 17], [9, 11, 13]]) 10 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_869 s_Q3_adj_p_870

theorem s_Q3_adj_p_872 : FcLB (evalCNF [[2, 11], [4, 15], [9, 10], [15, 17], [9, 11, 13], [13, 16, 17]]) 11 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_871

theorem s_Q3_adj_p_873 : FcLB (evalCNF [[9, 10], [2, 11, 12], [9, 11, 13], [13, 16, 17]]) 9 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_573

theorem s_Q3_adj_p_874 : FcLB (evalCNF [[15], [9, 10], [2, 11, 12], [9, 11, 13], [13, 16, 17]]) 10 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_873

theorem s_Q3_adj_p_875 : FcLB (evalCNF [[9, 10], [2, 11, 12], [9, 11, 13], [12, 15, 17], [13, 16, 17]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_123

theorem s_Q3_adj_p_876 : FcLB (evalCNF [[9, 10], [11, 12], [12, 17], [9, 11, 13], [13, 16, 17]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_366

theorem s_Q3_adj_p_877 : FcLB (evalCNF [[9, 10], [12, 17], [2, 11, 12], [9, 11, 13], [13, 16, 17]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_876

theorem s_Q3_adj_p_878 : FcLB (evalCNF [[4], [9, 10], [12, 17], [2, 11, 12], [9, 11, 13], [13, 16, 17]]) 10 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_877

theorem s_Q3_adj_p_879 : FcLB (evalCNF [[4, 15], [11, 13], [2, 11, 12], [12, 15, 17], [13, 16, 17]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_833

theorem s_Q3_adj_p_880 : FcLB (evalCNF [[10], [4, 15], [11, 13], [2, 11, 12], [12, 15, 17], [13, 16, 17]]) 10 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_879

theorem s_Q3_adj_p_881 : FcLB (evalCNF [[4, 15], [2, 11, 12], [12, 15, 17], [13, 16, 17]]) 9 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_536

theorem s_Q3_adj_p_882 : FcLB (evalCNF [[4, 15], [2, 11, 12], [9, 11, 13], [12, 15, 17], [13, 16, 17]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_838

theorem s_Q3_adj_p_883 : FcLB (evalCNF [[9], [4, 15], [11, 12], [16, 17], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_300

theorem s_Q3_adj_p_884 : FcLB (evalCNF [[4, 15], [9, 11], [11, 12], [16, 17], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_300

theorem s_Q3_adj_p_885 : FcLB (evalCNF [[4, 15], [9, 10], [9, 11], [11, 12], [16, 17], [12, 15, 17]]) 10 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_883 s_Q3_adj_p_884

theorem s_Q3_adj_p_886 : FcLB (evalCNF [[4, 15], [9, 10], [9, 11], [16, 17], [2, 11, 12], [12, 15, 17]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_885

theorem s_Q3_adj_p_887 : FcLB (evalCNF [[4, 15], [9, 10], [11, 12], [13, 17], [9, 11, 13], [12, 15, 17]]) 10 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_122

theorem s_Q3_adj_p_888 : FcLB (evalCNF [[4, 15], [9, 10], [13, 17], [2, 11, 12], [9, 11, 13], [12, 15, 17]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_887

theorem s_Q3_adj_p_889 : FcLB (evalCNF [[4, 15], [9, 10], [2, 11, 12], [9, 11, 13], [12, 15, 17]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_854

theorem s_Q3_adj_p_890 : FcLB (evalCNF [[15], [9, 10], [11, 12], [13, 16], [9, 11, 13]]) 8 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_137

theorem s_Q3_adj_p_891 : FcLB (evalCNF [[4, 15], [9, 10], [11, 12], [12, 15], [13, 16], [9, 11, 13]]) 10 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_890 s_Q3_adj_p_178

theorem s_Q3_adj_p_892 : FcLB (evalCNF [[4, 15], [9, 10], [12, 15], [13, 16], [2, 11, 12], [9, 11, 13]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_891

theorem s_Q3_adj_p_893 : FcLB (evalCNF [[9], [4, 15], [2, 11, 12], [12, 15, 17], [13, 16, 17]]) 10 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_881

theorem s_Q3_adj_p_894 : FcLB (evalCNF [[4, 15], [9, 10], [2, 11, 12], [9, 11, 13], [12, 15, 17], [13, 16, 17]]) 13 :=
  have hn : isNormCNF [[4, 15], [9, 10], [2, 11, 12], [9, 11, 13], [12, 15, 17], [13, 16, 17]] = true := rfl
  have hr0_2 : restrictCNF [[4, 15], [9, 10], [2, 11, 12], [9, 11, 13], [12, 15, 17], [13, 16, 17]] 2 false = [[4, 15], [9, 10], [11, 12], [9, 11, 13], [12, 15, 17], [13, 16, 17]] := rfl
  have hr1_2 : restrictCNF [[4, 15], [9, 10], [2, 11, 12], [9, 11, 13], [12, 15, 17], [13, 16, 17]] 2 true = [[4, 15], [9, 10], [9, 11, 13], [12, 15, 17], [13, 16, 17]] := rfl
  have hn1_2 : isNormCNF [[4, 15], [9, 10], [9, 11, 13], [12, 15, 17], [13, 16, 17]] = true := rfl
  have hr0_4 : restrictCNF [[4, 15], [9, 10], [2, 11, 12], [9, 11, 13], [12, 15, 17], [13, 16, 17]] 4 false = [[15], [9, 10], [2, 11, 12], [9, 11, 13], [13, 16, 17]] := rfl
  have hn0_4 : isNormCNF [[15], [9, 10], [2, 11, 12], [9, 11, 13], [13, 16, 17]] = true := rfl
  have hr1_4 : restrictCNF [[4, 15], [9, 10], [2, 11, 12], [9, 11, 13], [12, 15, 17], [13, 16, 17]] 4 true = [[9, 10], [2, 11, 12], [9, 11, 13], [12, 15, 17], [13, 16, 17]] := rfl
  have hn1_4 : isNormCNF [[9, 10], [2, 11, 12], [9, 11, 13], [12, 15, 17], [13, 16, 17]] = true := rfl
  have hr0_9 : restrictCNF [[4, 15], [9, 10], [2, 11, 12], [9, 11, 13], [12, 15, 17], [13, 16, 17]] 9 false = [[10], [4, 15], [11, 13], [2, 11, 12], [12, 15, 17], [13, 16, 17]] := rfl
  have hn0_9 : isNormCNF [[10], [4, 15], [11, 13], [2, 11, 12], [12, 15, 17], [13, 16, 17]] = true := rfl
  have hr1_9 : restrictCNF [[4, 15], [9, 10], [2, 11, 12], [9, 11, 13], [12, 15, 17], [13, 16, 17]] 9 true = [[4, 15], [2, 11, 12], [12, 15, 17], [13, 16, 17]] := rfl
  have hn1_9 : isNormCNF [[4, 15], [2, 11, 12], [12, 15, 17], [13, 16, 17]] = true := rfl
  have hr0_10 : restrictCNF [[4, 15], [9, 10], [2, 11, 12], [9, 11, 13], [12, 15, 17], [13, 16, 17]] 10 false = [[9], [4, 15], [2, 11, 12], [12, 15, 17], [13, 16, 17]] := rfl
  have hn0_10 : isNormCNF [[9], [4, 15], [2, 11, 12], [12, 15, 17], [13, 16, 17]] = true := rfl
  have hr1_10 : restrictCNF [[4, 15], [9, 10], [2, 11, 12], [9, 11, 13], [12, 15, 17], [13, 16, 17]] 10 true = [[4, 15], [2, 11, 12], [9, 11, 13], [12, 15, 17], [13, 16, 17]] := rfl
  have hn1_10 : isNormCNF [[4, 15], [2, 11, 12], [9, 11, 13], [12, 15, 17], [13, 16, 17]] = true := rfl
  have hr0_11 : restrictCNF [[4, 15], [9, 10], [2, 11, 12], [9, 11, 13], [12, 15, 17], [13, 16, 17]] 11 false = [[2, 12], [4, 15], [9, 10], [9, 13], [12, 15, 17], [13, 16, 17]] := rfl
  have hn0_11 : isNormCNF [[2, 12], [4, 15], [9, 10], [9, 13], [12, 15, 17], [13, 16, 17]] = true := rfl
  have hr1_11 : restrictCNF [[4, 15], [9, 10], [2, 11, 12], [9, 11, 13], [12, 15, 17], [13, 16, 17]] 11 true = [[4, 15], [9, 10], [12, 15, 17], [13, 16, 17]] := rfl
  have hn1_11 : isNormCNF [[4, 15], [9, 10], [12, 15, 17], [13, 16, 17]] = true := rfl
  have hr0_12 : restrictCNF [[4, 15], [9, 10], [2, 11, 12], [9, 11, 13], [12, 15, 17], [13, 16, 17]] 12 false = [[2, 11], [4, 15], [9, 10], [15, 17], [9, 11, 13], [13, 16, 17]] := rfl
  have hn0_12 : isNormCNF [[2, 11], [4, 15], [9, 10], [15, 17], [9, 11, 13], [13, 16, 17]] = true := rfl
  have hr1_12 : restrictCNF [[4, 15], [9, 10], [2, 11, 12], [9, 11, 13], [12, 15, 17], [13, 16, 17]] 12 true = [[4, 15], [9, 10], [9, 11, 13], [13, 16, 17]] := rfl
  have hn1_12 : isNormCNF [[4, 15], [9, 10], [9, 11, 13], [13, 16, 17]] = true := rfl
  have hr0_13 : restrictCNF [[4, 15], [9, 10], [2, 11, 12], [9, 11, 13], [12, 15, 17], [13, 16, 17]] 13 false = [[4, 15], [9, 10], [9, 11], [16, 17], [2, 11, 12], [12, 15, 17]] := rfl
  have hn0_13 : isNormCNF [[4, 15], [9, 10], [9, 11], [16, 17], [2, 11, 12], [12, 15, 17]] = true := rfl
  have hr1_13 : restrictCNF [[4, 15], [9, 10], [2, 11, 12], [9, 11, 13], [12, 15, 17], [13, 16, 17]] 13 true = [[4, 15], [9, 10], [2, 11, 12], [12, 15, 17]] := rfl
  have hn1_13 : isNormCNF [[4, 15], [9, 10], [2, 11, 12], [12, 15, 17]] = true := rfl
  have hr0_15 : restrictCNF [[4, 15], [9, 10], [2, 11, 12], [9, 11, 13], [12, 15, 17], [13, 16, 17]] 15 false = [[4], [9, 10], [12, 17], [2, 11, 12], [9, 11, 13], [13, 16, 17]] := rfl
  have hn0_15 : isNormCNF [[4], [9, 10], [12, 17], [2, 11, 12], [9, 11, 13], [13, 16, 17]] = true := rfl
  have hr1_15 : restrictCNF [[4, 15], [9, 10], [2, 11, 12], [9, 11, 13], [12, 15, 17], [13, 16, 17]] 15 true = [[9, 10], [2, 11, 12], [9, 11, 13], [13, 16, 17]] := rfl
  have hn1_15 : isNormCNF [[9, 10], [2, 11, 12], [9, 11, 13], [13, 16, 17]] = true := rfl
  have hr0_16 : restrictCNF [[4, 15], [9, 10], [2, 11, 12], [9, 11, 13], [12, 15, 17], [13, 16, 17]] 16 false = [[4, 15], [9, 10], [13, 17], [2, 11, 12], [9, 11, 13], [12, 15, 17]] := rfl
  have hn0_16 : isNormCNF [[4, 15], [9, 10], [13, 17], [2, 11, 12], [9, 11, 13], [12, 15, 17]] = true := rfl
  have hr1_16 : restrictCNF [[4, 15], [9, 10], [2, 11, 12], [9, 11, 13], [12, 15, 17], [13, 16, 17]] 16 true = [[4, 15], [9, 10], [2, 11, 12], [9, 11, 13], [12, 15, 17]] := rfl
  have hn1_16 : isNormCNF [[4, 15], [9, 10], [2, 11, 12], [9, 11, 13], [12, 15, 17]] = true := rfl
  have hr0_17 : restrictCNF [[4, 15], [9, 10], [2, 11, 12], [9, 11, 13], [12, 15, 17], [13, 16, 17]] 17 false = [[4, 15], [9, 10], [12, 15], [13, 16], [2, 11, 12], [9, 11, 13]] := rfl
  have hn0_17 : isNormCNF [[4, 15], [9, 10], [12, 15], [13, 16], [2, 11, 12], [9, 11, 13]] = true := rfl
  have hr1_17 : restrictCNF [[4, 15], [9, 10], [2, 11, 12], [9, 11, 13], [12, 15, 17], [13, 16, 17]] 17 true = [[4, 15], [9, 10], [2, 11, 12], [9, 11, 13]] := rfl
  have hn1_17 : isNormCNF [[4, 15], [9, 10], [2, 11, 12], [9, 11, 13]] = true := rfl
  cnf_first_gate (vs := [2, 4, 9, 10, 11, 12, 13, 15, 16, 17]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_Q3_adj_p_859) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_Q3_adj_p_859) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_Q3_adj_p_864) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_Q3_adj_p_864)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_859) (fg_km1_d2 hn hn1_9 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_859) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_864) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_864)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_859) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_859) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_864) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_864)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_859) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_Q3_adj_p_859) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_864) (fg_km4 hn hn1_2 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_868)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_859) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_Q3_adj_p_859) (fg_km1_d2 hn hn0_12 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_864) (fg_km4 hn hn1_2 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_872)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_859) (fg_km1_d2 hn hn1_13 hr0_2 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_859) (fg_km1_d2 hn hn0_13 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_864) (fg_km1_d2 hn hn1_13 hr1_2 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_864)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_2 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_859) (fg_km1_d2 hn hn1_15 hr0_2 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_859) (fg_km1_d2 hn hn0_15 hr1_2 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_864) (fg_km1_d2 hn hn1_15 hr1_2 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_864)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_2 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_859) (fg_km1_d2 hn hn1_16 hr0_2 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_859) (fg_km1_d2 hn hn0_16 hr1_2 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_864) (fg_km1_d2 hn hn1_16 hr1_2 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_864)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_2 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_859) (fg_km1_d2 hn hn1_17 hr0_2 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_859) (fg_km1_d2 hn hn0_17 hr1_2 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_864) (fg_km1_d2 hn hn1_17 hr1_2 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_864)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_874) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_874) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_875) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_875)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_874) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_874) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_875) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_875)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_874) (fg_km1_d2 hn hn1_11 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_874) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_875) (fg_km1_d2 hn hn1_11 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_875)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_874) (fg_km1_d2 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_874) (fg_km1_d2 hn hn0_12 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_875) (fg_km1_d2 hn hn1_12 hr1_4 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_875)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_874) (fg_km1_d2 hn hn1_13 hr0_4 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_874) (fg_km1_d2 hn hn0_13 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_875) (fg_km1_d2 hn hn1_13 hr1_4 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_875)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_4 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_874) (fg_km6 hn hn0_4 hr0_4 hr1_15 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_873 rfl (le_of_ble rfl) s_Q3_adj_p_878) (fg_km1_d2 hn hn0_15 hr1_4 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_875) (fg_km1_d1 hn hr1_4 rfl (le_of_ble rfl) s_Q3_adj_p_875)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_4 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_874) (fg_km1_d2 hn hn1_16 hr0_4 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_874) (fg_km1_d2 hn hn0_16 hr1_4 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_875) (fg_km1_d2 hn hn1_16 hr1_4 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_875)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_4 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_874) (fg_km1_d2 hn hn1_17 hr0_4 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_874) (fg_km1_d2 hn hn0_17 hr1_4 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_875) (fg_km1_d2 hn hn1_17 hr1_4 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_875)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_880) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_880) (fg_km5 hn hn0_10 hr1_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_881 rfl (le_of_ble rfl) s_Q3_adj_p_880) (fg_km2_d1 hn hr1_10 rfl (le_of_ble rfl) s_Q3_adj_p_882)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_880) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_880) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_868) (fg_km4 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_868)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_880) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_880) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_872) (fg_km4 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_872)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_880) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_880) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_886) (fg_km4 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_886)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_9 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_880) (fg_km1_d2 hn hn1_15 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_880) (fg_km2_d2 hn hn1_9 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_878) (fg_km5 hn hn1_15 hr1_9 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_881 rfl (le_of_ble rfl) s_Q3_adj_p_880)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_880) (fg_km1_d2 hn hn1_16 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_880) (fg_km2_d2 hn hn1_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_888) (fg_km2_d2 hn hn1_9 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_889)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_880) (fg_km1_d2 hn hn1_17 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_880) (fg_km2_d2 hn hn1_9 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_892) (fg_km4 hn hn1_9 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_892)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_893) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_893) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_882) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_882)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_893) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_893) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_882) (fg_km1_d2 hn hn1_12 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_882)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_893) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_893) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_882) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_882)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_10 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_893) (fg_km1_d2 hn hn1_15 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_893) (fg_km1_d2 hn hn0_15 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_882) (fg_km1_d2 hn hn1_15 hr1_10 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_882)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_893) (fg_km1_d2 hn hn1_16 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_893) (fg_km1_d2 hn hn0_16 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_882) (fg_km1_d2 hn hn1_16 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_882)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_10 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_893) (fg_km1_d2 hn hn1_17 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_893) (fg_km1_d2 hn hn0_17 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_882) (fg_km1_d2 hn hn1_17 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_882)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_868) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_868) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_872) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_868)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_868) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_868) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_886) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_868)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_11 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_868) (fg_km1_d2 hn hn1_15 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_868) (fg_km2_d2 hn hn1_11 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_878) (fg_km3 hn hn1_15 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_868)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_11 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_868) (fg_km1_d2 hn hn1_16 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_868) (fg_km2_d2 hn hn1_11 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_888) (fg_km2_d2 hn hn1_11 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_889)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_11 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_868) (fg_km1_d2 hn hn1_17 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_868) (fg_km2_d2 hn hn1_11 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_892) (fg_km3 hn hn1_17 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_868)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_872) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_872) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_886) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_872)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_12 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_872) (fg_km1_d2 hn hn1_15 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_872) (fg_km2_d2 hn hn1_12 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_878) (fg_km3 hn hn1_15 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_872)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_12 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_872) (fg_km1_d2 hn hn1_16 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_872) (fg_km2_d2 hn hn1_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_888) (fg_km2_d2 hn hn1_12 hr1_12 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_889)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_12 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_872) (fg_km1_d2 hn hn1_17 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_872) (fg_km2_d2 hn hn1_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_892) (fg_km3 hn hn1_17 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_872)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_13 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_886) (fg_km1_d2 hn hn1_15 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_886) (fg_km2_d2 hn hn1_13 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_878) (fg_km3 hn hn1_15 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_886)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_13 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_886) (fg_km1_d2 hn hn1_16 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_886) (fg_km2_d1 hn hr0_16 rfl (le_of_ble rfl) s_Q3_adj_p_888) (fg_km3 hn hn1_16 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_886)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_886) (fg_km1_d2 hn hn1_17 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_886) (fg_km2_d2 hn hn1_13 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_892) (fg_km3 hn hn1_17 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_886)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_878) (fg_km1_d2 hn hn1_16 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_878) (fg_km2_d2 hn hn1_15 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_888) (fg_km2_d2 hn hn1_15 hr1_15 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_889)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_15 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_878) (fg_km1_d2 hn hn1_17 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_878) (fg_km2_d2 hn hn1_15 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_892) (fg_km4 hn hn1_15 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_892)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_888) (fg_km1_d1 hn hr0_16 rfl (le_of_ble rfl) s_Q3_adj_p_888) (fg_km1_d2 hn hn0_17 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_889) (fg_km4 hn hn1_16 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_892)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_Q3_adj_p_895 : FcLB (evalCNF [[4, 15], [9, 10], [2, 11, 12], [5, 10, 16], [9, 11, 13], [12, 15, 17], [13, 16, 17]]) 15 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_858 s_Q3_adj_p_894

theorem s_Q3_adj_p_896 : FcLB (evalCNF [[4, 15], [9, 10], [2, 11, 12], [5, 10, 16], [9, 11, 13], [12, 15, 17], [7, 13, 16, 17]]) 16 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_895

theorem s_Q3_adj_p_897 : FcLB (evalCNF [[4, 15], [9, 10], [2, 11, 12], [5, 10, 16], [9, 11, 13], [6, 12, 15, 17], [7, 13, 16, 17]]) 17 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_896

theorem s_Q3_adj_p_898 : FcLB (evalCNF [[4, 15], [9, 10], [2, 11, 12], [5, 10, 16], [3, 9, 11, 13], [6, 12, 15, 17], [7, 13, 16, 17]]) 18 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_897

theorem s_Q3_adj_p_899 : FcLB (evalCNF [[4, 15], [1, 9, 10], [2, 11, 12], [5, 10, 16], [3, 9, 11, 13], [6, 12, 15, 17], [7, 13, 16, 17]]) 19 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_898

theorem s_Q3_adj_p_900 : FcLB (evalCNF [[14], [9, 10], [11, 12], [12, 17], [9, 11, 13], [13, 16, 17]]) 9 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_876

theorem s_Q3_adj_p_901 : FcLB (evalCNF [[9, 10], [9, 11], [11, 12], [12, 17], [16, 17], [10, 14, 16]]) 9 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_818

theorem s_Q3_adj_p_902 : FcLB (evalCNF [[9, 10], [11, 12], [12, 17], [9, 11, 13], [10, 14, 16], [13, 16, 17]]) 10 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_901

theorem s_Q3_adj_p_903 : FcLB (evalCNF [[14], [11, 12], [12, 17], [16, 17]]) 5 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_88

theorem s_Q3_adj_p_904 : FcLB (evalCNF [[11, 12], [12, 17], [14, 16], [16, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_adj_p_905 : FcLB (evalCNF [[4, 14], [11, 12], [12, 17], [14, 16], [16, 17]]) 7 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_903 s_Q3_adj_p_904

theorem s_Q3_adj_p_906 : FcLB (evalCNF [[4, 14], [11, 12], [12, 17], [14, 16], [13, 16, 17]]) 8 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_905

theorem s_Q3_adj_p_907 : FcLB (evalCNF [[9], [4, 14], [11, 12], [12, 17], [14, 16], [13, 16, 17]]) 9 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_906

theorem s_Q3_adj_p_908 : FcLB (evalCNF [[4], [11, 12], [12, 17], [9, 11, 13], [13, 16, 17]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_366

theorem s_Q3_adj_p_909 : FcLB (evalCNF [[4, 14], [11, 12], [12, 17], [9, 11, 13], [13, 16, 17]]) 9 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_908

theorem s_Q3_adj_p_910 : FcLB (evalCNF [[4, 14], [11, 12], [12, 17], [10, 14, 16], [13, 16, 17]]) 9 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_906

theorem s_Q3_adj_p_911 : FcLB (evalCNF [[4, 14], [9, 10], [9, 13], [10, 14, 16], [13, 16, 17]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_188

theorem s_Q3_adj_p_912 : FcLB (evalCNF [[12], [4, 14], [9, 10], [9, 13], [10, 14, 16], [13, 16, 17]]) 9 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_911

theorem s_Q3_adj_p_913 : FcLB (evalCNF [[4, 14], [9, 10], [12, 17], [10, 14, 16], [13, 16, 17]]) 9 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_509

theorem s_Q3_adj_p_914 : FcLB (evalCNF [[4, 14], [9, 10], [9, 13], [13, 16], [10, 14, 16]]) 7 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_61 s_Q3_adj_p_62

theorem s_Q3_adj_p_915 : FcLB (evalCNF [[4, 14], [9, 10], [13, 16], [9, 11, 13], [10, 14, 16]]) 9 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_914 s_Q3_adj_p_508

theorem s_Q3_adj_p_916 : FcLB (evalCNF [[4, 14], [9, 10], [9, 11, 13], [10, 14, 16], [13, 16, 17]]) 10 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_915

theorem s_Q3_adj_p_917 : FcLB (evalCNF [[4, 14], [9, 10], [9, 11], [11, 12], [12, 17], [16, 17], [10, 14, 16]]) 10 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_901

theorem s_Q3_adj_p_918 : FcLB (evalCNF [[9, 10], [10, 14], [11, 12], [12, 17], [13, 17], [9, 11, 13]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_111

theorem s_Q3_adj_p_919 : FcLB (evalCNF [[4, 14], [9, 10], [10, 14], [11, 12], [12, 17], [13, 17], [9, 11, 13]]) 10 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_158 s_Q3_adj_p_918

theorem s_Q3_adj_p_920 : FcLB (evalCNF [[12], [4, 14], [9, 10], [13, 16], [9, 11, 13], [10, 14, 16]]) 10 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_915

theorem s_Q3_adj_p_921 : FcLB (evalCNF [[14], [9, 10], [9, 11], [11, 12]]) 5 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_849

theorem s_Q3_adj_p_922 : FcLB (evalCNF [[9, 10], [9, 11], [10, 14], [11, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_adj_p_923 : FcLB (evalCNF [[4, 14], [9, 10], [9, 11], [10, 14], [11, 12]]) 7 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_921 s_Q3_adj_p_922

theorem s_Q3_adj_p_924 : FcLB (evalCNF [[4, 14], [9, 10], [9, 11], [11, 12], [10, 14, 16]]) 8 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_923

theorem s_Q3_adj_p_925 : FcLB (evalCNF [[4, 14], [9, 10], [11, 12], [9, 11, 13], [10, 14, 16]]) 9 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_924

theorem s_Q3_adj_p_926 : FcLB (evalCNF [[4, 14], [9, 10], [11, 12], [12, 17], [9, 11, 13], [10, 14, 16], [13, 16, 17]]) 12 :=
  have hn : isNormCNF [[4, 14], [9, 10], [11, 12], [12, 17], [9, 11, 13], [10, 14, 16], [13, 16, 17]] = true := rfl
  have hr0_4 : restrictCNF [[4, 14], [9, 10], [11, 12], [12, 17], [9, 11, 13], [10, 14, 16], [13, 16, 17]] 4 false = [[14], [9, 10], [11, 12], [12, 17], [9, 11, 13], [13, 16, 17]] := rfl
  have hn0_4 : isNormCNF [[14], [9, 10], [11, 12], [12, 17], [9, 11, 13], [13, 16, 17]] = true := rfl
  have hr1_4 : restrictCNF [[4, 14], [9, 10], [11, 12], [12, 17], [9, 11, 13], [10, 14, 16], [13, 16, 17]] 4 true = [[9, 10], [11, 12], [12, 17], [9, 11, 13], [10, 14, 16], [13, 16, 17]] := rfl
  have hr0_9 : restrictCNF [[4, 14], [9, 10], [11, 12], [12, 17], [9, 11, 13], [10, 14, 16], [13, 16, 17]] 9 false = [[10], [4, 14], [11, 12], [11, 13], [12, 17], [13, 16, 17]] := rfl
  have hn0_9 : isNormCNF [[10], [4, 14], [11, 12], [11, 13], [12, 17], [13, 16, 17]] = true := rfl
  have hr1_9 : restrictCNF [[4, 14], [9, 10], [11, 12], [12, 17], [9, 11, 13], [10, 14, 16], [13, 16, 17]] 9 true = [[4, 14], [11, 12], [12, 17], [10, 14, 16], [13, 16, 17]] := rfl
  have hn1_9 : isNormCNF [[4, 14], [11, 12], [12, 17], [10, 14, 16], [13, 16, 17]] = true := rfl
  have hr0_10 : restrictCNF [[4, 14], [9, 10], [11, 12], [12, 17], [9, 11, 13], [10, 14, 16], [13, 16, 17]] 10 false = [[9], [4, 14], [11, 12], [12, 17], [14, 16], [13, 16, 17]] := rfl
  have hn0_10 : isNormCNF [[9], [4, 14], [11, 12], [12, 17], [14, 16], [13, 16, 17]] = true := rfl
  have hr1_10 : restrictCNF [[4, 14], [9, 10], [11, 12], [12, 17], [9, 11, 13], [10, 14, 16], [13, 16, 17]] 10 true = [[4, 14], [11, 12], [12, 17], [9, 11, 13], [13, 16, 17]] := rfl
  have hn1_10 : isNormCNF [[4, 14], [11, 12], [12, 17], [9, 11, 13], [13, 16, 17]] = true := rfl
  have hr0_11 : restrictCNF [[4, 14], [9, 10], [11, 12], [12, 17], [9, 11, 13], [10, 14, 16], [13, 16, 17]] 11 false = [[12], [4, 14], [9, 10], [9, 13], [10, 14, 16], [13, 16, 17]] := rfl
  have hn0_11 : isNormCNF [[12], [4, 14], [9, 10], [9, 13], [10, 14, 16], [13, 16, 17]] = true := rfl
  have hr1_11 : restrictCNF [[4, 14], [9, 10], [11, 12], [12, 17], [9, 11, 13], [10, 14, 16], [13, 16, 17]] 11 true = [[4, 14], [9, 10], [12, 17], [10, 14, 16], [13, 16, 17]] := rfl
  have hn1_11 : isNormCNF [[4, 14], [9, 10], [12, 17], [10, 14, 16], [13, 16, 17]] = true := rfl
  have hr0_12 : restrictCNF [[4, 14], [9, 10], [11, 12], [12, 17], [9, 11, 13], [10, 14, 16], [13, 16, 17]] 12 false = [[11], [17], [4, 14], [9, 10], [10, 14, 16]] := rfl
  have hn0_12 : isNormCNF [[11], [17], [4, 14], [9, 10], [10, 14, 16]] = true := rfl
  have hr1_12 : restrictCNF [[4, 14], [9, 10], [11, 12], [12, 17], [9, 11, 13], [10, 14, 16], [13, 16, 17]] 12 true = [[4, 14], [9, 10], [9, 11, 13], [10, 14, 16], [13, 16, 17]] := rfl
  have hn1_12 : isNormCNF [[4, 14], [9, 10], [9, 11, 13], [10, 14, 16], [13, 16, 17]] = true := rfl
  have hr0_13 : restrictCNF [[4, 14], [9, 10], [11, 12], [12, 17], [9, 11, 13], [10, 14, 16], [13, 16, 17]] 13 false = [[4, 14], [9, 10], [9, 11], [11, 12], [12, 17], [16, 17], [10, 14, 16]] := rfl
  have hn0_13 : isNormCNF [[4, 14], [9, 10], [9, 11], [11, 12], [12, 17], [16, 17], [10, 14, 16]] = true := rfl
  have hr1_13 : restrictCNF [[4, 14], [9, 10], [11, 12], [12, 17], [9, 11, 13], [10, 14, 16], [13, 16, 17]] 13 true = [[4, 14], [9, 10], [11, 12], [12, 17], [10, 14, 16]] := rfl
  have hn1_13 : isNormCNF [[4, 14], [9, 10], [11, 12], [12, 17], [10, 14, 16]] = true := rfl
  have hr0_14 : restrictCNF [[4, 14], [9, 10], [11, 12], [12, 17], [9, 11, 13], [10, 14, 16], [13, 16, 17]] 14 false = [[4], [9, 10], [10, 16], [11, 12], [12, 17], [9, 11, 13], [13, 16, 17]] := rfl
  have hn0_14 : isNormCNF [[4], [9, 10], [10, 16], [11, 12], [12, 17], [9, 11, 13], [13, 16, 17]] = true := rfl
  have hr1_14 : restrictCNF [[4, 14], [9, 10], [11, 12], [12, 17], [9, 11, 13], [10, 14, 16], [13, 16, 17]] 14 true = [[9, 10], [11, 12], [12, 17], [9, 11, 13], [13, 16, 17]] := rfl
  have hn1_14 : isNormCNF [[9, 10], [11, 12], [12, 17], [9, 11, 13], [13, 16, 17]] = true := rfl
  have hr0_16 : restrictCNF [[4, 14], [9, 10], [11, 12], [12, 17], [9, 11, 13], [10, 14, 16], [13, 16, 17]] 16 false = [[4, 14], [9, 10], [10, 14], [11, 12], [12, 17], [13, 17], [9, 11, 13]] := rfl
  have hn0_16 : isNormCNF [[4, 14], [9, 10], [10, 14], [11, 12], [12, 17], [13, 17], [9, 11, 13]] = true := rfl
  have hr1_16 : restrictCNF [[4, 14], [9, 10], [11, 12], [12, 17], [9, 11, 13], [10, 14, 16], [13, 16, 17]] 16 true = [[4, 14], [9, 10], [11, 12], [12, 17], [9, 11, 13]] := rfl
  have hn1_16 : isNormCNF [[4, 14], [9, 10], [11, 12], [12, 17], [9, 11, 13]] = true := rfl
  have hr0_17 : restrictCNF [[4, 14], [9, 10], [11, 12], [12, 17], [9, 11, 13], [10, 14, 16], [13, 16, 17]] 17 false = [[12], [4, 14], [9, 10], [13, 16], [9, 11, 13], [10, 14, 16]] := rfl
  have hn0_17 : isNormCNF [[12], [4, 14], [9, 10], [13, 16], [9, 11, 13], [10, 14, 16]] = true := rfl
  have hr1_17 : restrictCNF [[4, 14], [9, 10], [11, 12], [12, 17], [9, 11, 13], [10, 14, 16], [13, 16, 17]] 17 true = [[4, 14], [9, 10], [11, 12], [9, 11, 13], [10, 14, 16]] := rfl
  have hn1_17 : isNormCNF [[4, 14], [9, 10], [11, 12], [9, 11, 13], [10, 14, 16]] = true := rfl
  cnf_first_gate (vs := [4, 9, 10, 11, 12, 13, 14, 16, 17]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_900) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_900) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_902) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_902)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_900) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_900) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_902) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_902)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_900) (fg_km1_d2 hn hn1_11 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_900) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_902) (fg_km1_d2 hn hn1_11 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_902)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_900) (fg_km1_d2 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_900) (fg_km1_d2 hn hn0_12 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_902) (fg_km1_d2 hn hn1_12 hr1_4 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_902)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_900) (fg_km1_d2 hn hn1_13 hr0_4 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_900) (fg_km1_d2 hn hn0_13 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_902) (fg_km1_d2 hn hn1_13 hr1_4 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_902)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_4 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_900) (fg_km4 hn hn0_4 hr0_4 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_832) (fg_km1_d2 hn hn0_14 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_902) (fg_km1_d1 hn hr1_4 rfl (le_of_ble rfl) s_Q3_adj_p_902)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_4 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_900) (fg_km1_d2 hn hn1_16 hr0_4 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_900) (fg_km1_d2 hn hn0_16 hr1_4 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_902) (fg_km1_d2 hn hn1_16 hr1_4 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_902)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_4 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_900) (fg_km1_d2 hn hn1_17 hr0_4 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_900) (fg_km1_d2 hn hn0_17 hr1_4 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_902) (fg_km1_d2 hn hn1_17 hr1_4 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_902)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_907) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_909) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_910) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_910)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_912) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_913) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_910) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_910)) (forall_mem_cons (forall_bool2 (fg_km4 hn hn0_9 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_916) (fg_km2_d2 hn hn0_9 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_916) (fg_km1_d2 hn hn0_12 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_910) (fg_km1_d2 hn hn1_12 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_910)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_917) (fg_km4 hn hn0_9 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_917) (fg_km1_d2 hn hn0_13 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_910) (fg_km1_d2 hn hn1_13 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_910)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_832) (fg_km4 hn hn0_9 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_832) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_910) (fg_km1_d2 hn hn1_14 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_910)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_919) (fg_km4 hn hn0_9 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_919) (fg_km1_d2 hn hn0_16 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_910) (fg_km1_d2 hn hn1_16 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_910)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_920) (fg_km2_d2 hn hn0_9 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_925) (fg_km1_d2 hn hn0_17 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_910) (fg_km1_d2 hn hn1_17 hr1_9 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_910)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_907) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_907) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_909) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_909)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_907) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_907) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_909) (fg_km1_d2 hn hn1_12 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_909)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_907) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_907) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_909) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_909)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_907) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_907) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_909) (fg_km1_d2 hn hn1_14 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_909)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_907) (fg_km1_d2 hn hn1_16 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_907) (fg_km1_d2 hn hn0_16 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_909) (fg_km1_d2 hn hn1_16 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_909)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_10 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_907) (fg_km1_d2 hn hn1_17 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_907) (fg_km1_d2 hn hn0_17 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_909) (fg_km1_d2 hn hn1_17 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_909)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_912) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_912) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_913) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_913)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_912) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_912) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_913) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_913)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_912) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_912) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_913) (fg_km1_d2 hn hn1_14 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_913)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_11 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_912) (fg_km1_d2 hn hn1_16 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_912) (fg_km1_d2 hn hn0_16 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_913) (fg_km1_d2 hn hn1_16 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_913)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_11 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_912) (fg_km1_d2 hn hn1_17 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_912) (fg_km1_d2 hn hn0_17 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_913) (fg_km1_d2 hn hn1_17 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_913)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d1 hn hr0_13 rfl (le_of_ble rfl) s_Q3_adj_p_917) (fg_km3 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_916) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_916) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_916)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_832) (fg_km3 hn hn1_14 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_916) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_916) (fg_km1_d2 hn hn1_14 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_916)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_919) (fg_km3 hn hn1_16 hr1_12 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_916) (fg_km1_d2 hn hn0_16 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_916) (fg_km1_d2 hn hn1_16 hr1_12 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_916)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_920) (fg_km2_d2 hn hn0_12 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_925) (fg_km1_d2 hn hn0_17 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_916) (fg_km1_d2 hn hn1_17 hr1_12 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_916)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_917) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_917) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_832) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_917)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_13 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_917) (fg_km1_d2 hn hn1_16 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_917) (fg_km2_d2 hn hn1_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_919) (fg_km3 hn hn1_16 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_917)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_917) (fg_km1_d2 hn hn1_17 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_917) (fg_km2_d2 hn hn1_13 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_920) (fg_km2_d2 hn hn1_13 hr1_13 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_925)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_832) (fg_km1_d2 hn hn1_16 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_832) (fg_km2_d2 hn hn1_14 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_919) (fg_km3 hn hn1_16 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_832)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_832) (fg_km1_d2 hn hn1_17 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_832) (fg_km2_d2 hn hn1_14 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_920) (fg_km2_d2 hn hn1_14 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_925)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_919) (fg_km1_d2 hn hn1_17 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_919) (fg_km2_d2 hn hn1_16 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_920) (fg_km2_d2 hn hn1_16 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_925)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_Q3_adj_p_927 : FcLB (evalCNF [[4, 14], [11, 12], [12, 17], [1, 9, 10], [9, 11, 13], [10, 14, 16], [13, 16, 17]]) 13 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_926

theorem s_Q3_adj_p_928 : FcLB (evalCNF [[4, 14], [9, 10], [11, 12], [9, 11, 13], [10, 14, 16], [13, 16, 17]]) 11 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_139

theorem s_Q3_adj_p_929 : FcLB (evalCNF [[14], [11, 12], [11, 13], [13, 16]]) 5 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1

theorem s_Q3_adj_p_930 : FcLB (evalCNF [[4, 14], [11, 12], [11, 13], [13, 16], [14, 16]]) 7 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_929 s_Q3_adj_p_211

theorem s_Q3_adj_p_931 : FcLB (evalCNF [[4, 14], [11, 12], [11, 13], [14, 16], [13, 16, 17]]) 8 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_930

theorem s_Q3_adj_p_932 : FcLB (evalCNF [[4, 14], [11, 12], [11, 13], [10, 14, 16], [13, 16, 17]]) 9 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_931

theorem s_Q3_adj_p_933 : FcLB (evalCNF [[4, 14], [11, 12], [9, 11, 13], [10, 14, 16], [13, 16, 17]]) 10 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_932

theorem s_Q3_adj_p_934 : FcLB (evalCNF [[11], [1, 10], [4, 14], [13, 16], [10, 14, 16]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_322

theorem s_Q3_adj_p_935 : FcLB (evalCNF [[1, 10], [4, 14], [11, 13], [13, 16], [10, 14, 16]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_322

theorem s_Q3_adj_p_936 : FcLB (evalCNF [[1, 10], [4, 14], [11, 12], [11, 13], [13, 16], [10, 14, 16]]) 10 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_934 s_Q3_adj_p_935

theorem s_Q3_adj_p_937 : FcLB (evalCNF [[1, 10], [4, 14], [11, 12], [11, 13], [10, 14, 16], [13, 16, 17]]) 11 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_936

theorem s_Q3_adj_p_938 : FcLB (evalCNF [[14], [1, 9], [11, 12], [13, 16], [9, 11, 13]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_372

theorem s_Q3_adj_p_939 : FcLB (evalCNF [[1, 9], [11, 12], [13, 16], [14, 16], [9, 11, 13]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_372

theorem s_Q3_adj_p_940 : FcLB (evalCNF [[1, 9], [4, 14], [11, 12], [13, 16], [14, 16], [9, 11, 13]]) 10 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_938 s_Q3_adj_p_939

theorem s_Q3_adj_p_941 : FcLB (evalCNF [[1, 9], [4, 14], [11, 12], [14, 16], [9, 11, 13], [13, 16, 17]]) 11 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_940

theorem s_Q3_adj_p_942 : FcLB (evalCNF [[11, 12], [1, 9, 10], [9, 11, 13], [13, 16, 17]]) 9 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_373

theorem s_Q3_adj_p_943 : FcLB (evalCNF [[14], [11, 12], [1, 9, 10], [9, 11, 13], [13, 16, 17]]) 10 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_942

theorem s_Q3_adj_p_944 : FcLB (evalCNF [[11, 12], [1, 9, 10], [9, 11, 13], [10, 14, 16], [13, 16, 17]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_139

theorem s_Q3_adj_p_945 : FcLB (evalCNF [[10, 16], [11, 12], [1, 9, 10], [9, 11, 13], [13, 16, 17]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_197

theorem s_Q3_adj_p_946 : FcLB (evalCNF [[4], [10, 16], [11, 12], [1, 9, 10], [9, 11, 13], [13, 16, 17]]) 10 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_945

theorem s_Q3_adj_p_947 : FcLB (evalCNF [[4, 14], [9, 13], [1, 9, 10], [10, 14, 16], [13, 16, 17]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_911

theorem s_Q3_adj_p_948 : FcLB (evalCNF [[12], [4, 14], [9, 13], [1, 9, 10], [10, 14, 16], [13, 16, 17]]) 10 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_947

theorem s_Q3_adj_p_949 : FcLB (evalCNF [[4, 14], [1, 9, 10], [10, 14, 16], [13, 16, 17]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_323

theorem s_Q3_adj_p_950 : FcLB (evalCNF [[11], [4, 14], [1, 9, 10], [10, 14, 16], [13, 16, 17]]) 10 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_949

theorem s_Q3_adj_p_951 : FcLB (evalCNF [[4, 14], [1, 9, 10], [9, 11, 13], [10, 14, 16], [13, 16, 17]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_916

theorem s_Q3_adj_p_952 : FcLB (evalCNF [[11], [4, 14], [9, 10], [16, 17], [10, 14, 16]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_527

theorem s_Q3_adj_p_953 : FcLB (evalCNF [[4, 14], [9, 10], [9, 11], [16, 17], [10, 14, 16]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_527

theorem s_Q3_adj_p_954 : FcLB (evalCNF [[4, 14], [9, 10], [9, 11], [11, 12], [16, 17], [10, 14, 16]]) 10 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_952 s_Q3_adj_p_953

theorem s_Q3_adj_p_955 : FcLB (evalCNF [[4, 14], [9, 11], [11, 12], [16, 17], [1, 9, 10], [10, 14, 16]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_954

theorem s_Q3_adj_p_956 : FcLB (evalCNF [[14], [9, 10], [11, 12], [13, 17], [9, 11, 13]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_121

theorem s_Q3_adj_p_957 : FcLB (evalCNF [[4, 14], [9, 10], [10, 14], [11, 12], [13, 17], [9, 11, 13]]) 10 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_956 s_Q3_adj_p_159

theorem s_Q3_adj_p_958 : FcLB (evalCNF [[4, 14], [10, 14], [11, 12], [13, 17], [1, 9, 10], [9, 11, 13]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_957

theorem s_Q3_adj_p_959 : FcLB (evalCNF [[4, 14], [9, 10], [11, 12], [13, 16], [9, 11, 13], [10, 14, 16]]) 10 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_138

theorem s_Q3_adj_p_960 : FcLB (evalCNF [[4, 14], [11, 12], [13, 16], [1, 9, 10], [9, 11, 13], [10, 14, 16]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_959

theorem s_Q3_adj_p_961 : FcLB (evalCNF [[4, 14], [11, 12], [1, 9, 10], [9, 11, 13], [10, 14, 16]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_925

theorem s_Q3_adj_p_962 : FcLB (evalCNF [[4, 14], [11, 12], [1, 9, 10], [9, 11, 13], [10, 14, 16], [13, 16, 17]]) 13 :=
  have hn : isNormCNF [[4, 14], [11, 12], [1, 9, 10], [9, 11, 13], [10, 14, 16], [13, 16, 17]] = true := rfl
  have hr0_1 : restrictCNF [[4, 14], [11, 12], [1, 9, 10], [9, 11, 13], [10, 14, 16], [13, 16, 17]] 1 false = [[4, 14], [9, 10], [11, 12], [9, 11, 13], [10, 14, 16], [13, 16, 17]] := rfl
  have hr1_1 : restrictCNF [[4, 14], [11, 12], [1, 9, 10], [9, 11, 13], [10, 14, 16], [13, 16, 17]] 1 true = [[4, 14], [11, 12], [9, 11, 13], [10, 14, 16], [13, 16, 17]] := rfl
  have hn1_1 : isNormCNF [[4, 14], [11, 12], [9, 11, 13], [10, 14, 16], [13, 16, 17]] = true := rfl
  have hr0_4 : restrictCNF [[4, 14], [11, 12], [1, 9, 10], [9, 11, 13], [10, 14, 16], [13, 16, 17]] 4 false = [[14], [11, 12], [1, 9, 10], [9, 11, 13], [13, 16, 17]] := rfl
  have hn0_4 : isNormCNF [[14], [11, 12], [1, 9, 10], [9, 11, 13], [13, 16, 17]] = true := rfl
  have hr1_4 : restrictCNF [[4, 14], [11, 12], [1, 9, 10], [9, 11, 13], [10, 14, 16], [13, 16, 17]] 4 true = [[11, 12], [1, 9, 10], [9, 11, 13], [10, 14, 16], [13, 16, 17]] := rfl
  have hn1_4 : isNormCNF [[11, 12], [1, 9, 10], [9, 11, 13], [10, 14, 16], [13, 16, 17]] = true := rfl
  have hr0_9 : restrictCNF [[4, 14], [11, 12], [1, 9, 10], [9, 11, 13], [10, 14, 16], [13, 16, 17]] 9 false = [[1, 10], [4, 14], [11, 12], [11, 13], [10, 14, 16], [13, 16, 17]] := rfl
  have hn0_9 : isNormCNF [[1, 10], [4, 14], [11, 12], [11, 13], [10, 14, 16], [13, 16, 17]] = true := rfl
  have hr1_9 : restrictCNF [[4, 14], [11, 12], [1, 9, 10], [9, 11, 13], [10, 14, 16], [13, 16, 17]] 9 true = [[4, 14], [11, 12], [10, 14, 16], [13, 16, 17]] := rfl
  have hn1_9 : isNormCNF [[4, 14], [11, 12], [10, 14, 16], [13, 16, 17]] = true := rfl
  have hr0_10 : restrictCNF [[4, 14], [11, 12], [1, 9, 10], [9, 11, 13], [10, 14, 16], [13, 16, 17]] 10 false = [[1, 9], [4, 14], [11, 12], [14, 16], [9, 11, 13], [13, 16, 17]] := rfl
  have hn0_10 : isNormCNF [[1, 9], [4, 14], [11, 12], [14, 16], [9, 11, 13], [13, 16, 17]] = true := rfl
  have hr1_10 : restrictCNF [[4, 14], [11, 12], [1, 9, 10], [9, 11, 13], [10, 14, 16], [13, 16, 17]] 10 true = [[4, 14], [11, 12], [9, 11, 13], [13, 16, 17]] := rfl
  have hn1_10 : isNormCNF [[4, 14], [11, 12], [9, 11, 13], [13, 16, 17]] = true := rfl
  have hr0_11 : restrictCNF [[4, 14], [11, 12], [1, 9, 10], [9, 11, 13], [10, 14, 16], [13, 16, 17]] 11 false = [[12], [4, 14], [9, 13], [1, 9, 10], [10, 14, 16], [13, 16, 17]] := rfl
  have hn0_11 : isNormCNF [[12], [4, 14], [9, 13], [1, 9, 10], [10, 14, 16], [13, 16, 17]] = true := rfl
  have hr1_11 : restrictCNF [[4, 14], [11, 12], [1, 9, 10], [9, 11, 13], [10, 14, 16], [13, 16, 17]] 11 true = [[4, 14], [1, 9, 10], [10, 14, 16], [13, 16, 17]] := rfl
  have hn1_11 : isNormCNF [[4, 14], [1, 9, 10], [10, 14, 16], [13, 16, 17]] = true := rfl
  have hr0_12 : restrictCNF [[4, 14], [11, 12], [1, 9, 10], [9, 11, 13], [10, 14, 16], [13, 16, 17]] 12 false = [[11], [4, 14], [1, 9, 10], [10, 14, 16], [13, 16, 17]] := rfl
  have hn0_12 : isNormCNF [[11], [4, 14], [1, 9, 10], [10, 14, 16], [13, 16, 17]] = true := rfl
  have hr1_12 : restrictCNF [[4, 14], [11, 12], [1, 9, 10], [9, 11, 13], [10, 14, 16], [13, 16, 17]] 12 true = [[4, 14], [1, 9, 10], [9, 11, 13], [10, 14, 16], [13, 16, 17]] := rfl
  have hn1_12 : isNormCNF [[4, 14], [1, 9, 10], [9, 11, 13], [10, 14, 16], [13, 16, 17]] = true := rfl
  have hr0_13 : restrictCNF [[4, 14], [11, 12], [1, 9, 10], [9, 11, 13], [10, 14, 16], [13, 16, 17]] 13 false = [[4, 14], [9, 11], [11, 12], [16, 17], [1, 9, 10], [10, 14, 16]] := rfl
  have hn0_13 : isNormCNF [[4, 14], [9, 11], [11, 12], [16, 17], [1, 9, 10], [10, 14, 16]] = true := rfl
  have hr1_13 : restrictCNF [[4, 14], [11, 12], [1, 9, 10], [9, 11, 13], [10, 14, 16], [13, 16, 17]] 13 true = [[4, 14], [11, 12], [1, 9, 10], [10, 14, 16]] := rfl
  have hn1_13 : isNormCNF [[4, 14], [11, 12], [1, 9, 10], [10, 14, 16]] = true := rfl
  have hr0_14 : restrictCNF [[4, 14], [11, 12], [1, 9, 10], [9, 11, 13], [10, 14, 16], [13, 16, 17]] 14 false = [[4], [10, 16], [11, 12], [1, 9, 10], [9, 11, 13], [13, 16, 17]] := rfl
  have hn0_14 : isNormCNF [[4], [10, 16], [11, 12], [1, 9, 10], [9, 11, 13], [13, 16, 17]] = true := rfl
  have hr1_14 : restrictCNF [[4, 14], [11, 12], [1, 9, 10], [9, 11, 13], [10, 14, 16], [13, 16, 17]] 14 true = [[11, 12], [1, 9, 10], [9, 11, 13], [13, 16, 17]] := rfl
  have hn1_14 : isNormCNF [[11, 12], [1, 9, 10], [9, 11, 13], [13, 16, 17]] = true := rfl
  have hr0_16 : restrictCNF [[4, 14], [11, 12], [1, 9, 10], [9, 11, 13], [10, 14, 16], [13, 16, 17]] 16 false = [[4, 14], [10, 14], [11, 12], [13, 17], [1, 9, 10], [9, 11, 13]] := rfl
  have hn0_16 : isNormCNF [[4, 14], [10, 14], [11, 12], [13, 17], [1, 9, 10], [9, 11, 13]] = true := rfl
  have hr1_16 : restrictCNF [[4, 14], [11, 12], [1, 9, 10], [9, 11, 13], [10, 14, 16], [13, 16, 17]] 16 true = [[4, 14], [11, 12], [1, 9, 10], [9, 11, 13]] := rfl
  have hn1_16 : isNormCNF [[4, 14], [11, 12], [1, 9, 10], [9, 11, 13]] = true := rfl
  have hr0_17 : restrictCNF [[4, 14], [11, 12], [1, 9, 10], [9, 11, 13], [10, 14, 16], [13, 16, 17]] 17 false = [[4, 14], [11, 12], [13, 16], [1, 9, 10], [9, 11, 13], [10, 14, 16]] := rfl
  have hn0_17 : isNormCNF [[4, 14], [11, 12], [13, 16], [1, 9, 10], [9, 11, 13], [10, 14, 16]] = true := rfl
  have hr1_17 : restrictCNF [[4, 14], [11, 12], [1, 9, 10], [9, 11, 13], [10, 14, 16], [13, 16, 17]] 17 true = [[4, 14], [11, 12], [1, 9, 10], [9, 11, 13], [10, 14, 16]] := rfl
  have hn1_17 : isNormCNF [[4, 14], [11, 12], [1, 9, 10], [9, 11, 13], [10, 14, 16]] = true := rfl
  cnf_first_gate (vs := [1, 4, 9, 10, 11, 12, 13, 14, 16, 17]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_Q3_adj_p_928) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_Q3_adj_p_928) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_Q3_adj_p_933) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_Q3_adj_p_933)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_928) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_Q3_adj_p_928) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_933) (fg_km4 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_937)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_928) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_Q3_adj_p_928) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_933) (fg_km4 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_941)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_928) (fg_km1_d2 hn hn1_11 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_928) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_933) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_933)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_928) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_928) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_933) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_933)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_928) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_928) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_933) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_933)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_928) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_928) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_933) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_933)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_1 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_928) (fg_km1_d2 hn hn1_16 hr0_1 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_928) (fg_km1_d2 hn hn0_16 hr1_1 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_933) (fg_km1_d2 hn hn1_16 hr1_1 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_933)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_1 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_928) (fg_km1_d2 hn hn1_17 hr0_1 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_928) (fg_km1_d2 hn hn0_17 hr1_1 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_933) (fg_km1_d2 hn hn1_17 hr1_1 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_933)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_943) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_943) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_944) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_944)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_943) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_943) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_944) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_944)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_943) (fg_km1_d2 hn hn1_11 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_943) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_944) (fg_km1_d2 hn hn1_11 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_944)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_943) (fg_km1_d2 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_943) (fg_km1_d2 hn hn0_12 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_944) (fg_km1_d2 hn hn1_12 hr1_4 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_944)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_943) (fg_km1_d2 hn hn1_13 hr0_4 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_943) (fg_km1_d2 hn hn0_13 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_944) (fg_km1_d2 hn hn1_13 hr1_4 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_944)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_4 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_943) (fg_km6 hn hn0_4 hr0_4 hr1_14 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_942 rfl (le_of_ble rfl) s_Q3_adj_p_946) (fg_km1_d2 hn hn0_14 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_944) (fg_km1_d1 hn hr1_4 rfl (le_of_ble rfl) s_Q3_adj_p_944)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_4 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_943) (fg_km1_d2 hn hn1_16 hr0_4 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_943) (fg_km1_d2 hn hn0_16 hr1_4 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_944) (fg_km1_d2 hn hn1_16 hr1_4 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_944)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_4 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_943) (fg_km1_d2 hn hn1_17 hr0_4 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_943) (fg_km1_d2 hn hn0_17 hr1_4 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_944) (fg_km1_d2 hn hn1_17 hr1_4 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_944)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_937) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_937) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_941) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_937)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_937) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_937) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_948) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_937)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_937) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_937) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_950) (fg_km2_d2 hn hn1_9 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_951)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_937) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_937) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_955) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_937)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_937) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_937) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_946) (fg_km3 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_937)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_937) (fg_km1_d2 hn hn1_16 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_937) (fg_km2_d2 hn hn1_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_958) (fg_km3 hn hn1_16 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_937)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_937) (fg_km1_d2 hn hn1_17 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_937) (fg_km2_d2 hn hn1_9 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_960) (fg_km2_d2 hn hn1_9 hr1_9 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_961)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_941) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_941) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_948) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_941)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_941) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_941) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_950) (fg_km2_d2 hn hn1_10 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_951)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_941) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_941) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_955) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_941)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_941) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_941) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_946) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_941)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_941) (fg_km1_d2 hn hn1_16 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_941) (fg_km2_d2 hn hn1_10 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_958) (fg_km3 hn hn1_16 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_941)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_10 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_941) (fg_km1_d2 hn hn1_17 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_941) (fg_km2_d2 hn hn1_10 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_960) (fg_km2_d2 hn hn1_10 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_961)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_948) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_948) (fg_km5 hn hn0_12 hr1_11 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_949 rfl (le_of_ble rfl) s_Q3_adj_p_948) (fg_km2_d1 hn hr1_12 rfl (le_of_ble rfl) s_Q3_adj_p_951)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_948) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_948) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_955) (fg_km4 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_955)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_948) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_948) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_946) (fg_km5 hn hn1_14 hr1_11 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_949 rfl (le_of_ble rfl) s_Q3_adj_p_948)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_11 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_948) (fg_km1_d2 hn hn1_16 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_948) (fg_km2_d2 hn hn1_11 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_958) (fg_km4 hn hn1_11 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_958)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_11 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_948) (fg_km1_d2 hn hn1_17 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_948) (fg_km2_d2 hn hn1_11 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_960) (fg_km2_d2 hn hn1_11 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_961)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_950) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_950) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_951) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_951)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_950) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_950) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_951) (fg_km1_d2 hn hn1_14 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_951)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_12 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_950) (fg_km1_d2 hn hn1_16 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_950) (fg_km1_d2 hn hn0_16 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_951) (fg_km1_d2 hn hn1_16 hr1_12 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_951)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_12 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_950) (fg_km1_d2 hn hn1_17 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_950) (fg_km1_d2 hn hn0_17 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_951) (fg_km1_d2 hn hn1_17 hr1_12 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_951)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_955) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_955) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_946) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_955)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_13 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_955) (fg_km1_d2 hn hn1_16 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_955) (fg_km2_d2 hn hn1_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_958) (fg_km3 hn hn1_16 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_955)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_955) (fg_km1_d2 hn hn1_17 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_955) (fg_km2_d1 hn hr0_17 rfl (le_of_ble rfl) s_Q3_adj_p_960) (fg_km3 hn hn1_17 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_955)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_946) (fg_km1_d2 hn hn1_16 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_946) (fg_km2_d2 hn hn1_14 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_958) (fg_km4 hn hn1_14 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_958)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_946) (fg_km1_d2 hn hn1_17 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_946) (fg_km2_d2 hn hn1_14 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_960) (fg_km2_d2 hn hn1_14 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_961)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_958) (fg_km1_d2 hn hn1_17 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_958) (fg_km2_d1 hn hr0_17 rfl (le_of_ble rfl) s_Q3_adj_p_960) (fg_km3 hn hn1_17 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_958)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_Q3_adj_p_963 : FcLB (evalCNF [[4, 14], [11, 12], [1, 9, 10], [6, 12, 17], [9, 11, 13], [10, 14, 16], [13, 16, 17]]) 15 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_927 s_Q3_adj_p_962

theorem s_Q3_adj_p_964 : FcLB (evalCNF [[4, 14], [11, 12], [1, 9, 10], [6, 12, 17], [9, 11, 13], [10, 14, 16], [7, 13, 16, 17]]) 16 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_963

theorem s_Q3_adj_p_965 : FcLB (evalCNF [[4, 14], [11, 12], [1, 9, 10], [6, 12, 17], [9, 11, 13], [5, 10, 14, 16], [7, 13, 16, 17]]) 17 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_964

theorem s_Q3_adj_p_966 : FcLB (evalCNF [[4, 14], [11, 12], [1, 9, 10], [6, 12, 17], [3, 9, 11, 13], [5, 10, 14, 16], [7, 13, 16, 17]]) 18 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_965

theorem s_Q3_adj_p_967 : FcLB (evalCNF [[4, 14], [1, 9, 10], [2, 11, 12], [6, 12, 17], [3, 9, 11, 13], [5, 10, 14, 16], [7, 13, 16, 17]]) 19 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_966

theorem s_Q3_adj_p_968 : FcLB (evalCNF [[9, 10], [11, 12], [4, 14, 15], [9, 11, 13], [10, 14, 16], [6, 12, 15, 17], [7, 13, 16, 17]]) 16 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_201

theorem s_Q3_adj_p_969 : FcLB (evalCNF [[9, 10], [11, 12], [4, 14, 15], [10, 14, 16], [3, 9, 11, 13], [6, 12, 15, 17], [7, 13, 16, 17]]) 17 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_968

theorem s_Q3_adj_p_970 : FcLB (evalCNF [[9, 10], [2, 11, 12], [4, 14, 15], [10, 14, 16], [3, 9, 11, 13], [6, 12, 15, 17], [7, 13, 16, 17]]) 18 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_969

theorem s_Q3_adj_p_971 : FcLB (evalCNF [[1, 9, 10], [2, 11, 12], [4, 14, 15], [10, 14, 16], [3, 9, 11, 13], [6, 12, 15, 17], [7, 13, 16, 17]]) 19 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_970

theorem s_Q3_adj_p_972 : FcLB (evalCNF [[2, 12], [4, 15], [7, 13, 17], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_641

theorem s_Q3_adj_p_973 : FcLB (evalCNF [[4, 15], [2, 11, 12], [7, 13, 17], [12, 15, 17]]) 9 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_972

theorem s_Q3_adj_p_974 : FcLB (evalCNF [[9], [4, 15], [2, 11, 12], [7, 13, 17], [12, 15, 17]]) 10 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_973

theorem s_Q3_adj_p_975 : FcLB (evalCNF [[4, 15], [11, 12], [7, 13, 17], [9, 11, 13], [12, 15, 17]]) 10 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_837

theorem s_Q3_adj_p_976 : FcLB (evalCNF [[4, 15], [2, 11, 12], [7, 13, 17], [9, 11, 13], [12, 15, 17]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_975

theorem s_Q3_adj_p_977 : FcLB (evalCNF [[11, 12], [11, 13], [12, 15]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_adj_p_978 : FcLB (evalCNF [[11, 12], [11, 13], [12, 15, 17]]) 5 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_977

theorem s_Q3_adj_p_979 : FcLB (evalCNF [[11, 12], [11, 13], [7, 13, 17], [12, 15, 17]]) 7 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_27 s_Q3_adj_p_978

theorem s_Q3_adj_p_980 : FcLB (evalCNF [[4, 15], [11, 12], [11, 13], [7, 13, 17], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_979

theorem s_Q3_adj_p_981 : FcLB (evalCNF [[4, 15], [11, 13], [2, 11, 12], [7, 13, 17], [12, 15, 17]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_980

theorem s_Q3_adj_p_982 : FcLB (evalCNF [[1], [4, 15], [11, 13], [2, 11, 12], [7, 13, 17], [12, 15, 17]]) 10 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_981

theorem s_Q3_adj_p_983 : FcLB (evalCNF [[1, 9], [4, 15], [11, 12], [7, 13, 17], [9, 11, 13], [12, 15, 17]]) 11 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_975

theorem s_Q3_adj_p_984 : FcLB (evalCNF [[4, 15], [13, 17], [15, 17]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_adj_p_985 : FcLB (evalCNF [[9], [4, 15], [13, 17], [15, 17]]) 5 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_984

theorem s_Q3_adj_p_986 : FcLB (evalCNF [[4, 15], [9, 13], [13, 17], [15, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_adj_p_987 : FcLB (evalCNF [[1, 9], [4, 15], [9, 13], [13, 17], [15, 17]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_985 s_Q3_adj_p_986

theorem s_Q3_adj_p_988 : FcLB (evalCNF [[1, 9], [4, 15], [9, 13], [13, 17], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_987

theorem s_Q3_adj_p_989 : FcLB (evalCNF [[1, 9], [4, 15], [13, 17], [9, 11, 13], [12, 15, 17]]) 9 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_988

theorem s_Q3_adj_p_990 : FcLB (evalCNF [[1, 9], [4, 15], [7, 13, 17], [9, 11, 13], [12, 15, 17]]) 10 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_989

theorem s_Q3_adj_p_991 : FcLB (evalCNF [[1, 9], [2, 12], [4, 15], [9, 13], [13, 17], [12, 15, 17]]) 10 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_865 s_Q3_adj_p_866

theorem s_Q3_adj_p_992 : FcLB (evalCNF [[1, 9], [2, 12], [4, 15], [9, 13], [7, 13, 17], [12, 15, 17]]) 11 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_991

theorem s_Q3_adj_p_993 : FcLB (evalCNF [[1, 9], [2, 11], [4, 15], [13, 17], [15, 17], [9, 11, 13]]) 10 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_410 s_Q3_adj_p_411

theorem s_Q3_adj_p_994 : FcLB (evalCNF [[1, 9], [2, 11], [4, 15], [15, 17], [7, 13, 17], [9, 11, 13]]) 11 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_993

theorem s_Q3_adj_p_995 : FcLB (evalCNF [[2, 11], [7, 13], [9, 11, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_adj_p_996 : FcLB (evalCNF [[1, 9], [7, 13], [9, 11, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_adj_p_997 : FcLB (evalCNF [[7]]) 0 :=
  cnf_triv [[7]]

theorem s_Q3_adj_p_998 : FcLB (evalCNF [[7, 13]]) 1 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_997

theorem s_Q3_adj_p_999 : FcLB (evalCNF [[2], [7, 13]]) 2 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_998

end FcKernel.Certs
