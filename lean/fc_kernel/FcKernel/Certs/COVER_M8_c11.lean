import FcKernel.CertHelpers
import FcKernel.Certs.COVER_M8_c0
import FcKernel.Certs.COVER_M8_c1
import FcKernel.Certs.COVER_M8_c2
import FcKernel.Certs.COVER_M8_c4
import FcKernel.Certs.COVER_M8_c5
import FcKernel.Certs.COVER_M8_c6
import FcKernel.Certs.COVER_M8_c7
import FcKernel.Certs.COVER_M8_c8
import FcKernel.Certs.COVER_M8_c9
import FcKernel.Certs.COVER_M8_c10

namespace FcKernel.Certs

theorem s_COVER_M8_2750 : FcLB (evalCNF [[2, 3], [6, 10], [1, 2, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_2751 : FcLB (evalCNF [[0, 1], [2, 3]]) 3 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_411

theorem s_COVER_M8_2752 : FcLB (evalCNF [[10], [0, 1], [2, 3]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2751

theorem s_COVER_M8_2753 : FcLB (evalCNF [[2], [6, 10]]) 2 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2533

theorem s_COVER_M8_2754 : FcLB (evalCNF [[2, 3], [6, 10]]) 3 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2753

theorem s_COVER_M8_2755 : FcLB (evalCNF [[1], [2, 3], [6, 10]]) 4 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2754

theorem s_COVER_M8_2756 : FcLB (evalCNF [[1], [10], [2, 3]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_490

theorem s_COVER_M8_2757 : FcLB (evalCNF [[0, 1], [2, 3], [6, 10], [1, 2, 10]]) 7 :=
  cnf_f1_pair_cc (v1 := 6) (v2 := 0) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_2749 s_COVER_M8_2750 s_COVER_M8_2752 s_COVER_M8_2755 s_COVER_M8_2756

theorem s_COVER_M8_2758 : FcLB (evalCNF [[0, 1], [2, 3], [1, 2, 10], [5, 6, 10]]) 8 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2757

theorem s_COVER_M8_2759 : FcLB (evalCNF [[0, 1], [2, 3], [4, 5], [1, 2, 10], [5, 6, 10]]) 9 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2758

theorem s_COVER_M8_2760 : FcLB (evalCNF [[2, 3], [5, 10], [1, 2, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_2761 : FcLB (evalCNF [[2], [5, 10]]) 2 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2457

theorem s_COVER_M8_2762 : FcLB (evalCNF [[2, 3], [5, 10]]) 3 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2761

theorem s_COVER_M8_2763 : FcLB (evalCNF [[1], [2, 3], [5, 10]]) 4 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2762

theorem s_COVER_M8_2764 : FcLB (evalCNF [[0, 1], [2, 3], [5, 10], [1, 2, 10]]) 7 :=
  cnf_f1_pair_cc (v1 := 5) (v2 := 0) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_2749 s_COVER_M8_2760 s_COVER_M8_2752 s_COVER_M8_2763 s_COVER_M8_2756

theorem s_COVER_M8_2765 : FcLB (evalCNF [[0, 1], [2, 3], [1, 2, 10], [5, 6, 10]]) 8 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2764

theorem s_COVER_M8_2766 : FcLB (evalCNF [[0, 1], [2, 3], [6, 7], [1, 2, 10], [5, 6, 10]]) 9 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2765

theorem s_COVER_M8_2767 : FcLB (evalCNF [[5], [0, 1], [2, 3], [1, 2, 10]]) 6 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2749

theorem s_COVER_M8_2768 : FcLB (evalCNF [[0, 1], [2, 3], [4, 5], [1, 2, 10]]) 7 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2767

theorem s_COVER_M8_2769 : FcLB (evalCNF [[6], [0, 1], [2, 3], [4, 5], [1, 2, 10]]) 8 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2768

theorem s_COVER_M8_2770 : FcLB (evalCNF [[7], [0, 1], [2, 3], [1, 2, 10]]) 6 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2749

theorem s_COVER_M8_2771 : FcLB (evalCNF [[0, 1], [2, 3], [6, 7], [1, 2, 10]]) 7 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2770

theorem s_COVER_M8_2772 : FcLB (evalCNF [[5], [0, 1], [2, 3], [6, 7], [1, 2, 10]]) 8 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2771

theorem s_COVER_M8_2773 : FcLB (evalCNF [[0, 1], [2, 3], [1, 2, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_2774 : FcLB (evalCNF [[6], [0, 1], [2, 3], [1, 2, 10]]) 6 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2773

theorem s_COVER_M8_2775 : FcLB (evalCNF [[5], [6], [0, 1], [2, 3], [1, 2, 10]]) 7 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2774

theorem s_COVER_M8_2776 : FcLB (evalCNF [[0, 1], [2, 3], [4, 5], [6, 7], [1, 2, 10], [5, 6, 10]]) 11 :=
  cnf_f1_pair_cc (v1 := 7) (v2 := 4) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_2759 s_COVER_M8_2766 s_COVER_M8_2769 s_COVER_M8_2772 s_COVER_M8_2775

theorem s_COVER_M8_2777 : FcLB (evalCNF [[0, 1], [1, 2], [2, 3], [0, 7, 8], [3, 4, 8]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_389

theorem s_COVER_M8_2778 : FcLB (evalCNF [[0, 1], [2, 3], [0, 7, 8], [1, 2, 10], [3, 4, 8]]) 10 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2777

theorem s_COVER_M8_2779 : FcLB (evalCNF [[0, 1], [2, 3], [6, 7], [0, 7, 8], [1, 2, 10], [3, 4, 8]]) 11 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2778

theorem s_COVER_M8_2780 : FcLB (evalCNF [[2, 3], [2, 10], [4, 5], [3, 4, 8], [5, 6, 10]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2705

theorem s_COVER_M8_2781 : FcLB (evalCNF [[2, 3], [2, 10], [4, 5], [6, 7], [3, 4, 8], [5, 6, 10]]) 10 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2780

theorem s_COVER_M8_2782 : FcLB (evalCNF [[0], [2, 3], [2, 10], [4, 5], [6, 7], [3, 4, 8], [5, 6, 10]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2781

theorem s_COVER_M8_2783 : FcLB (evalCNF [[0], [1, 2], [2, 3], [3, 4], [4, 5]]) 6 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1570

theorem s_COVER_M8_2784 : FcLB (evalCNF [[0], [6], [1, 2], [2, 3], [3, 4], [4, 5]]) 7 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2783

theorem s_COVER_M8_2785 : FcLB (evalCNF [[4], [0, 1], [0, 7], [5, 6], [6, 7]]) 6 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1660

theorem s_COVER_M8_2786 : FcLB (evalCNF [[2], [4], [0, 1], [0, 7], [5, 6], [6, 7]]) 7 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2785

theorem s_COVER_M8_2787 : FcLB (evalCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]]) 11 :=
  have hn : isNormCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] 0 false = [[1], [7], [2, 3], [3, 4], [4, 5], [5, 6]] := rfl
  have hn0_0 : isNormCNF [[1], [7], [2, 3], [3, 4], [4, 5], [5, 6]] = true := rfl
  have hr1_0 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] 0 true = [[1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] := rfl
  have hr0_1 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] 1 false = [[0], [2], [3, 4], [4, 5], [5, 6], [6, 7]] := rfl
  have hn0_1 : isNormCNF [[0], [2], [3, 4], [4, 5], [5, 6], [6, 7]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] 1 true = [[0, 7], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] := rfl
  have hn1_1 : isNormCNF [[0, 7], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] = true := rfl
  have hr0_2 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] 2 false = [[1], [3], [0, 7], [4, 5], [5, 6], [6, 7]] := rfl
  have hn0_2 : isNormCNF [[1], [3], [0, 7], [4, 5], [5, 6], [6, 7]] = true := rfl
  have hr1_2 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] 2 true = [[0, 1], [0, 7], [3, 4], [4, 5], [5, 6], [6, 7]] := rfl
  have hn1_2 : isNormCNF [[0, 1], [0, 7], [3, 4], [4, 5], [5, 6], [6, 7]] = true := rfl
  have hr0_3 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] 3 false = [[2], [4], [0, 1], [0, 7], [5, 6], [6, 7]] := rfl
  have hn0_3 : isNormCNF [[2], [4], [0, 1], [0, 7], [5, 6], [6, 7]] = true := rfl
  have hr1_3 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] 3 true = [[0, 1], [0, 7], [1, 2], [4, 5], [5, 6], [6, 7]] := rfl
  have hn1_3 : isNormCNF [[0, 1], [0, 7], [1, 2], [4, 5], [5, 6], [6, 7]] = true := rfl
  have hr0_4 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] 4 false = [[3], [5], [0, 1], [0, 7], [1, 2], [6, 7]] := rfl
  have hn0_4 : isNormCNF [[3], [5], [0, 1], [0, 7], [1, 2], [6, 7]] = true := rfl
  have hr1_4 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] 4 true = [[0, 1], [0, 7], [1, 2], [2, 3], [5, 6], [6, 7]] := rfl
  have hn1_4 : isNormCNF [[0, 1], [0, 7], [1, 2], [2, 3], [5, 6], [6, 7]] = true := rfl
  have hr0_5 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] 5 false = [[4], [6], [0, 1], [0, 7], [1, 2], [2, 3]] := rfl
  have hn0_5 : isNormCNF [[4], [6], [0, 1], [0, 7], [1, 2], [2, 3]] = true := rfl
  have hr1_5 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] 5 true = [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [6, 7]] := rfl
  have hn1_5 : isNormCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [6, 7]] = true := rfl
  have hr0_6 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] 6 false = [[5], [7], [0, 1], [1, 2], [2, 3], [3, 4]] := rfl
  have hn0_6 : isNormCNF [[5], [7], [0, 1], [1, 2], [2, 3], [3, 4]] = true := rfl
  have hr1_6 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] 6 true = [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5]] := rfl
  have hn1_6 : isNormCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5]] = true := rfl
  have hr0_7 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] 7 false = [[0], [6], [1, 2], [2, 3], [3, 4], [4, 5]] := rfl
  have hn0_7 : isNormCNF [[0], [6], [1, 2], [2, 3], [3, 4], [4, 5]] = true := rfl
  have hr1_7 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] 7 true = [[0, 1], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6]] := rfl
  have hn1_7 : isNormCNF [[0, 1], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 4, 5, 6, 7]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_1 hr0_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_2178 rfl (le_of_ble rfl) s_COVER_M8_1572) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_1546) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_1572) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_1572)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_2 hr0_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2178 rfl (le_of_ble rfl) s_COVER_M8_1572) (fg_km2_d2 hn hn0_0 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2204) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1572) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1572)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2178 rfl (le_of_ble rfl) s_COVER_M8_1572) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1650) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1572) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1572)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2178 rfl (le_of_ble rfl) s_COVER_M8_1572) (fg_km2_d2 hn hn0_0 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1554) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1572) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1572)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2178 rfl (le_of_ble rfl) s_COVER_M8_1572) (fg_km2_d2 hn hn0_0 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1541) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1572) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1572)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2178 rfl (le_of_ble rfl) s_COVER_M8_1572) (fg_km2_d2 hn hn0_0 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2209) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1572) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1572)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2178 rfl (le_of_ble rfl) s_COVER_M8_1572) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1655) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1572) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1572)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_2 hr0_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2491 rfl (le_of_ble rfl) s_COVER_M8_1546) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2204) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1546) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1546)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2491 rfl (le_of_ble rfl) s_COVER_M8_1546) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1650) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1546) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1546)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2491 rfl (le_of_ble rfl) s_COVER_M8_1546) (fg_km2_d2 hn hn0_1 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1554) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1546) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1546)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2491 rfl (le_of_ble rfl) s_COVER_M8_1546) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1541) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1546) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1546)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2221 rfl (le_of_ble rfl) s_COVER_M8_2209) (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2209) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1546) (fg_km2_d2 hn hn1_1 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2209)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2491 rfl (le_of_ble rfl) s_COVER_M8_1546) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1655) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1546) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1546)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2225 rfl (le_of_ble rfl) s_COVER_M8_2204) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1650) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2204) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2204)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_4 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1676 rfl (le_of_ble rfl) s_COVER_M8_1554) (fg_km2_d2 hn hn0_2 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1554) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2204) (fg_km2_d2 hn hn1_2 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1554)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2225 rfl (le_of_ble rfl) s_COVER_M8_2204) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1541) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2204) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2204)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2221 rfl (le_of_ble rfl) s_COVER_M8_2209) (fg_km2_d2 hn hn0_2 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2209) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2204) (fg_km2_d2 hn hn1_2 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2209)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2225 rfl (le_of_ble rfl) s_COVER_M8_2204) (fg_km2_d2 hn hn0_2 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1655) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2204) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2204)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_4 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1676 rfl (le_of_ble rfl) s_COVER_M8_1554) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1554) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1650) (fg_km2_d2 hn hn1_3 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1554)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2786 rfl (le_of_ble rfl) s_COVER_M8_1650) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1541) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1650) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1650)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2221 rfl (le_of_ble rfl) s_COVER_M8_2209) (fg_km2_d2 hn hn0_3 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2209) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1650) (fg_km2_d2 hn hn1_3 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2209)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2784 rfl (le_of_ble rfl) s_COVER_M8_1655) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1655) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1650) (fg_km2_d2 hn hn1_3 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1655)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1676 rfl (le_of_ble rfl) s_COVER_M8_1554) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1541) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1554) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1554)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2221 rfl (le_of_ble rfl) s_COVER_M8_2209) (fg_km2_d2 hn hn0_4 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2209) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1554) (fg_km2_d2 hn hn1_4 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2209)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1676 rfl (le_of_ble rfl) s_COVER_M8_1554) (fg_km2_d2 hn hn0_4 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1655) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1554) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1554)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2221 rfl (le_of_ble rfl) s_COVER_M8_2209) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2209) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1541) (fg_km2_d2 hn hn1_5 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2209)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2784 rfl (le_of_ble rfl) s_COVER_M8_1655) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1655) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1541) (fg_km2_d2 hn hn1_5 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1655)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2221 rfl (le_of_ble rfl) s_COVER_M8_2209) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1655) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2209) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2209)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_2788 : FcLB (evalCNF [[0, 1], [0, 7], [2, 3], [3, 4], [4, 5], [6, 7], [1, 2, 10], [5, 6, 10]]) 12 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2787

theorem s_COVER_M8_2789 : FcLB (evalCNF [[2, 3], [4, 5], [5, 10], [1, 2, 10], [3, 4, 8]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2740

theorem s_COVER_M8_2790 : FcLB (evalCNF [[0, 1], [2, 3], [4, 5], [5, 10], [1, 2, 10], [3, 4, 8]]) 10 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2789

theorem s_COVER_M8_2791 : FcLB (evalCNF [[7], [0, 1], [2, 3], [4, 5], [5, 10], [1, 2, 10], [3, 4, 8]]) 11 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2790

theorem s_COVER_M8_2792 : FcLB (evalCNF [[0, 1], [0, 8], [2, 3], [1, 2, 10], [3, 4, 8]]) 9 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2745

theorem s_COVER_M8_2793 : FcLB (evalCNF [[0, 1], [0, 8], [2, 3], [4, 5], [1, 2, 10], [3, 4, 8]]) 10 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2792

theorem s_COVER_M8_2794 : FcLB (evalCNF [[6], [0, 1], [0, 8], [2, 3], [4, 5], [1, 2, 10], [3, 4, 8]]) 11 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2793

theorem s_COVER_M8_2795 : FcLB (evalCNF [[0, 1], [0, 7], [1, 10], [6, 7], [6, 10]]) 7 :=
  have hn : isNormCNF [[0, 1], [0, 7], [1, 10], [6, 7], [6, 10]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [0, 7], [1, 10], [6, 7], [6, 10]] 0 false = [[1], [7], [6, 10]] := rfl
  have hn0_0 : isNormCNF [[1], [7], [6, 10]] = true := rfl
  have hr1_0 : restrictCNF [[0, 1], [0, 7], [1, 10], [6, 7], [6, 10]] 0 true = [[1, 10], [6, 7], [6, 10]] := rfl
  have hn1_0 : isNormCNF [[1, 10], [6, 7], [6, 10]] = true := rfl
  have hr0_1 : restrictCNF [[0, 1], [0, 7], [1, 10], [6, 7], [6, 10]] 1 false = [[0], [10], [6, 7]] := rfl
  have hn0_1 : isNormCNF [[0], [10], [6, 7]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [0, 7], [1, 10], [6, 7], [6, 10]] 1 true = [[0, 7], [6, 7], [6, 10]] := rfl
  have hr0_6 : restrictCNF [[0, 1], [0, 7], [1, 10], [6, 7], [6, 10]] 6 false = [[7], [10], [0, 1]] := rfl
  have hn0_6 : isNormCNF [[7], [10], [0, 1]] = true := rfl
  have hr1_6 : restrictCNF [[0, 1], [0, 7], [1, 10], [6, 7], [6, 10]] 6 true = [[0, 1], [0, 7], [1, 10]] := rfl
  have hn1_6 : isNormCNF [[0, 1], [0, 7], [1, 10]] = true := rfl
  have hr0_7 : restrictCNF [[0, 1], [0, 7], [1, 10], [6, 7], [6, 10]] 7 false = [[0], [6], [1, 10]] := rfl
  have hn0_7 : isNormCNF [[0], [6], [1, 10]] = true := rfl
  have hr1_7 : restrictCNF [[0, 1], [0, 7], [1, 10], [6, 7], [6, 10]] 7 true = [[0, 1], [1, 10], [6, 10]] := rfl
  have hn1_7 : isNormCNF [[0, 1], [1, 10], [6, 10]] = true := rfl
  have hr0_10 : restrictCNF [[0, 1], [0, 7], [1, 10], [6, 7], [6, 10]] 10 false = [[1], [6], [0, 7]] := rfl
  have hn0_10 : isNormCNF [[1], [6], [0, 7]] = true := rfl
  have hr1_10 : restrictCNF [[0, 1], [0, 7], [1, 10], [6, 7], [6, 10]] 10 true = [[0, 1], [0, 7], [6, 7]] := rfl
  have hn1_10 : isNormCNF [[0, 1], [0, 7], [6, 7]] = true := rfl
  cnf_first_gate (vs := [0, 1, 6, 7, 10]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_1 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_2532 rfl (le_of_ble rfl) s_COVER_M8_2527) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_2527) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_2525) (fg_km2_d2 hn hn1_0 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_2527)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2531 rfl (le_of_ble rfl) s_COVER_M8_2526) (fg_km2_d2 hn hn0_0 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2526) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2525) (fg_km2_d2 hn hn1_0 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2526)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2535 rfl (le_of_ble rfl) s_COVER_M8_2525) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2528) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2525) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2525)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_0 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2535 rfl (le_of_ble rfl) s_COVER_M8_2525) (fg_km2_d2 hn hn0_0 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1564) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2525) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2525)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2532 rfl (le_of_ble rfl) s_COVER_M8_2527) (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2526) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2527) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2527)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2532 rfl (le_of_ble rfl) s_COVER_M8_2527) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2528) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2527) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2527)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2532 rfl (le_of_ble rfl) s_COVER_M8_2527) (fg_km2_d2 hn hn0_1 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1564) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2527) (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2527)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2531 rfl (le_of_ble rfl) s_COVER_M8_2526) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2528) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2526) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2526)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2531 rfl (le_of_ble rfl) s_COVER_M8_2526) (fg_km2_d2 hn hn0_6 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1564) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2526) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2526)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2529 rfl (le_of_ble rfl) s_COVER_M8_2528) (fg_km2_d2 hn hn0_7 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1564) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2528) (fg_km1_d2 hn hn1_10 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2528)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_COVER_M8_2796 : FcLB (evalCNF [[0, 1], [0, 7], [1, 10], [6, 7], [5, 6, 10]]) 8 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2795

theorem s_COVER_M8_2797 : FcLB (evalCNF [[0, 1], [1, 10], [6, 7], [0, 7, 8], [5, 6, 10]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2796

theorem s_COVER_M8_2798 : FcLB (evalCNF [[0, 1], [1, 10], [4, 5], [6, 7], [0, 7, 8], [5, 6, 10]]) 10 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2797

theorem s_COVER_M8_2799 : FcLB (evalCNF [[3], [0, 1], [1, 10], [4, 5], [6, 7], [0, 7, 8], [5, 6, 10]]) 11 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2798

theorem s_COVER_M8_2800 : FcLB (evalCNF [[4, 5], [6, 7], [7, 8], [3, 4, 8], [5, 6, 10]]) 9 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2697

theorem s_COVER_M8_2801 : FcLB (evalCNF [[2, 3], [4, 5], [6, 7], [7, 8], [3, 4, 8], [5, 6, 10]]) 10 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2800

theorem s_COVER_M8_2802 : FcLB (evalCNF [[1], [2, 3], [4, 5], [6, 7], [7, 8], [3, 4, 8], [5, 6, 10]]) 11 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2801

set_option maxHeartbeats 4000000 in
theorem s_COVER_M8_2803 : FcLB (evalCNF [[0, 1], [2, 3], [4, 5], [6, 7], [0, 7, 8], [1, 2, 10], [3, 4, 8], [5, 6, 10]]) 14 :=
  have hn : isNormCNF [[0, 1], [2, 3], [4, 5], [6, 7], [0, 7, 8], [1, 2, 10], [3, 4, 8], [5, 6, 10]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [2, 3], [4, 5], [6, 7], [0, 7, 8], [1, 2, 10], [3, 4, 8], [5, 6, 10]] 0 false = [[1], [2, 3], [4, 5], [6, 7], [7, 8], [3, 4, 8], [5, 6, 10]] := rfl
  have hr1_0 : restrictCNF [[0, 1], [2, 3], [4, 5], [6, 7], [0, 7, 8], [1, 2, 10], [3, 4, 8], [5, 6, 10]] 0 true = [[2, 3], [4, 5], [6, 7], [1, 2, 10], [3, 4, 8], [5, 6, 10]] := rfl
  have hr0_1 : restrictCNF [[0, 1], [2, 3], [4, 5], [6, 7], [0, 7, 8], [1, 2, 10], [3, 4, 8], [5, 6, 10]] 1 false = [[0], [2, 3], [2, 10], [4, 5], [6, 7], [3, 4, 8], [5, 6, 10]] := rfl
  have hn0_1 : isNormCNF [[0], [2, 3], [2, 10], [4, 5], [6, 7], [3, 4, 8], [5, 6, 10]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [2, 3], [4, 5], [6, 7], [0, 7, 8], [1, 2, 10], [3, 4, 8], [5, 6, 10]] 1 true = [[2, 3], [4, 5], [6, 7], [0, 7, 8], [3, 4, 8], [5, 6, 10]] := rfl
  have hn1_1 : isNormCNF [[2, 3], [4, 5], [6, 7], [0, 7, 8], [3, 4, 8], [5, 6, 10]] = true := rfl
  have hr0_2 : restrictCNF [[0, 1], [2, 3], [4, 5], [6, 7], [0, 7, 8], [1, 2, 10], [3, 4, 8], [5, 6, 10]] 2 false = [[3], [0, 1], [1, 10], [4, 5], [6, 7], [0, 7, 8], [5, 6, 10]] := rfl
  have hn0_2 : isNormCNF [[3], [0, 1], [1, 10], [4, 5], [6, 7], [0, 7, 8], [5, 6, 10]] = true := rfl
  have hr1_2 : restrictCNF [[0, 1], [2, 3], [4, 5], [6, 7], [0, 7, 8], [1, 2, 10], [3, 4, 8], [5, 6, 10]] 2 true = [[0, 1], [4, 5], [6, 7], [0, 7, 8], [3, 4, 8], [5, 6, 10]] := rfl
  have hn1_2 : isNormCNF [[0, 1], [4, 5], [6, 7], [0, 7, 8], [3, 4, 8], [5, 6, 10]] = true := rfl
  have hr0_3 : restrictCNF [[0, 1], [2, 3], [4, 5], [6, 7], [0, 7, 8], [1, 2, 10], [3, 4, 8], [5, 6, 10]] 3 false = [[2], [0, 1], [4, 5], [4, 8], [6, 7], [0, 7, 8], [5, 6, 10]] := rfl
  have hn0_3 : isNormCNF [[2], [0, 1], [4, 5], [4, 8], [6, 7], [0, 7, 8], [5, 6, 10]] = true := rfl
  have hr1_3 : restrictCNF [[0, 1], [2, 3], [4, 5], [6, 7], [0, 7, 8], [1, 2, 10], [3, 4, 8], [5, 6, 10]] 3 true = [[0, 1], [4, 5], [6, 7], [0, 7, 8], [1, 2, 10], [5, 6, 10]] := rfl
  have hn1_3 : isNormCNF [[0, 1], [4, 5], [6, 7], [0, 7, 8], [1, 2, 10], [5, 6, 10]] = true := rfl
  have hr0_4 : restrictCNF [[0, 1], [2, 3], [4, 5], [6, 7], [0, 7, 8], [1, 2, 10], [3, 4, 8], [5, 6, 10]] 4 false = [[5], [0, 1], [2, 3], [3, 8], [6, 7], [0, 7, 8], [1, 2, 10]] := rfl
  have hn0_4 : isNormCNF [[5], [0, 1], [2, 3], [3, 8], [6, 7], [0, 7, 8], [1, 2, 10]] = true := rfl
  have hr1_4 : restrictCNF [[0, 1], [2, 3], [4, 5], [6, 7], [0, 7, 8], [1, 2, 10], [3, 4, 8], [5, 6, 10]] 4 true = [[0, 1], [2, 3], [6, 7], [0, 7, 8], [1, 2, 10], [5, 6, 10]] := rfl
  have hn1_4 : isNormCNF [[0, 1], [2, 3], [6, 7], [0, 7, 8], [1, 2, 10], [5, 6, 10]] = true := rfl
  have hr0_5 : restrictCNF [[0, 1], [2, 3], [4, 5], [6, 7], [0, 7, 8], [1, 2, 10], [3, 4, 8], [5, 6, 10]] 5 false = [[4], [0, 1], [2, 3], [6, 7], [6, 10], [0, 7, 8], [1, 2, 10]] := rfl
  have hn0_5 : isNormCNF [[4], [0, 1], [2, 3], [6, 7], [6, 10], [0, 7, 8], [1, 2, 10]] = true := rfl
  have hr1_5 : restrictCNF [[0, 1], [2, 3], [4, 5], [6, 7], [0, 7, 8], [1, 2, 10], [3, 4, 8], [5, 6, 10]] 5 true = [[0, 1], [2, 3], [6, 7], [0, 7, 8], [1, 2, 10], [3, 4, 8]] := rfl
  have hn1_5 : isNormCNF [[0, 1], [2, 3], [6, 7], [0, 7, 8], [1, 2, 10], [3, 4, 8]] = true := rfl
  have hr0_6 : restrictCNF [[0, 1], [2, 3], [4, 5], [6, 7], [0, 7, 8], [1, 2, 10], [3, 4, 8], [5, 6, 10]] 6 false = [[7], [0, 1], [2, 3], [4, 5], [5, 10], [1, 2, 10], [3, 4, 8]] := rfl
  have hn0_6 : isNormCNF [[7], [0, 1], [2, 3], [4, 5], [5, 10], [1, 2, 10], [3, 4, 8]] = true := rfl
  have hr1_6 : restrictCNF [[0, 1], [2, 3], [4, 5], [6, 7], [0, 7, 8], [1, 2, 10], [3, 4, 8], [5, 6, 10]] 6 true = [[0, 1], [2, 3], [4, 5], [0, 7, 8], [1, 2, 10], [3, 4, 8]] := rfl
  have hn1_6 : isNormCNF [[0, 1], [2, 3], [4, 5], [0, 7, 8], [1, 2, 10], [3, 4, 8]] = true := rfl
  have hr0_7 : restrictCNF [[0, 1], [2, 3], [4, 5], [6, 7], [0, 7, 8], [1, 2, 10], [3, 4, 8], [5, 6, 10]] 7 false = [[6], [0, 1], [0, 8], [2, 3], [4, 5], [1, 2, 10], [3, 4, 8]] := rfl
  have hn0_7 : isNormCNF [[6], [0, 1], [0, 8], [2, 3], [4, 5], [1, 2, 10], [3, 4, 8]] = true := rfl
  have hr1_7 : restrictCNF [[0, 1], [2, 3], [4, 5], [6, 7], [0, 7, 8], [1, 2, 10], [3, 4, 8], [5, 6, 10]] 7 true = [[0, 1], [2, 3], [4, 5], [1, 2, 10], [3, 4, 8], [5, 6, 10]] := rfl
  have hn1_7 : isNormCNF [[0, 1], [2, 3], [4, 5], [1, 2, 10], [3, 4, 8], [5, 6, 10]] = true := rfl
  have hr0_8 : restrictCNF [[0, 1], [2, 3], [4, 5], [6, 7], [0, 7, 8], [1, 2, 10], [3, 4, 8], [5, 6, 10]] 8 false = [[0, 1], [0, 7], [2, 3], [3, 4], [4, 5], [6, 7], [1, 2, 10], [5, 6, 10]] := rfl
  have hn0_8 : isNormCNF [[0, 1], [0, 7], [2, 3], [3, 4], [4, 5], [6, 7], [1, 2, 10], [5, 6, 10]] = true := rfl
  have hr1_8 : restrictCNF [[0, 1], [2, 3], [4, 5], [6, 7], [0, 7, 8], [1, 2, 10], [3, 4, 8], [5, 6, 10]] 8 true = [[0, 1], [2, 3], [4, 5], [6, 7], [1, 2, 10], [5, 6, 10]] := rfl
  have hn1_8 : isNormCNF [[0, 1], [2, 3], [4, 5], [6, 7], [1, 2, 10], [5, 6, 10]] = true := rfl
  have hr0_10 : restrictCNF [[0, 1], [2, 3], [4, 5], [6, 7], [0, 7, 8], [1, 2, 10], [3, 4, 8], [5, 6, 10]] 10 false = [[0, 1], [1, 2], [2, 3], [4, 5], [5, 6], [6, 7], [0, 7, 8], [3, 4, 8]] := rfl
  have hn0_10 : isNormCNF [[0, 1], [1, 2], [2, 3], [4, 5], [5, 6], [6, 7], [0, 7, 8], [3, 4, 8]] = true := rfl
  have hr1_10 : restrictCNF [[0, 1], [2, 3], [4, 5], [6, 7], [0, 7, 8], [1, 2, 10], [3, 4, 8], [5, 6, 10]] 10 true = [[0, 1], [2, 3], [4, 5], [6, 7], [0, 7, 8], [3, 4, 8]] := rfl
  have hn1_10 : isNormCNF [[0, 1], [2, 3], [4, 5], [6, 7], [0, 7, 8], [3, 4, 8]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 4, 5, 6, 7, 8, 10]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_2802) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_2802) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_2708) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_2708)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2802) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2802) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2708) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2708)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2802) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2802) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2708) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2708)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2802) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2802) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2708) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2708)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2802) (fg_km1_d2 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2802) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2708) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2708)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2802) (fg_km1_d2 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2802) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2708) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2708)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2802) (fg_km1_d2 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2802) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2708) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2708)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2802) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2802) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2708) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2708)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2802) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2802) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2708) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2708)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2782) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2782) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2700) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2700)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2782) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2782) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2700) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2700)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2782) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2782) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2700) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2700)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2782) (fg_km1_d2 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2782) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2700) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2700)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2782) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2782) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2700) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2700)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2794) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2743) (fg_km2_d2 hn hn1_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2794) (fg_km2_d2 hn hn1_1 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2743)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2782) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2782) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2700) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2700)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2500) (fg_km2_d2 hn hn0_1 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2733) (fg_km2_d2 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2500) (fg_km2_d2 hn hn1_1 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2733)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2799) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2799) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2738) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2738)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2799) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2799) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2738) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2738)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2799) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2799) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2738) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2738)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2799) (fg_km1_d2 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2799) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2738) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2738)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2794) (fg_km2_d2 hn hn0_2 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2743) (fg_km2_d2 hn hn1_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2794) (fg_km2_d2 hn hn1_2 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2743)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2799) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2799) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2738) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2738)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2500) (fg_km2_d2 hn hn0_2 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2733) (fg_km2_d2 hn hn1_2 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2500) (fg_km2_d2 hn hn1_2 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2733)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_488) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2711) (fg_km2_d2 hn hn1_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_488) (fg_km2_d2 hn hn1_3 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2711)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2634) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2779) (fg_km2_d2 hn hn1_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2634) (fg_km2_d2 hn hn1_3 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2779)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2791) (fg_km2_d2 hn hn0_3 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2748) (fg_km2_d2 hn hn1_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2791) (fg_km2_d2 hn hn1_3 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2748)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2794) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2743) (fg_km2_d2 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2794) (fg_km2_d2 hn hn1_3 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2743)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2788) (fg_km2_d2 hn hn0_3 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2776) (fg_km2_d2 hn hn1_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2788) (fg_km2_d2 hn hn1_3 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2776)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2500) (fg_km2_d2 hn hn0_3 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2733) (fg_km2_d2 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2500) (fg_km2_d2 hn hn1_3 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2733)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_488) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_488) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2711) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2711)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_488) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_488) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2711) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2711)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2794) (fg_km2_d2 hn hn0_4 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2743) (fg_km2_d2 hn hn1_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2794) (fg_km2_d2 hn hn1_4 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2743)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_488) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_488) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2711) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2711)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2500) (fg_km2_d2 hn hn0_4 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2733) (fg_km2_d2 hn hn1_4 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2500) (fg_km2_d2 hn hn1_4 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2733)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2634) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2634) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2779) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2779)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2794) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2743) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2794) (fg_km2_d2 hn hn1_5 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2743)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2634) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2634) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2779) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2779)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2500) (fg_km2_d2 hn hn0_5 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2733) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2500) (fg_km2_d2 hn hn1_5 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2733)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2794) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2743) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2794) (fg_km2_d2 hn hn1_6 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2743)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2788) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2776) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2788) (fg_km2_d2 hn hn1_6 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2776)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2500) (fg_km2_d2 hn hn0_6 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2733) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2500) (fg_km2_d2 hn hn1_6 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2733)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2794) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2794) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2743) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2743)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2500) (fg_km2_d2 hn hn0_7 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2733) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2500) (fg_km2_d2 hn hn1_7 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2733)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2500) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2733) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2500) (fg_km2_d2 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2733)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_2804 : FcLB (evalCNF [[1, 2], [1, 9], [2, 3], [3, 4], [4, 9]]) 7 :=
  have hn : isNormCNF [[1, 2], [1, 9], [2, 3], [3, 4], [4, 9]] = true := rfl
  have hr0_1 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 4], [4, 9]] 1 false = [[2], [9], [3, 4]] := rfl
  have hn0_1 : isNormCNF [[2], [9], [3, 4]] = true := rfl
  have hr1_1 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 4], [4, 9]] 1 true = [[2, 3], [3, 4], [4, 9]] := rfl
  have hn1_1 : isNormCNF [[2, 3], [3, 4], [4, 9]] = true := rfl
  have hr0_2 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 4], [4, 9]] 2 false = [[1], [3], [4, 9]] := rfl
  have hn0_2 : isNormCNF [[1], [3], [4, 9]] = true := rfl
  have hr1_2 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 4], [4, 9]] 2 true = [[1, 9], [3, 4], [4, 9]] := rfl
  have hn1_2 : isNormCNF [[1, 9], [3, 4], [4, 9]] = true := rfl
  have hr0_3 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 4], [4, 9]] 3 false = [[2], [4], [1, 9]] := rfl
  have hn0_3 : isNormCNF [[2], [4], [1, 9]] = true := rfl
  have hr1_3 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 4], [4, 9]] 3 true = [[1, 2], [1, 9], [4, 9]] := rfl
  have hr0_4 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 4], [4, 9]] 4 false = [[3], [9], [1, 2]] := rfl
  have hn0_4 : isNormCNF [[3], [9], [1, 2]] = true := rfl
  have hr1_4 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 4], [4, 9]] 4 true = [[1, 2], [1, 9], [2, 3]] := rfl
  have hn1_4 : isNormCNF [[1, 2], [1, 9], [2, 3]] = true := rfl
  have hr0_9 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 4], [4, 9]] 9 false = [[1], [4], [2, 3]] := rfl
  have hn0_9 : isNormCNF [[1], [4], [2, 3]] = true := rfl
  have hr1_9 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 4], [4, 9]] 9 true = [[1, 2], [2, 3], [3, 4]] := rfl
  have hn1_9 : isNormCNF [[1, 2], [2, 3], [3, 4]] = true := rfl
  cnf_first_gate (vs := [1, 2, 3, 4, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_2 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1436 rfl (le_of_ble rfl) s_COVER_M8_1430) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1430) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1432) (fg_km2_d2 hn hn1_1 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1430)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_3 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1435 rfl (le_of_ble rfl) s_COVER_M8_1431) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1431) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1432) (fg_km2_d2 hn hn1_1 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1431)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1990 rfl (le_of_ble rfl) s_COVER_M8_1432) (fg_km2_d2 hn hn0_1 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_464) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1432) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1432)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1988 rfl (le_of_ble rfl) s_COVER_M8_1537) (fg_km2_d2 hn hn0_1 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1537) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1432) (fg_km2_d2 hn hn1_1 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1537)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_3 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1435 rfl (le_of_ble rfl) s_COVER_M8_1431) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1431) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1430) (fg_km2_d2 hn hn1_2 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1431)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1436 rfl (le_of_ble rfl) s_COVER_M8_1430) (fg_km2_d2 hn hn0_2 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_464) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1430) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1430)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1988 rfl (le_of_ble rfl) s_COVER_M8_1537) (fg_km2_d2 hn hn0_2 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1537) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1430) (fg_km2_d2 hn hn1_2 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1537)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1435 rfl (le_of_ble rfl) s_COVER_M8_1431) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_464) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1431) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1431)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1435 rfl (le_of_ble rfl) s_COVER_M8_1431) (fg_km2_d2 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1537) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1431) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1431)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1988 rfl (le_of_ble rfl) s_COVER_M8_1537) (fg_km2_d2 hn hn0_4 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1537) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_464) (fg_km2_d2 hn hn1_4 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1537)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_COVER_M8_2805 : FcLB (evalCNF [[1, 2], [1, 9], [2, 3], [3, 4], [4, 5, 9]]) 8 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2804

theorem s_COVER_M8_2806 : FcLB (evalCNF [[1, 9], [2, 3], [3, 4], [1, 2, 10], [4, 5, 9]]) 9 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2805

theorem s_COVER_M8_2807 : FcLB (evalCNF [[2, 3], [3, 4], [0, 1, 9], [1, 2, 10], [4, 5, 9]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2806

theorem s_COVER_M8_2808 : FcLB (evalCNF [[0, 7], [2, 3], [3, 4], [0, 1, 9], [1, 2, 10], [4, 5, 9]]) 11 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2807

theorem s_COVER_M8_2809 : FcLB (evalCNF [[0, 7], [6, 7], [0, 1, 9], [4, 5, 9], [5, 6, 10]]) 10 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_535

theorem s_COVER_M8_2810 : FcLB (evalCNF [[0, 7], [3, 4], [6, 7], [0, 1, 9], [4, 5, 9], [5, 6, 10]]) 11 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2809

theorem s_COVER_M8_2811 : FcLB (evalCNF [[0, 7], [6, 7], [0, 1, 9], [1, 2, 10], [5, 6, 10]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2692

theorem s_COVER_M8_2812 : FcLB (evalCNF [[0, 7], [2, 3], [6, 7], [0, 1, 9], [1, 2, 10], [5, 6, 10]]) 11 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2811

theorem s_COVER_M8_2813 : FcLB (evalCNF [[2], [0, 1], [0, 7], [5, 6], [6, 7]]) 6 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1566

theorem s_COVER_M8_2814 : FcLB (evalCNF [[2], [4], [0, 1], [0, 7], [5, 6], [6, 7]]) 7 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2813

theorem s_COVER_M8_2815 : FcLB (evalCNF [[6], [1, 2], [2, 3], [3, 4], [4, 5]]) 6 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2207

theorem s_COVER_M8_2816 : FcLB (evalCNF [[0], [6], [1, 2], [2, 3], [3, 4], [4, 5]]) 7 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2815

theorem s_COVER_M8_2817 : FcLB (evalCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]]) 11 :=
  have hn : isNormCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] 0 false = [[1], [7], [2, 3], [3, 4], [4, 5], [5, 6]] := rfl
  have hn0_0 : isNormCNF [[1], [7], [2, 3], [3, 4], [4, 5], [5, 6]] = true := rfl
  have hr1_0 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] 0 true = [[1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] := rfl
  have hn1_0 : isNormCNF [[1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] = true := rfl
  have hr0_1 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] 1 false = [[0], [2], [3, 4], [4, 5], [5, 6], [6, 7]] := rfl
  have hn0_1 : isNormCNF [[0], [2], [3, 4], [4, 5], [5, 6], [6, 7]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] 1 true = [[0, 7], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] := rfl
  have hn1_1 : isNormCNF [[0, 7], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] = true := rfl
  have hr0_2 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] 2 false = [[1], [3], [0, 7], [4, 5], [5, 6], [6, 7]] := rfl
  have hn0_2 : isNormCNF [[1], [3], [0, 7], [4, 5], [5, 6], [6, 7]] = true := rfl
  have hr1_2 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] 2 true = [[0, 1], [0, 7], [3, 4], [4, 5], [5, 6], [6, 7]] := rfl
  have hr0_3 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] 3 false = [[2], [4], [0, 1], [0, 7], [5, 6], [6, 7]] := rfl
  have hn0_3 : isNormCNF [[2], [4], [0, 1], [0, 7], [5, 6], [6, 7]] = true := rfl
  have hr1_3 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] 3 true = [[0, 1], [0, 7], [1, 2], [4, 5], [5, 6], [6, 7]] := rfl
  have hn1_3 : isNormCNF [[0, 1], [0, 7], [1, 2], [4, 5], [5, 6], [6, 7]] = true := rfl
  have hr0_4 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] 4 false = [[3], [5], [0, 1], [0, 7], [1, 2], [6, 7]] := rfl
  have hn0_4 : isNormCNF [[3], [5], [0, 1], [0, 7], [1, 2], [6, 7]] = true := rfl
  have hr1_4 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] 4 true = [[0, 1], [0, 7], [1, 2], [2, 3], [5, 6], [6, 7]] := rfl
  have hn1_4 : isNormCNF [[0, 1], [0, 7], [1, 2], [2, 3], [5, 6], [6, 7]] = true := rfl
  have hr0_5 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] 5 false = [[4], [6], [0, 1], [0, 7], [1, 2], [2, 3]] := rfl
  have hn0_5 : isNormCNF [[4], [6], [0, 1], [0, 7], [1, 2], [2, 3]] = true := rfl
  have hr1_5 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] 5 true = [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [6, 7]] := rfl
  have hn1_5 : isNormCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [6, 7]] = true := rfl
  have hr0_6 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] 6 false = [[5], [7], [0, 1], [1, 2], [2, 3], [3, 4]] := rfl
  have hn0_6 : isNormCNF [[5], [7], [0, 1], [1, 2], [2, 3], [3, 4]] = true := rfl
  have hr1_6 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] 6 true = [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5]] := rfl
  have hn1_6 : isNormCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5]] = true := rfl
  have hr0_7 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] 7 false = [[0], [6], [1, 2], [2, 3], [3, 4], [4, 5]] := rfl
  have hn0_7 : isNormCNF [[0], [6], [1, 2], [2, 3], [3, 4], [4, 5]] = true := rfl
  have hr1_7 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] 7 true = [[0, 1], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6]] := rfl
  have hn1_7 : isNormCNF [[0, 1], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 4, 5, 6, 7]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_1 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_1586 rfl (le_of_ble rfl) s_COVER_M8_1658) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_1658) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_1670) (fg_km2_d2 hn hn1_0 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_1658)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_2 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2225 rfl (le_of_ble rfl) s_COVER_M8_1568) (fg_km2_d2 hn hn0_0 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1568) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1670) (fg_km2_d2 hn hn1_0 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1568)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2178 rfl (le_of_ble rfl) s_COVER_M8_1670) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1650) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1670) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1670)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_4 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1676 rfl (le_of_ble rfl) s_COVER_M8_1662) (fg_km2_d2 hn hn0_0 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1662) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1670) (fg_km2_d2 hn hn1_0 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1662)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2178 rfl (le_of_ble rfl) s_COVER_M8_1670) (fg_km2_d2 hn hn0_0 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1667) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1670) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1670)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2221 rfl (le_of_ble rfl) s_COVER_M8_1563) (fg_km2_d2 hn hn0_0 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1563) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1670) (fg_km2_d2 hn hn1_0 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1563)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2178 rfl (le_of_ble rfl) s_COVER_M8_1670) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1655) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1670) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1670)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_2 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2225 rfl (le_of_ble rfl) s_COVER_M8_1568) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1568) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1658) (fg_km2_d2 hn hn1_1 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1568)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1586 rfl (le_of_ble rfl) s_COVER_M8_1658) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1650) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1658) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1658)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_4 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1676 rfl (le_of_ble rfl) s_COVER_M8_1662) (fg_km2_d2 hn hn0_1 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1662) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1658) (fg_km2_d2 hn hn1_1 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1662)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1586 rfl (le_of_ble rfl) s_COVER_M8_1658) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1667) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1658) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1658)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1586 rfl (le_of_ble rfl) s_COVER_M8_1658) (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1563) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1658) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1658)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1586 rfl (le_of_ble rfl) s_COVER_M8_1658) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1655) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1658) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1658)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2225 rfl (le_of_ble rfl) s_COVER_M8_1568) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1650) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1568) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1568)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2225 rfl (le_of_ble rfl) s_COVER_M8_1568) (fg_km2_d2 hn hn0_2 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1662) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1568) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1568)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2225 rfl (le_of_ble rfl) s_COVER_M8_1568) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1667) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1568) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1568)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2225 rfl (le_of_ble rfl) s_COVER_M8_1568) (fg_km2_d2 hn hn0_2 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1563) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1568) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1568)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2225 rfl (le_of_ble rfl) s_COVER_M8_1568) (fg_km2_d2 hn hn0_2 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1655) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1568) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1568)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_4 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1676 rfl (le_of_ble rfl) s_COVER_M8_1662) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1662) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1650) (fg_km2_d2 hn hn1_3 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1662)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2814 rfl (le_of_ble rfl) s_COVER_M8_1650) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1667) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1650) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1650)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2221 rfl (le_of_ble rfl) s_COVER_M8_1563) (fg_km2_d2 hn hn0_3 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1563) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1650) (fg_km2_d2 hn hn1_3 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1563)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2814 rfl (le_of_ble rfl) s_COVER_M8_1650) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1655) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1650) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1650)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1676 rfl (le_of_ble rfl) s_COVER_M8_1662) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1667) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1662) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1662)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1676 rfl (le_of_ble rfl) s_COVER_M8_1662) (fg_km2_d2 hn hn0_4 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1563) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1662) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1662)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1676 rfl (le_of_ble rfl) s_COVER_M8_1662) (fg_km2_d2 hn hn0_4 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1655) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1662) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1662)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2221 rfl (le_of_ble rfl) s_COVER_M8_1563) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1563) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1667) (fg_km2_d2 hn hn1_5 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1563)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2816 rfl (le_of_ble rfl) s_COVER_M8_1655) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1655) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1667) (fg_km2_d2 hn hn1_5 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1655)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2221 rfl (le_of_ble rfl) s_COVER_M8_1563) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1655) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1563) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1563)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_2818 : FcLB (evalCNF [[0, 7], [1, 2], [2, 3], [3, 4], [5, 6], [6, 7], [0, 1, 9], [4, 5, 9]]) 12 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2817

theorem s_COVER_M8_2819 : FcLB (evalCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]]) 11 :=
  have hn : isNormCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] 0 false = [[1], [7], [2, 3], [3, 4], [4, 5], [5, 6]] := rfl
  have hn0_0 : isNormCNF [[1], [7], [2, 3], [3, 4], [4, 5], [5, 6]] = true := rfl
  have hr1_0 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] 0 true = [[1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] := rfl
  have hn1_0 : isNormCNF [[1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] = true := rfl
  have hr0_1 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] 1 false = [[0], [2], [3, 4], [4, 5], [5, 6], [6, 7]] := rfl
  have hn0_1 : isNormCNF [[0], [2], [3, 4], [4, 5], [5, 6], [6, 7]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] 1 true = [[0, 7], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] := rfl
  have hn1_1 : isNormCNF [[0, 7], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] = true := rfl
  have hr0_2 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] 2 false = [[1], [3], [0, 7], [4, 5], [5, 6], [6, 7]] := rfl
  have hn0_2 : isNormCNF [[1], [3], [0, 7], [4, 5], [5, 6], [6, 7]] = true := rfl
  have hr1_2 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] 2 true = [[0, 1], [0, 7], [3, 4], [4, 5], [5, 6], [6, 7]] := rfl
  have hn1_2 : isNormCNF [[0, 1], [0, 7], [3, 4], [4, 5], [5, 6], [6, 7]] = true := rfl
  have hr0_3 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] 3 false = [[2], [4], [0, 1], [0, 7], [5, 6], [6, 7]] := rfl
  have hn0_3 : isNormCNF [[2], [4], [0, 1], [0, 7], [5, 6], [6, 7]] = true := rfl
  have hr1_3 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] 3 true = [[0, 1], [0, 7], [1, 2], [4, 5], [5, 6], [6, 7]] := rfl
  have hn1_3 : isNormCNF [[0, 1], [0, 7], [1, 2], [4, 5], [5, 6], [6, 7]] = true := rfl
  have hr0_4 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] 4 false = [[3], [5], [0, 1], [0, 7], [1, 2], [6, 7]] := rfl
  have hn0_4 : isNormCNF [[3], [5], [0, 1], [0, 7], [1, 2], [6, 7]] = true := rfl
  have hr1_4 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] 4 true = [[0, 1], [0, 7], [1, 2], [2, 3], [5, 6], [6, 7]] := rfl
  have hr0_5 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] 5 false = [[4], [6], [0, 1], [0, 7], [1, 2], [2, 3]] := rfl
  have hn0_5 : isNormCNF [[4], [6], [0, 1], [0, 7], [1, 2], [2, 3]] = true := rfl
  have hr1_5 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] 5 true = [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [6, 7]] := rfl
  have hn1_5 : isNormCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [6, 7]] = true := rfl
  have hr0_6 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] 6 false = [[5], [7], [0, 1], [1, 2], [2, 3], [3, 4]] := rfl
  have hn0_6 : isNormCNF [[5], [7], [0, 1], [1, 2], [2, 3], [3, 4]] = true := rfl
  have hr1_6 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] 6 true = [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5]] := rfl
  have hn1_6 : isNormCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5]] = true := rfl
  have hr0_7 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] 7 false = [[0], [6], [1, 2], [2, 3], [3, 4], [4, 5]] := rfl
  have hn0_7 : isNormCNF [[0], [6], [1, 2], [2, 3], [3, 4], [4, 5]] = true := rfl
  have hr1_7 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] 7 true = [[0, 1], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6]] := rfl
  have hn1_7 : isNormCNF [[0, 1], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 4, 5, 6, 7]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_1 hr0_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_2219 rfl (le_of_ble rfl) s_COVER_M8_1670) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_1658) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_1670) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_1670)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_2 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2176 rfl (le_of_ble rfl) s_COVER_M8_1568) (fg_km2_d2 hn hn0_0 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1568) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1670) (fg_km2_d2 hn hn1_0 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1568)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2219 rfl (le_of_ble rfl) s_COVER_M8_1670) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1558) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1670) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1670)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_4 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1583 rfl (le_of_ble rfl) s_COVER_M8_1662) (fg_km2_d2 hn hn0_0 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1662) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1670) (fg_km2_d2 hn hn1_0 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1662)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1574 rfl (le_of_ble rfl) s_COVER_M8_1667) (fg_km2_d2 hn hn0_0 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1667) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1670) (fg_km2_d2 hn hn1_0 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1667)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2219 rfl (le_of_ble rfl) s_COVER_M8_1670) (fg_km2_d2 hn hn0_0 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1563) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1670) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1670)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2219 rfl (le_of_ble rfl) s_COVER_M8_1670) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1550) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1670) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1670)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_2 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2176 rfl (le_of_ble rfl) s_COVER_M8_1568) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1568) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1658) (fg_km2_d2 hn hn1_1 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1568)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_3 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2786 rfl (le_of_ble rfl) s_COVER_M8_1558) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1558) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1658) (fg_km2_d2 hn hn1_1 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1558)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_4 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1583 rfl (le_of_ble rfl) s_COVER_M8_1662) (fg_km2_d2 hn hn0_1 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1662) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1658) (fg_km2_d2 hn hn1_1 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1662)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1574 rfl (le_of_ble rfl) s_COVER_M8_1667) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1667) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1658) (fg_km2_d2 hn hn1_1 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1667)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2180 rfl (le_of_ble rfl) s_COVER_M8_1563) (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1563) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1658) (fg_km2_d2 hn hn1_1 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1563)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2784 rfl (le_of_ble rfl) s_COVER_M8_1550) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1550) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1658) (fg_km2_d2 hn hn1_1 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1550)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2176 rfl (le_of_ble rfl) s_COVER_M8_1568) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1558) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1568) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1568)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_4 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1583 rfl (le_of_ble rfl) s_COVER_M8_1662) (fg_km2_d2 hn hn0_2 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1662) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1568) (fg_km2_d2 hn hn1_2 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1662)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2176 rfl (le_of_ble rfl) s_COVER_M8_1568) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1667) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1568) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1568)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2176 rfl (le_of_ble rfl) s_COVER_M8_1568) (fg_km2_d2 hn hn0_2 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1563) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1568) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1568)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2176 rfl (le_of_ble rfl) s_COVER_M8_1568) (fg_km2_d2 hn hn0_2 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1550) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1568) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1568)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_4 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1583 rfl (le_of_ble rfl) s_COVER_M8_1662) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1662) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1558) (fg_km2_d2 hn hn1_3 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1662)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1574 rfl (le_of_ble rfl) s_COVER_M8_1667) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1667) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1558) (fg_km2_d2 hn hn1_3 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1667)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2180 rfl (le_of_ble rfl) s_COVER_M8_1563) (fg_km2_d2 hn hn0_3 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1563) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1558) (fg_km2_d2 hn hn1_3 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1563)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2786 rfl (le_of_ble rfl) s_COVER_M8_1558) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1550) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1558) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1558)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1583 rfl (le_of_ble rfl) s_COVER_M8_1662) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1667) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1662) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1662)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1583 rfl (le_of_ble rfl) s_COVER_M8_1662) (fg_km2_d2 hn hn0_4 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1563) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1662) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1662)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1583 rfl (le_of_ble rfl) s_COVER_M8_1662) (fg_km2_d2 hn hn0_4 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1550) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1662) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1662)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1574 rfl (le_of_ble rfl) s_COVER_M8_1667) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1563) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1667) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1667)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1574 rfl (le_of_ble rfl) s_COVER_M8_1667) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1550) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1667) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1667)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2180 rfl (le_of_ble rfl) s_COVER_M8_1563) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1550) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1563) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1563)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_2820 : FcLB (evalCNF [[0, 1], [0, 7], [2, 3], [3, 4], [4, 5], [6, 7], [1, 2, 10], [5, 6, 10]]) 12 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2819

theorem s_COVER_M8_2821 : FcLB (evalCNF [[2, 3], [3, 4], [1, 2, 10], [4, 5, 9], [5, 6, 10]]) 10 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2464

theorem s_COVER_M8_2822 : FcLB (evalCNF [[2, 3], [3, 4], [6, 7], [1, 2, 10], [4, 5, 9], [5, 6, 10]]) 11 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2821

theorem s_COVER_M8_2823 : FcLB (evalCNF [[1, 9], [5, 10], [4, 5, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_2824 : FcLB (evalCNF [[1, 9], [5, 10], [1, 2, 10], [4, 5, 9]]) 7 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_2432 s_COVER_M8_2823

theorem s_COVER_M8_2825 : FcLB (evalCNF [[3, 4], [5, 10]]) 3 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2458

theorem s_COVER_M8_2826 : FcLB (evalCNF [[9], [3, 4], [5, 10]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2825

theorem s_COVER_M8_2827 : FcLB (evalCNF [[4], [1, 9]]) 2 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1976

theorem s_COVER_M8_2828 : FcLB (evalCNF [[1, 9], [3, 4]]) 3 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2827

theorem s_COVER_M8_2829 : FcLB (evalCNF [[5], [1, 9], [3, 4]]) 4 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2828

theorem s_COVER_M8_2830 : FcLB (evalCNF [[5], [9], [3, 4]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1756

theorem s_COVER_M8_2831 : FcLB (evalCNF [[1, 9], [3, 4], [5, 10], [4, 5, 9]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 10) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_2418 s_COVER_M8_2417 s_COVER_M8_2826 s_COVER_M8_2829 s_COVER_M8_2830

theorem s_COVER_M8_2832 : FcLB (evalCNF [[3], [1, 9], [1, 10], [5, 10], [4, 5, 9]]) 6 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2412

theorem s_COVER_M8_2833 : FcLB (evalCNF [[1, 9], [2, 3], [3, 4], [4, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_2834 : FcLB (evalCNF [[10], [1, 9], [2, 3], [3, 4], [4, 9]]) 6 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2833

theorem s_COVER_M8_2835 : FcLB (evalCNF [[2, 3], [3, 4], [4, 5], [5, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_2836 : FcLB (evalCNF [[1], [2, 3], [3, 4], [4, 5], [5, 10]]) 6 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2835

theorem s_COVER_M8_2837 : FcLB (evalCNF [[1, 9], [5, 10], [1, 2, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_2838 : FcLB (evalCNF [[1, 9], [2, 3]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_490

theorem s_COVER_M8_2839 : FcLB (evalCNF [[10], [1, 9], [2, 3]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2838

theorem s_COVER_M8_2840 : FcLB (evalCNF [[1], [5, 10]]) 2 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2457

theorem s_COVER_M8_2841 : FcLB (evalCNF [[1, 9], [5, 10]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2840

theorem s_COVER_M8_2842 : FcLB (evalCNF [[2], [1, 9], [5, 10]]) 4 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2841

theorem s_COVER_M8_2843 : FcLB (evalCNF [[2], [10], [1, 9]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1977

theorem s_COVER_M8_2844 : FcLB (evalCNF [[1, 9], [2, 3], [5, 10], [1, 2, 10]]) 7 :=
  cnf_f1_pair_cc (v1 := 5) (v2 := 3) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_2564 s_COVER_M8_2837 s_COVER_M8_2839 s_COVER_M8_2842 s_COVER_M8_2843

theorem s_COVER_M8_2845 : FcLB (evalCNF [[3], [1, 9], [5, 9], [5, 10], [1, 2, 10]]) 6 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5

theorem s_COVER_M8_2846 : FcLB (evalCNF [[1, 9], [2, 3], [3, 4], [5, 10], [1, 2, 10], [4, 5, 9]]) 9 :=
  have hn : isNormCNF [[1, 9], [2, 3], [3, 4], [5, 10], [1, 2, 10], [4, 5, 9]] = true := rfl
  have hr0_1 : restrictCNF [[1, 9], [2, 3], [3, 4], [5, 10], [1, 2, 10], [4, 5, 9]] 1 false = [[9], [2, 3], [2, 10], [3, 4], [5, 10]] := rfl
  have hn0_1 : isNormCNF [[9], [2, 3], [2, 10], [3, 4], [5, 10]] = true := rfl
  have hr1_1 : restrictCNF [[1, 9], [2, 3], [3, 4], [5, 10], [1, 2, 10], [4, 5, 9]] 1 true = [[2, 3], [3, 4], [5, 10], [4, 5, 9]] := rfl
  have hn1_1 : isNormCNF [[2, 3], [3, 4], [5, 10], [4, 5, 9]] = true := rfl
  have hr0_2 : restrictCNF [[1, 9], [2, 3], [3, 4], [5, 10], [1, 2, 10], [4, 5, 9]] 2 false = [[3], [1, 9], [1, 10], [5, 10], [4, 5, 9]] := rfl
  have hn0_2 : isNormCNF [[3], [1, 9], [1, 10], [5, 10], [4, 5, 9]] = true := rfl
  have hr1_2 : restrictCNF [[1, 9], [2, 3], [3, 4], [5, 10], [1, 2, 10], [4, 5, 9]] 2 true = [[1, 9], [3, 4], [5, 10], [4, 5, 9]] := rfl
  have hn1_2 : isNormCNF [[1, 9], [3, 4], [5, 10], [4, 5, 9]] = true := rfl
  have hr0_3 : restrictCNF [[1, 9], [2, 3], [3, 4], [5, 10], [1, 2, 10], [4, 5, 9]] 3 false = [[2], [4], [1, 9], [5, 10]] := rfl
  have hn0_3 : isNormCNF [[2], [4], [1, 9], [5, 10]] = true := rfl
  have hr1_3 : restrictCNF [[1, 9], [2, 3], [3, 4], [5, 10], [1, 2, 10], [4, 5, 9]] 3 true = [[1, 9], [5, 10], [1, 2, 10], [4, 5, 9]] := rfl
  have hn1_3 : isNormCNF [[1, 9], [5, 10], [1, 2, 10], [4, 5, 9]] = true := rfl
  have hr0_4 : restrictCNF [[1, 9], [2, 3], [3, 4], [5, 10], [1, 2, 10], [4, 5, 9]] 4 false = [[3], [1, 9], [5, 9], [5, 10], [1, 2, 10]] := rfl
  have hn0_4 : isNormCNF [[3], [1, 9], [5, 9], [5, 10], [1, 2, 10]] = true := rfl
  have hr1_4 : restrictCNF [[1, 9], [2, 3], [3, 4], [5, 10], [1, 2, 10], [4, 5, 9]] 4 true = [[1, 9], [2, 3], [5, 10], [1, 2, 10]] := rfl
  have hn1_4 : isNormCNF [[1, 9], [2, 3], [5, 10], [1, 2, 10]] = true := rfl
  have hr0_5 : restrictCNF [[1, 9], [2, 3], [3, 4], [5, 10], [1, 2, 10], [4, 5, 9]] 5 false = [[10], [1, 9], [2, 3], [3, 4], [4, 9]] := rfl
  have hn0_5 : isNormCNF [[10], [1, 9], [2, 3], [3, 4], [4, 9]] = true := rfl
  have hr1_5 : restrictCNF [[1, 9], [2, 3], [3, 4], [5, 10], [1, 2, 10], [4, 5, 9]] 5 true = [[1, 9], [2, 3], [3, 4], [1, 2, 10]] := rfl
  have hn1_5 : isNormCNF [[1, 9], [2, 3], [3, 4], [1, 2, 10]] = true := rfl
  have hr0_9 : restrictCNF [[1, 9], [2, 3], [3, 4], [5, 10], [1, 2, 10], [4, 5, 9]] 9 false = [[1], [2, 3], [3, 4], [4, 5], [5, 10]] := rfl
  have hr1_9 : restrictCNF [[1, 9], [2, 3], [3, 4], [5, 10], [1, 2, 10], [4, 5, 9]] 9 true = [[2, 3], [3, 4], [5, 10], [1, 2, 10]] := rfl
  have hr0_10 : restrictCNF [[1, 9], [2, 3], [3, 4], [5, 10], [1, 2, 10], [4, 5, 9]] 10 false = [[5], [1, 2], [1, 9], [2, 3], [3, 4]] := rfl
  have hn0_10 : isNormCNF [[5], [1, 2], [1, 9], [2, 3], [3, 4]] = true := rfl
  have hr1_10 : restrictCNF [[1, 9], [2, 3], [3, 4], [5, 10], [1, 2, 10], [4, 5, 9]] 10 true = [[1, 9], [2, 3], [3, 4], [4, 5, 9]] := rfl
  have hn1_10 : isNormCNF [[1, 9], [2, 3], [3, 4], [4, 5, 9]] = true := rfl
  cnf_first_gate (vs := [1, 2, 3, 4, 5, 9, 10]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2429) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2429) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2415) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2415)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2429) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2824) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2415) (fg_km2_d2 hn hn1_1 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2824)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2429) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2429) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2415) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2415)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2429) (fg_km1_d2 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2429) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2415) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2415)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2836) (fg_km2_d2 hn hn0_1 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2427) (fg_km2_d2 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2836) (fg_km2_d2 hn hn1_1 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2427)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2431) (fg_km2_d2 hn hn0_1 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2411) (fg_km2_d2 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2431) (fg_km2_d2 hn hn1_1 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2411)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2832) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2824) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2831) (fg_km2_d2 hn hn1_2 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2824)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2832) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2832) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2831) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2831)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2834) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2416) (fg_km2_d2 hn hn1_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2834) (fg_km2_d2 hn hn1_2 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2416)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2836) (fg_km2_d2 hn hn0_2 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2427) (fg_km2_d2 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2836) (fg_km2_d2 hn hn1_2 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2427)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2431) (fg_km2_d2 hn hn0_2 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2411) (fg_km2_d2 hn hn1_2 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2431) (fg_km2_d2 hn hn1_2 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2411)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2845) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2844) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2824) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2824)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2834) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2416) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2824) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2824)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2836) (fg_km2_d2 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2427) (fg_km2_d2 hn hn1_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2836) (fg_km2_d2 hn hn1_3 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2427)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2431) (fg_km2_d2 hn hn0_3 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2411) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2824) (fg_km1_d2 hn hn1_10 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2824)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2834) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2416) (fg_km2_d2 hn hn1_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2834) (fg_km2_d2 hn hn1_4 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2416)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2836) (fg_km2_d2 hn hn0_4 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2427) (fg_km2_d2 hn hn1_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2836) (fg_km2_d2 hn hn1_4 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2427)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2431) (fg_km2_d2 hn hn0_4 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2411) (fg_km2_d2 hn hn1_4 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2431) (fg_km2_d2 hn hn1_4 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2411)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2836) (fg_km2_d2 hn hn0_5 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2427) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2836) (fg_km2_d2 hn hn1_5 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2427)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2431) (fg_km2_d2 hn hn0_5 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2411) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2431) (fg_km2_d2 hn hn1_5 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2411)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2836) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2836) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2427) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2427)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_2847 : FcLB (evalCNF [[1, 9], [2, 3], [3, 4], [1, 2, 10], [4, 5, 9], [5, 6, 10]]) 11 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_2846 s_COVER_M8_2806

theorem s_COVER_M8_2848 : FcLB (evalCNF [[2, 3], [3, 4], [0, 1, 9], [1, 2, 10], [4, 5, 9], [5, 6, 10]]) 12 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2847

theorem s_COVER_M8_2849 : FcLB (evalCNF [[10], [0, 7], [0, 9], [4, 9], [6, 7]]) 6 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2654

theorem s_COVER_M8_2850 : FcLB (evalCNF [[3], [10], [0, 7], [0, 9], [4, 9], [6, 7]]) 7 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2849

theorem s_COVER_M8_2851 : FcLB (evalCNF [[2], [0, 7], [0, 9], [6, 7], [6, 10]]) 6 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2589

theorem s_COVER_M8_2852 : FcLB (evalCNF [[2], [4], [0, 7], [0, 9], [6, 7], [6, 10]]) 7 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2851

theorem s_COVER_M8_2853 : FcLB (evalCNF [[2, 3], [2, 10], [3, 4], [4, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_2854 : FcLB (evalCNF [[0], [2, 3], [2, 10], [3, 4], [4, 9]]) 6 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2853

theorem s_COVER_M8_2855 : FcLB (evalCNF [[0], [6], [2, 3], [2, 10], [3, 4], [4, 9]]) 7 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2854

theorem s_COVER_M8_2856 : FcLB (evalCNF [[10], [0, 9], [2, 3], [3, 4], [4, 9]]) 6 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2659

theorem s_COVER_M8_2857 : FcLB (evalCNF [[7], [10], [0, 9], [2, 3], [3, 4], [4, 9]]) 7 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2856

theorem s_COVER_M8_2858 : FcLB (evalCNF [[2, 3], [2, 10], [3, 4], [6, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_2859 : FcLB (evalCNF [[7], [2, 3], [2, 10], [3, 4], [6, 10]]) 6 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2858

theorem s_COVER_M8_2860 : FcLB (evalCNF [[7], [9], [2, 3], [2, 10], [3, 4], [6, 10]]) 7 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2859

theorem s_COVER_M8_2861 : FcLB (evalCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]]) 11 :=
  have hn : isNormCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]] = true := rfl
  have hr0_0 : restrictCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]] 0 false = [[7], [9], [2, 3], [2, 10], [3, 4], [6, 10]] := rfl
  have hn0_0 : isNormCNF [[7], [9], [2, 3], [2, 10], [3, 4], [6, 10]] = true := rfl
  have hr1_0 : restrictCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]] 0 true = [[2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]] := rfl
  have hn1_0 : isNormCNF [[2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]] = true := rfl
  have hr0_2 : restrictCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]] 2 false = [[3], [10], [0, 7], [0, 9], [4, 9], [6, 7]] := rfl
  have hn0_2 : isNormCNF [[3], [10], [0, 7], [0, 9], [4, 9], [6, 7]] = true := rfl
  have hr1_2 : restrictCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]] 2 true = [[0, 7], [0, 9], [3, 4], [4, 9], [6, 7], [6, 10]] := rfl
  have hr0_3 : restrictCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]] 3 false = [[2], [4], [0, 7], [0, 9], [6, 7], [6, 10]] := rfl
  have hn0_3 : isNormCNF [[2], [4], [0, 7], [0, 9], [6, 7], [6, 10]] = true := rfl
  have hr1_3 : restrictCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]] 3 true = [[0, 7], [0, 9], [2, 10], [4, 9], [6, 7], [6, 10]] := rfl
  have hn1_3 : isNormCNF [[0, 7], [0, 9], [2, 10], [4, 9], [6, 7], [6, 10]] = true := rfl
  have hr0_4 : restrictCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]] 4 false = [[3], [9], [0, 7], [2, 10], [6, 7], [6, 10]] := rfl
  have hn0_4 : isNormCNF [[3], [9], [0, 7], [2, 10], [6, 7], [6, 10]] = true := rfl
  have hr1_4 : restrictCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]] 4 true = [[0, 7], [0, 9], [2, 3], [2, 10], [6, 7], [6, 10]] := rfl
  have hn1_4 : isNormCNF [[0, 7], [0, 9], [2, 3], [2, 10], [6, 7], [6, 10]] = true := rfl
  have hr0_6 : restrictCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]] 6 false = [[7], [10], [0, 9], [2, 3], [3, 4], [4, 9]] := rfl
  have hn0_6 : isNormCNF [[7], [10], [0, 9], [2, 3], [3, 4], [4, 9]] = true := rfl
  have hr1_6 : restrictCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]] 6 true = [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9]] := rfl
  have hn1_6 : isNormCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9]] = true := rfl
  have hr0_7 : restrictCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]] 7 false = [[0], [6], [2, 3], [2, 10], [3, 4], [4, 9]] := rfl
  have hn0_7 : isNormCNF [[0], [6], [2, 3], [2, 10], [3, 4], [4, 9]] = true := rfl
  have hr1_7 : restrictCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]] 7 true = [[0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 10]] := rfl
  have hn1_7 : isNormCNF [[0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 10]] = true := rfl
  have hr0_9 : restrictCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]] 9 false = [[0], [4], [2, 3], [2, 10], [6, 7], [6, 10]] := rfl
  have hn0_9 : isNormCNF [[0], [4], [2, 3], [2, 10], [6, 7], [6, 10]] = true := rfl
  have hr1_9 : restrictCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]] 9 true = [[0, 7], [2, 3], [2, 10], [3, 4], [6, 7], [6, 10]] := rfl
  have hn1_9 : isNormCNF [[0, 7], [2, 3], [2, 10], [3, 4], [6, 7], [6, 10]] = true := rfl
  have hr0_10 : restrictCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]] 10 false = [[2], [6], [0, 7], [0, 9], [3, 4], [4, 9]] := rfl
  have hn0_10 : isNormCNF [[2], [6], [0, 7], [0, 9], [3, 4], [4, 9]] = true := rfl
  have hr1_10 : restrictCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]] 10 true = [[0, 7], [0, 9], [2, 3], [3, 4], [4, 9], [6, 7]] := rfl
  have hn1_10 : isNormCNF [[0, 7], [0, 9], [2, 3], [3, 4], [4, 9], [6, 7]] = true := rfl
  cnf_first_gate (vs := [0, 2, 3, 4, 6, 7, 9, 10]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_2 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2850 rfl (le_of_ble rfl) s_COVER_M8_2591) (fg_km2_d2 hn hn0_0 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2591) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2600) (fg_km2_d2 hn hn1_0 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2591)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2860 rfl (le_of_ble rfl) s_COVER_M8_2600) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2656) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2600) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2600)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_4 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2669 rfl (le_of_ble rfl) s_COVER_M8_2582) (fg_km2_d2 hn hn0_0 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2582) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2600) (fg_km2_d2 hn hn1_0 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2582)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2860 rfl (le_of_ble rfl) s_COVER_M8_2600) (fg_km2_d2 hn hn0_0 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2587) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2600) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2600)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2860 rfl (le_of_ble rfl) s_COVER_M8_2600) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2661) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2600) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2600)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2860 rfl (le_of_ble rfl) s_COVER_M8_2600) (fg_km2_d2 hn hn0_0 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2596) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2600) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2600)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2673 rfl (le_of_ble rfl) s_COVER_M8_2614) (fg_km2_d2 hn hn0_0 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2614) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2600) (fg_km2_d2 hn hn1_0 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2614)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2850 rfl (le_of_ble rfl) s_COVER_M8_2591) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2656) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2591) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2591)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2850 rfl (le_of_ble rfl) s_COVER_M8_2591) (fg_km2_d2 hn hn0_2 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2582) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2591) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2591)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2850 rfl (le_of_ble rfl) s_COVER_M8_2591) (fg_km2_d2 hn hn0_2 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2587) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2591) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2591)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2850 rfl (le_of_ble rfl) s_COVER_M8_2591) (fg_km2_d2 hn hn0_2 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2661) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2591) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2591)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2850 rfl (le_of_ble rfl) s_COVER_M8_2591) (fg_km2_d2 hn hn0_2 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2596) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2591) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2591)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_2 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2850 rfl (le_of_ble rfl) s_COVER_M8_2591) (fg_km2_d2 hn hn0_2 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2614) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2591) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2591)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_4 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2669 rfl (le_of_ble rfl) s_COVER_M8_2582) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2582) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2656) (fg_km2_d2 hn hn1_3 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2582)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2857 rfl (le_of_ble rfl) s_COVER_M8_2587) (fg_km2_d2 hn hn0_3 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2587) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2656) (fg_km2_d2 hn hn1_3 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2587)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2852 rfl (le_of_ble rfl) s_COVER_M8_2656) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2661) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2656) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2656)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2852 rfl (le_of_ble rfl) s_COVER_M8_2656) (fg_km2_d2 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2596) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2656) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2656)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2673 rfl (le_of_ble rfl) s_COVER_M8_2614) (fg_km2_d2 hn hn0_3 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2614) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2656) (fg_km2_d2 hn hn1_3 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2614)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2669 rfl (le_of_ble rfl) s_COVER_M8_2582) (fg_km2_d2 hn hn0_4 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2587) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2582) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2582)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2669 rfl (le_of_ble rfl) s_COVER_M8_2582) (fg_km2_d2 hn hn0_4 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2661) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2582) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2582)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2669 rfl (le_of_ble rfl) s_COVER_M8_2582) (fg_km2_d2 hn hn0_4 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2596) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2582) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2582)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_4 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2669 rfl (le_of_ble rfl) s_COVER_M8_2582) (fg_km2_d2 hn hn0_4 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2614) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2582) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2582)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2857 rfl (le_of_ble rfl) s_COVER_M8_2587) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2661) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2587) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2587)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2857 rfl (le_of_ble rfl) s_COVER_M8_2587) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2596) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2587) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2587)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2673 rfl (le_of_ble rfl) s_COVER_M8_2614) (fg_km2_d2 hn hn0_6 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2614) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2587) (fg_km2_d2 hn hn1_6 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2614)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2855 rfl (le_of_ble rfl) s_COVER_M8_2661) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2596) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2661) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2661)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_7 hr0_7 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2673 rfl (le_of_ble rfl) s_COVER_M8_2614) (fg_km2_d2 hn hn0_7 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2614) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2661) (fg_km2_d2 hn hn1_7 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2614)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2673 rfl (le_of_ble rfl) s_COVER_M8_2614) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2614) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2596) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2614)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_2862 : FcLB (evalCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [6, 7], [4, 5, 9], [5, 6, 10]]) 12 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2861

theorem s_COVER_M8_2863 : FcLB (evalCNF [[7], [2, 3], [3, 4], [5, 10], [0, 1, 9], [1, 2, 10], [4, 5, 9]]) 12 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2465

theorem s_COVER_M8_2864 : FcLB (evalCNF [[0, 7], [5, 9], [6, 7], [0, 1, 9], [5, 6, 10]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1300

theorem s_COVER_M8_2865 : FcLB (evalCNF [[0, 7], [5, 9], [6, 7], [0, 1, 9], [1, 2, 10], [5, 6, 10]]) 11 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_334 s_COVER_M8_2864

theorem s_COVER_M8_2866 : FcLB (evalCNF [[3], [0, 7], [5, 9], [6, 7], [0, 1, 9], [1, 2, 10], [5, 6, 10]]) 12 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2865

theorem s_COVER_M8_2867 : FcLB (evalCNF [[7], [1, 9], [2, 3], [3, 4], [1, 2, 10], [4, 5, 9], [5, 6, 10]]) 12 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2847

theorem s_COVER_M8_2868 : FcLB (evalCNF [[9], [2, 3], [2, 10], [3, 4]]) 5 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2701

theorem s_COVER_M8_2869 : FcLB (evalCNF [[0, 9], [2, 3], [2, 10], [3, 4], [4, 9]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_2868 s_COVER_M8_2619

theorem s_COVER_M8_2870 : FcLB (evalCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9]]) 8 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2869

theorem s_COVER_M8_2871 : FcLB (evalCNF [[2, 3], [2, 10], [6, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_2872 : FcLB (evalCNF [[7], [2, 3], [2, 10], [6, 10]]) 5 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2871

theorem s_COVER_M8_2873 : FcLB (evalCNF [[0, 7], [2, 3], [2, 10], [6, 7], [6, 10]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_2872 s_COVER_M8_354

theorem s_COVER_M8_2874 : FcLB (evalCNF [[0, 7], [0, 9], [2, 3], [2, 10], [6, 7], [6, 10]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2873

theorem s_COVER_M8_2875 : FcLB (evalCNF [[10], [2, 3], [3, 4], [4, 9]]) 5 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1407

theorem s_COVER_M8_2876 : FcLB (evalCNF [[2, 3], [2, 10], [3, 4], [4, 9], [6, 10]]) 7 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_2875 s_COVER_M8_2853

theorem s_COVER_M8_2877 : FcLB (evalCNF [[2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]]) 8 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2876

theorem s_COVER_M8_2878 : FcLB (evalCNF [[0], [2, 3], [3, 4], [4, 9]]) 5 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1432

theorem s_COVER_M8_2879 : FcLB (evalCNF [[0, 7], [0, 9], [2, 3], [3, 4], [4, 9]]) 7 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_2878 s_COVER_M8_2626

theorem s_COVER_M8_2880 : FcLB (evalCNF [[0, 7], [0, 9], [2, 3], [3, 4], [4, 9], [6, 7]]) 8 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2879

theorem s_COVER_M8_2881 : FcLB (evalCNF [[0, 9], [3, 4], [4, 9]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_2882 : FcLB (evalCNF [[7], [0, 9], [3, 4], [4, 9]]) 5 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2881

theorem s_COVER_M8_2883 : FcLB (evalCNF [[0, 7], [0, 9], [3, 4], [4, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_2884 : FcLB (evalCNF [[0, 7], [0, 9], [3, 4], [4, 9], [6, 7]]) 7 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_2882 s_COVER_M8_2883

theorem s_COVER_M8_2885 : FcLB (evalCNF [[0, 7], [0, 9], [3, 4], [4, 9], [6, 7], [6, 10]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2884

theorem s_COVER_M8_2886 : FcLB (evalCNF [[6], [2, 3], [2, 10], [3, 4]]) 5 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2452

theorem s_COVER_M8_2887 : FcLB (evalCNF [[2, 3], [2, 10], [3, 4], [6, 7], [6, 10]]) 7 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_2886 s_COVER_M8_2858

theorem s_COVER_M8_2888 : FcLB (evalCNF [[0, 7], [2, 3], [2, 10], [3, 4], [6, 7], [6, 10]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2887

theorem s_COVER_M8_2889 : FcLB (evalCNF [[6], [0, 7], [0, 9], [3, 4], [4, 9]]) 6 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2883

theorem s_COVER_M8_2890 : FcLB (evalCNF [[2], [6], [0, 7], [0, 9], [3, 4], [4, 9]]) 7 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2889

theorem s_COVER_M8_2891 : FcLB (evalCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]]) 11 :=
  have hn : isNormCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]] = true := rfl
  have hr0_0 : restrictCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]] 0 false = [[7], [9], [2, 3], [2, 10], [3, 4], [6, 10]] := rfl
  have hn0_0 : isNormCNF [[7], [9], [2, 3], [2, 10], [3, 4], [6, 10]] = true := rfl
  have hr1_0 : restrictCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]] 0 true = [[2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]] := rfl
  have hn1_0 : isNormCNF [[2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]] = true := rfl
  have hr0_2 : restrictCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]] 2 false = [[3], [10], [0, 7], [0, 9], [4, 9], [6, 7]] := rfl
  have hn0_2 : isNormCNF [[3], [10], [0, 7], [0, 9], [4, 9], [6, 7]] = true := rfl
  have hr1_2 : restrictCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]] 2 true = [[0, 7], [0, 9], [3, 4], [4, 9], [6, 7], [6, 10]] := rfl
  have hn1_2 : isNormCNF [[0, 7], [0, 9], [3, 4], [4, 9], [6, 7], [6, 10]] = true := rfl
  have hr0_3 : restrictCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]] 3 false = [[2], [4], [0, 7], [0, 9], [6, 7], [6, 10]] := rfl
  have hn0_3 : isNormCNF [[2], [4], [0, 7], [0, 9], [6, 7], [6, 10]] = true := rfl
  have hr1_3 : restrictCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]] 3 true = [[0, 7], [0, 9], [2, 10], [4, 9], [6, 7], [6, 10]] := rfl
  have hn1_3 : isNormCNF [[0, 7], [0, 9], [2, 10], [4, 9], [6, 7], [6, 10]] = true := rfl
  have hr0_4 : restrictCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]] 4 false = [[3], [9], [0, 7], [2, 10], [6, 7], [6, 10]] := rfl
  have hn0_4 : isNormCNF [[3], [9], [0, 7], [2, 10], [6, 7], [6, 10]] = true := rfl
  have hr1_4 : restrictCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]] 4 true = [[0, 7], [0, 9], [2, 3], [2, 10], [6, 7], [6, 10]] := rfl
  have hn1_4 : isNormCNF [[0, 7], [0, 9], [2, 3], [2, 10], [6, 7], [6, 10]] = true := rfl
  have hr0_6 : restrictCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]] 6 false = [[7], [10], [0, 9], [2, 3], [3, 4], [4, 9]] := rfl
  have hn0_6 : isNormCNF [[7], [10], [0, 9], [2, 3], [3, 4], [4, 9]] = true := rfl
  have hr1_6 : restrictCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]] 6 true = [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9]] := rfl
  have hr0_7 : restrictCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]] 7 false = [[0], [6], [2, 3], [2, 10], [3, 4], [4, 9]] := rfl
  have hn0_7 : isNormCNF [[0], [6], [2, 3], [2, 10], [3, 4], [4, 9]] = true := rfl
  have hr1_7 : restrictCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]] 7 true = [[0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 10]] := rfl
  have hn1_7 : isNormCNF [[0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 10]] = true := rfl
  have hr0_9 : restrictCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]] 9 false = [[0], [4], [2, 3], [2, 10], [6, 7], [6, 10]] := rfl
  have hn0_9 : isNormCNF [[0], [4], [2, 3], [2, 10], [6, 7], [6, 10]] = true := rfl
  have hr1_9 : restrictCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]] 9 true = [[0, 7], [2, 3], [2, 10], [3, 4], [6, 7], [6, 10]] := rfl
  have hn1_9 : isNormCNF [[0, 7], [2, 3], [2, 10], [3, 4], [6, 7], [6, 10]] = true := rfl
  have hr0_10 : restrictCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]] 10 false = [[2], [6], [0, 7], [0, 9], [3, 4], [4, 9]] := rfl
  have hn0_10 : isNormCNF [[2], [6], [0, 7], [0, 9], [3, 4], [4, 9]] = true := rfl
  have hr1_10 : restrictCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]] 10 true = [[0, 7], [0, 9], [2, 3], [3, 4], [4, 9], [6, 7]] := rfl
  have hn1_10 : isNormCNF [[0, 7], [0, 9], [2, 3], [3, 4], [4, 9], [6, 7]] = true := rfl
  cnf_first_gate (vs := [0, 2, 3, 4, 6, 7, 9, 10]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_2 hr0_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2860 rfl (le_of_ble rfl) s_COVER_M8_2877) (fg_km2_d2 hn hn0_0 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2885) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2877) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2877)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2860 rfl (le_of_ble rfl) s_COVER_M8_2877) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2656) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2877) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2877)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2860 rfl (le_of_ble rfl) s_COVER_M8_2877) (fg_km2_d2 hn hn0_0 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2874) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2877) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2877)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2857 rfl (le_of_ble rfl) s_COVER_M8_2870) (fg_km2_d2 hn hn0_0 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2870) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2877) (fg_km2_d2 hn hn1_0 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2870)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2860 rfl (le_of_ble rfl) s_COVER_M8_2877) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2661) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2877) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2877)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2860 rfl (le_of_ble rfl) s_COVER_M8_2877) (fg_km2_d2 hn hn0_0 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2888) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2877) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2877)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_0 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2860 rfl (le_of_ble rfl) s_COVER_M8_2877) (fg_km2_d2 hn hn0_0 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2880) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2877) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2877)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2850 rfl (le_of_ble rfl) s_COVER_M8_2885) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2656) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2885) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2885)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_4 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2669 rfl (le_of_ble rfl) s_COVER_M8_2874) (fg_km2_d2 hn hn0_2 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2874) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2885) (fg_km2_d2 hn hn1_2 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2874)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2857 rfl (le_of_ble rfl) s_COVER_M8_2870) (fg_km2_d2 hn hn0_2 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2870) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2885) (fg_km2_d2 hn hn1_2 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2870)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2850 rfl (le_of_ble rfl) s_COVER_M8_2885) (fg_km2_d2 hn hn0_2 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2661) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2885) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2885)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2850 rfl (le_of_ble rfl) s_COVER_M8_2885) (fg_km2_d2 hn hn0_2 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2888) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2885) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2885)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2890 rfl (le_of_ble rfl) s_COVER_M8_2880) (fg_km2_d2 hn hn0_2 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2880) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2885) (fg_km2_d2 hn hn1_2 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2880)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_4 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2669 rfl (le_of_ble rfl) s_COVER_M8_2874) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2874) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2656) (fg_km2_d2 hn hn1_3 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2874)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2857 rfl (le_of_ble rfl) s_COVER_M8_2870) (fg_km2_d2 hn hn0_3 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2870) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2656) (fg_km2_d2 hn hn1_3 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2870)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2621 rfl (le_of_ble rfl) s_COVER_M8_2661) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2661) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2656) (fg_km2_d2 hn hn1_3 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2661)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2618 rfl (le_of_ble rfl) s_COVER_M8_2656) (fg_km2_d2 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2888) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2656) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2656)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2890 rfl (le_of_ble rfl) s_COVER_M8_2880) (fg_km2_d2 hn hn0_3 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2880) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2656) (fg_km2_d2 hn hn1_3 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2880)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2857 rfl (le_of_ble rfl) s_COVER_M8_2870) (fg_km2_d2 hn hn0_4 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2870) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2874) (fg_km2_d2 hn hn1_4 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2870)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2669 rfl (le_of_ble rfl) s_COVER_M8_2874) (fg_km2_d2 hn hn0_4 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2661) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2874) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2874)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2669 rfl (le_of_ble rfl) s_COVER_M8_2874) (fg_km2_d2 hn hn0_4 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2888) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2874) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2874)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2890 rfl (le_of_ble rfl) s_COVER_M8_2880) (fg_km2_d2 hn hn0_4 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2880) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2874) (fg_km2_d2 hn hn1_4 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2880)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2857 rfl (le_of_ble rfl) s_COVER_M8_2870) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2661) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2870) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2870)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2857 rfl (le_of_ble rfl) s_COVER_M8_2870) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2888) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2870) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2870)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2857 rfl (le_of_ble rfl) s_COVER_M8_2870) (fg_km2_d2 hn hn0_6 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2880) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2870) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2870)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2621 rfl (le_of_ble rfl) s_COVER_M8_2661) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2888) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2661) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2661)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_7 hr0_7 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2890 rfl (le_of_ble rfl) s_COVER_M8_2880) (fg_km2_d2 hn hn0_7 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2880) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2661) (fg_km2_d2 hn hn1_7 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2880)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2890 rfl (le_of_ble rfl) s_COVER_M8_2880) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2880) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2888) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2880)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_2892 : FcLB (evalCNF [[0, 7], [2, 3], [3, 4], [4, 9], [6, 7], [6, 10], [0, 1, 9], [1, 2, 10]]) 12 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2891

theorem s_COVER_M8_2893 : FcLB (evalCNF [[3], [0, 7], [1, 10], [6, 7], [0, 1, 9], [4, 5, 9], [5, 6, 10]]) 12 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2693

set_option maxHeartbeats 4000000 in
theorem s_COVER_M8_2894 : FcLB (evalCNF [[0, 7], [2, 3], [3, 4], [6, 7], [0, 1, 9], [1, 2, 10], [4, 5, 9], [5, 6, 10]]) 14 :=
  have hn : isNormCNF [[0, 7], [2, 3], [3, 4], [6, 7], [0, 1, 9], [1, 2, 10], [4, 5, 9], [5, 6, 10]] = true := rfl
  have hr0_0 : restrictCNF [[0, 7], [2, 3], [3, 4], [6, 7], [0, 1, 9], [1, 2, 10], [4, 5, 9], [5, 6, 10]] 0 false = [[7], [1, 9], [2, 3], [3, 4], [1, 2, 10], [4, 5, 9], [5, 6, 10]] := rfl
  have hn0_0 : isNormCNF [[7], [1, 9], [2, 3], [3, 4], [1, 2, 10], [4, 5, 9], [5, 6, 10]] = true := rfl
  have hr1_0 : restrictCNF [[0, 7], [2, 3], [3, 4], [6, 7], [0, 1, 9], [1, 2, 10], [4, 5, 9], [5, 6, 10]] 0 true = [[2, 3], [3, 4], [6, 7], [1, 2, 10], [4, 5, 9], [5, 6, 10]] := rfl
  have hn1_0 : isNormCNF [[2, 3], [3, 4], [6, 7], [1, 2, 10], [4, 5, 9], [5, 6, 10]] = true := rfl
  have hr0_1 : restrictCNF [[0, 7], [2, 3], [3, 4], [6, 7], [0, 1, 9], [1, 2, 10], [4, 5, 9], [5, 6, 10]] 1 false = [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [6, 7], [4, 5, 9], [5, 6, 10]] := rfl
  have hn0_1 : isNormCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [6, 7], [4, 5, 9], [5, 6, 10]] = true := rfl
  have hr1_1 : restrictCNF [[0, 7], [2, 3], [3, 4], [6, 7], [0, 1, 9], [1, 2, 10], [4, 5, 9], [5, 6, 10]] 1 true = [[0, 7], [2, 3], [3, 4], [6, 7], [4, 5, 9], [5, 6, 10]] := rfl
  have hn1_1 : isNormCNF [[0, 7], [2, 3], [3, 4], [6, 7], [4, 5, 9], [5, 6, 10]] = true := rfl
  have hr0_2 : restrictCNF [[0, 7], [2, 3], [3, 4], [6, 7], [0, 1, 9], [1, 2, 10], [4, 5, 9], [5, 6, 10]] 2 false = [[3], [0, 7], [1, 10], [6, 7], [0, 1, 9], [4, 5, 9], [5, 6, 10]] := rfl
  have hr1_2 : restrictCNF [[0, 7], [2, 3], [3, 4], [6, 7], [0, 1, 9], [1, 2, 10], [4, 5, 9], [5, 6, 10]] 2 true = [[0, 7], [3, 4], [6, 7], [0, 1, 9], [4, 5, 9], [5, 6, 10]] := rfl
  have hr0_3 : restrictCNF [[0, 7], [2, 3], [3, 4], [6, 7], [0, 1, 9], [1, 2, 10], [4, 5, 9], [5, 6, 10]] 3 false = [[2], [4], [0, 7], [6, 7], [0, 1, 9], [5, 6, 10]] := rfl
  have hn0_3 : isNormCNF [[2], [4], [0, 7], [6, 7], [0, 1, 9], [5, 6, 10]] = true := rfl
  have hr1_3 : restrictCNF [[0, 7], [2, 3], [3, 4], [6, 7], [0, 1, 9], [1, 2, 10], [4, 5, 9], [5, 6, 10]] 3 true = [[0, 7], [6, 7], [0, 1, 9], [1, 2, 10], [4, 5, 9], [5, 6, 10]] := rfl
  have hn1_3 : isNormCNF [[0, 7], [6, 7], [0, 1, 9], [1, 2, 10], [4, 5, 9], [5, 6, 10]] = true := rfl
  have hr0_4 : restrictCNF [[0, 7], [2, 3], [3, 4], [6, 7], [0, 1, 9], [1, 2, 10], [4, 5, 9], [5, 6, 10]] 4 false = [[3], [0, 7], [5, 9], [6, 7], [0, 1, 9], [1, 2, 10], [5, 6, 10]] := rfl
  have hn0_4 : isNormCNF [[3], [0, 7], [5, 9], [6, 7], [0, 1, 9], [1, 2, 10], [5, 6, 10]] = true := rfl
  have hr1_4 : restrictCNF [[0, 7], [2, 3], [3, 4], [6, 7], [0, 1, 9], [1, 2, 10], [4, 5, 9], [5, 6, 10]] 4 true = [[0, 7], [2, 3], [6, 7], [0, 1, 9], [1, 2, 10], [5, 6, 10]] := rfl
  have hn1_4 : isNormCNF [[0, 7], [2, 3], [6, 7], [0, 1, 9], [1, 2, 10], [5, 6, 10]] = true := rfl
  have hr0_5 : restrictCNF [[0, 7], [2, 3], [3, 4], [6, 7], [0, 1, 9], [1, 2, 10], [4, 5, 9], [5, 6, 10]] 5 false = [[0, 7], [2, 3], [3, 4], [4, 9], [6, 7], [6, 10], [0, 1, 9], [1, 2, 10]] := rfl
  have hn0_5 : isNormCNF [[0, 7], [2, 3], [3, 4], [4, 9], [6, 7], [6, 10], [0, 1, 9], [1, 2, 10]] = true := rfl
  have hr1_5 : restrictCNF [[0, 7], [2, 3], [3, 4], [6, 7], [0, 1, 9], [1, 2, 10], [4, 5, 9], [5, 6, 10]] 5 true = [[0, 7], [2, 3], [3, 4], [6, 7], [0, 1, 9], [1, 2, 10]] := rfl
  have hn1_5 : isNormCNF [[0, 7], [2, 3], [3, 4], [6, 7], [0, 1, 9], [1, 2, 10]] = true := rfl
  have hr0_6 : restrictCNF [[0, 7], [2, 3], [3, 4], [6, 7], [0, 1, 9], [1, 2, 10], [4, 5, 9], [5, 6, 10]] 6 false = [[7], [2, 3], [3, 4], [5, 10], [0, 1, 9], [1, 2, 10], [4, 5, 9]] := rfl
  have hn0_6 : isNormCNF [[7], [2, 3], [3, 4], [5, 10], [0, 1, 9], [1, 2, 10], [4, 5, 9]] = true := rfl
  have hr1_6 : restrictCNF [[0, 7], [2, 3], [3, 4], [6, 7], [0, 1, 9], [1, 2, 10], [4, 5, 9], [5, 6, 10]] 6 true = [[0, 7], [2, 3], [3, 4], [0, 1, 9], [1, 2, 10], [4, 5, 9]] := rfl
  have hn1_6 : isNormCNF [[0, 7], [2, 3], [3, 4], [0, 1, 9], [1, 2, 10], [4, 5, 9]] = true := rfl
  have hr0_7 : restrictCNF [[0, 7], [2, 3], [3, 4], [6, 7], [0, 1, 9], [1, 2, 10], [4, 5, 9], [5, 6, 10]] 7 false = [[0], [6], [2, 3], [3, 4], [1, 2, 10], [4, 5, 9]] := rfl
  have hn0_7 : isNormCNF [[0], [6], [2, 3], [3, 4], [1, 2, 10], [4, 5, 9]] = true := rfl
  have hr1_7 : restrictCNF [[0, 7], [2, 3], [3, 4], [6, 7], [0, 1, 9], [1, 2, 10], [4, 5, 9], [5, 6, 10]] 7 true = [[2, 3], [3, 4], [0, 1, 9], [1, 2, 10], [4, 5, 9], [5, 6, 10]] := rfl
  have hn1_7 : isNormCNF [[2, 3], [3, 4], [0, 1, 9], [1, 2, 10], [4, 5, 9], [5, 6, 10]] = true := rfl
  have hr0_9 : restrictCNF [[0, 7], [2, 3], [3, 4], [6, 7], [0, 1, 9], [1, 2, 10], [4, 5, 9], [5, 6, 10]] 9 false = [[0, 1], [0, 7], [2, 3], [3, 4], [4, 5], [6, 7], [1, 2, 10], [5, 6, 10]] := rfl
  have hn0_9 : isNormCNF [[0, 1], [0, 7], [2, 3], [3, 4], [4, 5], [6, 7], [1, 2, 10], [5, 6, 10]] = true := rfl
  have hr1_9 : restrictCNF [[0, 7], [2, 3], [3, 4], [6, 7], [0, 1, 9], [1, 2, 10], [4, 5, 9], [5, 6, 10]] 9 true = [[0, 7], [2, 3], [3, 4], [6, 7], [1, 2, 10], [5, 6, 10]] := rfl
  have hn1_9 : isNormCNF [[0, 7], [2, 3], [3, 4], [6, 7], [1, 2, 10], [5, 6, 10]] = true := rfl
  have hr0_10 : restrictCNF [[0, 7], [2, 3], [3, 4], [6, 7], [0, 1, 9], [1, 2, 10], [4, 5, 9], [5, 6, 10]] 10 false = [[0, 7], [1, 2], [2, 3], [3, 4], [5, 6], [6, 7], [0, 1, 9], [4, 5, 9]] := rfl
  have hn0_10 : isNormCNF [[0, 7], [1, 2], [2, 3], [3, 4], [5, 6], [6, 7], [0, 1, 9], [4, 5, 9]] = true := rfl
  have hr1_10 : restrictCNF [[0, 7], [2, 3], [3, 4], [6, 7], [0, 1, 9], [1, 2, 10], [4, 5, 9], [5, 6, 10]] 10 true = [[0, 7], [2, 3], [3, 4], [6, 7], [0, 1, 9], [4, 5, 9]] := rfl
  have hn1_10 : isNormCNF [[0, 7], [2, 3], [3, 4], [6, 7], [0, 1, 9], [4, 5, 9]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 4, 5, 6, 7, 9, 10]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_2862) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_2867) (fg_km2_d2 hn hn1_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_2862) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_2822)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2893) (fg_km2_d2 hn hn0_0 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2810) (fg_km2_d2 hn hn1_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2893) (fg_km2_d2 hn hn1_0 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2810)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2867) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2694) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2822) (fg_km2_d2 hn hn1_0 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2694)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2866) (fg_km2_d2 hn hn0_0 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2812) (fg_km2_d2 hn hn1_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2866) (fg_km2_d2 hn hn1_0 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2812)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2867) (fg_km1_d2 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2867) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2822) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2822)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2863) (fg_km2_d2 hn hn0_0 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2808) (fg_km2_d2 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2863) (fg_km2_d2 hn hn1_0 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2808)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2867) (fg_km1_d2 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2867) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2822) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2822)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2820) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2867) (fg_km2_d2 hn hn1_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2820) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2822)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2818) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2867) (fg_km2_d2 hn hn1_0 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2818) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2822)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2893) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2810) (fg_km2_d2 hn hn1_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2893) (fg_km2_d2 hn hn1_1 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2810)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2862) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2862) (fg_km3 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2862) (fg_km2_d2 hn hn1_1 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2694)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2862) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2862) (fg_km2_d2 hn hn1_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2866) (fg_km2_d2 hn hn1_1 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2812)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2862) (fg_km1_d2 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2862) (fg_km2_d2 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2892) (fg_km3 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2862)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2862) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2862) (fg_km2_d2 hn hn1_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2863) (fg_km2_d2 hn hn1_1 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2808)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2862) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2862) (fg_km3 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2862) (fg_km2_d2 hn hn1_1 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2848)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2862) (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2862) (fg_km2_d2 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2820) (fg_km3 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2862)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2818) (fg_km1_d2 hn hn1_10 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2862) (fg_km2_d2 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2818) (fg_km4 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2818)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2893) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2893) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2810) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2810)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2893) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2893) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2810) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2810)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2893) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2893) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2810) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2810)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2893) (fg_km1_d2 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2893) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2810) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2810)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2893) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2893) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2810) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2810)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2893) (fg_km1_d2 hn hn1_9 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2893) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2810) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2810)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2893) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2893) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2810) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2810)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2866) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2812) (fg_km2_d2 hn hn1_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2866) (fg_km2_d2 hn hn1_3 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2812)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2892) (fg_km3 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2694) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2694) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2694)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2863) (fg_km2_d2 hn hn0_3 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2808) (fg_km2_d2 hn hn1_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2863) (fg_km2_d2 hn hn1_3 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2808)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2694) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2848) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2694) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2694)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2820) (fg_km4 hn hn0_3 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2820) (fg_km2_d2 hn hn1_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2820) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2694)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2818) (fg_km4 hn hn0_3 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2818) (fg_km2_d2 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2818) (fg_km1_d2 hn hn1_10 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2694)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2866) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2866) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2812) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2812)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2863) (fg_km2_d2 hn hn0_4 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2808) (fg_km2_d2 hn hn1_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2863) (fg_km2_d2 hn hn1_4 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2808)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2866) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2866) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2812) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2812)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2820) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2866) (fg_km2_d2 hn hn1_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2820) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2812)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2818) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2866) (fg_km2_d2 hn hn1_4 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2818) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2812)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2863) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2808) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2863) (fg_km2_d2 hn hn1_5 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2808)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2892) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2848) (fg_km4 hn hn1_5 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2848) (fg_km2_d2 hn hn1_5 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2848)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2820) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2892) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2820) (fg_km4 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2820)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2818) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2892) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2818) (fg_km4 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2818)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2863) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2863) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2808) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2808)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2863) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2863) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2808) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2808)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2818) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2863) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2818) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2808)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2820) (fg_km4 hn hn0_7 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2820) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2820) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2848)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2818) (fg_km4 hn hn0_7 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2818) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2818) (fg_km1_d2 hn hn1_10 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2848)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2818) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2820) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2818) (fg_km4 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2818)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_2895 : FcLB (evalCNF [[1, 2], [1, 9], [2, 3], [3, 4], [4, 9]]) 7 :=
  have hn : isNormCNF [[1, 2], [1, 9], [2, 3], [3, 4], [4, 9]] = true := rfl
  have hr0_1 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 4], [4, 9]] 1 false = [[2], [9], [3, 4]] := rfl
  have hn0_1 : isNormCNF [[2], [9], [3, 4]] = true := rfl
  have hr1_1 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 4], [4, 9]] 1 true = [[2, 3], [3, 4], [4, 9]] := rfl
  have hn1_1 : isNormCNF [[2, 3], [3, 4], [4, 9]] = true := rfl
  have hr0_2 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 4], [4, 9]] 2 false = [[1], [3], [4, 9]] := rfl
  have hn0_2 : isNormCNF [[1], [3], [4, 9]] = true := rfl
  have hr1_2 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 4], [4, 9]] 2 true = [[1, 9], [3, 4], [4, 9]] := rfl
  have hn1_2 : isNormCNF [[1, 9], [3, 4], [4, 9]] = true := rfl
  have hr0_3 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 4], [4, 9]] 3 false = [[2], [4], [1, 9]] := rfl
  have hn0_3 : isNormCNF [[2], [4], [1, 9]] = true := rfl
  have hr1_3 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 4], [4, 9]] 3 true = [[1, 2], [1, 9], [4, 9]] := rfl
  have hn1_3 : isNormCNF [[1, 2], [1, 9], [4, 9]] = true := rfl
  have hr0_4 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 4], [4, 9]] 4 false = [[3], [9], [1, 2]] := rfl
  have hn0_4 : isNormCNF [[3], [9], [1, 2]] = true := rfl
  have hr1_4 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 4], [4, 9]] 4 true = [[1, 2], [1, 9], [2, 3]] := rfl
  have hn1_4 : isNormCNF [[1, 2], [1, 9], [2, 3]] = true := rfl
  have hr0_9 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 4], [4, 9]] 9 false = [[1], [4], [2, 3]] := rfl
  have hn0_9 : isNormCNF [[1], [4], [2, 3]] = true := rfl
  have hr1_9 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 4], [4, 9]] 9 true = [[1, 2], [2, 3], [3, 4]] := rfl
  cnf_first_gate (vs := [1, 2, 3, 4, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_2 hr0_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1990 rfl (le_of_ble rfl) s_COVER_M8_1432) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1430) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1432) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1432)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_3 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1435 rfl (le_of_ble rfl) s_COVER_M8_1431) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1431) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1432) (fg_km2_d2 hn hn1_1 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1431)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1990 rfl (le_of_ble rfl) s_COVER_M8_1432) (fg_km2_d2 hn hn0_1 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_430) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1432) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1432)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1988 rfl (le_of_ble rfl) s_COVER_M8_1537) (fg_km2_d2 hn hn0_1 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1537) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1432) (fg_km2_d2 hn hn1_1 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1537)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_3 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1435 rfl (le_of_ble rfl) s_COVER_M8_1431) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1431) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1430) (fg_km2_d2 hn hn1_2 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1431)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1436 rfl (le_of_ble rfl) s_COVER_M8_1430) (fg_km2_d2 hn hn0_2 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_430) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1430) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1430)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1988 rfl (le_of_ble rfl) s_COVER_M8_1537) (fg_km2_d2 hn hn0_2 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1537) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1430) (fg_km2_d2 hn hn1_2 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1537)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1435 rfl (le_of_ble rfl) s_COVER_M8_1431) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_430) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1431) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1431)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1988 rfl (le_of_ble rfl) s_COVER_M8_1537) (fg_km2_d2 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1537) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1431) (fg_km2_d2 hn hn1_3 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1537)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1988 rfl (le_of_ble rfl) s_COVER_M8_1537) (fg_km2_d2 hn hn0_4 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1537) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_430) (fg_km2_d2 hn hn1_4 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1537)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_COVER_M8_2896 : FcLB (evalCNF [[1, 2], [1, 9], [2, 3], [4, 9], [3, 4, 8]]) 8 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2895

theorem s_COVER_M8_2897 : FcLB (evalCNF [[1, 2], [1, 9], [2, 3], [3, 4, 8], [4, 5, 9]]) 9 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2896

theorem s_COVER_M8_2898 : FcLB (evalCNF [[1, 9], [2, 3], [1, 2, 10], [3, 4, 8], [4, 5, 9]]) 10 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2897

theorem s_COVER_M8_2899 : FcLB (evalCNF [[1, 9], [2, 3], [7, 8], [1, 2, 10], [3, 4, 8], [4, 5, 9]]) 11 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2898

theorem s_COVER_M8_2900 : FcLB (evalCNF [[1, 9], [2, 3], [1, 2, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_2901 : FcLB (evalCNF [[2], [6, 10]]) 2 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2565

theorem s_COVER_M8_2902 : FcLB (evalCNF [[2, 3], [6, 10]]) 3 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2901

theorem s_COVER_M8_2903 : FcLB (evalCNF [[1], [2, 3], [6, 10]]) 4 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2902

theorem s_COVER_M8_2904 : FcLB (evalCNF [[2], [1, 9]]) 2 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1433

theorem s_COVER_M8_2905 : FcLB (evalCNF [[1, 9], [2, 3]]) 3 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2904

theorem s_COVER_M8_2906 : FcLB (evalCNF [[10], [1, 9], [2, 3]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2905

theorem s_COVER_M8_2907 : FcLB (evalCNF [[1], [10], [2, 3]]) 3 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2440

theorem s_COVER_M8_2908 : FcLB (evalCNF [[1, 9], [2, 3], [6, 10], [1, 2, 10]]) 7 :=
  cnf_f1_pair_cc (v1 := 9) (v2 := 6) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_2750 s_COVER_M8_2900 s_COVER_M8_2903 s_COVER_M8_2906 s_COVER_M8_2907

theorem s_COVER_M8_2909 : FcLB (evalCNF [[7], [1, 9], [2, 3], [6, 10], [1, 2, 10]]) 8 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2908

theorem s_COVER_M8_2910 : FcLB (evalCNF [[1, 9], [2, 3], [6, 7], [6, 10], [1, 2, 10]]) 8 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2908

theorem s_COVER_M8_2911 : FcLB (evalCNF [[1, 9], [2, 3], [6, 7], [6, 10], [7, 8], [1, 2, 10]]) 10 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_2909 s_COVER_M8_2910

theorem s_COVER_M8_2912 : FcLB (evalCNF [[1, 9], [2, 3], [6, 7], [7, 8], [1, 2, 10], [5, 6, 10]]) 11 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2911

theorem s_COVER_M8_2913 : FcLB (evalCNF [[1, 9], [5, 10], [1, 2, 10], [4, 5, 9]]) 7 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_5 s_COVER_M8_2439

theorem s_COVER_M8_2914 : FcLB (evalCNF [[2, 3], [5, 10]]) 3 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2446

theorem s_COVER_M8_2915 : FcLB (evalCNF [[1], [2, 3], [5, 10]]) 4 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2914

theorem s_COVER_M8_2916 : FcLB (evalCNF [[1, 9], [2, 3], [5, 10], [1, 2, 10]]) 7 :=
  cnf_f1_pair_cc (v1 := 9) (v2 := 5) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_2760 s_COVER_M8_2900 s_COVER_M8_2915 s_COVER_M8_2906 s_COVER_M8_2907

theorem s_COVER_M8_2917 : FcLB (evalCNF [[1, 2], [1, 9], [2, 3], [3, 4]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_2918 : FcLB (evalCNF [[5], [1, 2], [1, 9], [2, 3], [3, 4]]) 6 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2917

theorem s_COVER_M8_2919 : FcLB (evalCNF [[1, 9], [3, 4], [4, 5, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_2920 : FcLB (evalCNF [[1, 9], [3, 4]]) 3 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1411

theorem s_COVER_M8_2921 : FcLB (evalCNF [[5], [1, 9], [3, 4]]) 4 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2920

theorem s_COVER_M8_2922 : FcLB (evalCNF [[9], [5, 10]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2421

theorem s_COVER_M8_2923 : FcLB (evalCNF [[1, 9], [5, 10]]) 3 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2922

theorem s_COVER_M8_2924 : FcLB (evalCNF [[4], [1, 9], [5, 10]]) 4 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2923

theorem s_COVER_M8_2925 : FcLB (evalCNF [[4], [5], [1, 9]]) 3 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1434

theorem s_COVER_M8_2926 : FcLB (evalCNF [[1, 9], [3, 4], [5, 10], [4, 5, 9]]) 7 :=
  cnf_f1_pair_cc (v1 := 10) (v2 := 3) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_2919 s_COVER_M8_2413 s_COVER_M8_2921 s_COVER_M8_2924 s_COVER_M8_2925

theorem s_COVER_M8_2927 : FcLB (evalCNF [[1, 9], [2, 3], [3, 4], [5, 10], [1, 2, 10], [4, 5, 9]]) 9 :=
  have hn : isNormCNF [[1, 9], [2, 3], [3, 4], [5, 10], [1, 2, 10], [4, 5, 9]] = true := rfl
  have hr0_1 : restrictCNF [[1, 9], [2, 3], [3, 4], [5, 10], [1, 2, 10], [4, 5, 9]] 1 false = [[9], [2, 3], [2, 10], [3, 4], [5, 10]] := rfl
  have hr1_1 : restrictCNF [[1, 9], [2, 3], [3, 4], [5, 10], [1, 2, 10], [4, 5, 9]] 1 true = [[2, 3], [3, 4], [5, 10], [4, 5, 9]] := rfl
  have hr0_2 : restrictCNF [[1, 9], [2, 3], [3, 4], [5, 10], [1, 2, 10], [4, 5, 9]] 2 false = [[3], [1, 9], [1, 10], [5, 10], [4, 5, 9]] := rfl
  have hn0_2 : isNormCNF [[3], [1, 9], [1, 10], [5, 10], [4, 5, 9]] = true := rfl
  have hr1_2 : restrictCNF [[1, 9], [2, 3], [3, 4], [5, 10], [1, 2, 10], [4, 5, 9]] 2 true = [[1, 9], [3, 4], [5, 10], [4, 5, 9]] := rfl
  have hn1_2 : isNormCNF [[1, 9], [3, 4], [5, 10], [4, 5, 9]] = true := rfl
  have hr0_3 : restrictCNF [[1, 9], [2, 3], [3, 4], [5, 10], [1, 2, 10], [4, 5, 9]] 3 false = [[2], [4], [1, 9], [5, 10]] := rfl
  have hn0_3 : isNormCNF [[2], [4], [1, 9], [5, 10]] = true := rfl
  have hr1_3 : restrictCNF [[1, 9], [2, 3], [3, 4], [5, 10], [1, 2, 10], [4, 5, 9]] 3 true = [[1, 9], [5, 10], [1, 2, 10], [4, 5, 9]] := rfl
  have hn1_3 : isNormCNF [[1, 9], [5, 10], [1, 2, 10], [4, 5, 9]] = true := rfl
  have hr0_4 : restrictCNF [[1, 9], [2, 3], [3, 4], [5, 10], [1, 2, 10], [4, 5, 9]] 4 false = [[3], [1, 9], [5, 9], [5, 10], [1, 2, 10]] := rfl
  have hn0_4 : isNormCNF [[3], [1, 9], [5, 9], [5, 10], [1, 2, 10]] = true := rfl
  have hr1_4 : restrictCNF [[1, 9], [2, 3], [3, 4], [5, 10], [1, 2, 10], [4, 5, 9]] 4 true = [[1, 9], [2, 3], [5, 10], [1, 2, 10]] := rfl
  have hn1_4 : isNormCNF [[1, 9], [2, 3], [5, 10], [1, 2, 10]] = true := rfl
  have hr0_5 : restrictCNF [[1, 9], [2, 3], [3, 4], [5, 10], [1, 2, 10], [4, 5, 9]] 5 false = [[10], [1, 9], [2, 3], [3, 4], [4, 9]] := rfl
  have hn0_5 : isNormCNF [[10], [1, 9], [2, 3], [3, 4], [4, 9]] = true := rfl
  have hr1_5 : restrictCNF [[1, 9], [2, 3], [3, 4], [5, 10], [1, 2, 10], [4, 5, 9]] 5 true = [[1, 9], [2, 3], [3, 4], [1, 2, 10]] := rfl
  have hn1_5 : isNormCNF [[1, 9], [2, 3], [3, 4], [1, 2, 10]] = true := rfl
  have hr0_9 : restrictCNF [[1, 9], [2, 3], [3, 4], [5, 10], [1, 2, 10], [4, 5, 9]] 9 false = [[1], [2, 3], [3, 4], [4, 5], [5, 10]] := rfl
  have hn0_9 : isNormCNF [[1], [2, 3], [3, 4], [4, 5], [5, 10]] = true := rfl
  have hr1_9 : restrictCNF [[1, 9], [2, 3], [3, 4], [5, 10], [1, 2, 10], [4, 5, 9]] 9 true = [[2, 3], [3, 4], [5, 10], [1, 2, 10]] := rfl
  have hn1_9 : isNormCNF [[2, 3], [3, 4], [5, 10], [1, 2, 10]] = true := rfl
  have hr0_10 : restrictCNF [[1, 9], [2, 3], [3, 4], [5, 10], [1, 2, 10], [4, 5, 9]] 10 false = [[5], [1, 2], [1, 9], [2, 3], [3, 4]] := rfl
  have hn0_10 : isNormCNF [[5], [1, 2], [1, 9], [2, 3], [3, 4]] = true := rfl
  have hr1_10 : restrictCNF [[1, 9], [2, 3], [3, 4], [5, 10], [1, 2, 10], [4, 5, 9]] 10 true = [[1, 9], [2, 3], [3, 4], [4, 5, 9]] := rfl
  have hn1_10 : isNormCNF [[1, 9], [2, 3], [3, 4], [4, 5, 9]] = true := rfl
  cnf_first_gate (vs := [1, 2, 3, 4, 5, 9, 10]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2429) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2429) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2415) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2415)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2429) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2429) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2415) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2415)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2429) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2429) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2415) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2415)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2429) (fg_km1_d2 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2429) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2415) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2415)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2429) (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2429) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2415) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2415)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2429) (fg_km1_d2 hn hn1_10 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2429) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2415) (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2415)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2433) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2913) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2926) (fg_km2_d2 hn hn1_2 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2913)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2449) (fg_km2_d2 hn hn0_2 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2916) (fg_km2_d2 hn hn1_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2449) (fg_km2_d2 hn hn1_2 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2916)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2437) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2416) (fg_km2_d2 hn hn1_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2437) (fg_km2_d2 hn hn1_2 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2416)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2836) (fg_km2_d2 hn hn0_2 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2427) (fg_km2_d2 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2836) (fg_km2_d2 hn hn1_2 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2427)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2918) (fg_km2_d2 hn hn0_2 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2411) (fg_km2_d2 hn hn1_2 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2918) (fg_km2_d2 hn hn1_2 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2411)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2449) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2916) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2913) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2913)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2437) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2416) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2913) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2913)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2836) (fg_km2_d2 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2427) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2913) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2913)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2918) (fg_km2_d2 hn hn0_3 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2411) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2913) (fg_km1_d2 hn hn1_10 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2913)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2437) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2416) (fg_km2_d2 hn hn1_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2437) (fg_km2_d2 hn hn1_4 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2416)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2836) (fg_km2_d2 hn hn0_4 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2427) (fg_km2_d2 hn hn1_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2836) (fg_km2_d2 hn hn1_4 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2427)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2918) (fg_km2_d2 hn hn0_4 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2411) (fg_km2_d2 hn hn1_4 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2918) (fg_km2_d2 hn hn1_4 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2411)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2437) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2437) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2416) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2416)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2437) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2437) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2416) (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2416)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2836) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2836) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2427) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2427)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_2928 : FcLB (evalCNF [[1, 9], [2, 3], [5, 10], [1, 2, 10], [4, 5, 9]]) 9 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_228 s_COVER_M8_2448

theorem s_COVER_M8_2929 : FcLB (evalCNF [[1, 9], [2, 3], [5, 10], [1, 2, 10], [3, 4, 8], [4, 5, 9]]) 11 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_2927 s_COVER_M8_2928

theorem s_COVER_M8_2930 : FcLB (evalCNF [[1, 9], [2, 3], [1, 2, 10], [3, 4, 8], [4, 5, 9], [5, 6, 10]]) 12 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2929

theorem s_COVER_M8_2931 : FcLB (evalCNF [[2, 3], [2, 10], [3, 8], [6, 7], [6, 10], [7, 8]]) 8 :=
  have hn : isNormCNF [[2, 3], [2, 10], [3, 8], [6, 7], [6, 10], [7, 8]] = true := rfl
  have hr0_2 : restrictCNF [[2, 3], [2, 10], [3, 8], [6, 7], [6, 10], [7, 8]] 2 false = [[3], [10], [6, 7], [7, 8]] := rfl
  have hn0_2 : isNormCNF [[3], [10], [6, 7], [7, 8]] = true := rfl
  have hr1_2 : restrictCNF [[2, 3], [2, 10], [3, 8], [6, 7], [6, 10], [7, 8]] 2 true = [[3, 8], [6, 7], [6, 10], [7, 8]] := rfl
  have hn1_2 : isNormCNF [[3, 8], [6, 7], [6, 10], [7, 8]] = true := rfl
  have hr0_3 : restrictCNF [[2, 3], [2, 10], [3, 8], [6, 7], [6, 10], [7, 8]] 3 false = [[2], [8], [6, 7], [6, 10]] := rfl
  have hn0_3 : isNormCNF [[2], [8], [6, 7], [6, 10]] = true := rfl
  have hr1_3 : restrictCNF [[2, 3], [2, 10], [3, 8], [6, 7], [6, 10], [7, 8]] 3 true = [[2, 10], [6, 7], [6, 10], [7, 8]] := rfl
  have hn1_3 : isNormCNF [[2, 10], [6, 7], [6, 10], [7, 8]] = true := rfl
  have hr0_6 : restrictCNF [[2, 3], [2, 10], [3, 8], [6, 7], [6, 10], [7, 8]] 6 false = [[7], [10], [2, 3], [3, 8]] := rfl
  have hn0_6 : isNormCNF [[7], [10], [2, 3], [3, 8]] = true := rfl
  have hr1_6 : restrictCNF [[2, 3], [2, 10], [3, 8], [6, 7], [6, 10], [7, 8]] 6 true = [[2, 3], [2, 10], [3, 8], [7, 8]] := rfl
  have hn1_6 : isNormCNF [[2, 3], [2, 10], [3, 8], [7, 8]] = true := rfl
  have hr0_7 : restrictCNF [[2, 3], [2, 10], [3, 8], [6, 7], [6, 10], [7, 8]] 7 false = [[6], [8], [2, 3], [2, 10]] := rfl
  have hn0_7 : isNormCNF [[6], [8], [2, 3], [2, 10]] = true := rfl
  have hr1_7 : restrictCNF [[2, 3], [2, 10], [3, 8], [6, 7], [6, 10], [7, 8]] 7 true = [[2, 3], [2, 10], [3, 8], [6, 10]] := rfl
  have hr0_8 : restrictCNF [[2, 3], [2, 10], [3, 8], [6, 7], [6, 10], [7, 8]] 8 false = [[3], [7], [2, 10], [6, 10]] := rfl
  have hn0_8 : isNormCNF [[3], [7], [2, 10], [6, 10]] = true := rfl
  have hr1_8 : restrictCNF [[2, 3], [2, 10], [3, 8], [6, 7], [6, 10], [7, 8]] 8 true = [[2, 3], [2, 10], [6, 7], [6, 10]] := rfl
  have hn1_8 : isNormCNF [[2, 3], [2, 10], [6, 7], [6, 10]] = true := rfl
  have hr0_10 : restrictCNF [[2, 3], [2, 10], [3, 8], [6, 7], [6, 10], [7, 8]] 10 false = [[2], [6], [3, 8], [7, 8]] := rfl
  have hn0_10 : isNormCNF [[2], [6], [3, 8], [7, 8]] = true := rfl
  have hr1_10 : restrictCNF [[2, 3], [2, 10], [3, 8], [6, 7], [6, 10], [7, 8]] 10 true = [[2, 3], [3, 8], [6, 7], [7, 8]] := rfl
  have hn1_10 : isNormCNF [[2, 3], [3, 8], [6, 7], [7, 8]] = true := rfl
  cnf_first_gate (vs := [2, 3, 6, 7, 8, 10]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_366 rfl (le_of_ble rfl) s_COVER_M8_353) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_349) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_353) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_353)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_366 rfl (le_of_ble rfl) s_COVER_M8_353) (fg_km2_d2 hn hn0_2 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_350) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_353) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_353)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_357 rfl (le_of_ble rfl) s_COVER_M8_351) (fg_km2_d2 hn hn0_2 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_351) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_353) (fg_km2_d2 hn hn1_2 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_351)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_366 rfl (le_of_ble rfl) s_COVER_M8_353) (fg_km2_d2 hn hn0_2 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_605) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_353) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_353)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_2 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_366 rfl (le_of_ble rfl) s_COVER_M8_353) (fg_km2_d2 hn hn0_2 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_451) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_353) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_353)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_360 rfl (le_of_ble rfl) s_COVER_M8_349) (fg_km2_d2 hn hn0_3 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_350) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_349) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_349)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_357 rfl (le_of_ble rfl) s_COVER_M8_351) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_351) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_349) (fg_km2_d2 hn hn1_3 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_351)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_360 rfl (le_of_ble rfl) s_COVER_M8_349) (fg_km2_d2 hn hn0_3 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_605) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_349) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_349)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_360 rfl (le_of_ble rfl) s_COVER_M8_349) (fg_km2_d2 hn hn0_3 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_451) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_349) (fg_km1_d2 hn hn1_10 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_349)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_357 rfl (le_of_ble rfl) s_COVER_M8_351) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_351) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_350) (fg_km2_d2 hn hn1_6 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_351)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_363 rfl (le_of_ble rfl) s_COVER_M8_350) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_605) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_350) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_350)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_608 rfl (le_of_ble rfl) s_COVER_M8_451) (fg_km2_d2 hn hn0_6 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_451) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_350) (fg_km2_d2 hn hn1_6 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_451)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_357 rfl (le_of_ble rfl) s_COVER_M8_351) (fg_km2_d2 hn hn0_7 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_605) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_351) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_351)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_357 rfl (le_of_ble rfl) s_COVER_M8_351) (fg_km2_d2 hn hn0_7 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_451) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_351) (fg_km1_d2 hn hn1_10 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_351)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_608 rfl (le_of_ble rfl) s_COVER_M8_451) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_451) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_605) (fg_km2_d2 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_451)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_2932 : FcLB (evalCNF [[2, 3], [2, 10], [6, 7], [6, 10], [7, 8], [3, 4, 8]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2931

theorem s_COVER_M8_2933 : FcLB (evalCNF [[2, 3], [2, 10], [6, 7], [7, 8], [3, 4, 8], [5, 6, 10]]) 10 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2932

theorem s_COVER_M8_2934 : FcLB (evalCNF [[2, 3], [6, 7], [7, 8], [1, 2, 10], [3, 4, 8], [5, 6, 10]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2933

theorem s_COVER_M8_2935 : FcLB (evalCNF [[6, 7], [7, 8], [3, 4, 8], [4, 5, 9], [5, 6, 10]]) 10 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2800

theorem s_COVER_M8_2936 : FcLB (evalCNF [[2, 3], [6, 7], [7, 8], [3, 4, 8], [4, 5, 9], [5, 6, 10]]) 11 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2935

theorem s_COVER_M8_2937 : FcLB (evalCNF [[7], [1, 9], [5, 9], [1, 2, 10], [5, 6, 10]]) 8 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_399

theorem s_COVER_M8_2938 : FcLB (evalCNF [[1, 9], [5, 9], [6, 7], [1, 2, 10], [5, 6, 10]]) 8 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_395

theorem s_COVER_M8_2939 : FcLB (evalCNF [[1, 9], [5, 9], [6, 7], [7, 8], [1, 2, 10], [5, 6, 10]]) 10 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_2937 s_COVER_M8_2938

theorem s_COVER_M8_2940 : FcLB (evalCNF [[1, 9], [6, 7], [7, 8], [1, 2, 10], [4, 5, 9], [5, 6, 10]]) 11 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2939

theorem s_COVER_M8_2941 : FcLB (evalCNF [[4, 5], [4, 8], [5, 6], [6, 7], [7, 8]]) 7 :=
  have hn : isNormCNF [[4, 5], [4, 8], [5, 6], [6, 7], [7, 8]] = true := rfl
  have hr0_4 : restrictCNF [[4, 5], [4, 8], [5, 6], [6, 7], [7, 8]] 4 false = [[5], [8], [6, 7]] := rfl
  have hn0_4 : isNormCNF [[5], [8], [6, 7]] = true := rfl
  have hr1_4 : restrictCNF [[4, 5], [4, 8], [5, 6], [6, 7], [7, 8]] 4 true = [[5, 6], [6, 7], [7, 8]] := rfl
  have hn1_4 : isNormCNF [[5, 6], [6, 7], [7, 8]] = true := rfl
  have hr0_5 : restrictCNF [[4, 5], [4, 8], [5, 6], [6, 7], [7, 8]] 5 false = [[4], [6], [7, 8]] := rfl
  have hn0_5 : isNormCNF [[4], [6], [7, 8]] = true := rfl
  have hr1_5 : restrictCNF [[4, 5], [4, 8], [5, 6], [6, 7], [7, 8]] 5 true = [[4, 8], [6, 7], [7, 8]] := rfl
  have hn1_5 : isNormCNF [[4, 8], [6, 7], [7, 8]] = true := rfl
  have hr0_6 : restrictCNF [[4, 5], [4, 8], [5, 6], [6, 7], [7, 8]] 6 false = [[5], [7], [4, 8]] := rfl
  have hn0_6 : isNormCNF [[5], [7], [4, 8]] = true := rfl
  have hr1_6 : restrictCNF [[4, 5], [4, 8], [5, 6], [6, 7], [7, 8]] 6 true = [[4, 5], [4, 8], [7, 8]] := rfl
  have hn1_6 : isNormCNF [[4, 5], [4, 8], [7, 8]] = true := rfl
  have hr0_7 : restrictCNF [[4, 5], [4, 8], [5, 6], [6, 7], [7, 8]] 7 false = [[6], [8], [4, 5]] := rfl
  have hn0_7 : isNormCNF [[6], [8], [4, 5]] = true := rfl
  have hr1_7 : restrictCNF [[4, 5], [4, 8], [5, 6], [6, 7], [7, 8]] 7 true = [[4, 5], [4, 8], [5, 6]] := rfl
  have hr0_8 : restrictCNF [[4, 5], [4, 8], [5, 6], [6, 7], [7, 8]] 8 false = [[4], [7], [5, 6]] := rfl
  have hn0_8 : isNormCNF [[4], [7], [5, 6]] = true := rfl
  have hr1_8 : restrictCNF [[4, 5], [4, 8], [5, 6], [6, 7], [7, 8]] 8 true = [[4, 5], [5, 6], [6, 7]] := rfl
  have hn1_8 : isNormCNF [[4, 5], [5, 6], [6, 7]] = true := rfl
  cnf_first_gate (vs := [4, 5, 6, 7, 8]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2249 rfl (le_of_ble rfl) s_COVER_M8_2246) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2246) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1031) (fg_km2_d2 hn hn1_4 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2246)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2248 rfl (le_of_ble rfl) s_COVER_M8_1031) (fg_km2_d2 hn hn0_4 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1448) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1031) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1031)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1926 rfl (le_of_ble rfl) s_COVER_M8_1451) (fg_km2_d2 hn hn0_4 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1451) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1031) (fg_km2_d2 hn hn1_4 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1451)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1927 rfl (le_of_ble rfl) s_COVER_M8_1646) (fg_km2_d2 hn hn0_4 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1646) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1031) (fg_km2_d2 hn hn1_4 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1646)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2249 rfl (le_of_ble rfl) s_COVER_M8_2246) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1448) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2246) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2246)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1926 rfl (le_of_ble rfl) s_COVER_M8_1451) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1451) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2246) (fg_km2_d2 hn hn1_5 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1451)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2249 rfl (le_of_ble rfl) s_COVER_M8_2246) (fg_km2_d2 hn hn0_5 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1646) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2246) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2246)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1926 rfl (le_of_ble rfl) s_COVER_M8_1451) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1451) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1448) (fg_km2_d2 hn hn1_6 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1451)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1927 rfl (le_of_ble rfl) s_COVER_M8_1646) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1646) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1448) (fg_km2_d2 hn hn1_6 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1646)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1926 rfl (le_of_ble rfl) s_COVER_M8_1451) (fg_km2_d2 hn hn0_7 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1646) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1451) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1451)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_COVER_M8_2942 : FcLB (evalCNF [[4, 5], [4, 8], [6, 7], [7, 8], [5, 6, 10]]) 8 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2941

theorem s_COVER_M8_2943 : FcLB (evalCNF [[4, 5], [6, 7], [7, 8], [3, 4, 8], [5, 6, 10]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2942

theorem s_COVER_M8_2944 : FcLB (evalCNF [[6, 7], [7, 8], [3, 4, 8], [4, 5, 9], [5, 6, 10]]) 10 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2943

theorem s_COVER_M8_2945 : FcLB (evalCNF [[1, 9], [6, 7], [7, 8], [3, 4, 8], [4, 5, 9], [5, 6, 10]]) 11 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2944

theorem s_COVER_M8_2946 : FcLB (evalCNF [[1, 9], [2, 3], [1, 2, 10], [4, 5, 9], [5, 6, 10]]) 10 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2928

theorem s_COVER_M8_2947 : FcLB (evalCNF [[1, 9], [2, 3], [6, 7], [1, 2, 10], [4, 5, 9], [5, 6, 10]]) 11 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2946

theorem s_COVER_M8_2948 : FcLB (evalCNF [[9], [2, 3], [2, 10], [6, 7], [6, 10], [7, 8], [3, 4, 8]]) 10 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2932

theorem s_COVER_M8_2949 : FcLB (evalCNF [[4, 9], [7, 8], [3, 4, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_2950 : FcLB (evalCNF [[4, 9], [7, 8]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1453

theorem s_COVER_M8_2951 : FcLB (evalCNF [[3], [4, 9], [7, 8]]) 4 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2950

theorem s_COVER_M8_2952 : FcLB (evalCNF [[4], [2, 3]]) 2 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_489

theorem s_COVER_M8_2953 : FcLB (evalCNF [[2, 3], [4, 9]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2952

theorem s_COVER_M8_2954 : FcLB (evalCNF [[8], [2, 3], [4, 9]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2953

theorem s_COVER_M8_2955 : FcLB (evalCNF [[8], [4, 9]]) 2 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1413

theorem s_COVER_M8_2956 : FcLB (evalCNF [[3], [8], [4, 9]]) 3 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2955

theorem s_COVER_M8_2957 : FcLB (evalCNF [[2, 3], [4, 9], [7, 8], [3, 4, 8]]) 7 :=
  cnf_f1_pair_cc (v1 := 2) (v2 := 7) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_2949 s_COVER_M8_1482 s_COVER_M8_2951 s_COVER_M8_2954 s_COVER_M8_2956

theorem s_COVER_M8_2958 : FcLB (evalCNF [[6], [2, 3], [4, 9], [7, 8], [3, 4, 8]]) 8 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2957

theorem s_COVER_M8_2959 : FcLB (evalCNF [[2, 3], [4, 9], [6, 7], [7, 8], [3, 4, 8]]) 8 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2957

theorem s_COVER_M8_2960 : FcLB (evalCNF [[2, 3], [4, 9], [6, 7], [6, 10], [7, 8], [3, 4, 8]]) 10 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_2958 s_COVER_M8_2959

theorem s_COVER_M8_2961 : FcLB (evalCNF [[1, 9], [2, 3], [4, 9], [6, 7], [6, 10], [7, 8], [1, 2, 10], [3, 4, 8]]) 12 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_2948 s_COVER_M8_2960

theorem s_COVER_M8_2962 : FcLB (evalCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]]) 11 :=
  have hn : isNormCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] = true := rfl
  have hr0_1 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] 1 false = [[2], [9], [3, 8], [5, 6], [6, 7], [7, 8]] := rfl
  have hn0_1 : isNormCNF [[2], [9], [3, 8], [5, 6], [6, 7], [7, 8]] = true := rfl
  have hr1_1 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] 1 true = [[2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] := rfl
  have hr0_2 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] 2 false = [[1], [3], [5, 6], [5, 9], [6, 7], [7, 8]] := rfl
  have hn0_2 : isNormCNF [[1], [3], [5, 6], [5, 9], [6, 7], [7, 8]] = true := rfl
  have hr1_2 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] 2 true = [[1, 9], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] := rfl
  have hn1_2 : isNormCNF [[1, 9], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] = true := rfl
  have hr0_3 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] 3 false = [[2], [8], [1, 9], [5, 6], [5, 9], [6, 7]] := rfl
  have hn0_3 : isNormCNF [[2], [8], [1, 9], [5, 6], [5, 9], [6, 7]] = true := rfl
  have hr1_3 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] 3 true = [[1, 2], [1, 9], [5, 6], [5, 9], [6, 7], [7, 8]] := rfl
  have hn1_3 : isNormCNF [[1, 2], [1, 9], [5, 6], [5, 9], [6, 7], [7, 8]] = true := rfl
  have hr0_5 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] 5 false = [[6], [9], [1, 2], [2, 3], [3, 8], [7, 8]] := rfl
  have hn0_5 : isNormCNF [[6], [9], [1, 2], [2, 3], [3, 8], [7, 8]] = true := rfl
  have hr1_5 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] 5 true = [[1, 2], [1, 9], [2, 3], [3, 8], [6, 7], [7, 8]] := rfl
  have hn1_5 : isNormCNF [[1, 2], [1, 9], [2, 3], [3, 8], [6, 7], [7, 8]] = true := rfl
  have hr0_6 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] 6 false = [[5], [7], [1, 2], [1, 9], [2, 3], [3, 8]] := rfl
  have hn0_6 : isNormCNF [[5], [7], [1, 2], [1, 9], [2, 3], [3, 8]] = true := rfl
  have hr1_6 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] 6 true = [[1, 2], [1, 9], [2, 3], [3, 8], [5, 9], [7, 8]] := rfl
  have hn1_6 : isNormCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 9], [7, 8]] = true := rfl
  have hr0_7 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] 7 false = [[6], [8], [1, 2], [1, 9], [2, 3], [5, 9]] := rfl
  have hn0_7 : isNormCNF [[6], [8], [1, 2], [1, 9], [2, 3], [5, 9]] = true := rfl
  have hr1_7 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] 7 true = [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9]] := rfl
  have hn1_7 : isNormCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9]] = true := rfl
  have hr0_8 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] 8 false = [[3], [7], [1, 2], [1, 9], [5, 6], [5, 9]] := rfl
  have hn0_8 : isNormCNF [[3], [7], [1, 2], [1, 9], [5, 6], [5, 9]] = true := rfl
  have hr1_8 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] 8 true = [[1, 2], [1, 9], [2, 3], [5, 6], [5, 9], [6, 7]] := rfl
  have hn1_8 : isNormCNF [[1, 2], [1, 9], [2, 3], [5, 6], [5, 9], [6, 7]] = true := rfl
  have hr0_9 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] 9 false = [[1], [5], [2, 3], [3, 8], [6, 7], [7, 8]] := rfl
  have hn0_9 : isNormCNF [[1], [5], [2, 3], [3, 8], [6, 7], [7, 8]] = true := rfl
  have hr1_9 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] 9 true = [[1, 2], [2, 3], [3, 8], [5, 6], [6, 7], [7, 8]] := rfl
  have hn1_9 : isNormCNF [[1, 2], [2, 3], [3, 8], [5, 6], [6, 7], [7, 8]] = true := rfl
  cnf_first_gate (vs := [1, 2, 3, 5, 6, 7, 8, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_2 hr0_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_477 rfl (le_of_ble rfl) s_COVER_M8_1042) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_463) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1042) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1042)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_477 rfl (le_of_ble rfl) s_COVER_M8_1042) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1034) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1042) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1042)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_477 rfl (le_of_ble rfl) s_COVER_M8_1042) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1038) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1042) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1042)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_477 rfl (le_of_ble rfl) s_COVER_M8_1042) (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_458) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1042) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1042)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_477 rfl (le_of_ble rfl) s_COVER_M8_1042) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1049) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1042) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1042)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_477 rfl (le_of_ble rfl) s_COVER_M8_1042) (fg_km2_d2 hn hn0_1 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1045) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1042) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1042)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_477 rfl (le_of_ble rfl) s_COVER_M8_1042) (fg_km2_d2 hn hn0_1 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1054) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1042) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1042)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_3 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_482 rfl (le_of_ble rfl) s_COVER_M8_1034) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1034) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_463) (fg_km2_d2 hn hn1_2 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1034)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_470 rfl (le_of_ble rfl) s_COVER_M8_1038) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1038) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_463) (fg_km2_d2 hn hn1_2 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1038)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1445 rfl (le_of_ble rfl) s_COVER_M8_463) (fg_km2_d2 hn hn0_2 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_458) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_463) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_463)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_484 rfl (le_of_ble rfl) s_COVER_M8_1049) (fg_km2_d2 hn hn0_2 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1049) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_463) (fg_km2_d2 hn hn1_2 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1049)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1445 rfl (le_of_ble rfl) s_COVER_M8_463) (fg_km2_d2 hn hn0_2 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1045) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_463) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_463)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1087 rfl (le_of_ble rfl) s_COVER_M8_1054) (fg_km2_d2 hn hn0_2 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1054) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_463) (fg_km2_d2 hn hn1_2 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1054)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_482 rfl (le_of_ble rfl) s_COVER_M8_1034) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1038) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1034) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1034)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_482 rfl (le_of_ble rfl) s_COVER_M8_1034) (fg_km2_d2 hn hn0_3 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_458) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1034) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1034)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_482 rfl (le_of_ble rfl) s_COVER_M8_1034) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1049) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1034) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1034)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_482 rfl (le_of_ble rfl) s_COVER_M8_1034) (fg_km2_d2 hn hn0_3 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1045) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1034) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1034)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_482 rfl (le_of_ble rfl) s_COVER_M8_1034) (fg_km2_d2 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1054) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1034) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1034)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_470 rfl (le_of_ble rfl) s_COVER_M8_1038) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_458) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1038) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1038)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_484 rfl (le_of_ble rfl) s_COVER_M8_1049) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1049) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1038) (fg_km2_d2 hn hn1_5 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1049)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_470 rfl (le_of_ble rfl) s_COVER_M8_1038) (fg_km2_d2 hn hn0_5 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1045) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1038) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1038)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1087 rfl (le_of_ble rfl) s_COVER_M8_1054) (fg_km2_d2 hn hn0_5 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1054) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1038) (fg_km2_d2 hn hn1_5 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1054)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_484 rfl (le_of_ble rfl) s_COVER_M8_1049) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1049) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_458) (fg_km2_d2 hn hn1_6 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1049)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1443 rfl (le_of_ble rfl) s_COVER_M8_458) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1045) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_458) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_458)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1087 rfl (le_of_ble rfl) s_COVER_M8_1054) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1054) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_458) (fg_km2_d2 hn hn1_6 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1054)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_484 rfl (le_of_ble rfl) s_COVER_M8_1049) (fg_km2_d2 hn hn0_7 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1045) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1049) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1049)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_7 hr0_7 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1087 rfl (le_of_ble rfl) s_COVER_M8_1054) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1054) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1049) (fg_km2_d2 hn hn1_7 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1054)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1087 rfl (le_of_ble rfl) s_COVER_M8_1054) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1054) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1045) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1054)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_2963 : FcLB (evalCNF [[1, 2], [1, 9], [2, 3], [5, 6], [6, 7], [7, 8], [3, 4, 8], [4, 5, 9]]) 12 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2962

theorem s_COVER_M8_2964 : FcLB (evalCNF [[1, 9], [1, 10], [5, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_2965 : FcLB (evalCNF [[1, 9], [1, 10], [5, 6, 10]]) 5 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2964

theorem s_COVER_M8_2966 : FcLB (evalCNF [[1, 9], [1, 10], [4, 5, 9], [5, 6, 10]]) 7 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_299 s_COVER_M8_2965

theorem s_COVER_M8_2967 : FcLB (evalCNF [[7], [1, 9], [1, 10], [4, 5, 9], [5, 6, 10]]) 8 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2966

theorem s_COVER_M8_2968 : FcLB (evalCNF [[1, 9], [1, 10], [4, 5, 9]]) 5 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_335

theorem s_COVER_M8_2969 : FcLB (evalCNF [[1, 9], [1, 10], [4, 5, 9], [5, 6, 10]]) 7 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_2412 s_COVER_M8_2968

theorem s_COVER_M8_2970 : FcLB (evalCNF [[1, 9], [1, 10], [6, 7], [4, 5, 9], [5, 6, 10]]) 8 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2969

theorem s_COVER_M8_2971 : FcLB (evalCNF [[1, 9], [1, 10], [6, 7], [7, 8], [4, 5, 9], [5, 6, 10]]) 10 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_2967 s_COVER_M8_2970

theorem s_COVER_M8_2972 : FcLB (evalCNF [[3], [1, 9], [1, 10], [6, 7], [7, 8], [4, 5, 9], [5, 6, 10]]) 11 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2971

theorem s_COVER_M8_2973 : FcLB (evalCNF [[4, 8], [6, 7], [7, 8], [4, 5, 9], [5, 6, 10]]) 9 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2474

theorem s_COVER_M8_2974 : FcLB (evalCNF [[1, 9], [4, 8], [6, 7], [7, 8], [4, 5, 9], [5, 6, 10]]) 10 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2973

theorem s_COVER_M8_2975 : FcLB (evalCNF [[2], [1, 9], [4, 8], [6, 7], [7, 8], [4, 5, 9], [5, 6, 10]]) 11 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2974

theorem s_COVER_M8_2976 : FcLB (evalCNF [[2], [1, 9], [4, 8], [6, 7], [7, 8], [4, 5, 9], [5, 6, 10]]) 11 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2974

theorem s_COVER_M8_2977 : FcLB (evalCNF [[1, 9], [5, 10], [1, 2, 10], [4, 5, 9]]) 7 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_227 s_COVER_M8_2837

theorem s_COVER_M8_2978 : FcLB (evalCNF [[1, 9], [2, 3]]) 3 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1977

theorem s_COVER_M8_2979 : FcLB (evalCNF [[10], [1, 9], [2, 3]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2978

theorem s_COVER_M8_2980 : FcLB (evalCNF [[1, 9], [2, 3], [5, 10], [1, 2, 10]]) 7 :=
  cnf_f1_pair_cc (v1 := 5) (v2 := 9) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_2900 s_COVER_M8_2760 s_COVER_M8_2979 s_COVER_M8_2763 s_COVER_M8_2756

theorem s_COVER_M8_2981 : FcLB (evalCNF [[2, 3], [2, 10], [3, 4], [5, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_2982 : FcLB (evalCNF [[9], [2, 3], [2, 10], [3, 4], [5, 10]]) 6 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2981

theorem s_COVER_M8_2983 : FcLB (evalCNF [[3, 4], [5, 10], [4, 5, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_2984 : FcLB (evalCNF [[3, 4], [5, 10]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1756

theorem s_COVER_M8_2985 : FcLB (evalCNF [[9], [3, 4], [5, 10]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2984

theorem s_COVER_M8_2986 : FcLB (evalCNF [[1, 9], [5, 10]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2105

theorem s_COVER_M8_2987 : FcLB (evalCNF [[4], [1, 9], [5, 10]]) 4 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2986

theorem s_COVER_M8_2988 : FcLB (evalCNF [[4], [9], [5, 10]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2458

theorem s_COVER_M8_2989 : FcLB (evalCNF [[1, 9], [3, 4], [5, 10], [4, 5, 9]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 3) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_2983 s_COVER_M8_2823 s_COVER_M8_2985 s_COVER_M8_2987 s_COVER_M8_2988

theorem s_COVER_M8_2990 : FcLB (evalCNF [[1, 9], [2, 3], [3, 4], [5, 10], [1, 2, 10], [4, 5, 9]]) 9 :=
  have hn : isNormCNF [[1, 9], [2, 3], [3, 4], [5, 10], [1, 2, 10], [4, 5, 9]] = true := rfl
  have hr0_1 : restrictCNF [[1, 9], [2, 3], [3, 4], [5, 10], [1, 2, 10], [4, 5, 9]] 1 false = [[9], [2, 3], [2, 10], [3, 4], [5, 10]] := rfl
  have hn0_1 : isNormCNF [[9], [2, 3], [2, 10], [3, 4], [5, 10]] = true := rfl
  have hr1_1 : restrictCNF [[1, 9], [2, 3], [3, 4], [5, 10], [1, 2, 10], [4, 5, 9]] 1 true = [[2, 3], [3, 4], [5, 10], [4, 5, 9]] := rfl
  have hn1_1 : isNormCNF [[2, 3], [3, 4], [5, 10], [4, 5, 9]] = true := rfl
  have hr0_2 : restrictCNF [[1, 9], [2, 3], [3, 4], [5, 10], [1, 2, 10], [4, 5, 9]] 2 false = [[3], [1, 9], [1, 10], [5, 10], [4, 5, 9]] := rfl
  have hn0_2 : isNormCNF [[3], [1, 9], [1, 10], [5, 10], [4, 5, 9]] = true := rfl
  have hr1_2 : restrictCNF [[1, 9], [2, 3], [3, 4], [5, 10], [1, 2, 10], [4, 5, 9]] 2 true = [[1, 9], [3, 4], [5, 10], [4, 5, 9]] := rfl
  have hn1_2 : isNormCNF [[1, 9], [3, 4], [5, 10], [4, 5, 9]] = true := rfl
  have hr0_3 : restrictCNF [[1, 9], [2, 3], [3, 4], [5, 10], [1, 2, 10], [4, 5, 9]] 3 false = [[2], [4], [1, 9], [5, 10]] := rfl
  have hn0_3 : isNormCNF [[2], [4], [1, 9], [5, 10]] = true := rfl
  have hr1_3 : restrictCNF [[1, 9], [2, 3], [3, 4], [5, 10], [1, 2, 10], [4, 5, 9]] 3 true = [[1, 9], [5, 10], [1, 2, 10], [4, 5, 9]] := rfl
  have hn1_3 : isNormCNF [[1, 9], [5, 10], [1, 2, 10], [4, 5, 9]] = true := rfl
  have hr0_4 : restrictCNF [[1, 9], [2, 3], [3, 4], [5, 10], [1, 2, 10], [4, 5, 9]] 4 false = [[3], [1, 9], [5, 9], [5, 10], [1, 2, 10]] := rfl
  have hn0_4 : isNormCNF [[3], [1, 9], [5, 9], [5, 10], [1, 2, 10]] = true := rfl
  have hr1_4 : restrictCNF [[1, 9], [2, 3], [3, 4], [5, 10], [1, 2, 10], [4, 5, 9]] 4 true = [[1, 9], [2, 3], [5, 10], [1, 2, 10]] := rfl
  have hn1_4 : isNormCNF [[1, 9], [2, 3], [5, 10], [1, 2, 10]] = true := rfl
  have hr0_5 : restrictCNF [[1, 9], [2, 3], [3, 4], [5, 10], [1, 2, 10], [4, 5, 9]] 5 false = [[10], [1, 9], [2, 3], [3, 4], [4, 9]] := rfl
  have hn0_5 : isNormCNF [[10], [1, 9], [2, 3], [3, 4], [4, 9]] = true := rfl
  have hr1_5 : restrictCNF [[1, 9], [2, 3], [3, 4], [5, 10], [1, 2, 10], [4, 5, 9]] 5 true = [[1, 9], [2, 3], [3, 4], [1, 2, 10]] := rfl
  have hn1_5 : isNormCNF [[1, 9], [2, 3], [3, 4], [1, 2, 10]] = true := rfl
  have hr0_9 : restrictCNF [[1, 9], [2, 3], [3, 4], [5, 10], [1, 2, 10], [4, 5, 9]] 9 false = [[1], [2, 3], [3, 4], [4, 5], [5, 10]] := rfl
  have hn0_9 : isNormCNF [[1], [2, 3], [3, 4], [4, 5], [5, 10]] = true := rfl
  have hr1_9 : restrictCNF [[1, 9], [2, 3], [3, 4], [5, 10], [1, 2, 10], [4, 5, 9]] 9 true = [[2, 3], [3, 4], [5, 10], [1, 2, 10]] := rfl
  have hn1_9 : isNormCNF [[2, 3], [3, 4], [5, 10], [1, 2, 10]] = true := rfl
  have hr0_10 : restrictCNF [[1, 9], [2, 3], [3, 4], [5, 10], [1, 2, 10], [4, 5, 9]] 10 false = [[5], [1, 2], [1, 9], [2, 3], [3, 4]] := rfl
  have hr1_10 : restrictCNF [[1, 9], [2, 3], [3, 4], [5, 10], [1, 2, 10], [4, 5, 9]] 10 true = [[1, 9], [2, 3], [3, 4], [4, 5, 9]] := rfl
  cnf_first_gate (vs := [1, 2, 3, 4, 5, 9, 10]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2982) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2982) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2415) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2415)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2982) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2977) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2415) (fg_km2_d2 hn hn1_1 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2977)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2982) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2982) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2415) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2415)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2437) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2416) (fg_km2_d2 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2437) (fg_km2_d2 hn hn1_1 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2416)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2836) (fg_km2_d2 hn hn0_1 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2427) (fg_km2_d2 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2836) (fg_km2_d2 hn hn1_1 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2427)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2431) (fg_km2_d2 hn hn0_1 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2411) (fg_km2_d2 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2431) (fg_km2_d2 hn hn1_1 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2411)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2832) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2977) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2989) (fg_km2_d2 hn hn1_2 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2977)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2845) (fg_km2_d2 hn hn0_2 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2980) (fg_km2_d2 hn hn1_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2845) (fg_km2_d2 hn hn1_2 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2980)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2437) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2416) (fg_km2_d2 hn hn1_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2437) (fg_km2_d2 hn hn1_2 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2416)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2836) (fg_km2_d2 hn hn0_2 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2427) (fg_km2_d2 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2836) (fg_km2_d2 hn hn1_2 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2427)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2431) (fg_km2_d2 hn hn0_2 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2411) (fg_km2_d2 hn hn1_2 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2431) (fg_km2_d2 hn hn1_2 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2411)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2845) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2980) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2977) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2977)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2437) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2416) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2977) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2977)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2836) (fg_km2_d2 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2427) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2977) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2977)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2431) (fg_km2_d2 hn hn0_3 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2411) (fg_km2_d2 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2431) (fg_km2_d2 hn hn1_3 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2411)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2437) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2416) (fg_km2_d2 hn hn1_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2437) (fg_km2_d2 hn hn1_4 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2416)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2836) (fg_km2_d2 hn hn0_4 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2427) (fg_km2_d2 hn hn1_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2836) (fg_km2_d2 hn hn1_4 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2427)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2431) (fg_km2_d2 hn hn0_4 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2411) (fg_km2_d2 hn hn1_4 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2431) (fg_km2_d2 hn hn1_4 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2411)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2836) (fg_km2_d2 hn hn0_5 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2427) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2836) (fg_km2_d2 hn hn1_5 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2427)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2431) (fg_km2_d2 hn hn0_5 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2411) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2431) (fg_km2_d2 hn hn1_5 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2411)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2431) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2411) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2431) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2411)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_2991 : FcLB (evalCNF [[2], [1, 9], [5, 9], [5, 10]]) 5 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_397

theorem s_COVER_M8_2992 : FcLB (evalCNF [[1, 9], [2, 3], [5, 9], [5, 10], [1, 2, 10]]) 7 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_2991 s_COVER_M8_5

theorem s_COVER_M8_2993 : FcLB (evalCNF [[1, 9], [2, 3], [5, 10], [1, 2, 10], [4, 5, 9]]) 9 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_2992 s_COVER_M8_2844

theorem s_COVER_M8_2994 : FcLB (evalCNF [[1, 9], [2, 3], [5, 10], [1, 2, 10], [3, 4, 8], [4, 5, 9]]) 11 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_2990 s_COVER_M8_2993

theorem s_COVER_M8_2995 : FcLB (evalCNF [[7], [1, 9], [2, 3], [5, 10], [1, 2, 10], [3, 4, 8], [4, 5, 9]]) 12 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2994

theorem s_COVER_M8_2996 : FcLB (evalCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]]) 11 :=
  have hn : isNormCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] = true := rfl
  have hr0_1 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] 1 false = [[2], [9], [3, 8], [5, 6], [6, 7], [7, 8]] := rfl
  have hn0_1 : isNormCNF [[2], [9], [3, 8], [5, 6], [6, 7], [7, 8]] = true := rfl
  have hr1_1 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] 1 true = [[2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] := rfl
  have hn1_1 : isNormCNF [[2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] = true := rfl
  have hr0_2 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] 2 false = [[1], [3], [5, 6], [5, 9], [6, 7], [7, 8]] := rfl
  have hn0_2 : isNormCNF [[1], [3], [5, 6], [5, 9], [6, 7], [7, 8]] = true := rfl
  have hr1_2 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] 2 true = [[1, 9], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] := rfl
  have hr0_3 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] 3 false = [[2], [8], [1, 9], [5, 6], [5, 9], [6, 7]] := rfl
  have hn0_3 : isNormCNF [[2], [8], [1, 9], [5, 6], [5, 9], [6, 7]] = true := rfl
  have hr1_3 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] 3 true = [[1, 2], [1, 9], [5, 6], [5, 9], [6, 7], [7, 8]] := rfl
  have hn1_3 : isNormCNF [[1, 2], [1, 9], [5, 6], [5, 9], [6, 7], [7, 8]] = true := rfl
  have hr0_5 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] 5 false = [[6], [9], [1, 2], [2, 3], [3, 8], [7, 8]] := rfl
  have hn0_5 : isNormCNF [[6], [9], [1, 2], [2, 3], [3, 8], [7, 8]] = true := rfl
  have hr1_5 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] 5 true = [[1, 2], [1, 9], [2, 3], [3, 8], [6, 7], [7, 8]] := rfl
  have hn1_5 : isNormCNF [[1, 2], [1, 9], [2, 3], [3, 8], [6, 7], [7, 8]] = true := rfl
  have hr0_6 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] 6 false = [[5], [7], [1, 2], [1, 9], [2, 3], [3, 8]] := rfl
  have hn0_6 : isNormCNF [[5], [7], [1, 2], [1, 9], [2, 3], [3, 8]] = true := rfl
  have hr1_6 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] 6 true = [[1, 2], [1, 9], [2, 3], [3, 8], [5, 9], [7, 8]] := rfl
  have hn1_6 : isNormCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 9], [7, 8]] = true := rfl
  have hr0_7 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] 7 false = [[6], [8], [1, 2], [1, 9], [2, 3], [5, 9]] := rfl
  have hn0_7 : isNormCNF [[6], [8], [1, 2], [1, 9], [2, 3], [5, 9]] = true := rfl
  have hr1_7 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] 7 true = [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9]] := rfl
  have hn1_7 : isNormCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9]] = true := rfl
  have hr0_8 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] 8 false = [[3], [7], [1, 2], [1, 9], [5, 6], [5, 9]] := rfl
  have hn0_8 : isNormCNF [[3], [7], [1, 2], [1, 9], [5, 6], [5, 9]] = true := rfl
  have hr1_8 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] 8 true = [[1, 2], [1, 9], [2, 3], [5, 6], [5, 9], [6, 7]] := rfl
  have hn1_8 : isNormCNF [[1, 2], [1, 9], [2, 3], [5, 6], [5, 9], [6, 7]] = true := rfl
  have hr0_9 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] 9 false = [[1], [5], [2, 3], [3, 8], [6, 7], [7, 8]] := rfl
  have hn0_9 : isNormCNF [[1], [5], [2, 3], [3, 8], [6, 7], [7, 8]] = true := rfl
  have hr1_9 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] 9 true = [[1, 2], [2, 3], [3, 8], [5, 6], [6, 7], [7, 8]] := rfl
  have hn1_9 : isNormCNF [[1, 2], [2, 3], [3, 8], [5, 6], [6, 7], [7, 8]] = true := rfl
  cnf_first_gate (vs := [1, 2, 3, 5, 6, 7, 8, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_2 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_582 rfl (le_of_ble rfl) s_COVER_M8_572) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_572) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1042) (fg_km2_d2 hn hn1_1 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_572)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1062 rfl (le_of_ble rfl) s_COVER_M8_1042) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1034) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1042) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1042)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1062 rfl (le_of_ble rfl) s_COVER_M8_1042) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1038) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1042) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1042)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1062 rfl (le_of_ble rfl) s_COVER_M8_1042) (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_567) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1042) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1042)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1062 rfl (le_of_ble rfl) s_COVER_M8_1042) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1049) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1042) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1042)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1060 rfl (le_of_ble rfl) s_COVER_M8_1045) (fg_km2_d2 hn hn0_1 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1045) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1042) (fg_km2_d2 hn hn1_1 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1045)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1062 rfl (le_of_ble rfl) s_COVER_M8_1042) (fg_km2_d2 hn hn0_1 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1054) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1042) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1042)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_582 rfl (le_of_ble rfl) s_COVER_M8_572) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1034) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_572) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_572)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_582 rfl (le_of_ble rfl) s_COVER_M8_572) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1038) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_572) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_572)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_582 rfl (le_of_ble rfl) s_COVER_M8_572) (fg_km2_d2 hn hn0_2 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_567) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_572) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_572)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_582 rfl (le_of_ble rfl) s_COVER_M8_572) (fg_km2_d2 hn hn0_2 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1049) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_572) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_572)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_582 rfl (le_of_ble rfl) s_COVER_M8_572) (fg_km2_d2 hn hn0_2 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1045) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_572) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_572)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_582 rfl (le_of_ble rfl) s_COVER_M8_572) (fg_km2_d2 hn hn0_2 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1054) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_572) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_572)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1312 rfl (le_of_ble rfl) s_COVER_M8_1034) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1038) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1034) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1034)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_574 rfl (le_of_ble rfl) s_COVER_M8_567) (fg_km2_d2 hn hn0_3 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_567) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1034) (fg_km2_d2 hn hn1_3 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_567)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1312 rfl (le_of_ble rfl) s_COVER_M8_1034) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1049) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1034) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1034)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1060 rfl (le_of_ble rfl) s_COVER_M8_1045) (fg_km2_d2 hn hn0_3 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1045) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1034) (fg_km2_d2 hn hn1_3 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1045)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1087 rfl (le_of_ble rfl) s_COVER_M8_1054) (fg_km2_d2 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1054) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1034) (fg_km2_d2 hn hn1_3 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1054)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_574 rfl (le_of_ble rfl) s_COVER_M8_567) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_567) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1038) (fg_km2_d2 hn hn1_5 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_567)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1310 rfl (le_of_ble rfl) s_COVER_M8_1038) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1049) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1038) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1038)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1060 rfl (le_of_ble rfl) s_COVER_M8_1045) (fg_km2_d2 hn hn0_5 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1045) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1038) (fg_km2_d2 hn hn1_5 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1045)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1087 rfl (le_of_ble rfl) s_COVER_M8_1054) (fg_km2_d2 hn hn0_5 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1054) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1038) (fg_km2_d2 hn hn1_5 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1054)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_574 rfl (le_of_ble rfl) s_COVER_M8_567) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1049) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_567) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_567)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1060 rfl (le_of_ble rfl) s_COVER_M8_1045) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1045) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_567) (fg_km2_d2 hn hn1_6 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1045)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_574 rfl (le_of_ble rfl) s_COVER_M8_567) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1054) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_567) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_567)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_7 hr0_7 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1060 rfl (le_of_ble rfl) s_COVER_M8_1045) (fg_km2_d2 hn hn0_7 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1045) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1049) (fg_km2_d2 hn hn1_7 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1045)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_7 hr0_7 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1087 rfl (le_of_ble rfl) s_COVER_M8_1054) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1054) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1049) (fg_km2_d2 hn hn1_7 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1054)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1060 rfl (le_of_ble rfl) s_COVER_M8_1045) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1054) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1045) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1045)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_2997 : FcLB (evalCNF [[1, 9], [2, 3], [3, 8], [5, 9], [6, 7], [7, 8], [1, 2, 10], [5, 6, 10]]) 12 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2996

theorem s_COVER_M8_2998 : FcLB (evalCNF [[2, 3], [2, 10], [3, 8], [6, 7], [7, 8], [5, 6, 10]]) 9 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_618

theorem s_COVER_M8_2999 : FcLB (evalCNF [[2, 3], [2, 10], [6, 7], [7, 8], [3, 4, 8], [5, 6, 10]]) 10 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2998

end FcKernel.Certs
