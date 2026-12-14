import FcKernel.CertHelpers
import FcKernel.Certs.M8_rng_p_c0
import FcKernel.Certs.M8_rng_p_c1
import FcKernel.Certs.M8_rng_p_c2
import FcKernel.Certs.M8_rng_p_c3
import FcKernel.Certs.M8_rng_p_c4
import FcKernel.Certs.M8_rng_p_c5
import FcKernel.Certs.M8_rng_p_c6
import FcKernel.Certs.M8_rng_p_c7
import FcKernel.Certs.M8_rng_p_c8
import FcKernel.Certs.M8_rng_p_c9
import FcKernel.Certs.M8_rng_p_c10

namespace FcKernel.Certs

theorem s_M8_rng_p_2750 : FcLB (evalCNF [[18], [9, 16], [11, 12], [13, 17], [12, 13, 16]]) 8 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1287

theorem s_M8_rng_p_2751 : FcLB (evalCNF [[9, 16], [11, 12], [11, 18], [13, 17], [12, 13, 16]]) 8 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1287

theorem s_M8_rng_p_2752 : FcLB (evalCNF [[9, 16], [11, 12], [11, 18], [13, 17], [15, 18], [12, 13, 16]]) 10 :=
  cnf_split2 (v := 15) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_2750 s_M8_rng_p_2751

theorem s_M8_rng_p_2753 : FcLB (evalCNF [[0, 15], [9, 16], [11, 12], [11, 18], [13, 17], [15, 18], [12, 13, 16]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2752

theorem s_M8_rng_p_2754 : FcLB (evalCNF [[11, 12], [11, 18], [12, 13], [13, 14], [14, 18]]) 7 :=
  have hn : isNormCNF [[11, 12], [11, 18], [12, 13], [13, 14], [14, 18]] = true := rfl
  have hr0_11 : restrictCNF [[11, 12], [11, 18], [12, 13], [13, 14], [14, 18]] 11 false = [[12], [18], [13, 14]] := rfl
  have hn0_11 : isNormCNF [[12], [18], [13, 14]] = true := rfl
  have hr1_11 : restrictCNF [[11, 12], [11, 18], [12, 13], [13, 14], [14, 18]] 11 true = [[12, 13], [13, 14], [14, 18]] := rfl
  have hn1_11 : isNormCNF [[12, 13], [13, 14], [14, 18]] = true := rfl
  have hr0_12 : restrictCNF [[11, 12], [11, 18], [12, 13], [13, 14], [14, 18]] 12 false = [[11], [13], [14, 18]] := rfl
  have hn0_12 : isNormCNF [[11], [13], [14, 18]] = true := rfl
  have hr1_12 : restrictCNF [[11, 12], [11, 18], [12, 13], [13, 14], [14, 18]] 12 true = [[11, 18], [13, 14], [14, 18]] := rfl
  have hn1_12 : isNormCNF [[11, 18], [13, 14], [14, 18]] = true := rfl
  have hr0_13 : restrictCNF [[11, 12], [11, 18], [12, 13], [13, 14], [14, 18]] 13 false = [[12], [14], [11, 18]] := rfl
  have hn0_13 : isNormCNF [[12], [14], [11, 18]] = true := rfl
  have hr1_13 : restrictCNF [[11, 12], [11, 18], [12, 13], [13, 14], [14, 18]] 13 true = [[11, 12], [11, 18], [14, 18]] := rfl
  have hn1_13 : isNormCNF [[11, 12], [11, 18], [14, 18]] = true := rfl
  have hr0_14 : restrictCNF [[11, 12], [11, 18], [12, 13], [13, 14], [14, 18]] 14 false = [[13], [18], [11, 12]] := rfl
  have hn0_14 : isNormCNF [[13], [18], [11, 12]] = true := rfl
  have hr1_14 : restrictCNF [[11, 12], [11, 18], [12, 13], [13, 14], [14, 18]] 14 true = [[11, 12], [11, 18], [12, 13]] := rfl
  have hr0_18 : restrictCNF [[11, 12], [11, 18], [12, 13], [13, 14], [14, 18]] 18 false = [[11], [14], [12, 13]] := rfl
  have hn0_18 : isNormCNF [[11], [14], [12, 13]] = true := rfl
  have hr1_18 : restrictCNF [[11, 12], [11, 18], [12, 13], [13, 14], [14, 18]] 18 true = [[11, 12], [12, 13], [13, 14]] := rfl
  have hn1_18 : isNormCNF [[11, 12], [12, 13], [13, 14]] = true := rfl
  cnf_first_gate (vs := [11, 12, 13, 14, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_481 rfl (le_of_ble rfl) s_M8_rng_p_478) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_478) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_476) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_478)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_483 rfl (le_of_ble rfl) s_M8_rng_p_476) (fg_km2_d2 hn hn0_11 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2084) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_476) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_476)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2552 rfl (le_of_ble rfl) s_M8_rng_p_2551) (fg_km2_d2 hn hn0_11 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2551) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_476) (fg_km2_d2 hn hn1_11 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2551)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2553 rfl (le_of_ble rfl) s_M8_rng_p_479) (fg_km2_d2 hn hn0_11 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_479) (fg_km1_d2 hn hn0_18 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_476) (fg_km2_d2 hn hn1_11 hr1_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_479)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_481 rfl (le_of_ble rfl) s_M8_rng_p_478) (fg_km2_d2 hn hn0_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2084) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_478) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_478)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2552 rfl (le_of_ble rfl) s_M8_rng_p_2551) (fg_km2_d2 hn hn0_12 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2551) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_478) (fg_km2_d2 hn hn1_12 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2551)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_12 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_481 rfl (le_of_ble rfl) s_M8_rng_p_478) (fg_km2_d2 hn hn0_12 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_479) (fg_km1_d2 hn hn0_18 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_478) (fg_km1_d2 hn hn1_18 hr1_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_478)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2552 rfl (le_of_ble rfl) s_M8_rng_p_2551) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2551) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2084) (fg_km2_d2 hn hn1_13 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2551)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2553 rfl (le_of_ble rfl) s_M8_rng_p_479) (fg_km2_d2 hn hn0_13 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_479) (fg_km1_d2 hn hn0_18 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2084) (fg_km2_d2 hn hn1_13 hr1_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_479)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_14 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2552 rfl (le_of_ble rfl) s_M8_rng_p_2551) (fg_km2_d2 hn hn0_14 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_479) (fg_km1_d2 hn hn0_18 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2551) (fg_km1_d2 hn hn1_18 hr1_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2551)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_M8_rng_p_2755 : FcLB (evalCNF [[11, 12], [11, 18], [13, 14], [14, 18], [12, 13, 16]]) 8 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2754

theorem s_M8_rng_p_2756 : FcLB (evalCNF [[11, 12], [11, 18], [14, 18], [12, 13, 16], [13, 14, 17]]) 9 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2755

theorem s_M8_rng_p_2757 : FcLB (evalCNF [[9, 16], [11, 12], [11, 18], [14, 18], [12, 13, 16], [13, 14, 17]]) 10 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2756

theorem s_M8_rng_p_2758 : FcLB (evalCNF [[0], [9, 16], [11, 12], [11, 18], [14, 18], [12, 13, 16], [13, 14, 17]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2757

theorem s_M8_rng_p_2759 : FcLB (evalCNF [[0, 15], [14, 17], [14, 15, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_2760 : FcLB (evalCNF [[14], [0, 15]]) 2 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_695

theorem s_M8_rng_p_2761 : FcLB (evalCNF [[0, 15], [14, 17]]) 3 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2760

theorem s_M8_rng_p_2762 : FcLB (evalCNF [[18], [0, 15], [14, 17]]) 4 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2761

theorem s_M8_rng_p_2763 : FcLB (evalCNF [[0, 15], [11, 18], [14, 17], [14, 15, 18]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 11) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_2647 s_M8_rng_p_2759 s_M8_rng_p_2649 s_M8_rng_p_2762 s_M8_rng_p_2653

theorem s_M8_rng_p_2764 : FcLB (evalCNF [[12], [0, 15], [11, 18], [14, 17], [14, 15, 18]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2763

theorem s_M8_rng_p_2765 : FcLB (evalCNF [[0, 15], [11, 12], [11, 18], [14, 17], [14, 15, 18]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2763

theorem s_M8_rng_p_2766 : FcLB (evalCNF [[0, 15], [11, 12], [11, 18], [12, 16], [14, 17], [14, 15, 18]]) 10 :=
  cnf_split2 (v := 16) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_2764 s_M8_rng_p_2765

theorem s_M8_rng_p_2767 : FcLB (evalCNF [[0, 15], [9, 16], [11, 12], [11, 18], [12, 16], [14, 17], [14, 15, 18]]) 11 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2766

theorem s_M8_rng_p_2768 : FcLB (evalCNF [[9, 16], [11, 12], [11, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]]) 11 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2642

theorem s_M8_rng_p_2769 : FcLB (evalCNF [[0, 15], [11, 12], [11, 18], [12, 13], [15, 18]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_2671 s_M8_rng_p_2672

theorem s_M8_rng_p_2770 : FcLB (evalCNF [[0, 15], [11, 12], [11, 18], [12, 13], [14, 15, 18]]) 8 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2769

theorem s_M8_rng_p_2771 : FcLB (evalCNF [[0, 15], [11, 12], [11, 18], [12, 13, 16], [14, 15, 18]]) 9 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2770

theorem s_M8_rng_p_2772 : FcLB (evalCNF [[0, 15], [9, 16], [11, 12], [11, 18], [12, 13, 16], [14, 15, 18]]) 10 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2771

theorem s_M8_rng_p_2773 : FcLB (evalCNF [[0, 15], [11, 12], [11, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2635

theorem s_M8_rng_p_2774 : FcLB (evalCNF [[0, 15], [9, 16], [13, 16], [13, 14, 17], [14, 15, 18]]) 9 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2741

theorem s_M8_rng_p_2775 : FcLB (evalCNF [[11], [0, 15], [9, 16], [13, 16], [13, 14, 17], [14, 15, 18]]) 10 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2774

theorem s_M8_rng_p_2776 : FcLB (evalCNF [[11, 12], [11, 18], [12, 13], [13, 14], [14, 18]]) 7 :=
  have hn : isNormCNF [[11, 12], [11, 18], [12, 13], [13, 14], [14, 18]] = true := rfl
  have hr0_11 : restrictCNF [[11, 12], [11, 18], [12, 13], [13, 14], [14, 18]] 11 false = [[12], [18], [13, 14]] := rfl
  have hn0_11 : isNormCNF [[12], [18], [13, 14]] = true := rfl
  have hr1_11 : restrictCNF [[11, 12], [11, 18], [12, 13], [13, 14], [14, 18]] 11 true = [[12, 13], [13, 14], [14, 18]] := rfl
  have hn1_11 : isNormCNF [[12, 13], [13, 14], [14, 18]] = true := rfl
  have hr0_12 : restrictCNF [[11, 12], [11, 18], [12, 13], [13, 14], [14, 18]] 12 false = [[11], [13], [14, 18]] := rfl
  have hn0_12 : isNormCNF [[11], [13], [14, 18]] = true := rfl
  have hr1_12 : restrictCNF [[11, 12], [11, 18], [12, 13], [13, 14], [14, 18]] 12 true = [[11, 18], [13, 14], [14, 18]] := rfl
  have hn1_12 : isNormCNF [[11, 18], [13, 14], [14, 18]] = true := rfl
  have hr0_13 : restrictCNF [[11, 12], [11, 18], [12, 13], [13, 14], [14, 18]] 13 false = [[12], [14], [11, 18]] := rfl
  have hn0_13 : isNormCNF [[12], [14], [11, 18]] = true := rfl
  have hr1_13 : restrictCNF [[11, 12], [11, 18], [12, 13], [13, 14], [14, 18]] 13 true = [[11, 12], [11, 18], [14, 18]] := rfl
  have hr0_14 : restrictCNF [[11, 12], [11, 18], [12, 13], [13, 14], [14, 18]] 14 false = [[13], [18], [11, 12]] := rfl
  have hn0_14 : isNormCNF [[13], [18], [11, 12]] = true := rfl
  have hr1_14 : restrictCNF [[11, 12], [11, 18], [12, 13], [13, 14], [14, 18]] 14 true = [[11, 12], [11, 18], [12, 13]] := rfl
  have hn1_14 : isNormCNF [[11, 12], [11, 18], [12, 13]] = true := rfl
  have hr0_18 : restrictCNF [[11, 12], [11, 18], [12, 13], [13, 14], [14, 18]] 18 false = [[11], [14], [12, 13]] := rfl
  have hn0_18 : isNormCNF [[11], [14], [12, 13]] = true := rfl
  have hr1_18 : restrictCNF [[11, 12], [11, 18], [12, 13], [13, 14], [14, 18]] 18 true = [[11, 12], [12, 13], [13, 14]] := rfl
  have hn1_18 : isNormCNF [[11, 12], [12, 13], [13, 14]] = true := rfl
  cnf_first_gate (vs := [11, 12, 13, 14, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2445 rfl (le_of_ble rfl) s_M8_rng_p_2440) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2440) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2441) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2440)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2444 rfl (le_of_ble rfl) s_M8_rng_p_2084) (fg_km2_d2 hn hn0_11 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2084) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2441) (fg_km2_d2 hn hn1_11 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2084)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2442 rfl (le_of_ble rfl) s_M8_rng_p_2441) (fg_km2_d2 hn hn0_11 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2551) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2441) (fg_km1_d2 hn hn1_14 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2441)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2443 rfl (le_of_ble rfl) s_M8_rng_p_522) (fg_km2_d2 hn hn0_11 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_522) (fg_km1_d2 hn hn0_18 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2441) (fg_km2_d2 hn hn1_11 hr1_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_522)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2444 rfl (le_of_ble rfl) s_M8_rng_p_2084) (fg_km2_d2 hn hn0_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2084) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2440) (fg_km2_d2 hn hn1_12 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2084)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2445 rfl (le_of_ble rfl) s_M8_rng_p_2440) (fg_km2_d2 hn hn0_12 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2551) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2440) (fg_km1_d2 hn hn1_14 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2440)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2443 rfl (le_of_ble rfl) s_M8_rng_p_522) (fg_km2_d2 hn hn0_12 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_522) (fg_km1_d2 hn hn0_18 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2440) (fg_km2_d2 hn hn1_12 hr1_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_522)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2444 rfl (le_of_ble rfl) s_M8_rng_p_2084) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2551) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2084) (fg_km1_d2 hn hn1_14 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2084)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_13 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2444 rfl (le_of_ble rfl) s_M8_rng_p_2084) (fg_km2_d2 hn hn0_13 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_522) (fg_km1_d2 hn hn0_18 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2084) (fg_km1_d2 hn hn1_18 hr1_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2084)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_14 hr0_14 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2443 rfl (le_of_ble rfl) s_M8_rng_p_522) (fg_km2_d2 hn hn0_14 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_522) (fg_km1_d2 hn hn0_18 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2551) (fg_km2_d2 hn hn1_14 hr1_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_522)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_M8_rng_p_2777 : FcLB (evalCNF [[11, 12], [11, 18], [12, 13], [13, 14], [14, 15, 18]]) 8 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2776

theorem s_M8_rng_p_2778 : FcLB (evalCNF [[11, 12], [11, 18], [12, 13], [13, 14, 17], [14, 15, 18]]) 9 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2777

theorem s_M8_rng_p_2779 : FcLB (evalCNF [[0, 15], [11, 12], [11, 18], [12, 13], [13, 14, 17], [14, 15, 18]]) 10 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2778

theorem s_M8_rng_p_2780 : FcLB (evalCNF [[9], [0, 15], [11, 12], [11, 18], [12, 13], [13, 14, 17], [14, 15, 18]]) 11 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2779

theorem s_M8_rng_p_2781 : FcLB (evalCNF [[0, 15], [13, 14], [14, 15]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_2782 : FcLB (evalCNF [[16], [0, 15], [13, 14], [14, 15]]) 5 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2781

theorem s_M8_rng_p_2783 : FcLB (evalCNF [[0, 15], [13, 14], [13, 16], [14, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_2784 : FcLB (evalCNF [[0, 15], [9, 16], [13, 14], [13, 16], [14, 15]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_2782 s_M8_rng_p_2783

theorem s_M8_rng_p_2785 : FcLB (evalCNF [[0, 15], [9, 16], [13, 14], [14, 15], [12, 13, 16]]) 8 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2784

theorem s_M8_rng_p_2786 : FcLB (evalCNF [[0, 15], [9, 16], [14, 15], [12, 13, 16], [13, 14, 17]]) 9 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2785

theorem s_M8_rng_p_2787 : FcLB (evalCNF [[11], [0, 15], [9, 16], [14, 15], [12, 13, 16], [13, 14, 17]]) 10 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2786

theorem s_M8_rng_p_2788 : FcLB (evalCNF [[0, 15], [14, 17], [14, 15, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_2789 : FcLB (evalCNF [[0, 15], [11, 18]]) 3 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1722

theorem s_M8_rng_p_2790 : FcLB (evalCNF [[14], [0, 15], [11, 18]]) 4 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2789

theorem s_M8_rng_p_2791 : FcLB (evalCNF [[0, 15], [14, 17]]) 3 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1725

theorem s_M8_rng_p_2792 : FcLB (evalCNF [[18], [0, 15], [14, 17]]) 4 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2791

theorem s_M8_rng_p_2793 : FcLB (evalCNF [[18], [0, 15]]) 2 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_841

theorem s_M8_rng_p_2794 : FcLB (evalCNF [[14], [18], [0, 15]]) 3 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2793

theorem s_M8_rng_p_2795 : FcLB (evalCNF [[0, 15], [11, 18], [14, 17], [14, 15, 18]]) 7 :=
  cnf_f1_pair_cc (v1 := 17) (v2 := 11) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_835 s_M8_rng_p_2788 s_M8_rng_p_2790 s_M8_rng_p_2792 s_M8_rng_p_2794

theorem s_M8_rng_p_2796 : FcLB (evalCNF [[0, 15], [11, 12], [11, 18], [14, 17], [14, 15, 18]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2795

theorem s_M8_rng_p_2797 : FcLB (evalCNF [[0, 15], [11, 12], [11, 18], [13, 14, 17], [14, 15, 18]]) 9 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2796

theorem s_M8_rng_p_2798 : FcLB (evalCNF [[16], [0, 15], [11, 12], [11, 18], [13, 14, 17], [14, 15, 18]]) 10 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2797

theorem s_M8_rng_p_2799 : FcLB (evalCNF [[9, 16], [11, 12], [11, 18], [12, 13, 16], [13, 14, 17]]) 9 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2751

theorem s_M8_rng_p_2800 : FcLB (evalCNF [[15], [9, 16], [11, 12], [11, 18], [12, 13, 16], [13, 14, 17]]) 10 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2799

theorem s_M8_rng_p_2801 : FcLB (evalCNF [[0, 15], [11, 12], [11, 18], [13, 14], [12, 13, 16], [14, 15, 18]]) 10 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_591

theorem s_M8_rng_p_2802 : FcLB (evalCNF [[0, 15], [9, 16], [11, 12], [11, 18], [13, 14], [12, 13, 16], [14, 15, 18]]) 11 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2801

set_option maxHeartbeats 4000000 in
theorem s_M8_rng_p_2803 : FcLB (evalCNF [[0, 15], [9, 16], [11, 12], [11, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]]) 13 :=
  have hn : isNormCNF [[0, 15], [9, 16], [11, 12], [11, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]] = true := rfl
  have hr0_0 : restrictCNF [[0, 15], [9, 16], [11, 12], [11, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 0 false = [[15], [9, 16], [11, 12], [11, 18], [12, 13, 16], [13, 14, 17]] := rfl
  have hn0_0 : isNormCNF [[15], [9, 16], [11, 12], [11, 18], [12, 13, 16], [13, 14, 17]] = true := rfl
  have hr1_0 : restrictCNF [[0, 15], [9, 16], [11, 12], [11, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 0 true = [[9, 16], [11, 12], [11, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]] := rfl
  have hn1_0 : isNormCNF [[9, 16], [11, 12], [11, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]] = true := rfl
  have hr0_9 : restrictCNF [[0, 15], [9, 16], [11, 12], [11, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 9 false = [[16], [0, 15], [11, 12], [11, 18], [13, 14, 17], [14, 15, 18]] := rfl
  have hn0_9 : isNormCNF [[16], [0, 15], [11, 12], [11, 18], [13, 14, 17], [14, 15, 18]] = true := rfl
  have hr1_9 : restrictCNF [[0, 15], [9, 16], [11, 12], [11, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 9 true = [[0, 15], [11, 12], [11, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]] := rfl
  have hn1_9 : isNormCNF [[0, 15], [11, 12], [11, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]] = true := rfl
  have hr0_11 : restrictCNF [[0, 15], [9, 16], [11, 12], [11, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 11 false = [[12], [18], [0, 15], [9, 16], [13, 14, 17]] := rfl
  have hn0_11 : isNormCNF [[12], [18], [0, 15], [9, 16], [13, 14, 17]] = true := rfl
  have hr1_11 : restrictCNF [[0, 15], [9, 16], [11, 12], [11, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 11 true = [[0, 15], [9, 16], [12, 13, 16], [13, 14, 17], [14, 15, 18]] := rfl
  have hn1_11 : isNormCNF [[0, 15], [9, 16], [12, 13, 16], [13, 14, 17], [14, 15, 18]] = true := rfl
  have hr0_12 : restrictCNF [[0, 15], [9, 16], [11, 12], [11, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 12 false = [[11], [0, 15], [9, 16], [13, 16], [13, 14, 17], [14, 15, 18]] := rfl
  have hn0_12 : isNormCNF [[11], [0, 15], [9, 16], [13, 16], [13, 14, 17], [14, 15, 18]] = true := rfl
  have hr1_12 : restrictCNF [[0, 15], [9, 16], [11, 12], [11, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 12 true = [[0, 15], [9, 16], [11, 18], [13, 14, 17], [14, 15, 18]] := rfl
  have hn1_12 : isNormCNF [[0, 15], [9, 16], [11, 18], [13, 14, 17], [14, 15, 18]] = true := rfl
  have hr0_13 : restrictCNF [[0, 15], [9, 16], [11, 12], [11, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 13 false = [[0, 15], [9, 16], [11, 12], [11, 18], [12, 16], [14, 17], [14, 15, 18]] := rfl
  have hn0_13 : isNormCNF [[0, 15], [9, 16], [11, 12], [11, 18], [12, 16], [14, 17], [14, 15, 18]] = true := rfl
  have hr1_13 : restrictCNF [[0, 15], [9, 16], [11, 12], [11, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 13 true = [[0, 15], [9, 16], [11, 12], [11, 18], [14, 15, 18]] := rfl
  have hn1_13 : isNormCNF [[0, 15], [9, 16], [11, 12], [11, 18], [14, 15, 18]] = true := rfl
  have hr0_14 : restrictCNF [[0, 15], [9, 16], [11, 12], [11, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 14 false = [[0, 15], [9, 16], [11, 12], [11, 18], [13, 17], [15, 18], [12, 13, 16]] := rfl
  have hn0_14 : isNormCNF [[0, 15], [9, 16], [11, 12], [11, 18], [13, 17], [15, 18], [12, 13, 16]] = true := rfl
  have hr1_14 : restrictCNF [[0, 15], [9, 16], [11, 12], [11, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 14 true = [[0, 15], [9, 16], [11, 12], [11, 18], [12, 13, 16]] := rfl
  have hn1_14 : isNormCNF [[0, 15], [9, 16], [11, 12], [11, 18], [12, 13, 16]] = true := rfl
  have hr0_15 : restrictCNF [[0, 15], [9, 16], [11, 12], [11, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 15 false = [[0], [9, 16], [11, 12], [11, 18], [14, 18], [12, 13, 16], [13, 14, 17]] := rfl
  have hn0_15 : isNormCNF [[0], [9, 16], [11, 12], [11, 18], [14, 18], [12, 13, 16], [13, 14, 17]] = true := rfl
  have hr1_15 : restrictCNF [[0, 15], [9, 16], [11, 12], [11, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 15 true = [[9, 16], [11, 12], [11, 18], [12, 13, 16], [13, 14, 17]] := rfl
  have hn1_15 : isNormCNF [[9, 16], [11, 12], [11, 18], [12, 13, 16], [13, 14, 17]] = true := rfl
  have hr0_16 : restrictCNF [[0, 15], [9, 16], [11, 12], [11, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 16 false = [[9], [0, 15], [11, 12], [11, 18], [12, 13], [13, 14, 17], [14, 15, 18]] := rfl
  have hn0_16 : isNormCNF [[9], [0, 15], [11, 12], [11, 18], [12, 13], [13, 14, 17], [14, 15, 18]] = true := rfl
  have hr1_16 : restrictCNF [[0, 15], [9, 16], [11, 12], [11, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 16 true = [[0, 15], [11, 12], [11, 18], [13, 14, 17], [14, 15, 18]] := rfl
  have hn1_16 : isNormCNF [[0, 15], [11, 12], [11, 18], [13, 14, 17], [14, 15, 18]] = true := rfl
  have hr0_17 : restrictCNF [[0, 15], [9, 16], [11, 12], [11, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 17 false = [[0, 15], [9, 16], [11, 12], [11, 18], [13, 14], [12, 13, 16], [14, 15, 18]] := rfl
  have hn0_17 : isNormCNF [[0, 15], [9, 16], [11, 12], [11, 18], [13, 14], [12, 13, 16], [14, 15, 18]] = true := rfl
  have hr1_17 : restrictCNF [[0, 15], [9, 16], [11, 12], [11, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 17 true = [[0, 15], [9, 16], [11, 12], [11, 18], [12, 13, 16], [14, 15, 18]] := rfl
  have hn1_17 : isNormCNF [[0, 15], [9, 16], [11, 12], [11, 18], [12, 13, 16], [14, 15, 18]] = true := rfl
  have hr0_18 : restrictCNF [[0, 15], [9, 16], [11, 12], [11, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 18 false = [[11], [0, 15], [9, 16], [14, 15], [12, 13, 16], [13, 14, 17]] := rfl
  have hr1_18 : restrictCNF [[0, 15], [9, 16], [11, 12], [11, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 18 true = [[0, 15], [9, 16], [11, 12], [12, 13, 16], [13, 14, 17]] := rfl
  cnf_first_gate (vs := [0, 9, 11, 12, 13, 14, 15, 16, 17, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_2800) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_2800) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_2768) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_2768)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2800) (fg_km2_d2 hn hn0_0 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2743) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2768) (fg_km2_d2 hn hn1_0 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2743)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2800) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2800) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2768) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2768)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2800) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2800) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2768) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2768)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2800) (fg_km1_d2 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2800) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2768) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2768)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2758) (fg_km4 hn hn0_0 hr0_0 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2758) (fg_km2_d2 hn hn1_0 hr1_0 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2758) (fg_km1_d1 hn hr1_0 rfl (le_of_ble rfl) s_M8_rng_p_2768)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_0 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2800) (fg_km1_d2 hn hn1_16 hr0_0 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2800) (fg_km1_d2 hn hn0_16 hr1_0 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2768) (fg_km1_d2 hn hn1_16 hr1_0 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2768)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_0 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2800) (fg_km1_d2 hn hn1_17 hr0_0 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2800) (fg_km1_d2 hn hn0_17 hr1_0 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2768) (fg_km1_d2 hn hn1_17 hr1_0 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2768)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2787) (fg_km2_d2 hn hn0_0 hr0_0 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2749) (fg_km2_d2 hn hn1_0 hr1_0 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2787) (fg_km2_d2 hn hn1_0 hr1_0 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2749)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2798) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2743) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2773) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2743)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2798) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2798) (fg_km1_d2 hn hn0_12 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2773) (fg_km1_d2 hn hn1_12 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2773)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2767) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2798) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2767) (fg_km1_d2 hn hn1_13 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2773)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2753) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2798) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2753) (fg_km1_d2 hn hn1_14 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2773)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2758) (fg_km1_d2 hn hn1_15 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2798) (fg_km2_d2 hn hn1_9 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2758) (fg_km1_d2 hn hn1_15 hr1_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2773)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2798) (fg_km4 hn hn0_9 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2780) (fg_km1_d2 hn hn0_16 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2773) (fg_km1_d1 hn hr1_9 rfl (le_of_ble rfl) s_M8_rng_p_2773)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2802) (fg_km2_d2 hn hn0_9 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2772) (fg_km2_d2 hn hn1_9 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2802) (fg_km2_d2 hn hn1_9 hr1_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2772)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2787) (fg_km2_d2 hn hn0_9 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2749) (fg_km2_d2 hn hn1_9 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2787) (fg_km2_d2 hn hn1_9 hr1_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2749)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2775) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2736) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2743) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2743)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2767) (fg_km4 hn hn0_11 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2767) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2743) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2743)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2753) (fg_km4 hn hn0_11 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2753) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2743) (fg_km1_d2 hn hn1_14 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2743)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2758) (fg_km4 hn hn0_11 hr0_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2758) (fg_km2_d2 hn hn1_11 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2758) (fg_km1_d2 hn hn1_15 hr1_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2743)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2780) (fg_km4 hn hn0_11 hr0_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2780) (fg_km1_d2 hn hn0_16 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2743) (fg_km1_d2 hn hn1_16 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2743)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2802) (fg_km2_d2 hn hn0_11 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2772) (fg_km1_d2 hn hn0_17 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2743) (fg_km1_d2 hn hn1_17 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2743)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2787) (fg_km2_d2 hn hn0_11 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2749) (fg_km2_d2 hn hn1_11 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2787) (fg_km2_d2 hn hn1_11 hr1_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2749)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2767) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2775) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2767) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2736)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2753) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2775) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2753) (fg_km1_d2 hn hn1_14 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2736)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2758) (fg_km1_d2 hn hn1_15 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2775) (fg_km2_d2 hn hn1_12 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2758) (fg_km1_d2 hn hn1_15 hr1_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2736)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2780) (fg_km1_d2 hn hn1_16 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2775) (fg_km2_d2 hn hn1_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2780) (fg_km1_d2 hn hn1_16 hr1_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2736)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2802) (fg_km2_d2 hn hn0_12 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2772) (fg_km2_d2 hn hn1_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2802) (fg_km2_d2 hn hn1_12 hr1_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2772)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2787) (fg_km2_d2 hn hn0_12 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2749) (fg_km2_d2 hn hn1_12 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2787) (fg_km2_d2 hn hn1_12 hr1_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2749)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2753) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2767) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2753) (fg_km4 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2753)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2758) (fg_km1_d2 hn hn1_15 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2767) (fg_km2_d2 hn hn1_13 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2758) (fg_km4 hn hn1_13 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2758)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2767) (fg_km1_d2 hn hn1_16 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2767) (fg_km2_d2 hn hn1_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2780) (fg_km3 hn hn1_16 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2767)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2802) (fg_km2_d2 hn hn0_13 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2772) (fg_km2_d1 hn hr0_17 rfl (le_of_ble rfl) s_M8_rng_p_2802) (fg_km3 hn hn1_17 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2767)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2787) (fg_km2_d2 hn hn0_13 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2749) (fg_km2_d2 hn hn1_13 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2787) (fg_km2_d2 hn hn1_13 hr1_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2749)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2758) (fg_km1_d2 hn hn1_15 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2753) (fg_km2_d2 hn hn1_14 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2758) (fg_km4 hn hn1_14 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2758)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2753) (fg_km1_d2 hn hn1_16 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2753) (fg_km2_d2 hn hn1_14 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2780) (fg_km3 hn hn1_16 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2753)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2802) (fg_km2_d2 hn hn0_14 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2772) (fg_km2_d1 hn hr0_17 rfl (le_of_ble rfl) s_M8_rng_p_2802) (fg_km3 hn hn1_17 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2753)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2787) (fg_km2_d2 hn hn0_14 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2749) (fg_km2_d2 hn hn1_14 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2787) (fg_km2_d2 hn hn1_14 hr1_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2749)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2758) (fg_km1_d2 hn hn1_16 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2758) (fg_km2_d2 hn hn1_15 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2780) (fg_km3 hn hn1_16 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2758)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2758) (fg_km1_d2 hn hn1_17 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2758) (fg_km2_d2 hn hn1_15 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2802) (fg_km2_d2 hn hn1_15 hr1_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2772)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2787) (fg_km2_d2 hn hn0_15 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2749) (fg_km2_d2 hn hn1_15 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2787) (fg_km2_d2 hn hn1_15 hr1_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2749)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_16 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2802) (fg_km2_d2 hn hn0_16 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2772) (fg_km2_d2 hn hn1_16 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2802) (fg_km2_d2 hn hn1_16 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2772)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_16 hr0_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2787) (fg_km2_d2 hn hn0_16 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2749) (fg_km2_d2 hn hn1_16 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2787) (fg_km2_d2 hn hn1_16 hr1_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2749)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_17 hr0_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2787) (fg_km2_d2 hn hn0_17 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2749) (fg_km2_d2 hn hn1_17 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2787) (fg_km2_d2 hn hn1_17 hr1_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2749)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rng_p_2804 : FcLB (evalCNF [[8, 15], [8, 16], [11, 12], [11, 18], [13, 17], [15, 18], [12, 13, 16]]) 10 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2323

theorem s_M8_rng_p_2805 : FcLB (evalCNF [[8, 16], [11, 12], [12, 13, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_2806 : FcLB (evalCNF [[8, 16], [13, 17], [12, 13, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_2807 : FcLB (evalCNF [[8, 16], [11, 12]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_419

theorem s_M8_rng_p_2808 : FcLB (evalCNF [[13], [8, 16], [11, 12]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2807

theorem s_M8_rng_p_2809 : FcLB (evalCNF [[8, 16], [13, 17]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_118

theorem s_M8_rng_p_2810 : FcLB (evalCNF [[12], [8, 16], [13, 17]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2809

theorem s_M8_rng_p_2811 : FcLB (evalCNF [[12], [13], [8, 16]]) 3 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1241

theorem s_M8_rng_p_2812 : FcLB (evalCNF [[8, 16], [11, 12], [13, 17], [12, 13, 16]]) 7 :=
  cnf_f1_pair_cc (v1 := 17) (v2 := 11) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_2805 s_M8_rng_p_2806 s_M8_rng_p_2808 s_M8_rng_p_2810 s_M8_rng_p_2811

theorem s_M8_rng_p_2813 : FcLB (evalCNF [[18], [8, 16], [11, 12], [13, 17], [12, 13, 16]]) 8 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2812

theorem s_M8_rng_p_2814 : FcLB (evalCNF [[8, 16], [11, 12], [11, 18], [13, 17], [12, 13, 16]]) 8 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2812

theorem s_M8_rng_p_2815 : FcLB (evalCNF [[8, 16], [11, 12], [11, 18], [13, 17], [15, 18], [12, 13, 16]]) 10 :=
  cnf_split2 (v := 15) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_2813 s_M8_rng_p_2814

theorem s_M8_rng_p_2816 : FcLB (evalCNF [[8, 16], [11, 12], [11, 18], [13, 17], [15, 18], [0, 8, 15], [12, 13, 16]]) 12 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_2804 s_M8_rng_p_2815

theorem s_M8_rng_p_2817 : FcLB (evalCNF [[11, 12], [11, 18], [13, 17], [15, 18], [0, 8, 15], [8, 9, 16], [12, 13, 16]]) 13 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2816

theorem s_M8_rng_p_2818 : FcLB (evalCNF [[8], [11, 12], [11, 18], [12, 13], [13, 14], [14, 15, 18]]) 9 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2777

theorem s_M8_rng_p_2819 : FcLB (evalCNF [[8, 15], [11, 12], [11, 18], [12, 13], [13, 14], [14, 15, 18]]) 9 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2777

theorem s_M8_rng_p_2820 : FcLB (evalCNF [[8, 9], [8, 15], [11, 12], [11, 18], [12, 13], [13, 14], [14, 15, 18]]) 11 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_2818 s_M8_rng_p_2819

theorem s_M8_rng_p_2821 : FcLB (evalCNF [[8, 9], [8, 15], [11, 12], [11, 18], [12, 13], [13, 14, 17], [14, 15, 18]]) 12 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2820

theorem s_M8_rng_p_2822 : FcLB (evalCNF [[8, 9], [11, 12], [11, 18], [12, 13], [0, 8, 15], [13, 14, 17], [14, 15, 18]]) 13 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2821

theorem s_M8_rng_p_2823 : FcLB (evalCNF [[8], [11, 12], [11, 18], [13, 14], [14, 18], [12, 13, 16]]) 9 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2755

theorem s_M8_rng_p_2824 : FcLB (evalCNF [[8, 16], [11, 12], [11, 18], [13, 14], [14, 18], [12, 13, 16]]) 9 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2755

theorem s_M8_rng_p_2825 : FcLB (evalCNF [[0, 8], [8, 16], [11, 12], [11, 18], [13, 14], [14, 18], [12, 13, 16]]) 11 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_2823 s_M8_rng_p_2824

theorem s_M8_rng_p_2826 : FcLB (evalCNF [[0, 8], [8, 16], [11, 12], [11, 18], [14, 18], [12, 13, 16], [13, 14, 17]]) 12 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2825

theorem s_M8_rng_p_2827 : FcLB (evalCNF [[0, 8], [11, 12], [11, 18], [14, 18], [8, 9, 16], [12, 13, 16], [13, 14, 17]]) 13 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2826

theorem s_M8_rng_p_2828 : FcLB (evalCNF [[8, 15], [8, 16], [11, 12], [11, 18], [12, 16], [14, 17], [14, 15, 18]]) 10 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2435

theorem s_M8_rng_p_2829 : FcLB (evalCNF [[8, 15], [11, 12], [11, 18], [12, 16], [14, 17], [8, 9, 16], [14, 15, 18]]) 12 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_2828 s_M8_rng_p_1731

theorem s_M8_rng_p_2830 : FcLB (evalCNF [[11, 12], [11, 18], [12, 16], [14, 17], [0, 8, 15], [8, 9, 16], [14, 15, 18]]) 13 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2829

theorem s_M8_rng_p_2831 : FcLB (evalCNF [[11, 12], [13, 17], [8, 9, 16], [12, 13, 16]]) 8 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1438

theorem s_M8_rng_p_2832 : FcLB (evalCNF [[0, 8], [11, 12], [13, 17], [8, 9, 16], [12, 13, 16]]) 9 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2831

theorem s_M8_rng_p_2833 : FcLB (evalCNF [[11, 12], [13, 17], [0, 8, 15], [8, 9, 16], [12, 13, 16]]) 10 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2832

theorem s_M8_rng_p_2834 : FcLB (evalCNF [[11, 12], [0, 8, 15], [8, 9, 16], [12, 13, 16], [13, 14, 17]]) 11 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2833

theorem s_M8_rng_p_2835 : FcLB (evalCNF [[11], [14, 15], [0, 8, 15], [8, 9, 16], [12, 13, 16], [13, 14, 17]]) 12 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2733

theorem s_M8_rng_p_2836 : FcLB (evalCNF [[11, 12], [11, 18], [0, 8, 15], [8, 9, 16], [12, 13, 16], [14, 15, 18]]) 12 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2634

theorem s_M8_rng_p_2837 : FcLB (evalCNF [[11, 12], [11, 18], [0, 8, 15], [12, 13, 16], [13, 14, 17], [14, 15, 18]]) 12 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2773

theorem s_M8_rng_p_2838 : FcLB (evalCNF [[8, 16], [11, 12], [11, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]]) 11 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2642

theorem s_M8_rng_p_2839 : FcLB (evalCNF [[11, 12], [11, 18], [8, 9, 16], [12, 13, 16], [13, 14, 17], [14, 15, 18]]) 12 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2838

theorem s_M8_rng_p_2840 : FcLB (evalCNF [[8, 15], [13, 16], [8, 9, 16], [13, 14, 17], [14, 15, 18]]) 10 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2392

theorem s_M8_rng_p_2841 : FcLB (evalCNF [[13, 16], [0, 8, 15], [8, 9, 16], [13, 14, 17], [14, 15, 18]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2840

theorem s_M8_rng_p_2842 : FcLB (evalCNF [[11], [13, 16], [0, 8, 15], [8, 9, 16], [13, 14, 17], [14, 15, 18]]) 12 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2841

theorem s_M8_rng_p_2843 : FcLB (evalCNF [[11, 18], [14, 17], [0, 8, 15], [14, 15, 18]]) 8 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2763

theorem s_M8_rng_p_2844 : FcLB (evalCNF [[8, 16], [11, 18], [14, 17], [0, 8, 15], [14, 15, 18]]) 9 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2843

theorem s_M8_rng_p_2845 : FcLB (evalCNF [[11, 18], [14, 17], [0, 8, 15], [8, 9, 16], [14, 15, 18]]) 10 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2844

theorem s_M8_rng_p_2846 : FcLB (evalCNF [[11, 18], [0, 8, 15], [8, 9, 16], [13, 14, 17], [14, 15, 18]]) 11 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2845

theorem s_M8_rng_p_2847 : FcLB (evalCNF [[8, 15], [11, 12], [11, 18], [13, 14], [8, 9, 16], [12, 13, 16], [14, 15, 18]]) 12 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2590

theorem s_M8_rng_p_2848 : FcLB (evalCNF [[11, 12], [11, 18], [13, 14], [0, 8, 15], [8, 9, 16], [12, 13, 16], [14, 15, 18]]) 13 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2847

theorem s_M8_rng_p_2849 : FcLB (evalCNF [[8, 15], [8, 16], [11, 12], [11, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]]) 12 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2572

theorem s_M8_rng_p_2850 : FcLB (evalCNF [[8, 16], [11, 12], [11, 18], [0, 8, 15], [12, 13, 16], [13, 14, 17], [14, 15, 18]]) 13 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2849

theorem s_M8_rng_p_2851 : FcLB (evalCNF [[16], [13, 14]]) 2 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_264

theorem s_M8_rng_p_2852 : FcLB (evalCNF [[8, 16], [13, 14]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2851

theorem s_M8_rng_p_2853 : FcLB (evalCNF [[12], [8, 16], [13, 14]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2852

theorem s_M8_rng_p_2854 : FcLB (evalCNF [[8, 16], [11, 12], [13, 14], [12, 13, 16]]) 7 :=
  cnf_f1_pair_cc (v1 := 14) (v2 := 11) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_2805 s_M8_rng_p_2452 s_M8_rng_p_2808 s_M8_rng_p_2853 s_M8_rng_p_2811

theorem s_M8_rng_p_2855 : FcLB (evalCNF [[8, 15], [8, 16], [11, 12], [11, 18], [13, 14], [12, 13, 16], [14, 15, 18]]) 11 :=
  cnf_f1_pair_cc (v1 := 18) (v2 := 15) (a1 := true) (a2 := true)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_2578 s_M8_rng_p_2577 s_M8_rng_p_2586 s_M8_rng_p_2579 s_M8_rng_p_2854

theorem s_M8_rng_p_2856 : FcLB (evalCNF [[8, 15], [8, 16], [11, 12], [11, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]]) 12 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2855

theorem s_M8_rng_p_2857 : FcLB (evalCNF [[8, 15], [11, 12], [11, 18], [8, 9, 16], [12, 13, 16], [13, 14, 17], [14, 15, 18]]) 13 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2856

set_option maxHeartbeats 4000000 in
theorem s_M8_rng_p_2858 : FcLB (evalCNF [[11, 12], [11, 18], [0, 8, 15], [8, 9, 16], [12, 13, 16], [13, 14, 17], [14, 15, 18]]) 15 :=
  have hn : isNormCNF [[11, 12], [11, 18], [0, 8, 15], [8, 9, 16], [12, 13, 16], [13, 14, 17], [14, 15, 18]] = true := rfl
  have hr0_0 : restrictCNF [[11, 12], [11, 18], [0, 8, 15], [8, 9, 16], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 0 false = [[8, 15], [11, 12], [11, 18], [8, 9, 16], [12, 13, 16], [13, 14, 17], [14, 15, 18]] := rfl
  have hn0_0 : isNormCNF [[8, 15], [11, 12], [11, 18], [8, 9, 16], [12, 13, 16], [13, 14, 17], [14, 15, 18]] = true := rfl
  have hr1_0 : restrictCNF [[11, 12], [11, 18], [0, 8, 15], [8, 9, 16], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 0 true = [[11, 12], [11, 18], [8, 9, 16], [12, 13, 16], [13, 14, 17], [14, 15, 18]] := rfl
  have hn1_0 : isNormCNF [[11, 12], [11, 18], [8, 9, 16], [12, 13, 16], [13, 14, 17], [14, 15, 18]] = true := rfl
  have hr0_8 : restrictCNF [[11, 12], [11, 18], [0, 8, 15], [8, 9, 16], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 8 false = [[0, 15], [9, 16], [11, 12], [11, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]] := rfl
  have hn0_8 : isNormCNF [[0, 15], [9, 16], [11, 12], [11, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]] = true := rfl
  have hr1_8 : restrictCNF [[11, 12], [11, 18], [0, 8, 15], [8, 9, 16], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 8 true = [[11, 12], [11, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]] := rfl
  have hn1_8 : isNormCNF [[11, 12], [11, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]] = true := rfl
  have hr0_9 : restrictCNF [[11, 12], [11, 18], [0, 8, 15], [8, 9, 16], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 9 false = [[8, 16], [11, 12], [11, 18], [0, 8, 15], [12, 13, 16], [13, 14, 17], [14, 15, 18]] := rfl
  have hn0_9 : isNormCNF [[8, 16], [11, 12], [11, 18], [0, 8, 15], [12, 13, 16], [13, 14, 17], [14, 15, 18]] = true := rfl
  have hr1_9 : restrictCNF [[11, 12], [11, 18], [0, 8, 15], [8, 9, 16], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 9 true = [[11, 12], [11, 18], [0, 8, 15], [12, 13, 16], [13, 14, 17], [14, 15, 18]] := rfl
  have hn1_9 : isNormCNF [[11, 12], [11, 18], [0, 8, 15], [12, 13, 16], [13, 14, 17], [14, 15, 18]] = true := rfl
  have hr0_11 : restrictCNF [[11, 12], [11, 18], [0, 8, 15], [8, 9, 16], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 11 false = [[12], [18], [0, 8, 15], [8, 9, 16], [13, 14, 17]] := rfl
  have hn0_11 : isNormCNF [[12], [18], [0, 8, 15], [8, 9, 16], [13, 14, 17]] = true := rfl
  have hr1_11 : restrictCNF [[11, 12], [11, 18], [0, 8, 15], [8, 9, 16], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 11 true = [[0, 8, 15], [8, 9, 16], [12, 13, 16], [13, 14, 17], [14, 15, 18]] := rfl
  have hn1_11 : isNormCNF [[0, 8, 15], [8, 9, 16], [12, 13, 16], [13, 14, 17], [14, 15, 18]] = true := rfl
  have hr0_12 : restrictCNF [[11, 12], [11, 18], [0, 8, 15], [8, 9, 16], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 12 false = [[11], [13, 16], [0, 8, 15], [8, 9, 16], [13, 14, 17], [14, 15, 18]] := rfl
  have hn0_12 : isNormCNF [[11], [13, 16], [0, 8, 15], [8, 9, 16], [13, 14, 17], [14, 15, 18]] = true := rfl
  have hr1_12 : restrictCNF [[11, 12], [11, 18], [0, 8, 15], [8, 9, 16], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 12 true = [[11, 18], [0, 8, 15], [8, 9, 16], [13, 14, 17], [14, 15, 18]] := rfl
  have hn1_12 : isNormCNF [[11, 18], [0, 8, 15], [8, 9, 16], [13, 14, 17], [14, 15, 18]] = true := rfl
  have hr0_13 : restrictCNF [[11, 12], [11, 18], [0, 8, 15], [8, 9, 16], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 13 false = [[11, 12], [11, 18], [12, 16], [14, 17], [0, 8, 15], [8, 9, 16], [14, 15, 18]] := rfl
  have hr1_13 : restrictCNF [[11, 12], [11, 18], [0, 8, 15], [8, 9, 16], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 13 true = [[11, 12], [11, 18], [0, 8, 15], [8, 9, 16], [14, 15, 18]] := rfl
  have hn1_13 : isNormCNF [[11, 12], [11, 18], [0, 8, 15], [8, 9, 16], [14, 15, 18]] = true := rfl
  have hr0_14 : restrictCNF [[11, 12], [11, 18], [0, 8, 15], [8, 9, 16], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 14 false = [[11, 12], [11, 18], [13, 17], [15, 18], [0, 8, 15], [8, 9, 16], [12, 13, 16]] := rfl
  have hn0_14 : isNormCNF [[11, 12], [11, 18], [13, 17], [15, 18], [0, 8, 15], [8, 9, 16], [12, 13, 16]] = true := rfl
  have hr1_14 : restrictCNF [[11, 12], [11, 18], [0, 8, 15], [8, 9, 16], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 14 true = [[11, 12], [11, 18], [0, 8, 15], [8, 9, 16], [12, 13, 16]] := rfl
  have hn1_14 : isNormCNF [[11, 12], [11, 18], [0, 8, 15], [8, 9, 16], [12, 13, 16]] = true := rfl
  have hr0_15 : restrictCNF [[11, 12], [11, 18], [0, 8, 15], [8, 9, 16], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 15 false = [[0, 8], [11, 12], [11, 18], [14, 18], [8, 9, 16], [12, 13, 16], [13, 14, 17]] := rfl
  have hn0_15 : isNormCNF [[0, 8], [11, 12], [11, 18], [14, 18], [8, 9, 16], [12, 13, 16], [13, 14, 17]] = true := rfl
  have hr1_15 : restrictCNF [[11, 12], [11, 18], [0, 8, 15], [8, 9, 16], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 15 true = [[11, 12], [11, 18], [8, 9, 16], [12, 13, 16], [13, 14, 17]] := rfl
  have hn1_15 : isNormCNF [[11, 12], [11, 18], [8, 9, 16], [12, 13, 16], [13, 14, 17]] = true := rfl
  have hr0_16 : restrictCNF [[11, 12], [11, 18], [0, 8, 15], [8, 9, 16], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 16 false = [[8, 9], [11, 12], [11, 18], [12, 13], [0, 8, 15], [13, 14, 17], [14, 15, 18]] := rfl
  have hn0_16 : isNormCNF [[8, 9], [11, 12], [11, 18], [12, 13], [0, 8, 15], [13, 14, 17], [14, 15, 18]] = true := rfl
  have hr1_16 : restrictCNF [[11, 12], [11, 18], [0, 8, 15], [8, 9, 16], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 16 true = [[11, 12], [11, 18], [0, 8, 15], [13, 14, 17], [14, 15, 18]] := rfl
  have hn1_16 : isNormCNF [[11, 12], [11, 18], [0, 8, 15], [13, 14, 17], [14, 15, 18]] = true := rfl
  have hr0_17 : restrictCNF [[11, 12], [11, 18], [0, 8, 15], [8, 9, 16], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 17 false = [[11, 12], [11, 18], [13, 14], [0, 8, 15], [8, 9, 16], [12, 13, 16], [14, 15, 18]] := rfl
  have hn0_17 : isNormCNF [[11, 12], [11, 18], [13, 14], [0, 8, 15], [8, 9, 16], [12, 13, 16], [14, 15, 18]] = true := rfl
  have hr1_17 : restrictCNF [[11, 12], [11, 18], [0, 8, 15], [8, 9, 16], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 17 true = [[11, 12], [11, 18], [0, 8, 15], [8, 9, 16], [12, 13, 16], [14, 15, 18]] := rfl
  have hn1_17 : isNormCNF [[11, 12], [11, 18], [0, 8, 15], [8, 9, 16], [12, 13, 16], [14, 15, 18]] = true := rfl
  have hr0_18 : restrictCNF [[11, 12], [11, 18], [0, 8, 15], [8, 9, 16], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 18 false = [[11], [14, 15], [0, 8, 15], [8, 9, 16], [12, 13, 16], [13, 14, 17]] := rfl
  have hn0_18 : isNormCNF [[11], [14, 15], [0, 8, 15], [8, 9, 16], [12, 13, 16], [13, 14, 17]] = true := rfl
  have hr1_18 : restrictCNF [[11, 12], [11, 18], [0, 8, 15], [8, 9, 16], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 18 true = [[11, 12], [0, 8, 15], [8, 9, 16], [12, 13, 16], [13, 14, 17]] := rfl
  have hn1_18 : isNormCNF [[11, 12], [0, 8, 15], [8, 9, 16], [12, 13, 16], [13, 14, 17]] = true := rfl
  cnf_first_gate (vs := [0, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rng_p_2803) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_M8_rng_p_2857) (fg_km2_d2 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rng_p_2803) (fg_km4 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rng_p_2803)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_2850) (fg_km2_d2 hn hn0_0 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_2837) (fg_km2_d2 hn hn1_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_2850) (fg_km2_d2 hn hn1_0 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_2837)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2857) (fg_km2_d2 hn hn0_0 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2734) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2839) (fg_km2_d2 hn hn1_0 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2734)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2842) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2857) (fg_km2_d2 hn hn1_0 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2842) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2839)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2830) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2857) (fg_km2_d2 hn hn1_0 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2830) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2839)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2817) (fg_km1_d2 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2857) (fg_km2_d2 hn hn1_0 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2817) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2839)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2827) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_M8_rng_p_2857) (fg_km2_d2 hn hn1_0 hr1_0 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2827) (fg_km4 hn hn1_0 hr1_0 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2827)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2822) (fg_km1_d2 hn hn1_16 hr0_0 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2857) (fg_km2_d2 hn hn1_0 hr1_0 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2822) (fg_km1_d2 hn hn1_16 hr1_0 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2839)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2848) (fg_km2_d2 hn hn0_0 hr0_0 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2836) (fg_km2_d2 hn hn1_0 hr1_0 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2848) (fg_km2_d2 hn hn1_0 hr1_0 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2836)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2835) (fg_km1_d2 hn hn1_18 hr0_0 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2857) (fg_km2_d2 hn hn1_0 hr1_0 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2835) (fg_km1_d2 hn hn1_18 hr1_0 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2839)) forall_mem_nil)))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_2850) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_2837) (fg_km2_d1 hn hr0_9 rfl (le_of_ble rfl) s_M8_rng_p_2850) (fg_km3 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_2803)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2803) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2734) (fg_km3 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2803) (fg_km2_d2 hn hn1_8 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2734)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2842) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2803) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2842) (fg_km3 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2803)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2830) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2803) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2830) (fg_km4 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2830)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2817) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2803) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2817) (fg_km4 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2817)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2827) (fg_km1_d2 hn hn1_15 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2803) (fg_km2_d2 hn hn1_8 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2827) (fg_km4 hn hn1_8 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2827)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2822) (fg_km1_d2 hn hn1_16 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2803) (fg_km2_d2 hn hn1_8 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2822) (fg_km4 hn hn1_8 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2822)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2803) (fg_km1_d2 hn hn1_17 hr0_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2803) (fg_km2_d2 hn hn1_8 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2848) (fg_km2_d2 hn hn1_8 hr1_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2836)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2835) (fg_km1_d2 hn hn1_18 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2803) (fg_km2_d2 hn hn1_8 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2835) (fg_km3 hn hn1_18 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2803)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2850) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2734) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2837) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2734)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2842) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2850) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2842) (fg_km1_d2 hn hn1_12 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2837)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2830) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2850) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2830) (fg_km1_d2 hn hn1_13 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2837)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2817) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2850) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2817) (fg_km1_d2 hn hn1_14 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2837)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2827) (fg_km1_d2 hn hn1_15 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2850) (fg_km2_d2 hn hn1_9 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2827) (fg_km1_d2 hn hn1_15 hr1_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2837)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2850) (fg_km1_d1 hn hr0_9 rfl (le_of_ble rfl) s_M8_rng_p_2850) (fg_km1_d2 hn hn0_16 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2837) (fg_km4 hn hn1_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2822)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2850) (fg_km1_d2 hn hn1_17 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2850) (fg_km1_d2 hn hn0_17 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2837) (fg_km1_d2 hn hn1_17 hr1_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2837)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2835) (fg_km1_d2 hn hn1_18 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2850) (fg_km2_d2 hn hn1_9 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2835) (fg_km1_d2 hn hn1_18 hr1_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2837)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2842) (fg_km6 hn hn0_11 hr0_11 hr1_12 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2846 rfl (le_of_ble rfl) s_M8_rng_p_2842) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2734) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2734)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2830) (fg_km4 hn hn0_11 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2830) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2830) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2734)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2817) (fg_km4 hn hn0_11 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2817) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2817) (fg_km1_d2 hn hn1_14 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2734)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2827) (fg_km4 hn hn0_11 hr0_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2827) (fg_km2_d2 hn hn1_11 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2827) (fg_km1_d2 hn hn1_15 hr1_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2734)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2822) (fg_km4 hn hn0_11 hr0_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2822) (fg_km1_d2 hn hn0_16 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2734) (fg_km1_d2 hn hn1_16 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2734)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2848) (fg_km2_d2 hn hn0_11 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2836) (fg_km1_d2 hn hn0_17 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2734) (fg_km1_d2 hn hn1_17 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2734)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2835) (fg_km6 hn hn0_11 hr0_11 hr1_18 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2834 rfl (le_of_ble rfl) s_M8_rng_p_2835) (fg_km2_d2 hn hn1_11 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2835) (fg_km1_d2 hn hn1_18 hr1_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2734)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2830) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2842) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2830) (fg_km4 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2830)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2817) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2842) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2817) (fg_km4 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2817)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2827) (fg_km1_d2 hn hn1_15 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2842) (fg_km2_d2 hn hn1_12 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2827) (fg_km4 hn hn1_12 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2827)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2842) (fg_km1_d2 hn hn1_16 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2842) (fg_km2_d2 hn hn1_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2822) (fg_km4 hn hn1_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2822)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2842) (fg_km1_d2 hn hn1_17 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2842) (fg_km2_d2 hn hn1_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2848) (fg_km2_d2 hn hn1_12 hr1_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2836)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2835) (fg_km1_d2 hn hn1_18 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2842) (fg_km2_d2 hn hn1_12 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2835) (fg_km6 hn hn1_12 hr1_12 hr1_18 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2834 rfl (le_of_ble rfl) s_M8_rng_p_2835)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2830) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2830) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2817) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2830)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2830) (fg_km1_d2 hn hn1_15 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2830) (fg_km2_d2 hn hn1_13 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2827) (fg_km3 hn hn1_15 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2830)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2830) (fg_km1_d2 hn hn1_16 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2830) (fg_km2_d2 hn hn1_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2822) (fg_km3 hn hn1_16 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2830)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2830) (fg_km1_d2 hn hn1_17 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2830) (fg_km2_d1 hn hr0_17 rfl (le_of_ble rfl) s_M8_rng_p_2848) (fg_km3 hn hn1_17 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2830)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2830) (fg_km1_d2 hn hn1_18 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2830) (fg_km2_d2 hn hn1_13 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2835) (fg_km3 hn hn1_18 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2830)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2827) (fg_km1_d2 hn hn1_15 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2817) (fg_km2_d2 hn hn1_14 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2827) (fg_km4 hn hn1_14 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2827)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2817) (fg_km1_d2 hn hn1_16 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2817) (fg_km2_d2 hn hn1_14 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2822) (fg_km3 hn hn1_16 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2817)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2817) (fg_km1_d2 hn hn1_17 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2817) (fg_km2_d1 hn hr0_17 rfl (le_of_ble rfl) s_M8_rng_p_2848) (fg_km3 hn hn1_17 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2817)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2817) (fg_km1_d2 hn hn1_18 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2817) (fg_km2_d2 hn hn1_14 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2835) (fg_km3 hn hn1_18 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2817)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2827) (fg_km1_d2 hn hn1_16 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2827) (fg_km2_d2 hn hn1_15 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2822) (fg_km3 hn hn1_16 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2827)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2827) (fg_km1_d2 hn hn1_17 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2827) (fg_km2_d2 hn hn1_15 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2848) (fg_km2_d2 hn hn1_15 hr1_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2836)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2827) (fg_km1_d2 hn hn1_18 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2827) (fg_km2_d2 hn hn1_15 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2835) (fg_km3 hn hn1_18 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2827)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2822) (fg_km1_d2 hn hn1_17 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2822) (fg_km2_d2 hn hn1_16 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2848) (fg_km2_d2 hn hn1_16 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2836)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_16 hr0_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2835) (fg_km1_d2 hn hn1_18 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2822) (fg_km2_d2 hn hn1_16 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2835) (fg_km3 hn hn1_18 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2822)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_17 hr0_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2835) (fg_km1_d2 hn hn1_18 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2848) (fg_km2_d2 hn hn1_17 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2835) (fg_km1_d2 hn hn1_18 hr1_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2836)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rng_p_2859 : FcLB (evalCNF [[11, 12], [11, 18], [0, 8, 15], [2, 9, 17], [8, 9, 16], [12, 13, 16], [13, 14, 17], [14, 15, 18]]) 17 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_2728 s_M8_rng_p_2858

theorem s_M8_rng_p_2860 : FcLB (evalCNF [[11, 12], [11, 18], [0, 8, 15], [2, 9, 17], [8, 9, 16], [12, 13, 16], [14, 15, 18], [6, 13, 14, 17]]) 18 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2859

theorem s_M8_rng_p_2861 : FcLB (evalCNF [[11, 18], [0, 8, 15], [2, 9, 17], [4, 11, 12], [8, 9, 16], [12, 13, 16], [14, 15, 18], [6, 13, 14, 17]]) 19 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2860

theorem s_M8_rng_p_2862 : FcLB (evalCNF [[9, 16], [9, 17], [14, 17], [14, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_2863 : FcLB (evalCNF [[9, 16], [9, 17], [12, 16], [14, 17], [14, 18]]) 7 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_2093 s_M8_rng_p_2862

theorem s_M8_rng_p_2864 : FcLB (evalCNF [[11, 12], [11, 18], [12, 16]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_2865 : FcLB (evalCNF [[9], [11, 12], [11, 18], [12, 16]]) 5 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2864

theorem s_M8_rng_p_2866 : FcLB (evalCNF [[9, 16], [11, 12], [11, 18], [12, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_2867 : FcLB (evalCNF [[9, 16], [9, 17], [11, 12], [11, 18], [12, 16]]) 7 :=
  cnf_split2 (v := 17) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_2865 s_M8_rng_p_2866

theorem s_M8_rng_p_2868 : FcLB (evalCNF [[9, 17], [11, 18], [14, 17], [14, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_2869 : FcLB (evalCNF [[9, 16], [9, 17], [11, 18], [14, 17], [14, 18]]) 7 :=
  cnf_split2 (v := 16) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_2098 s_M8_rng_p_2868

theorem s_M8_rng_p_2870 : FcLB (evalCNF [[11, 18], [14, 17], [14, 18]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_2871 : FcLB (evalCNF [[12], [11, 18], [14, 17], [14, 18]]) 5 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2870

theorem s_M8_rng_p_2872 : FcLB (evalCNF [[11, 12], [11, 18], [14, 17], [14, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_2873 : FcLB (evalCNF [[11, 12], [11, 18], [12, 16], [14, 17], [14, 18]]) 7 :=
  cnf_split2 (v := 16) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_2871 s_M8_rng_p_2872

theorem s_M8_rng_p_2874 : FcLB (evalCNF [[18], [9, 16], [11, 12], [12, 16]]) 5 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1508

theorem s_M8_rng_p_2875 : FcLB (evalCNF [[9, 16], [11, 12], [11, 18], [12, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_2876 : FcLB (evalCNF [[9, 16], [11, 12], [11, 18], [12, 16], [14, 18]]) 7 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_2874 s_M8_rng_p_2875

theorem s_M8_rng_p_2877 : FcLB (evalCNF [[16], [11, 12], [11, 18], [14, 18]]) 5 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_475

theorem s_M8_rng_p_2878 : FcLB (evalCNF [[16], [17], [11, 12], [11, 18], [14, 18]]) 6 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2877

theorem s_M8_rng_p_2879 : FcLB (evalCNF [[9], [11, 18], [14, 17], [14, 18]]) 5 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2870

theorem s_M8_rng_p_2880 : FcLB (evalCNF [[9], [12], [11, 18], [14, 17], [14, 18]]) 6 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2879

theorem s_M8_rng_p_2881 : FcLB (evalCNF [[17], [18], [9, 16], [11, 12], [12, 16]]) 6 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2874

theorem s_M8_rng_p_2882 : FcLB (evalCNF [[11], [14], [9, 16], [9, 17], [12, 16]]) 6 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2077

theorem s_M8_rng_p_2883 : FcLB (evalCNF [[9, 16], [9, 17], [11, 12], [11, 18], [12, 16], [14, 17], [14, 18]]) 10 :=
  have hn : isNormCNF [[9, 16], [9, 17], [11, 12], [11, 18], [12, 16], [14, 17], [14, 18]] = true := rfl
  have hr0_9 : restrictCNF [[9, 16], [9, 17], [11, 12], [11, 18], [12, 16], [14, 17], [14, 18]] 9 false = [[16], [17], [11, 12], [11, 18], [14, 18]] := rfl
  have hn0_9 : isNormCNF [[16], [17], [11, 12], [11, 18], [14, 18]] = true := rfl
  have hr1_9 : restrictCNF [[9, 16], [9, 17], [11, 12], [11, 18], [12, 16], [14, 17], [14, 18]] 9 true = [[11, 12], [11, 18], [12, 16], [14, 17], [14, 18]] := rfl
  have hn1_9 : isNormCNF [[11, 12], [11, 18], [12, 16], [14, 17], [14, 18]] = true := rfl
  have hr0_11 : restrictCNF [[9, 16], [9, 17], [11, 12], [11, 18], [12, 16], [14, 17], [14, 18]] 11 false = [[12], [18], [9, 16], [9, 17], [14, 17]] := rfl
  have hn0_11 : isNormCNF [[12], [18], [9, 16], [9, 17], [14, 17]] = true := rfl
  have hr1_11 : restrictCNF [[9, 16], [9, 17], [11, 12], [11, 18], [12, 16], [14, 17], [14, 18]] 11 true = [[9, 16], [9, 17], [12, 16], [14, 17], [14, 18]] := rfl
  have hn1_11 : isNormCNF [[9, 16], [9, 17], [12, 16], [14, 17], [14, 18]] = true := rfl
  have hr0_12 : restrictCNF [[9, 16], [9, 17], [11, 12], [11, 18], [12, 16], [14, 17], [14, 18]] 12 false = [[11], [16], [9, 17], [14, 17], [14, 18]] := rfl
  have hn0_12 : isNormCNF [[11], [16], [9, 17], [14, 17], [14, 18]] = true := rfl
  have hr1_12 : restrictCNF [[9, 16], [9, 17], [11, 12], [11, 18], [12, 16], [14, 17], [14, 18]] 12 true = [[9, 16], [9, 17], [11, 18], [14, 17], [14, 18]] := rfl
  have hn1_12 : isNormCNF [[9, 16], [9, 17], [11, 18], [14, 17], [14, 18]] = true := rfl
  have hr0_14 : restrictCNF [[9, 16], [9, 17], [11, 12], [11, 18], [12, 16], [14, 17], [14, 18]] 14 false = [[17], [18], [9, 16], [11, 12], [12, 16]] := rfl
  have hn0_14 : isNormCNF [[17], [18], [9, 16], [11, 12], [12, 16]] = true := rfl
  have hr1_14 : restrictCNF [[9, 16], [9, 17], [11, 12], [11, 18], [12, 16], [14, 17], [14, 18]] 14 true = [[9, 16], [9, 17], [11, 12], [11, 18], [12, 16]] := rfl
  have hr0_16 : restrictCNF [[9, 16], [9, 17], [11, 12], [11, 18], [12, 16], [14, 17], [14, 18]] 16 false = [[9], [12], [11, 18], [14, 17], [14, 18]] := rfl
  have hn0_16 : isNormCNF [[9], [12], [11, 18], [14, 17], [14, 18]] = true := rfl
  have hr1_16 : restrictCNF [[9, 16], [9, 17], [11, 12], [11, 18], [12, 16], [14, 17], [14, 18]] 16 true = [[9, 17], [11, 12], [11, 18], [14, 17], [14, 18]] := rfl
  have hn1_16 : isNormCNF [[9, 17], [11, 12], [11, 18], [14, 17], [14, 18]] = true := rfl
  have hr0_17 : restrictCNF [[9, 16], [9, 17], [11, 12], [11, 18], [12, 16], [14, 17], [14, 18]] 17 false = [[9], [14], [11, 12], [11, 18], [12, 16]] := rfl
  have hn0_17 : isNormCNF [[9], [14], [11, 12], [11, 18], [12, 16]] = true := rfl
  have hr1_17 : restrictCNF [[9, 16], [9, 17], [11, 12], [11, 18], [12, 16], [14, 17], [14, 18]] 17 true = [[9, 16], [11, 12], [11, 18], [12, 16], [14, 18]] := rfl
  have hn1_17 : isNormCNF [[9, 16], [11, 12], [11, 18], [12, 16], [14, 18]] = true := rfl
  have hr0_18 : restrictCNF [[9, 16], [9, 17], [11, 12], [11, 18], [12, 16], [14, 17], [14, 18]] 18 false = [[11], [14], [9, 16], [9, 17], [12, 16]] := rfl
  have hn0_18 : isNormCNF [[11], [14], [9, 16], [9, 17], [12, 16]] = true := rfl
  have hr1_18 : restrictCNF [[9, 16], [9, 17], [11, 12], [11, 18], [12, 16], [14, 17], [14, 18]] 18 true = [[9, 16], [9, 17], [11, 12], [12, 16], [14, 17]] := rfl
  have hn1_18 : isNormCNF [[9, 16], [9, 17], [11, 12], [12, 16], [14, 17]] = true := rfl
  cnf_first_gate (vs := [9, 11, 12, 14, 16, 17, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2096 rfl (le_of_ble rfl) s_M8_rng_p_2863) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2863) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2873) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2863)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2878 rfl (le_of_ble rfl) s_M8_rng_p_2873) (fg_km2_d2 hn hn0_9 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2869) (fg_km1_d2 hn hn0_12 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2873) (fg_km1_d2 hn hn1_12 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2873)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2881 rfl (le_of_ble rfl) s_M8_rng_p_2867) (fg_km2_d2 hn hn0_9 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2867) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2873) (fg_km2_d2 hn hn1_9 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2867)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2880 rfl (le_of_ble rfl) s_M8_rng_p_2064) (fg_km2_d2 hn hn0_9 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2064) (fg_km1_d2 hn hn0_16 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2873) (fg_km2_d2 hn hn1_9 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2064)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_9 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2878 rfl (le_of_ble rfl) s_M8_rng_p_2873) (fg_km2_d2 hn hn0_9 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2876) (fg_km1_d2 hn hn0_17 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2873) (fg_km1_d2 hn hn1_17 hr1_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2873)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2882 rfl (le_of_ble rfl) s_M8_rng_p_2067) (fg_km2_d2 hn hn0_9 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2067) (fg_km1_d2 hn hn0_18 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2873) (fg_km2_d2 hn hn1_9 hr1_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2067)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2096 rfl (le_of_ble rfl) s_M8_rng_p_2863) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2869) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2863) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2863)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2881 rfl (le_of_ble rfl) s_M8_rng_p_2867) (fg_km2_d2 hn hn0_11 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2867) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2863) (fg_km2_d2 hn hn1_11 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2867)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2880 rfl (le_of_ble rfl) s_M8_rng_p_2064) (fg_km2_d2 hn hn0_11 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2064) (fg_km1_d2 hn hn0_16 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2863) (fg_km2_d2 hn hn1_11 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2064)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_11 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2096 rfl (le_of_ble rfl) s_M8_rng_p_2863) (fg_km2_d2 hn hn0_11 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2876) (fg_km1_d2 hn hn0_17 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2863) (fg_km1_d2 hn hn1_17 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2863)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_11 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2096 rfl (le_of_ble rfl) s_M8_rng_p_2863) (fg_km2_d2 hn hn0_11 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2067) (fg_km1_d2 hn hn0_18 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2863) (fg_km1_d2 hn hn1_18 hr1_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2863)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2881 rfl (le_of_ble rfl) s_M8_rng_p_2867) (fg_km2_d2 hn hn0_12 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2867) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2869) (fg_km2_d2 hn hn1_12 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2867)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2880 rfl (le_of_ble rfl) s_M8_rng_p_2064) (fg_km2_d2 hn hn0_12 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2064) (fg_km1_d2 hn hn0_16 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2869) (fg_km2_d2 hn hn1_12 hr1_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2064)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2094 rfl (le_of_ble rfl) s_M8_rng_p_2869) (fg_km2_d2 hn hn0_12 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2876) (fg_km1_d2 hn hn0_17 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2869) (fg_km1_d2 hn hn1_17 hr1_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2869)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2882 rfl (le_of_ble rfl) s_M8_rng_p_2067) (fg_km2_d2 hn hn0_12 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2067) (fg_km1_d2 hn hn0_18 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2869) (fg_km2_d2 hn hn1_12 hr1_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2067)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_14 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2881 rfl (le_of_ble rfl) s_M8_rng_p_2867) (fg_km2_d2 hn hn0_14 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2064) (fg_km1_d2 hn hn0_16 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2867) (fg_km1_d2 hn hn1_16 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2867)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_14 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2881 rfl (le_of_ble rfl) s_M8_rng_p_2867) (fg_km2_d2 hn hn0_14 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2876) (fg_km1_d2 hn hn0_17 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2867) (fg_km1_d2 hn hn1_17 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2867)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_14 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2881 rfl (le_of_ble rfl) s_M8_rng_p_2867) (fg_km2_d2 hn hn0_14 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2067) (fg_km1_d2 hn hn0_18 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2867) (fg_km1_d2 hn hn1_18 hr1_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2867)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_16 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2880 rfl (le_of_ble rfl) s_M8_rng_p_2064) (fg_km2_d2 hn hn0_16 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2876) (fg_km1_d2 hn hn0_17 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2064) (fg_km1_d2 hn hn1_17 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2064)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_16 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2880 rfl (le_of_ble rfl) s_M8_rng_p_2064) (fg_km2_d2 hn hn0_16 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2067) (fg_km1_d2 hn hn0_18 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2064) (fg_km1_d2 hn hn1_18 hr1_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2064)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_17 hr0_17 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2882 rfl (le_of_ble rfl) s_M8_rng_p_2067) (fg_km2_d2 hn hn0_17 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2067) (fg_km1_d2 hn hn0_18 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2876) (fg_km2_d2 hn hn1_17 hr1_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2067)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rng_p_2884 : FcLB (evalCNF [[9, 16], [9, 17], [11, 12], [11, 18], [14, 18], [12, 13, 16], [13, 14, 17]]) 11 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2883

theorem s_M8_rng_p_2885 : FcLB (evalCNF [[9, 16], [11, 12], [14, 18], [9, 10, 17], [10, 11, 18], [12, 13, 16], [13, 14, 17]]) 12 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2884

theorem s_M8_rng_p_2886 : FcLB (evalCNF [[9, 16], [11, 12], [9, 10, 17], [10, 11, 18], [12, 13, 16], [13, 14, 17]]) 12 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1464

theorem s_M8_rng_p_2887 : FcLB (evalCNF [[9, 16], [11, 12], [9, 10, 17], [10, 11, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]]) 14 :=
  cnf_split2 (v := 15) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_2885 s_M8_rng_p_2886

theorem s_M8_rng_p_2888 : FcLB (evalCNF [[0, 15], [9, 16], [11, 12], [9, 10, 17], [10, 11, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]]) 15 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2887

theorem s_M8_rng_p_2889 : FcLB (evalCNF [[0, 15], [10, 18]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2793

theorem s_M8_rng_p_2890 : FcLB (evalCNF [[14], [0, 15], [10, 18]]) 4 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2889

theorem s_M8_rng_p_2891 : FcLB (evalCNF [[0, 15], [10, 18], [14, 17], [14, 15, 18]]) 7 :=
  cnf_f1_pair_cc (v1 := 17) (v2 := 0) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_795 s_M8_rng_p_1733 s_M8_rng_p_2890 s_M8_rng_p_1758 s_M8_rng_p_1759

theorem s_M8_rng_p_2892 : FcLB (evalCNF [[0, 15], [10, 18], [13, 14, 17], [14, 15, 18]]) 8 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2891

theorem s_M8_rng_p_2893 : FcLB (evalCNF [[0, 15], [10, 18], [13, 16], [13, 14, 17], [14, 15, 18]]) 9 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2892

theorem s_M8_rng_p_2894 : FcLB (evalCNF [[0, 15], [10, 17], [10, 18], [14, 17], [14, 15, 18]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_94 s_M8_rng_p_71

theorem s_M8_rng_p_2895 : FcLB (evalCNF [[0, 15], [14, 17]]) 3 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_842

theorem s_M8_rng_p_2896 : FcLB (evalCNF [[18], [0, 15], [14, 17]]) 4 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2895

theorem s_M8_rng_p_2897 : FcLB (evalCNF [[0, 15], [10, 18], [14, 17], [14, 15, 18]]) 7 :=
  cnf_f1_pair_cc (v1 := 10) (v2 := 0) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_2759 s_M8_rng_p_45 s_M8_rng_p_2896 s_M8_rng_p_101 s_M8_rng_p_102

theorem s_M8_rng_p_2898 : FcLB (evalCNF [[0, 15], [10, 18], [14, 17], [9, 10, 17], [14, 15, 18]]) 9 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_2894 s_M8_rng_p_2897

theorem s_M8_rng_p_2899 : FcLB (evalCNF [[0, 15], [10, 18], [9, 10, 17], [13, 14, 17], [14, 15, 18]]) 10 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2898

theorem s_M8_rng_p_2900 : FcLB (evalCNF [[9, 10], [9, 16], [10, 18], [13, 14], [13, 16], [14, 18]]) 8 :=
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
  have hn1_13 : isNormCNF [[9, 10], [9, 16], [10, 18], [14, 18]] = true := rfl
  have hr0_14 : restrictCNF [[9, 10], [9, 16], [10, 18], [13, 14], [13, 16], [14, 18]] 14 false = [[13], [18], [9, 10], [9, 16]] := rfl
  have hn0_14 : isNormCNF [[13], [18], [9, 10], [9, 16]] = true := rfl
  have hr1_14 : restrictCNF [[9, 10], [9, 16], [10, 18], [13, 14], [13, 16], [14, 18]] 14 true = [[9, 10], [9, 16], [10, 18], [13, 16]] := rfl
  have hr0_16 : restrictCNF [[9, 10], [9, 16], [10, 18], [13, 14], [13, 16], [14, 18]] 16 false = [[9], [13], [10, 18], [14, 18]] := rfl
  have hn0_16 : isNormCNF [[9], [13], [10, 18], [14, 18]] = true := rfl
  have hr1_16 : restrictCNF [[9, 10], [9, 16], [10, 18], [13, 14], [13, 16], [14, 18]] 16 true = [[9, 10], [10, 18], [13, 14], [14, 18]] := rfl
  have hn1_16 : isNormCNF [[9, 10], [10, 18], [13, 14], [14, 18]] = true := rfl
  have hr0_18 : restrictCNF [[9, 10], [9, 16], [10, 18], [13, 14], [13, 16], [14, 18]] 18 false = [[10], [14], [9, 16], [13, 16]] := rfl
  have hn0_18 : isNormCNF [[10], [14], [9, 16], [13, 16]] = true := rfl
  have hr1_18 : restrictCNF [[9, 10], [9, 16], [10, 18], [13, 14], [13, 16], [14, 18]] 18 true = [[9, 10], [9, 16], [13, 14], [13, 16]] := rfl
  have hn1_18 : isNormCNF [[9, 10], [9, 16], [13, 14], [13, 16]] = true := rfl
  cnf_first_gate (vs := [9, 10, 13, 14, 16, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_2151 rfl (le_of_ble rfl) s_M8_rng_p_2147) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_213) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_2147) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_2147)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2151 rfl (le_of_ble rfl) s_M8_rng_p_2147) (fg_km2_d2 hn hn0_9 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_211) (fg_km1_d2 hn hn0_13 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2147) (fg_km1_d2 hn hn1_13 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2147)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2154 rfl (le_of_ble rfl) s_M8_rng_p_2148) (fg_km2_d2 hn hn0_9 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2148) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2147) (fg_km2_d2 hn hn1_9 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2148)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2151 rfl (le_of_ble rfl) s_M8_rng_p_2147) (fg_km2_d2 hn hn0_9 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_214) (fg_km1_d2 hn hn0_16 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2147) (fg_km1_d2 hn hn1_16 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2147)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_9 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2151 rfl (le_of_ble rfl) s_M8_rng_p_2147) (fg_km2_d2 hn hn0_9 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_212) (fg_km1_d2 hn hn0_18 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2147) (fg_km1_d2 hn hn1_18 hr1_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2147)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_223 rfl (le_of_ble rfl) s_M8_rng_p_213) (fg_km2_d2 hn hn0_10 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_211) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_213) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_213)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2154 rfl (le_of_ble rfl) s_M8_rng_p_2148) (fg_km2_d2 hn hn0_10 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2148) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_213) (fg_km2_d2 hn hn1_10 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2148)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1087 rfl (le_of_ble rfl) s_M8_rng_p_214) (fg_km2_d2 hn hn0_10 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_214) (fg_km1_d2 hn hn0_16 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_213) (fg_km2_d2 hn hn1_10 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_214)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_10 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_223 rfl (le_of_ble rfl) s_M8_rng_p_213) (fg_km2_d2 hn hn0_10 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_212) (fg_km1_d2 hn hn0_18 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_213) (fg_km1_d2 hn hn1_18 hr1_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_213)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2154 rfl (le_of_ble rfl) s_M8_rng_p_2148) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2148) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_211) (fg_km2_d2 hn hn1_13 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2148)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1087 rfl (le_of_ble rfl) s_M8_rng_p_214) (fg_km2_d2 hn hn0_13 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_214) (fg_km1_d2 hn hn0_16 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_211) (fg_km2_d2 hn hn1_13 hr1_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_214)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_226 rfl (le_of_ble rfl) s_M8_rng_p_212) (fg_km2_d2 hn hn0_13 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_212) (fg_km1_d2 hn hn0_18 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_211) (fg_km2_d2 hn hn1_13 hr1_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_212)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_14 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2154 rfl (le_of_ble rfl) s_M8_rng_p_2148) (fg_km2_d2 hn hn0_14 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_214) (fg_km1_d2 hn hn0_16 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2148) (fg_km1_d2 hn hn1_16 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2148)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_14 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2154 rfl (le_of_ble rfl) s_M8_rng_p_2148) (fg_km2_d2 hn hn0_14 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_212) (fg_km1_d2 hn hn0_18 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2148) (fg_km1_d2 hn hn1_18 hr1_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2148)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_16 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1087 rfl (le_of_ble rfl) s_M8_rng_p_214) (fg_km2_d2 hn hn0_16 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_212) (fg_km1_d2 hn hn0_18 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_214) (fg_km1_d2 hn hn1_18 hr1_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_214)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_M8_rng_p_2901 : FcLB (evalCNF [[9, 16], [10, 18], [13, 16], [14, 18], [9, 10, 17], [13, 14, 17]]) 9 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2900

theorem s_M8_rng_p_2902 : FcLB (evalCNF [[0], [9, 16], [10, 18], [13, 16], [14, 18], [9, 10, 17], [13, 14, 17]]) 10 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2901

theorem s_M8_rng_p_2903 : FcLB (evalCNF [[0, 15], [10, 18], [15, 18]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_2904 : FcLB (evalCNF [[9], [0, 15], [10, 18], [15, 18]]) 5 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2903

theorem s_M8_rng_p_2905 : FcLB (evalCNF [[0, 15], [9, 10], [10, 18], [15, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_2906 : FcLB (evalCNF [[0, 15], [9, 10], [9, 16], [10, 18], [15, 18]]) 7 :=
  cnf_split2 (v := 16) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_2904 s_M8_rng_p_2905

theorem s_M8_rng_p_2907 : FcLB (evalCNF [[0, 15], [9, 16], [10, 18], [15, 18], [9, 10, 17]]) 8 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2906

theorem s_M8_rng_p_2908 : FcLB (evalCNF [[0, 15], [9, 16], [10, 18], [9, 10, 17], [14, 15, 18]]) 9 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2907

theorem s_M8_rng_p_2909 : FcLB (evalCNF [[9, 16], [13, 16], [13, 14, 17]]) 5 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_321

theorem s_M8_rng_p_2910 : FcLB (evalCNF [[9, 16], [13, 16], [9, 10, 17], [13, 14, 17]]) 7 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_337 s_M8_rng_p_2909

theorem s_M8_rng_p_2911 : FcLB (evalCNF [[0], [9, 16], [13, 16], [9, 10, 17], [13, 14, 17]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2910

theorem s_M8_rng_p_2912 : FcLB (evalCNF [[0, 15], [9, 16], [13, 16], [9, 10, 17], [13, 14, 17]]) 9 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2911

theorem s_M8_rng_p_2913 : FcLB (evalCNF [[10], [9, 16], [13, 16], [13, 17]]) 5 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1404

theorem s_M8_rng_p_2914 : FcLB (evalCNF [[9, 16], [10, 18], [13, 16], [13, 17], [9, 10, 17]]) 7 :=
  cnf_split2 (v := 18) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_2913 s_M8_rng_p_1054

theorem s_M8_rng_p_2915 : FcLB (evalCNF [[15], [9, 16], [10, 18], [13, 16], [13, 17], [9, 10, 17]]) 8 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2914

theorem s_M8_rng_p_2916 : FcLB (evalCNF [[9, 16], [10, 18], [13, 16], [13, 17], [15, 18], [9, 10, 17]]) 8 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2914

theorem s_M8_rng_p_2917 : FcLB (evalCNF [[0, 15], [9, 16], [10, 18], [13, 16], [13, 17], [15, 18], [9, 10, 17]]) 10 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_2915 s_M8_rng_p_2916

theorem s_M8_rng_p_2918 : FcLB (evalCNF [[9, 16], [10, 18], [13, 16], [9, 10, 17], [13, 14, 17], [14, 15, 18]]) 10 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2901

theorem s_M8_rng_p_2919 : FcLB (evalCNF [[0, 15], [10, 17], [10, 18], [13, 14, 17], [14, 15, 18]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2386

theorem s_M8_rng_p_2920 : FcLB (evalCNF [[16], [0, 15], [10, 17], [10, 18], [13, 14, 17], [14, 15, 18]]) 9 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2919

theorem s_M8_rng_p_2921 : FcLB (evalCNF [[0, 15], [9, 16], [13, 16], [14, 15], [13, 14, 17]]) 8 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2784

theorem s_M8_rng_p_2922 : FcLB (evalCNF [[10], [0, 15], [9, 16], [13, 16], [14, 15], [13, 14, 17]]) 9 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2921

theorem s_M8_rng_p_2923 : FcLB (evalCNF [[16], [0, 15], [10, 18], [14, 17], [9, 10, 17], [14, 15, 18]]) 10 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2898

theorem s_M8_rng_p_2924 : FcLB (evalCNF [[9, 16], [10, 18], [13, 16], [9, 10, 17], [13, 14, 17]]) 8 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2910

theorem s_M8_rng_p_2925 : FcLB (evalCNF [[15], [9, 16], [10, 18], [13, 16], [9, 10, 17], [13, 14, 17]]) 9 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2924

set_option maxHeartbeats 4000000 in
theorem s_M8_rng_p_2926 : FcLB (evalCNF [[0, 15], [9, 16], [10, 18], [13, 16], [9, 10, 17], [13, 14, 17], [14, 15, 18]]) 12 :=
  have hn : isNormCNF [[0, 15], [9, 16], [10, 18], [13, 16], [9, 10, 17], [13, 14, 17], [14, 15, 18]] = true := rfl
  have hr0_0 : restrictCNF [[0, 15], [9, 16], [10, 18], [13, 16], [9, 10, 17], [13, 14, 17], [14, 15, 18]] 0 false = [[15], [9, 16], [10, 18], [13, 16], [9, 10, 17], [13, 14, 17]] := rfl
  have hn0_0 : isNormCNF [[15], [9, 16], [10, 18], [13, 16], [9, 10, 17], [13, 14, 17]] = true := rfl
  have hr1_0 : restrictCNF [[0, 15], [9, 16], [10, 18], [13, 16], [9, 10, 17], [13, 14, 17], [14, 15, 18]] 0 true = [[9, 16], [10, 18], [13, 16], [9, 10, 17], [13, 14, 17], [14, 15, 18]] := rfl
  have hn1_0 : isNormCNF [[9, 16], [10, 18], [13, 16], [9, 10, 17], [13, 14, 17], [14, 15, 18]] = true := rfl
  have hr0_9 : restrictCNF [[0, 15], [9, 16], [10, 18], [13, 16], [9, 10, 17], [13, 14, 17], [14, 15, 18]] 9 false = [[16], [0, 15], [10, 17], [10, 18], [13, 14, 17], [14, 15, 18]] := rfl
  have hn0_9 : isNormCNF [[16], [0, 15], [10, 17], [10, 18], [13, 14, 17], [14, 15, 18]] = true := rfl
  have hr1_9 : restrictCNF [[0, 15], [9, 16], [10, 18], [13, 16], [9, 10, 17], [13, 14, 17], [14, 15, 18]] 9 true = [[0, 15], [10, 18], [13, 16], [13, 14, 17], [14, 15, 18]] := rfl
  have hn1_9 : isNormCNF [[0, 15], [10, 18], [13, 16], [13, 14, 17], [14, 15, 18]] = true := rfl
  have hr0_10 : restrictCNF [[0, 15], [9, 16], [10, 18], [13, 16], [9, 10, 17], [13, 14, 17], [14, 15, 18]] 10 false = [[18], [0, 15], [9, 16], [9, 17], [13, 16], [13, 14, 17]] := rfl
  have hn0_10 : isNormCNF [[18], [0, 15], [9, 16], [9, 17], [13, 16], [13, 14, 17]] = true := rfl
  have hr1_10 : restrictCNF [[0, 15], [9, 16], [10, 18], [13, 16], [9, 10, 17], [13, 14, 17], [14, 15, 18]] 10 true = [[0, 15], [9, 16], [13, 16], [13, 14, 17], [14, 15, 18]] := rfl
  have hn1_10 : isNormCNF [[0, 15], [9, 16], [13, 16], [13, 14, 17], [14, 15, 18]] = true := rfl
  have hr0_13 : restrictCNF [[0, 15], [9, 16], [10, 18], [13, 16], [9, 10, 17], [13, 14, 17], [14, 15, 18]] 13 false = [[16], [0, 15], [10, 18], [14, 17], [9, 10, 17], [14, 15, 18]] := rfl
  have hn0_13 : isNormCNF [[16], [0, 15], [10, 18], [14, 17], [9, 10, 17], [14, 15, 18]] = true := rfl
  have hr1_13 : restrictCNF [[0, 15], [9, 16], [10, 18], [13, 16], [9, 10, 17], [13, 14, 17], [14, 15, 18]] 13 true = [[0, 15], [9, 16], [10, 18], [9, 10, 17], [14, 15, 18]] := rfl
  have hn1_13 : isNormCNF [[0, 15], [9, 16], [10, 18], [9, 10, 17], [14, 15, 18]] = true := rfl
  have hr0_14 : restrictCNF [[0, 15], [9, 16], [10, 18], [13, 16], [9, 10, 17], [13, 14, 17], [14, 15, 18]] 14 false = [[0, 15], [9, 16], [10, 18], [13, 16], [13, 17], [15, 18], [9, 10, 17]] := rfl
  have hn0_14 : isNormCNF [[0, 15], [9, 16], [10, 18], [13, 16], [13, 17], [15, 18], [9, 10, 17]] = true := rfl
  have hr1_14 : restrictCNF [[0, 15], [9, 16], [10, 18], [13, 16], [9, 10, 17], [13, 14, 17], [14, 15, 18]] 14 true = [[0, 15], [9, 16], [10, 18], [13, 16], [9, 10, 17]] := rfl
  have hn1_14 : isNormCNF [[0, 15], [9, 16], [10, 18], [13, 16], [9, 10, 17]] = true := rfl
  have hr0_15 : restrictCNF [[0, 15], [9, 16], [10, 18], [13, 16], [9, 10, 17], [13, 14, 17], [14, 15, 18]] 15 false = [[0], [9, 16], [10, 18], [13, 16], [14, 18], [9, 10, 17], [13, 14, 17]] := rfl
  have hr1_15 : restrictCNF [[0, 15], [9, 16], [10, 18], [13, 16], [9, 10, 17], [13, 14, 17], [14, 15, 18]] 15 true = [[9, 16], [10, 18], [13, 16], [9, 10, 17], [13, 14, 17]] := rfl
  have hn1_15 : isNormCNF [[9, 16], [10, 18], [13, 16], [9, 10, 17], [13, 14, 17]] = true := rfl
  have hr0_16 : restrictCNF [[0, 15], [9, 16], [10, 18], [13, 16], [9, 10, 17], [13, 14, 17], [14, 15, 18]] 16 false = [[9], [13], [0, 15], [10, 18], [14, 15, 18]] := rfl
  have hn0_16 : isNormCNF [[9], [13], [0, 15], [10, 18], [14, 15, 18]] = true := rfl
  have hr1_16 : restrictCNF [[0, 15], [9, 16], [10, 18], [13, 16], [9, 10, 17], [13, 14, 17], [14, 15, 18]] 16 true = [[0, 15], [10, 18], [9, 10, 17], [13, 14, 17], [14, 15, 18]] := rfl
  have hn1_16 : isNormCNF [[0, 15], [10, 18], [9, 10, 17], [13, 14, 17], [14, 15, 18]] = true := rfl
  have hr0_17 : restrictCNF [[0, 15], [9, 16], [10, 18], [13, 16], [9, 10, 17], [13, 14, 17], [14, 15, 18]] 17 false = [[0, 15], [9, 10], [9, 16], [10, 18], [13, 14], [13, 16], [14, 15, 18]] := rfl
  have hn0_17 : isNormCNF [[0, 15], [9, 10], [9, 16], [10, 18], [13, 14], [13, 16], [14, 15, 18]] = true := rfl
  have hr1_17 : restrictCNF [[0, 15], [9, 16], [10, 18], [13, 16], [9, 10, 17], [13, 14, 17], [14, 15, 18]] 17 true = [[0, 15], [9, 16], [10, 18], [13, 16], [14, 15, 18]] := rfl
  have hn1_17 : isNormCNF [[0, 15], [9, 16], [10, 18], [13, 16], [14, 15, 18]] = true := rfl
  have hr0_18 : restrictCNF [[0, 15], [9, 16], [10, 18], [13, 16], [9, 10, 17], [13, 14, 17], [14, 15, 18]] 18 false = [[10], [0, 15], [9, 16], [13, 16], [14, 15], [13, 14, 17]] := rfl
  have hn0_18 : isNormCNF [[10], [0, 15], [9, 16], [13, 16], [14, 15], [13, 14, 17]] = true := rfl
  have hr1_18 : restrictCNF [[0, 15], [9, 16], [10, 18], [13, 16], [9, 10, 17], [13, 14, 17], [14, 15, 18]] 18 true = [[0, 15], [9, 16], [13, 16], [9, 10, 17], [13, 14, 17]] := rfl
  have hn1_18 : isNormCNF [[0, 15], [9, 16], [13, 16], [9, 10, 17], [13, 14, 17]] = true := rfl
  cnf_first_gate (vs := [0, 9, 10, 13, 14, 15, 16, 17, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_2925) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_2925) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_2918) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_2918)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_2925) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_2925) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_2918) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_2918)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2925) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2925) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2918) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2918)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2917) (fg_km1_d2 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2925) (fg_km2_d2 hn hn1_0 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2917) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2918)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2902) (fg_km4 hn hn0_0 hr0_0 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2902) (fg_km2_d2 hn hn1_0 hr1_0 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2902) (fg_km1_d1 hn hr1_0 rfl (le_of_ble rfl) s_M8_rng_p_2918)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_0 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2925) (fg_km1_d2 hn hn1_16 hr0_0 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2925) (fg_km1_d2 hn hn0_16 hr1_0 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2918) (fg_km1_d2 hn hn1_16 hr1_0 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2918)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_0 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2925) (fg_km1_d2 hn hn1_17 hr0_0 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2925) (fg_km1_d2 hn hn0_17 hr1_0 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2918) (fg_km1_d2 hn hn1_17 hr1_0 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2918)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_0 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2925) (fg_km1_d2 hn hn1_18 hr0_0 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2925) (fg_km1_d2 hn hn0_18 hr1_0 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2918) (fg_km1_d2 hn hn1_18 hr1_0 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2918)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_2920) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_2920) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_2893) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_2893)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2920) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2920) (fg_km1_d2 hn hn0_13 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2893) (fg_km1_d2 hn hn1_13 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2893)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2917) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2920) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2917) (fg_km1_d2 hn hn1_14 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2893)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2902) (fg_km1_d2 hn hn1_15 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2920) (fg_km2_d2 hn hn1_9 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2902) (fg_km1_d2 hn hn1_15 hr1_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2893)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2920) (fg_km1_d2 hn hn1_16 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2920) (fg_km1_d2 hn hn0_16 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2893) (fg_km1_d2 hn hn1_16 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2893)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2920) (fg_km1_d2 hn hn1_17 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2920) (fg_km1_d2 hn hn0_17 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2893) (fg_km1_d2 hn hn1_17 hr1_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2893)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2920) (fg_km1_d2 hn hn1_18 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2920) (fg_km1_d2 hn hn0_18 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2893) (fg_km1_d2 hn hn1_18 hr1_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2893)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2923) (fg_km2_d2 hn hn0_10 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2908) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2923) (fg_km2_d2 hn hn1_10 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2908)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2917) (fg_km4 hn hn0_10 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2917) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2917) (fg_km1_d2 hn hn1_14 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2774)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2902) (fg_km4 hn hn0_10 hr0_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2902) (fg_km2_d2 hn hn1_10 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2902) (fg_km1_d2 hn hn1_15 hr1_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2774)) (forall_mem_cons (forall_bool2 (fg_km4 hn hn0_10 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2899) (fg_km2_d2 hn hn0_10 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2899) (fg_km1_d2 hn hn0_16 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2774) (fg_km2_d2 hn hn1_10 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2899)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_793) (fg_km4 hn hn0_10 hr0_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_793) (fg_km2_d2 hn hn1_10 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_793) (fg_km1_d2 hn hn1_17 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2774)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2922) (fg_km2_d2 hn hn0_10 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2912) (fg_km2_d2 hn hn1_10 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2922) (fg_km2_d2 hn hn1_10 hr1_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2912)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2917) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2923) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2917) (fg_km1_d2 hn hn1_14 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2908)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2902) (fg_km1_d2 hn hn1_15 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2923) (fg_km2_d2 hn hn1_13 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2902) (fg_km1_d2 hn hn1_15 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2908)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2923) (fg_km1_d2 hn hn1_16 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2923) (fg_km1_d2 hn hn0_16 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2908) (fg_km1_d2 hn hn1_16 hr1_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2908)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2923) (fg_km1_d2 hn hn1_17 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2923) (fg_km1_d2 hn hn0_17 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2908) (fg_km1_d2 hn hn1_17 hr1_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2908)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2923) (fg_km1_d2 hn hn1_18 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2923) (fg_km1_d2 hn hn0_18 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2908) (fg_km1_d2 hn hn1_18 hr1_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2908)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2902) (fg_km1_d2 hn hn1_15 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2917) (fg_km2_d2 hn hn1_14 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2902) (fg_km4 hn hn1_14 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2902)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2917) (fg_km1_d2 hn hn1_16 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2917) (fg_km3 hn hn0_16 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2917) (fg_km2_d2 hn hn1_14 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2899)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2917) (fg_km1_d2 hn hn1_17 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2917) (fg_km2_d2 hn hn1_14 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_793) (fg_km3 hn hn1_17 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2917)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2917) (fg_km1_d2 hn hn1_18 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2917) (fg_km2_d2 hn hn1_14 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2922) (fg_km2_d2 hn hn1_14 hr1_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2912)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2902) (fg_km1_d2 hn hn1_16 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2902) (fg_km3 hn hn0_16 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2902) (fg_km2_d2 hn hn1_15 hr1_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2899)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2902) (fg_km1_d2 hn hn1_17 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2902) (fg_km2_d2 hn hn1_15 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_793) (fg_km3 hn hn1_17 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2902)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2902) (fg_km1_d2 hn hn1_18 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2902) (fg_km2_d2 hn hn1_15 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2922) (fg_km2_d2 hn hn1_15 hr1_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2912)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d1 hn hr0_17 rfl (le_of_ble rfl) s_M8_rng_p_793) (fg_km3 hn hn1_17 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2899) (fg_km1_d2 hn hn0_17 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2899) (fg_km1_d2 hn hn1_17 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2899)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_16 hr0_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2922) (fg_km2_d2 hn hn0_16 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2912) (fg_km1_d2 hn hn0_18 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2899) (fg_km1_d2 hn hn1_18 hr1_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2899)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_793) (fg_km1_d2 hn hn1_18 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_793) (fg_km2_d2 hn hn1_17 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2922) (fg_km2_d2 hn hn1_17 hr1_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2912)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rng_p_2927 : FcLB (evalCNF [[0, 15], [9, 16], [13, 16], [9, 10, 17], [10, 11, 18], [13, 14, 17], [14, 15, 18]]) 13 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2926

theorem s_M8_rng_p_2928 : FcLB (evalCNF [[10, 11], [14, 17], [9, 10, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_2929 : FcLB (evalCNF [[10], [14, 17]]) 2 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1711

theorem s_M8_rng_p_2930 : FcLB (evalCNF [[10, 11], [14, 17]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2929

theorem s_M8_rng_p_2931 : FcLB (evalCNF [[9], [10, 11], [14, 17]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2930

theorem s_M8_rng_p_2932 : FcLB (evalCNF [[10], [9, 16]]) 2 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_122

theorem s_M8_rng_p_2933 : FcLB (evalCNF [[9, 16], [10, 11]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2932

theorem s_M8_rng_p_2934 : FcLB (evalCNF [[17], [9, 16], [10, 11]]) 4 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2933

theorem s_M8_rng_p_2935 : FcLB (evalCNF [[9], [17], [10, 11]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1273

theorem s_M8_rng_p_2936 : FcLB (evalCNF [[9, 16], [10, 11], [14, 17], [9, 10, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 16) (v2 := 14) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_2928 s_M8_rng_p_1420 s_M8_rng_p_2931 s_M8_rng_p_2934 s_M8_rng_p_2935

theorem s_M8_rng_p_2937 : FcLB (evalCNF [[15], [9, 16], [10, 11], [14, 17], [9, 10, 17]]) 8 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2936

theorem s_M8_rng_p_2938 : FcLB (evalCNF [[9, 16], [10, 11], [14, 15], [14, 17], [9, 10, 17]]) 8 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2936

theorem s_M8_rng_p_2939 : FcLB (evalCNF [[0, 15], [9, 16], [10, 11], [14, 15], [14, 17], [9, 10, 17]]) 10 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_2937 s_M8_rng_p_2938

theorem s_M8_rng_p_2940 : FcLB (evalCNF [[0, 15], [9, 16], [10, 11], [14, 15], [9, 10, 17], [13, 14, 17]]) 11 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2939

theorem s_M8_rng_p_2941 : FcLB (evalCNF [[15], [9, 16], [10, 18], [13, 17], [9, 10, 17]]) 8 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_333

theorem s_M8_rng_p_2942 : FcLB (evalCNF [[9, 16], [10, 18], [13, 17], [15, 18], [9, 10, 17]]) 8 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_333

theorem s_M8_rng_p_2943 : FcLB (evalCNF [[0, 15], [9, 16], [10, 18], [13, 17], [15, 18], [9, 10, 17]]) 10 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_2941 s_M8_rng_p_2942

theorem s_M8_rng_p_2944 : FcLB (evalCNF [[0, 15], [9, 16], [13, 17], [15, 18], [9, 10, 17], [10, 11, 18]]) 11 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2943

theorem s_M8_rng_p_2945 : FcLB (evalCNF [[0, 15], [10, 18], [14, 15, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_2946 : FcLB (evalCNF [[0, 15], [10, 18]]) 3 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_643

theorem s_M8_rng_p_2947 : FcLB (evalCNF [[14], [0, 15], [10, 18]]) 4 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2946

theorem s_M8_rng_p_2948 : FcLB (evalCNF [[0, 15], [13, 14]]) 3 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_881

theorem s_M8_rng_p_2949 : FcLB (evalCNF [[18], [0, 15], [13, 14]]) 4 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2948

theorem s_M8_rng_p_2950 : FcLB (evalCNF [[0, 15], [10, 18], [13, 14], [14, 15, 18]]) 7 :=
  cnf_f1_pair_cc (v1 := 13) (v2 := 10) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_2945 s_M8_rng_p_834 s_M8_rng_p_2947 s_M8_rng_p_2949 s_M8_rng_p_2794

theorem s_M8_rng_p_2951 : FcLB (evalCNF [[9], [0, 15], [10, 18], [13, 14], [14, 15, 18]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2950

theorem s_M8_rng_p_2952 : FcLB (evalCNF [[0, 15], [9, 10], [10, 18], [13, 14], [14, 15, 18]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2950

theorem s_M8_rng_p_2953 : FcLB (evalCNF [[0, 15], [9, 10], [9, 16], [10, 18], [13, 14], [14, 15, 18]]) 10 :=
  cnf_split2 (v := 16) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_2951 s_M8_rng_p_2952

theorem s_M8_rng_p_2954 : FcLB (evalCNF [[0, 15], [9, 10], [9, 16], [13, 14], [10, 11, 18], [14, 15, 18]]) 11 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2953

theorem s_M8_rng_p_2955 : FcLB (evalCNF [[0, 15], [14, 17]]) 3 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_53

theorem s_M8_rng_p_2956 : FcLB (evalCNF [[18], [0, 15], [14, 17]]) 4 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2955

theorem s_M8_rng_p_2957 : FcLB (evalCNF [[0, 15], [11, 18], [14, 17], [14, 15, 18]]) 7 :=
  cnf_f1_pair_cc (v1 := 11) (v2 := 17) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_2788 s_M8_rng_p_835 s_M8_rng_p_2956 s_M8_rng_p_840 s_M8_rng_p_843

theorem s_M8_rng_p_2958 : FcLB (evalCNF [[9], [0, 15], [11, 18], [14, 17], [14, 15, 18]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2957

theorem s_M8_rng_p_2959 : FcLB (evalCNF [[0, 15], [9, 17], [11, 18], [14, 17], [14, 15, 18]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2957

theorem s_M8_rng_p_2960 : FcLB (evalCNF [[0, 15], [9, 16], [9, 17], [11, 18], [14, 17], [14, 15, 18]]) 10 :=
  cnf_split2 (v := 16) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_2958 s_M8_rng_p_2959

theorem s_M8_rng_p_2961 : FcLB (evalCNF [[0, 15], [9, 16], [9, 17], [11, 18], [13, 14, 17], [14, 15, 18]]) 11 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2960

theorem s_M8_rng_p_2962 : FcLB (evalCNF [[0, 15], [10, 11, 18], [13, 14, 17], [14, 15, 18]]) 9 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_845

theorem s_M8_rng_p_2963 : FcLB (evalCNF [[10, 17], [14, 18], [10, 11, 18], [13, 14, 17]]) 7 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_1176 s_M8_rng_p_2305

theorem s_M8_rng_p_2964 : FcLB (evalCNF [[10, 17], [10, 11, 18], [13, 14, 17], [14, 15, 18]]) 8 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2963

theorem s_M8_rng_p_2965 : FcLB (evalCNF [[0, 15], [10, 17], [10, 11, 18], [13, 14, 17], [14, 15, 18]]) 9 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2964

theorem s_M8_rng_p_2966 : FcLB (evalCNF [[16], [0, 15], [10, 17], [10, 11, 18], [13, 14, 17], [14, 15, 18]]) 10 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2965

theorem s_M8_rng_p_2967 : FcLB (evalCNF [[9, 10], [9, 16], [10, 18]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_2968 : FcLB (evalCNF [[15], [9, 10], [9, 16], [10, 18]]) 5 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2967

theorem s_M8_rng_p_2969 : FcLB (evalCNF [[9, 10], [9, 16], [10, 18], [15, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_2970 : FcLB (evalCNF [[0, 15], [9, 10], [9, 16], [10, 18], [15, 18]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_2968 s_M8_rng_p_2969

theorem s_M8_rng_p_2971 : FcLB (evalCNF [[0, 15], [9, 10], [9, 16], [10, 18], [14, 15, 18]]) 8 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2970

theorem s_M8_rng_p_2972 : FcLB (evalCNF [[0, 15], [9, 16], [10, 18], [9, 10, 17], [14, 15, 18]]) 9 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2971

theorem s_M8_rng_p_2973 : FcLB (evalCNF [[0, 15], [9, 16], [9, 10, 17], [10, 11, 18], [14, 15, 18]]) 10 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2972

theorem s_M8_rng_p_2974 : FcLB (evalCNF [[0, 15], [10, 17], [10, 18], [14, 17], [14, 15, 18]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_1752 s_M8_rng_p_44

theorem s_M8_rng_p_2975 : FcLB (evalCNF [[0, 15], [10, 18], [14, 17], [9, 10, 17], [14, 15, 18]]) 9 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_2974 s_M8_rng_p_2891

theorem s_M8_rng_p_2976 : FcLB (evalCNF [[0, 15], [14, 17], [9, 10, 17], [10, 11, 18], [14, 15, 18]]) 10 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2975

theorem s_M8_rng_p_2977 : FcLB (evalCNF [[0, 15], [9, 10, 17], [10, 11, 18], [13, 14, 17], [14, 15, 18]]) 11 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2976

theorem s_M8_rng_p_2978 : FcLB (evalCNF [[0, 15], [14, 15], [14, 17]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_2979 : FcLB (evalCNF [[9], [0, 15], [14, 15], [14, 17]]) 5 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2978

theorem s_M8_rng_p_2980 : FcLB (evalCNF [[0, 15], [9, 17], [14, 15], [14, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_2981 : FcLB (evalCNF [[0, 15], [9, 16], [9, 17], [14, 15], [14, 17]]) 7 :=
  cnf_split2 (v := 16) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_2979 s_M8_rng_p_2980

theorem s_M8_rng_p_2982 : FcLB (evalCNF [[0, 15], [9, 16], [14, 15], [14, 17], [9, 10, 17]]) 8 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2981

theorem s_M8_rng_p_2983 : FcLB (evalCNF [[0, 15], [9, 16], [14, 17], [9, 10, 17], [14, 15, 18]]) 9 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2982

theorem s_M8_rng_p_2984 : FcLB (evalCNF [[0, 15], [9, 16], [9, 10, 17], [13, 14, 17], [14, 15, 18]]) 10 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2983

theorem s_M8_rng_p_2985 : FcLB (evalCNF [[9], [10, 18], [14, 17], [14, 18]]) 5 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_179

theorem s_M8_rng_p_2986 : FcLB (evalCNF [[9, 16], [10, 18], [14, 17], [14, 18], [9, 10, 17]]) 7 :=
  cnf_split2 (v := 16) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_2985 s_M8_rng_p_90

theorem s_M8_rng_p_2987 : FcLB (evalCNF [[9, 16], [10, 18], [14, 17], [9, 10, 17], [14, 15, 18]]) 9 :=
  cnf_split2 (v := 15) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_2986 s_M8_rng_p_255

theorem s_M8_rng_p_2988 : FcLB (evalCNF [[9, 16], [14, 17], [9, 10, 17], [10, 11, 18], [14, 15, 18]]) 10 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2987

theorem s_M8_rng_p_2989 : FcLB (evalCNF [[9, 16], [9, 10, 17], [10, 11, 18], [13, 14, 17], [14, 15, 18]]) 11 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2988

theorem s_M8_rng_p_2990 : FcLB (evalCNF [[14, 18], [9, 10, 17], [10, 11, 18], [13, 14, 17]]) 8 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2395

theorem s_M8_rng_p_2991 : FcLB (evalCNF [[9, 16], [14, 18], [9, 10, 17], [10, 11, 18], [13, 14, 17]]) 9 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2990

theorem s_M8_rng_p_2992 : FcLB (evalCNF [[0], [9, 16], [14, 18], [9, 10, 17], [10, 11, 18], [13, 14, 17]]) 10 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2991

theorem s_M8_rng_p_2993 : FcLB (evalCNF [[9, 16], [14, 17], [9, 10, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_2994 : FcLB (evalCNF [[9, 16], [14, 17]]) 3 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1712

theorem s_M8_rng_p_2995 : FcLB (evalCNF [[10], [9, 16], [14, 17]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2994

theorem s_M8_rng_p_2996 : FcLB (evalCNF [[9], [10, 11]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1228

theorem s_M8_rng_p_2997 : FcLB (evalCNF [[9, 16], [10, 11]]) 3 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2996

theorem s_M8_rng_p_2998 : FcLB (evalCNF [[17], [9, 16], [10, 11]]) 4 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2997

theorem s_M8_rng_p_2999 : FcLB (evalCNF [[17], [9, 16]]) 2 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_137

end FcKernel.Certs
