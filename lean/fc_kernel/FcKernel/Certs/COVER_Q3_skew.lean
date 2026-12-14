import FcKernel.CertHelpers

namespace FcKernel.Certs

theorem s_COVER_Q3_skew_0 : FcLB (evalCNF [[6, 7], [7, 9]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_skew_1 : FcLB (evalCNF [[5], [6, 7], [7, 9]]) 3 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_0

theorem s_COVER_Q3_skew_2 : FcLB (evalCNF [[3], [5], [6, 7], [7, 9]]) 4 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_1

theorem s_COVER_Q3_skew_3 : FcLB (evalCNF [[3, 6], [5, 9], [6, 7], [7, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_skew_4 : FcLB (evalCNF [[2, 5], [5, 9], [6, 7], [7, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_skew_5 : FcLB (evalCNF [[2, 3], [3, 6], [6, 7], [7, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_skew_6 : FcLB (evalCNF [[2, 3], [2, 5], [5, 9], [7, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_skew_7 : FcLB (evalCNF [[2, 3], [2, 5], [3, 6], [5, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_skew_8 : FcLB (evalCNF [[2, 3], [2, 5], [3, 6], [6, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_skew_9 : FcLB (evalCNF [[5, 9], [7, 9]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_skew_10 : FcLB (evalCNF [[6], [5, 9], [7, 9]]) 3 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_9

theorem s_COVER_Q3_skew_11 : FcLB (evalCNF [[2], [6], [5, 9], [7, 9]]) 4 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_10

theorem s_COVER_Q3_skew_12 : FcLB (evalCNF [[3, 6], [6, 7]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_skew_13 : FcLB (evalCNF [[9], [3, 6], [6, 7]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_12

theorem s_COVER_Q3_skew_14 : FcLB (evalCNF [[2], [9], [3, 6], [6, 7]]) 4 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_13

theorem s_COVER_Q3_skew_15 : FcLB (evalCNF [[2, 5], [5, 9]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_skew_16 : FcLB (evalCNF [[7], [2, 5], [5, 9]]) 3 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_15

theorem s_COVER_Q3_skew_17 : FcLB (evalCNF [[3], [7], [2, 5], [5, 9]]) 4 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_16

theorem s_COVER_Q3_skew_18 : FcLB (evalCNF [[2, 3], [2, 5]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_skew_19 : FcLB (evalCNF [[9], [2, 3], [2, 5]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_18

theorem s_COVER_Q3_skew_20 : FcLB (evalCNF [[6], [9], [2, 3], [2, 5]]) 4 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_19

theorem s_COVER_Q3_skew_21 : FcLB (evalCNF [[2, 3], [2, 5], [3, 6], [5, 9], [6, 7], [7, 9]]) 8 :=
  have hn : isNormCNF [[2, 3], [2, 5], [3, 6], [5, 9], [6, 7], [7, 9]] = true := rfl
  have hr0_2 : restrictCNF [[2, 3], [2, 5], [3, 6], [5, 9], [6, 7], [7, 9]] 2 false = [[3], [5], [6, 7], [7, 9]] := rfl
  have hn0_2 : isNormCNF [[3], [5], [6, 7], [7, 9]] = true := rfl
  have hr1_2 : restrictCNF [[2, 3], [2, 5], [3, 6], [5, 9], [6, 7], [7, 9]] 2 true = [[3, 6], [5, 9], [6, 7], [7, 9]] := rfl
  have hr0_3 : restrictCNF [[2, 3], [2, 5], [3, 6], [5, 9], [6, 7], [7, 9]] 3 false = [[2], [6], [5, 9], [7, 9]] := rfl
  have hn0_3 : isNormCNF [[2], [6], [5, 9], [7, 9]] = true := rfl
  have hr1_3 : restrictCNF [[2, 3], [2, 5], [3, 6], [5, 9], [6, 7], [7, 9]] 3 true = [[2, 5], [5, 9], [6, 7], [7, 9]] := rfl
  have hn1_3 : isNormCNF [[2, 5], [5, 9], [6, 7], [7, 9]] = true := rfl
  have hr0_5 : restrictCNF [[2, 3], [2, 5], [3, 6], [5, 9], [6, 7], [7, 9]] 5 false = [[2], [9], [3, 6], [6, 7]] := rfl
  have hn0_5 : isNormCNF [[2], [9], [3, 6], [6, 7]] = true := rfl
  have hr1_5 : restrictCNF [[2, 3], [2, 5], [3, 6], [5, 9], [6, 7], [7, 9]] 5 true = [[2, 3], [3, 6], [6, 7], [7, 9]] := rfl
  have hn1_5 : isNormCNF [[2, 3], [3, 6], [6, 7], [7, 9]] = true := rfl
  have hr0_6 : restrictCNF [[2, 3], [2, 5], [3, 6], [5, 9], [6, 7], [7, 9]] 6 false = [[3], [7], [2, 5], [5, 9]] := rfl
  have hn0_6 : isNormCNF [[3], [7], [2, 5], [5, 9]] = true := rfl
  have hr1_6 : restrictCNF [[2, 3], [2, 5], [3, 6], [5, 9], [6, 7], [7, 9]] 6 true = [[2, 3], [2, 5], [5, 9], [7, 9]] := rfl
  have hn1_6 : isNormCNF [[2, 3], [2, 5], [5, 9], [7, 9]] = true := rfl
  have hr0_7 : restrictCNF [[2, 3], [2, 5], [3, 6], [5, 9], [6, 7], [7, 9]] 7 false = [[6], [9], [2, 3], [2, 5]] := rfl
  have hn0_7 : isNormCNF [[6], [9], [2, 3], [2, 5]] = true := rfl
  have hr1_7 : restrictCNF [[2, 3], [2, 5], [3, 6], [5, 9], [6, 7], [7, 9]] 7 true = [[2, 3], [2, 5], [3, 6], [5, 9]] := rfl
  have hn1_7 : isNormCNF [[2, 3], [2, 5], [3, 6], [5, 9]] = true := rfl
  have hr0_9 : restrictCNF [[2, 3], [2, 5], [3, 6], [5, 9], [6, 7], [7, 9]] 9 false = [[5], [7], [2, 3], [3, 6]] := rfl
  have hn0_9 : isNormCNF [[5], [7], [2, 3], [3, 6]] = true := rfl
  have hr1_9 : restrictCNF [[2, 3], [2, 5], [3, 6], [5, 9], [6, 7], [7, 9]] 9 true = [[2, 3], [2, 5], [3, 6], [6, 7]] := rfl
  have hn1_9 : isNormCNF [[2, 3], [2, 5], [3, 6], [6, 7]] = true := rfl
  cnf_first_gate (vs := [2, 3, 5, 6, 7, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_2 rfl (le_of_ble rfl) s_COVER_Q3_skew_3) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_4) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_3) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_3)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_2 rfl (le_of_ble rfl) s_COVER_Q3_skew_3) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_5) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_3) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_3)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_2 rfl (le_of_ble rfl) s_COVER_Q3_skew_3) (fg_km2_d2 hn hn0_2 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_6) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_3) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_3)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_2 rfl (le_of_ble rfl) s_COVER_Q3_skew_3) (fg_km2_d2 hn hn0_2 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_7) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_3) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_3)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_2 rfl (le_of_ble rfl) s_COVER_Q3_skew_3) (fg_km2_d2 hn hn0_2 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_8) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_3) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_3)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_11 rfl (le_of_ble rfl) s_COVER_Q3_skew_4) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_5) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_4) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_4)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_11 rfl (le_of_ble rfl) s_COVER_Q3_skew_4) (fg_km2_d2 hn hn0_3 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_6) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_4) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_4)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_11 rfl (le_of_ble rfl) s_COVER_Q3_skew_4) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_7) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_4) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_4)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_11 rfl (le_of_ble rfl) s_COVER_Q3_skew_4) (fg_km2_d2 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_8) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_4) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_4)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_14 rfl (le_of_ble rfl) s_COVER_Q3_skew_5) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_6) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_5) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_5)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_14 rfl (le_of_ble rfl) s_COVER_Q3_skew_5) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_7) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_5) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_5)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_14 rfl (le_of_ble rfl) s_COVER_Q3_skew_5) (fg_km2_d2 hn hn0_5 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_8) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_5) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_5)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_17 rfl (le_of_ble rfl) s_COVER_Q3_skew_6) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_7) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_6) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_6)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_17 rfl (le_of_ble rfl) s_COVER_Q3_skew_6) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_8) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_6) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_6)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_20 rfl (le_of_ble rfl) s_COVER_Q3_skew_7) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_8) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_7) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_7)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_COVER_Q3_skew_22 : FcLB (evalCNF [[2, 3], [2, 5], [6, 7], [7, 9], [3, 6, 8], [5, 8, 9]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_21

theorem s_COVER_Q3_skew_23 : FcLB (evalCNF [[2, 3], [6, 7], [7, 9], [2, 4, 5], [3, 6, 8], [5, 8, 9]]) 10 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_22

theorem s_COVER_Q3_skew_24 : FcLB (evalCNF [[0], [2, 3], [6, 7], [7, 9], [2, 4, 5], [3, 6, 8], [5, 8, 9]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_23

theorem s_COVER_Q3_skew_25 : FcLB (evalCNF [[2, 3], [3, 8], [5, 8]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_skew_26 : FcLB (evalCNF [[4], [2, 3], [3, 8], [5, 8]]) 5 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_25

theorem s_COVER_Q3_skew_27 : FcLB (evalCNF [[2, 3], [3, 8], [5, 8], [2, 4, 5]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_skew_28 : FcLB (evalCNF [[0, 4], [2, 3], [3, 8], [5, 8], [2, 4, 5]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_skew_26 s_COVER_Q3_skew_27

theorem s_COVER_Q3_skew_29 : FcLB (evalCNF [[2, 3], [5, 8], [2, 4, 5]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_skew_30 : FcLB (evalCNF [[0, 4], [5, 8], [2, 4, 5]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_skew_31 : FcLB (evalCNF [[5]]) 0 :=
  cnf_triv [[5]]

theorem s_COVER_Q3_skew_32 : FcLB (evalCNF [[5, 8]]) 1 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_31

theorem s_COVER_Q3_skew_33 : FcLB (evalCNF [[2], [5, 8]]) 2 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_32

theorem s_COVER_Q3_skew_34 : FcLB (evalCNF [[2, 3], [5, 8]]) 3 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_33

theorem s_COVER_Q3_skew_35 : FcLB (evalCNF [[4], [2, 3], [5, 8]]) 4 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_34

theorem s_COVER_Q3_skew_36 : FcLB (evalCNF [[0], [5, 8]]) 2 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_32

theorem s_COVER_Q3_skew_37 : FcLB (evalCNF [[0, 4], [5, 8]]) 3 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_36

theorem s_COVER_Q3_skew_38 : FcLB (evalCNF [[2], [0, 4], [5, 8]]) 4 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_37

theorem s_COVER_Q3_skew_39 : FcLB (evalCNF [[4], [5, 8]]) 2 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_32

theorem s_COVER_Q3_skew_40 : FcLB (evalCNF [[2], [4], [5, 8]]) 3 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_39

theorem s_COVER_Q3_skew_41 : FcLB (evalCNF [[0, 4], [2, 3], [5, 8], [2, 4, 5]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 3) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_skew_29 s_COVER_Q3_skew_30 s_COVER_Q3_skew_35 s_COVER_Q3_skew_38 s_COVER_Q3_skew_40

theorem s_COVER_Q3_skew_42 : FcLB (evalCNF [[0, 4], [2, 3], [5, 8], [2, 4, 5], [3, 6, 8]]) 9 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_skew_28 s_COVER_Q3_skew_41

theorem s_COVER_Q3_skew_43 : FcLB (evalCNF [[0, 4], [2, 3], [2, 4, 5], [3, 6, 8], [5, 8, 9]]) 10 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_42

theorem s_COVER_Q3_skew_44 : FcLB (evalCNF [[0, 4], [2, 3], [7, 9], [2, 4, 5], [3, 6, 8], [5, 8, 9]]) 11 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_43

theorem s_COVER_Q3_skew_45 : FcLB (evalCNF [[2, 3], [7, 9], [1, 6, 7], [2, 4, 5], [3, 6, 8], [5, 8, 9]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_23

theorem s_COVER_Q3_skew_46 : FcLB (evalCNF [[4], [5, 9], [7, 9]]) 3 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_9

theorem s_COVER_Q3_skew_47 : FcLB (evalCNF [[1], [4], [5, 9], [7, 9]]) 4 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_46

theorem s_COVER_Q3_skew_48 : FcLB (evalCNF [[1, 7], [4, 5], [5, 9], [7, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_skew_49 : FcLB (evalCNF [[0, 4], [4, 5], [5, 9], [7, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_skew_50 : FcLB (evalCNF [[0, 1], [1, 7], [5, 9], [7, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_skew_51 : FcLB (evalCNF [[0, 1], [0, 4], [1, 7], [7, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_skew_52 : FcLB (evalCNF [[0, 1], [0, 4], [4, 5], [5, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_skew_53 : FcLB (evalCNF [[0, 1], [0, 4], [1, 7], [4, 5]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_skew_54 : FcLB (evalCNF [[4, 5], [5, 9]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_skew_55 : FcLB (evalCNF [[7], [4, 5], [5, 9]]) 3 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_54

theorem s_COVER_Q3_skew_56 : FcLB (evalCNF [[0], [7], [4, 5], [5, 9]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_55

theorem s_COVER_Q3_skew_57 : FcLB (evalCNF [[1, 7], [7, 9]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_skew_58 : FcLB (evalCNF [[5], [1, 7], [7, 9]]) 3 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_57

theorem s_COVER_Q3_skew_59 : FcLB (evalCNF [[0], [5], [1, 7], [7, 9]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_58

theorem s_COVER_Q3_skew_60 : FcLB (evalCNF [[0, 1], [1, 7]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_skew_61 : FcLB (evalCNF [[9], [0, 1], [1, 7]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_60

theorem s_COVER_Q3_skew_62 : FcLB (evalCNF [[4], [9], [0, 1], [1, 7]]) 4 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_61

theorem s_COVER_Q3_skew_63 : FcLB (evalCNF [[0, 4], [4, 5]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_skew_64 : FcLB (evalCNF [[9], [0, 4], [4, 5]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_63

theorem s_COVER_Q3_skew_65 : FcLB (evalCNF [[1], [9], [0, 4], [4, 5]]) 4 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_64

theorem s_COVER_Q3_skew_66 : FcLB (evalCNF [[0, 1], [0, 4], [1, 7], [4, 5], [5, 9], [7, 9]]) 8 :=
  have hn : isNormCNF [[0, 1], [0, 4], [1, 7], [4, 5], [5, 9], [7, 9]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [0, 4], [1, 7], [4, 5], [5, 9], [7, 9]] 0 false = [[1], [4], [5, 9], [7, 9]] := rfl
  have hn0_0 : isNormCNF [[1], [4], [5, 9], [7, 9]] = true := rfl
  have hr1_0 : restrictCNF [[0, 1], [0, 4], [1, 7], [4, 5], [5, 9], [7, 9]] 0 true = [[1, 7], [4, 5], [5, 9], [7, 9]] := rfl
  have hr0_1 : restrictCNF [[0, 1], [0, 4], [1, 7], [4, 5], [5, 9], [7, 9]] 1 false = [[0], [7], [4, 5], [5, 9]] := rfl
  have hn0_1 : isNormCNF [[0], [7], [4, 5], [5, 9]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [0, 4], [1, 7], [4, 5], [5, 9], [7, 9]] 1 true = [[0, 4], [4, 5], [5, 9], [7, 9]] := rfl
  have hn1_1 : isNormCNF [[0, 4], [4, 5], [5, 9], [7, 9]] = true := rfl
  have hr0_4 : restrictCNF [[0, 1], [0, 4], [1, 7], [4, 5], [5, 9], [7, 9]] 4 false = [[0], [5], [1, 7], [7, 9]] := rfl
  have hn0_4 : isNormCNF [[0], [5], [1, 7], [7, 9]] = true := rfl
  have hr1_4 : restrictCNF [[0, 1], [0, 4], [1, 7], [4, 5], [5, 9], [7, 9]] 4 true = [[0, 1], [1, 7], [5, 9], [7, 9]] := rfl
  have hn1_4 : isNormCNF [[0, 1], [1, 7], [5, 9], [7, 9]] = true := rfl
  have hr0_5 : restrictCNF [[0, 1], [0, 4], [1, 7], [4, 5], [5, 9], [7, 9]] 5 false = [[4], [9], [0, 1], [1, 7]] := rfl
  have hn0_5 : isNormCNF [[4], [9], [0, 1], [1, 7]] = true := rfl
  have hr1_5 : restrictCNF [[0, 1], [0, 4], [1, 7], [4, 5], [5, 9], [7, 9]] 5 true = [[0, 1], [0, 4], [1, 7], [7, 9]] := rfl
  have hn1_5 : isNormCNF [[0, 1], [0, 4], [1, 7], [7, 9]] = true := rfl
  have hr0_7 : restrictCNF [[0, 1], [0, 4], [1, 7], [4, 5], [5, 9], [7, 9]] 7 false = [[1], [9], [0, 4], [4, 5]] := rfl
  have hn0_7 : isNormCNF [[1], [9], [0, 4], [4, 5]] = true := rfl
  have hr1_7 : restrictCNF [[0, 1], [0, 4], [1, 7], [4, 5], [5, 9], [7, 9]] 7 true = [[0, 1], [0, 4], [4, 5], [5, 9]] := rfl
  have hn1_7 : isNormCNF [[0, 1], [0, 4], [4, 5], [5, 9]] = true := rfl
  have hr0_9 : restrictCNF [[0, 1], [0, 4], [1, 7], [4, 5], [5, 9], [7, 9]] 9 false = [[5], [7], [0, 1], [0, 4]] := rfl
  have hn0_9 : isNormCNF [[5], [7], [0, 1], [0, 4]] = true := rfl
  have hr1_9 : restrictCNF [[0, 1], [0, 4], [1, 7], [4, 5], [5, 9], [7, 9]] 9 true = [[0, 1], [0, 4], [1, 7], [4, 5]] := rfl
  have hn1_9 : isNormCNF [[0, 1], [0, 4], [1, 7], [4, 5]] = true := rfl
  cnf_first_gate (vs := [0, 1, 4, 5, 7, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_1 hr0_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_47 rfl (le_of_ble rfl) s_COVER_Q3_skew_48) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_49) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_48) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_48)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_47 rfl (le_of_ble rfl) s_COVER_Q3_skew_48) (fg_km2_d2 hn hn0_0 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_50) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_48) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_48)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_47 rfl (le_of_ble rfl) s_COVER_Q3_skew_48) (fg_km2_d2 hn hn0_0 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_51) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_48) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_48)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_47 rfl (le_of_ble rfl) s_COVER_Q3_skew_48) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_52) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_48) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_48)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_47 rfl (le_of_ble rfl) s_COVER_Q3_skew_48) (fg_km2_d2 hn hn0_0 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_53) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_48) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_48)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_56 rfl (le_of_ble rfl) s_COVER_Q3_skew_49) (fg_km2_d2 hn hn0_1 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_50) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_49) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_49)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_56 rfl (le_of_ble rfl) s_COVER_Q3_skew_49) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_51) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_49) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_49)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_56 rfl (le_of_ble rfl) s_COVER_Q3_skew_49) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_52) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_49) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_49)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_56 rfl (le_of_ble rfl) s_COVER_Q3_skew_49) (fg_km2_d2 hn hn0_1 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_53) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_49) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_49)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_59 rfl (le_of_ble rfl) s_COVER_Q3_skew_50) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_51) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_50) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_50)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_59 rfl (le_of_ble rfl) s_COVER_Q3_skew_50) (fg_km2_d2 hn hn0_4 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_52) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_50) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_50)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_59 rfl (le_of_ble rfl) s_COVER_Q3_skew_50) (fg_km2_d2 hn hn0_4 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_53) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_50) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_50)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_62 rfl (le_of_ble rfl) s_COVER_Q3_skew_51) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_52) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_51) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_51)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_62 rfl (le_of_ble rfl) s_COVER_Q3_skew_51) (fg_km2_d2 hn hn0_5 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_53) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_51) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_51)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_65 rfl (le_of_ble rfl) s_COVER_Q3_skew_52) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_53) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_52) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_52)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_COVER_Q3_skew_67 : FcLB (evalCNF [[0, 1], [0, 4], [1, 7], [4, 5], [7, 9], [5, 8, 9]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_66

theorem s_COVER_Q3_skew_68 : FcLB (evalCNF [[0, 1], [0, 4], [4, 5], [7, 9], [1, 6, 7], [5, 8, 9]]) 10 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_67

theorem s_COVER_Q3_skew_69 : FcLB (evalCNF [[3], [0, 1], [0, 4], [4, 5], [7, 9], [1, 6, 7], [5, 8, 9]]) 11 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_68

theorem s_COVER_Q3_skew_70 : FcLB (evalCNF [[6, 8], [7, 9], [8, 9]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_skew_71 : FcLB (evalCNF [[1], [6, 8], [7, 9], [8, 9]]) 5 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_70

theorem s_COVER_Q3_skew_72 : FcLB (evalCNF [[6, 8], [7, 9], [8, 9], [1, 6, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_skew_73 : FcLB (evalCNF [[0, 1], [6, 8], [7, 9], [8, 9], [1, 6, 7]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_skew_71 s_COVER_Q3_skew_72

theorem s_COVER_Q3_skew_74 : FcLB (evalCNF [[6, 8], [7, 9], [1, 6, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_skew_75 : FcLB (evalCNF [[0, 1], [7, 9], [1, 6, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_skew_76 : FcLB (evalCNF [[7]]) 0 :=
  cnf_triv [[7]]

theorem s_COVER_Q3_skew_77 : FcLB (evalCNF [[7, 9]]) 1 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_76

theorem s_COVER_Q3_skew_78 : FcLB (evalCNF [[6], [7, 9]]) 2 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_77

theorem s_COVER_Q3_skew_79 : FcLB (evalCNF [[6, 8], [7, 9]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_78

theorem s_COVER_Q3_skew_80 : FcLB (evalCNF [[1], [6, 8], [7, 9]]) 4 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_79

theorem s_COVER_Q3_skew_81 : FcLB (evalCNF [[0], [7, 9]]) 2 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_77

theorem s_COVER_Q3_skew_82 : FcLB (evalCNF [[0, 1], [7, 9]]) 3 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_81

theorem s_COVER_Q3_skew_83 : FcLB (evalCNF [[6], [0, 1], [7, 9]]) 4 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_82

theorem s_COVER_Q3_skew_84 : FcLB (evalCNF [[1], [6], [7, 9]]) 3 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_78

theorem s_COVER_Q3_skew_85 : FcLB (evalCNF [[0, 1], [6, 8], [7, 9], [1, 6, 7]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 8) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_skew_74 s_COVER_Q3_skew_75 s_COVER_Q3_skew_80 s_COVER_Q3_skew_83 s_COVER_Q3_skew_84

theorem s_COVER_Q3_skew_86 : FcLB (evalCNF [[0, 1], [6, 8], [7, 9], [1, 6, 7], [5, 8, 9]]) 9 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_skew_73 s_COVER_Q3_skew_85

theorem s_COVER_Q3_skew_87 : FcLB (evalCNF [[0, 1], [0, 4], [6, 8], [7, 9], [1, 6, 7], [5, 8, 9]]) 10 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_86

theorem s_COVER_Q3_skew_88 : FcLB (evalCNF [[0, 1], [0, 4], [7, 9], [1, 6, 7], [3, 6, 8], [5, 8, 9]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_87

theorem s_COVER_Q3_skew_89 : FcLB (evalCNF [[2], [0, 1], [0, 4], [6, 8], [7, 9], [1, 6, 7], [5, 8, 9]]) 11 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_87

theorem s_COVER_Q3_skew_90 : FcLB (evalCNF [[0, 1], [0, 4], [7, 9], [1, 6, 7], [2, 4, 5], [5, 8, 9]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_68

theorem s_COVER_Q3_skew_91 : FcLB (evalCNF [[2, 3], [2, 5], [7, 9], [1, 6, 7], [3, 6, 8], [5, 8, 9]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_22

theorem s_COVER_Q3_skew_92 : FcLB (evalCNF [[0], [2, 3], [2, 5], [7, 9], [1, 6, 7], [3, 6, 8], [5, 8, 9]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_91

theorem s_COVER_Q3_skew_93 : FcLB (evalCNF [[0, 1], [7, 9], [1, 6, 7], [3, 6, 8], [5, 8, 9]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_86

theorem s_COVER_Q3_skew_94 : FcLB (evalCNF [[0, 1], [2, 3], [7, 9], [1, 6, 7], [3, 6, 8], [5, 8, 9]]) 11 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_93

theorem s_COVER_Q3_skew_95 : FcLB (evalCNF [[2, 3], [3, 8], [7, 9], [8, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_skew_96 : FcLB (evalCNF [[4], [2, 3], [3, 8], [7, 9], [8, 9]]) 6 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_95

theorem s_COVER_Q3_skew_97 : FcLB (evalCNF [[1], [4], [2, 3], [3, 8], [7, 9], [8, 9]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_96

theorem s_COVER_Q3_skew_98 : FcLB (evalCNF [[3, 8], [7, 9], [8, 9]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_skew_99 : FcLB (evalCNF [[2], [3, 8], [7, 9], [8, 9]]) 5 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_98

theorem s_COVER_Q3_skew_100 : FcLB (evalCNF [[2, 3], [2, 4], [3, 8], [7, 9], [8, 9]]) 7 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_skew_99 s_COVER_Q3_skew_95

theorem s_COVER_Q3_skew_101 : FcLB (evalCNF [[1, 7], [2, 3], [2, 4], [3, 8], [7, 9], [8, 9]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_100

theorem s_COVER_Q3_skew_102 : FcLB (evalCNF [[0, 4], [2, 3], [2, 4], [3, 8], [7, 9], [8, 9]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_100

theorem s_COVER_Q3_skew_103 : FcLB (evalCNF [[1, 7], [7, 9], [8, 9]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_skew_104 : FcLB (evalCNF [[0], [1, 7], [7, 9], [8, 9]]) 5 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_103

theorem s_COVER_Q3_skew_105 : FcLB (evalCNF [[0, 1], [1, 7], [7, 9], [8, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_skew_106 : FcLB (evalCNF [[0, 1], [0, 4], [1, 7], [7, 9], [8, 9]]) 7 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_skew_104 s_COVER_Q3_skew_105

theorem s_COVER_Q3_skew_107 : FcLB (evalCNF [[0, 1], [0, 4], [1, 7], [3, 8], [7, 9], [8, 9]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_106

theorem s_COVER_Q3_skew_108 : FcLB (evalCNF [[0, 1], [0, 4], [1, 7], [2, 4], [7, 9], [8, 9]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_106

theorem s_COVER_Q3_skew_109 : FcLB (evalCNF [[2, 3], [3, 8], [8, 9]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_skew_110 : FcLB (evalCNF [[7], [2, 3], [3, 8], [8, 9]]) 5 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_109

theorem s_COVER_Q3_skew_111 : FcLB (evalCNF [[1, 7], [2, 3], [3, 8], [7, 9], [8, 9]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_skew_110 s_COVER_Q3_skew_95

theorem s_COVER_Q3_skew_112 : FcLB (evalCNF [[0, 1], [1, 7], [2, 3], [3, 8], [7, 9], [8, 9]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_111

theorem s_COVER_Q3_skew_113 : FcLB (evalCNF [[4], [2, 3], [3, 8], [8, 9]]) 5 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_109

theorem s_COVER_Q3_skew_114 : FcLB (evalCNF [[2, 3], [2, 4], [3, 8], [8, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_skew_115 : FcLB (evalCNF [[0, 4], [2, 3], [2, 4], [3, 8], [8, 9]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_skew_113 s_COVER_Q3_skew_114

theorem s_COVER_Q3_skew_116 : FcLB (evalCNF [[0, 1], [0, 4], [2, 3], [2, 4], [3, 8], [8, 9]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_115

theorem s_COVER_Q3_skew_117 : FcLB (evalCNF [[0, 1], [1, 7], [7, 9]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_skew_118 : FcLB (evalCNF [[4], [0, 1], [1, 7], [7, 9]]) 5 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_117

theorem s_COVER_Q3_skew_119 : FcLB (evalCNF [[0, 1], [0, 4], [1, 7], [2, 4], [7, 9]]) 7 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_skew_118 s_COVER_Q3_skew_51

theorem s_COVER_Q3_skew_120 : FcLB (evalCNF [[0, 1], [0, 4], [1, 7], [2, 3], [2, 4], [7, 9]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_119

theorem s_COVER_Q3_skew_121 : FcLB (evalCNF [[2, 3], [2, 4], [3, 8]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_skew_122 : FcLB (evalCNF [[0], [2, 3], [2, 4], [3, 8]]) 5 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_121

theorem s_COVER_Q3_skew_123 : FcLB (evalCNF [[0, 4], [2, 3], [2, 4], [3, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_skew_124 : FcLB (evalCNF [[0, 1], [0, 4], [2, 3], [2, 4], [3, 8]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_skew_122 s_COVER_Q3_skew_123

theorem s_COVER_Q3_skew_125 : FcLB (evalCNF [[0, 1], [0, 4], [1, 7], [2, 3], [2, 4], [3, 8]]) 8 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_124

theorem s_COVER_Q3_skew_126 : FcLB (evalCNF [[7], [2, 3], [2, 4], [3, 8], [8, 9]]) 6 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_114

theorem s_COVER_Q3_skew_127 : FcLB (evalCNF [[0], [7], [2, 3], [2, 4], [3, 8], [8, 9]]) 7 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_126

theorem s_COVER_Q3_skew_128 : FcLB (evalCNF [[4], [0, 1], [1, 7], [7, 9], [8, 9]]) 6 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_105

theorem s_COVER_Q3_skew_129 : FcLB (evalCNF [[3], [4], [0, 1], [1, 7], [7, 9], [8, 9]]) 7 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_128

theorem s_COVER_Q3_skew_130 : FcLB (evalCNF [[8], [0, 1], [0, 4], [1, 7], [7, 9]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_51

theorem s_COVER_Q3_skew_131 : FcLB (evalCNF [[2], [8], [0, 1], [0, 4], [1, 7], [7, 9]]) 7 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_130

theorem s_COVER_Q3_skew_132 : FcLB (evalCNF [[1, 7], [3, 8], [7, 9], [8, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_skew_133 : FcLB (evalCNF [[2], [1, 7], [3, 8], [7, 9], [8, 9]]) 6 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_132

theorem s_COVER_Q3_skew_134 : FcLB (evalCNF [[0], [2], [1, 7], [3, 8], [7, 9], [8, 9]]) 7 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_133

theorem s_COVER_Q3_skew_135 : FcLB (evalCNF [[9], [0, 4], [2, 3], [2, 4], [3, 8]]) 6 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_123

theorem s_COVER_Q3_skew_136 : FcLB (evalCNF [[1], [9], [0, 4], [2, 3], [2, 4], [3, 8]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_135

theorem s_COVER_Q3_skew_137 : FcLB (evalCNF [[0, 1], [0, 4], [1, 7], [2, 4]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_skew_138 : FcLB (evalCNF [[9], [0, 1], [0, 4], [1, 7], [2, 4]]) 6 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_137

theorem s_COVER_Q3_skew_139 : FcLB (evalCNF [[3], [9], [0, 1], [0, 4], [1, 7], [2, 4]]) 7 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_138

theorem s_COVER_Q3_skew_140 : FcLB (evalCNF [[0, 1], [0, 4], [1, 7], [2, 3], [2, 4], [3, 8], [7, 9], [8, 9]]) 11 :=
  have hn : isNormCNF [[0, 1], [0, 4], [1, 7], [2, 3], [2, 4], [3, 8], [7, 9], [8, 9]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [0, 4], [1, 7], [2, 3], [2, 4], [3, 8], [7, 9], [8, 9]] 0 false = [[1], [4], [2, 3], [3, 8], [7, 9], [8, 9]] := rfl
  have hn0_0 : isNormCNF [[1], [4], [2, 3], [3, 8], [7, 9], [8, 9]] = true := rfl
  have hr1_0 : restrictCNF [[0, 1], [0, 4], [1, 7], [2, 3], [2, 4], [3, 8], [7, 9], [8, 9]] 0 true = [[1, 7], [2, 3], [2, 4], [3, 8], [7, 9], [8, 9]] := rfl
  have hr0_1 : restrictCNF [[0, 1], [0, 4], [1, 7], [2, 3], [2, 4], [3, 8], [7, 9], [8, 9]] 1 false = [[0], [7], [2, 3], [2, 4], [3, 8], [8, 9]] := rfl
  have hn0_1 : isNormCNF [[0], [7], [2, 3], [2, 4], [3, 8], [8, 9]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [0, 4], [1, 7], [2, 3], [2, 4], [3, 8], [7, 9], [8, 9]] 1 true = [[0, 4], [2, 3], [2, 4], [3, 8], [7, 9], [8, 9]] := rfl
  have hn1_1 : isNormCNF [[0, 4], [2, 3], [2, 4], [3, 8], [7, 9], [8, 9]] = true := rfl
  have hr0_2 : restrictCNF [[0, 1], [0, 4], [1, 7], [2, 3], [2, 4], [3, 8], [7, 9], [8, 9]] 2 false = [[3], [4], [0, 1], [1, 7], [7, 9], [8, 9]] := rfl
  have hn0_2 : isNormCNF [[3], [4], [0, 1], [1, 7], [7, 9], [8, 9]] = true := rfl
  have hr1_2 : restrictCNF [[0, 1], [0, 4], [1, 7], [2, 3], [2, 4], [3, 8], [7, 9], [8, 9]] 2 true = [[0, 1], [0, 4], [1, 7], [3, 8], [7, 9], [8, 9]] := rfl
  have hn1_2 : isNormCNF [[0, 1], [0, 4], [1, 7], [3, 8], [7, 9], [8, 9]] = true := rfl
  have hr0_3 : restrictCNF [[0, 1], [0, 4], [1, 7], [2, 3], [2, 4], [3, 8], [7, 9], [8, 9]] 3 false = [[2], [8], [0, 1], [0, 4], [1, 7], [7, 9]] := rfl
  have hn0_3 : isNormCNF [[2], [8], [0, 1], [0, 4], [1, 7], [7, 9]] = true := rfl
  have hr1_3 : restrictCNF [[0, 1], [0, 4], [1, 7], [2, 3], [2, 4], [3, 8], [7, 9], [8, 9]] 3 true = [[0, 1], [0, 4], [1, 7], [2, 4], [7, 9], [8, 9]] := rfl
  have hn1_3 : isNormCNF [[0, 1], [0, 4], [1, 7], [2, 4], [7, 9], [8, 9]] = true := rfl
  have hr0_4 : restrictCNF [[0, 1], [0, 4], [1, 7], [2, 3], [2, 4], [3, 8], [7, 9], [8, 9]] 4 false = [[0], [2], [1, 7], [3, 8], [7, 9], [8, 9]] := rfl
  have hn0_4 : isNormCNF [[0], [2], [1, 7], [3, 8], [7, 9], [8, 9]] = true := rfl
  have hr1_4 : restrictCNF [[0, 1], [0, 4], [1, 7], [2, 3], [2, 4], [3, 8], [7, 9], [8, 9]] 4 true = [[0, 1], [1, 7], [2, 3], [3, 8], [7, 9], [8, 9]] := rfl
  have hn1_4 : isNormCNF [[0, 1], [1, 7], [2, 3], [3, 8], [7, 9], [8, 9]] = true := rfl
  have hr0_7 : restrictCNF [[0, 1], [0, 4], [1, 7], [2, 3], [2, 4], [3, 8], [7, 9], [8, 9]] 7 false = [[1], [9], [0, 4], [2, 3], [2, 4], [3, 8]] := rfl
  have hn0_7 : isNormCNF [[1], [9], [0, 4], [2, 3], [2, 4], [3, 8]] = true := rfl
  have hr1_7 : restrictCNF [[0, 1], [0, 4], [1, 7], [2, 3], [2, 4], [3, 8], [7, 9], [8, 9]] 7 true = [[0, 1], [0, 4], [2, 3], [2, 4], [3, 8], [8, 9]] := rfl
  have hn1_7 : isNormCNF [[0, 1], [0, 4], [2, 3], [2, 4], [3, 8], [8, 9]] = true := rfl
  have hr0_8 : restrictCNF [[0, 1], [0, 4], [1, 7], [2, 3], [2, 4], [3, 8], [7, 9], [8, 9]] 8 false = [[3], [9], [0, 1], [0, 4], [1, 7], [2, 4]] := rfl
  have hn0_8 : isNormCNF [[3], [9], [0, 1], [0, 4], [1, 7], [2, 4]] = true := rfl
  have hr1_8 : restrictCNF [[0, 1], [0, 4], [1, 7], [2, 3], [2, 4], [3, 8], [7, 9], [8, 9]] 8 true = [[0, 1], [0, 4], [1, 7], [2, 3], [2, 4], [7, 9]] := rfl
  have hn1_8 : isNormCNF [[0, 1], [0, 4], [1, 7], [2, 3], [2, 4], [7, 9]] = true := rfl
  have hr0_9 : restrictCNF [[0, 1], [0, 4], [1, 7], [2, 3], [2, 4], [3, 8], [7, 9], [8, 9]] 9 false = [[7], [8], [0, 1], [0, 4], [2, 3], [2, 4]] := rfl
  have hn0_9 : isNormCNF [[7], [8], [0, 1], [0, 4], [2, 3], [2, 4]] = true := rfl
  have hr1_9 : restrictCNF [[0, 1], [0, 4], [1, 7], [2, 3], [2, 4], [3, 8], [7, 9], [8, 9]] 9 true = [[0, 1], [0, 4], [1, 7], [2, 3], [2, 4], [3, 8]] := rfl
  have hn1_9 : isNormCNF [[0, 1], [0, 4], [1, 7], [2, 3], [2, 4], [3, 8]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 4, 7, 8, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_1 hr0_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_97 rfl (le_of_ble rfl) s_COVER_Q3_skew_101) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_102) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_101) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_101)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_2 hr0_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_97 rfl (le_of_ble rfl) s_COVER_Q3_skew_101) (fg_km2_d2 hn hn0_0 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_107) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_101) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_101)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_97 rfl (le_of_ble rfl) s_COVER_Q3_skew_101) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_108) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_101) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_101)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_97 rfl (le_of_ble rfl) s_COVER_Q3_skew_101) (fg_km2_d2 hn hn0_0 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_112) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_101) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_101)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_97 rfl (le_of_ble rfl) s_COVER_Q3_skew_101) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_116) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_101) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_101)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_97 rfl (le_of_ble rfl) s_COVER_Q3_skew_101) (fg_km2_d2 hn hn0_0 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_120) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_101) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_101)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_97 rfl (le_of_ble rfl) s_COVER_Q3_skew_101) (fg_km2_d2 hn hn0_0 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_125) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_101) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_101)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_2 hr0_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_127 rfl (le_of_ble rfl) s_COVER_Q3_skew_102) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_107) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_102) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_102)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_127 rfl (le_of_ble rfl) s_COVER_Q3_skew_102) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_108) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_102) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_102)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_127 rfl (le_of_ble rfl) s_COVER_Q3_skew_102) (fg_km2_d2 hn hn0_1 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_112) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_102) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_102)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_127 rfl (le_of_ble rfl) s_COVER_Q3_skew_102) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_116) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_102) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_102)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_127 rfl (le_of_ble rfl) s_COVER_Q3_skew_102) (fg_km2_d2 hn hn0_1 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_120) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_102) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_102)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_127 rfl (le_of_ble rfl) s_COVER_Q3_skew_102) (fg_km2_d2 hn hn0_1 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_125) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_102) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_102)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_129 rfl (le_of_ble rfl) s_COVER_Q3_skew_107) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_108) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_107) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_107)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_129 rfl (le_of_ble rfl) s_COVER_Q3_skew_107) (fg_km2_d2 hn hn0_2 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_112) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_107) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_107)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_129 rfl (le_of_ble rfl) s_COVER_Q3_skew_107) (fg_km2_d2 hn hn0_2 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_116) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_107) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_107)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_129 rfl (le_of_ble rfl) s_COVER_Q3_skew_107) (fg_km2_d2 hn hn0_2 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_120) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_107) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_107)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_129 rfl (le_of_ble rfl) s_COVER_Q3_skew_107) (fg_km2_d2 hn hn0_2 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_125) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_107) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_107)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_131 rfl (le_of_ble rfl) s_COVER_Q3_skew_108) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_112) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_108) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_108)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_131 rfl (le_of_ble rfl) s_COVER_Q3_skew_108) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_116) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_108) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_108)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_131 rfl (le_of_ble rfl) s_COVER_Q3_skew_108) (fg_km2_d2 hn hn0_3 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_120) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_108) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_108)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_131 rfl (le_of_ble rfl) s_COVER_Q3_skew_108) (fg_km2_d2 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_125) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_108) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_108)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_134 rfl (le_of_ble rfl) s_COVER_Q3_skew_112) (fg_km2_d2 hn hn0_4 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_116) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_112) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_112)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_134 rfl (le_of_ble rfl) s_COVER_Q3_skew_112) (fg_km2_d2 hn hn0_4 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_120) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_112) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_112)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_134 rfl (le_of_ble rfl) s_COVER_Q3_skew_112) (fg_km2_d2 hn hn0_4 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_125) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_112) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_112)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_136 rfl (le_of_ble rfl) s_COVER_Q3_skew_116) (fg_km2_d2 hn hn0_7 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_120) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_116) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_116)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_136 rfl (le_of_ble rfl) s_COVER_Q3_skew_116) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_125) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_116) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_116)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_139 rfl (le_of_ble rfl) s_COVER_Q3_skew_120) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_125) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_120) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_120)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_Q3_skew_141 : FcLB (evalCNF [[0, 1], [0, 4], [2, 3], [2, 4], [7, 9], [8, 9], [1, 6, 7], [3, 6, 8]]) 12 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_140

theorem s_COVER_Q3_skew_142 : FcLB (evalCNF [[0, 1], [0, 4], [1, 7], [2, 3], [3, 8], [7, 9], [2, 4, 5], [5, 8, 9]]) 12 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_140

theorem s_COVER_Q3_skew_143 : FcLB (evalCNF [[2, 3], [3, 6]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_skew_144 : FcLB (evalCNF [[4], [2, 3], [3, 6]]) 3 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_143

theorem s_COVER_Q3_skew_145 : FcLB (evalCNF [[1], [4], [2, 3], [3, 6]]) 4 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_144

theorem s_COVER_Q3_skew_146 : FcLB (evalCNF [[1, 6], [2, 3], [2, 4], [3, 6]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_skew_147 : FcLB (evalCNF [[0, 4], [2, 3], [2, 4], [3, 6]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_skew_148 : FcLB (evalCNF [[0, 1], [0, 4], [1, 6], [3, 6]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_skew_149 : FcLB (evalCNF [[0, 1], [0, 4], [1, 6], [2, 4]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_skew_150 : FcLB (evalCNF [[0, 1], [1, 6], [2, 3], [3, 6]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_skew_151 : FcLB (evalCNF [[0, 1], [0, 4], [2, 3], [2, 4]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_skew_152 : FcLB (evalCNF [[2, 3], [2, 4]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_skew_153 : FcLB (evalCNF [[6], [2, 3], [2, 4]]) 3 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_152

theorem s_COVER_Q3_skew_154 : FcLB (evalCNF [[0], [6], [2, 3], [2, 4]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_153

theorem s_COVER_Q3_skew_155 : FcLB (evalCNF [[0, 1], [1, 6]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_skew_156 : FcLB (evalCNF [[4], [0, 1], [1, 6]]) 3 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_155

theorem s_COVER_Q3_skew_157 : FcLB (evalCNF [[3], [4], [0, 1], [1, 6]]) 4 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_156

theorem s_COVER_Q3_skew_158 : FcLB (evalCNF [[0, 1], [0, 4]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_skew_159 : FcLB (evalCNF [[6], [0, 1], [0, 4]]) 3 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_158

theorem s_COVER_Q3_skew_160 : FcLB (evalCNF [[2], [6], [0, 1], [0, 4]]) 4 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_159

theorem s_COVER_Q3_skew_161 : FcLB (evalCNF [[1, 6], [3, 6]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_skew_162 : FcLB (evalCNF [[2], [1, 6], [3, 6]]) 3 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_161

theorem s_COVER_Q3_skew_163 : FcLB (evalCNF [[0], [2], [1, 6], [3, 6]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_162

theorem s_COVER_Q3_skew_164 : FcLB (evalCNF [[0, 1], [0, 4], [1, 6], [2, 3], [2, 4], [3, 6]]) 8 :=
  have hn : isNormCNF [[0, 1], [0, 4], [1, 6], [2, 3], [2, 4], [3, 6]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [0, 4], [1, 6], [2, 3], [2, 4], [3, 6]] 0 false = [[1], [4], [2, 3], [3, 6]] := rfl
  have hn0_0 : isNormCNF [[1], [4], [2, 3], [3, 6]] = true := rfl
  have hr1_0 : restrictCNF [[0, 1], [0, 4], [1, 6], [2, 3], [2, 4], [3, 6]] 0 true = [[1, 6], [2, 3], [2, 4], [3, 6]] := rfl
  have hr0_1 : restrictCNF [[0, 1], [0, 4], [1, 6], [2, 3], [2, 4], [3, 6]] 1 false = [[0], [6], [2, 3], [2, 4]] := rfl
  have hn0_1 : isNormCNF [[0], [6], [2, 3], [2, 4]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [0, 4], [1, 6], [2, 3], [2, 4], [3, 6]] 1 true = [[0, 4], [2, 3], [2, 4], [3, 6]] := rfl
  have hn1_1 : isNormCNF [[0, 4], [2, 3], [2, 4], [3, 6]] = true := rfl
  have hr0_2 : restrictCNF [[0, 1], [0, 4], [1, 6], [2, 3], [2, 4], [3, 6]] 2 false = [[3], [4], [0, 1], [1, 6]] := rfl
  have hn0_2 : isNormCNF [[3], [4], [0, 1], [1, 6]] = true := rfl
  have hr1_2 : restrictCNF [[0, 1], [0, 4], [1, 6], [2, 3], [2, 4], [3, 6]] 2 true = [[0, 1], [0, 4], [1, 6], [3, 6]] := rfl
  have hn1_2 : isNormCNF [[0, 1], [0, 4], [1, 6], [3, 6]] = true := rfl
  have hr0_3 : restrictCNF [[0, 1], [0, 4], [1, 6], [2, 3], [2, 4], [3, 6]] 3 false = [[2], [6], [0, 1], [0, 4]] := rfl
  have hn0_3 : isNormCNF [[2], [6], [0, 1], [0, 4]] = true := rfl
  have hr1_3 : restrictCNF [[0, 1], [0, 4], [1, 6], [2, 3], [2, 4], [3, 6]] 3 true = [[0, 1], [0, 4], [1, 6], [2, 4]] := rfl
  have hn1_3 : isNormCNF [[0, 1], [0, 4], [1, 6], [2, 4]] = true := rfl
  have hr0_4 : restrictCNF [[0, 1], [0, 4], [1, 6], [2, 3], [2, 4], [3, 6]] 4 false = [[0], [2], [1, 6], [3, 6]] := rfl
  have hn0_4 : isNormCNF [[0], [2], [1, 6], [3, 6]] = true := rfl
  have hr1_4 : restrictCNF [[0, 1], [0, 4], [1, 6], [2, 3], [2, 4], [3, 6]] 4 true = [[0, 1], [1, 6], [2, 3], [3, 6]] := rfl
  have hn1_4 : isNormCNF [[0, 1], [1, 6], [2, 3], [3, 6]] = true := rfl
  have hr0_6 : restrictCNF [[0, 1], [0, 4], [1, 6], [2, 3], [2, 4], [3, 6]] 6 false = [[1], [3], [0, 4], [2, 4]] := rfl
  have hn0_6 : isNormCNF [[1], [3], [0, 4], [2, 4]] = true := rfl
  have hr1_6 : restrictCNF [[0, 1], [0, 4], [1, 6], [2, 3], [2, 4], [3, 6]] 6 true = [[0, 1], [0, 4], [2, 3], [2, 4]] := rfl
  have hn1_6 : isNormCNF [[0, 1], [0, 4], [2, 3], [2, 4]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 4, 6]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_1 hr0_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_145 rfl (le_of_ble rfl) s_COVER_Q3_skew_146) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_147) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_146) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_146)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_2 hr0_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_145 rfl (le_of_ble rfl) s_COVER_Q3_skew_146) (fg_km2_d2 hn hn0_0 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_148) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_146) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_146)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_145 rfl (le_of_ble rfl) s_COVER_Q3_skew_146) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_149) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_146) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_146)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_145 rfl (le_of_ble rfl) s_COVER_Q3_skew_146) (fg_km2_d2 hn hn0_0 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_150) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_146) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_146)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_145 rfl (le_of_ble rfl) s_COVER_Q3_skew_146) (fg_km2_d2 hn hn0_0 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_151) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_146) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_146)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_2 hr0_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_154 rfl (le_of_ble rfl) s_COVER_Q3_skew_147) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_148) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_147) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_147)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_154 rfl (le_of_ble rfl) s_COVER_Q3_skew_147) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_149) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_147) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_147)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_154 rfl (le_of_ble rfl) s_COVER_Q3_skew_147) (fg_km2_d2 hn hn0_1 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_150) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_147) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_147)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_154 rfl (le_of_ble rfl) s_COVER_Q3_skew_147) (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_151) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_147) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_147)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_157 rfl (le_of_ble rfl) s_COVER_Q3_skew_148) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_149) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_148) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_148)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_157 rfl (le_of_ble rfl) s_COVER_Q3_skew_148) (fg_km2_d2 hn hn0_2 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_150) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_148) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_148)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_157 rfl (le_of_ble rfl) s_COVER_Q3_skew_148) (fg_km2_d2 hn hn0_2 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_151) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_148) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_148)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_160 rfl (le_of_ble rfl) s_COVER_Q3_skew_149) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_150) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_149) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_149)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_160 rfl (le_of_ble rfl) s_COVER_Q3_skew_149) (fg_km2_d2 hn hn0_3 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_151) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_149) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_149)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_163 rfl (le_of_ble rfl) s_COVER_Q3_skew_150) (fg_km2_d2 hn hn0_4 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_151) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_150) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_150)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_COVER_Q3_skew_165 : FcLB (evalCNF [[0, 1], [0, 4], [1, 6], [2, 3], [2, 4], [3, 6, 8]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_164

theorem s_COVER_Q3_skew_166 : FcLB (evalCNF [[0, 1], [0, 4], [1, 6], [2, 3], [2, 4, 5], [3, 6, 8]]) 10 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_165

theorem s_COVER_Q3_skew_167 : FcLB (evalCNF [[9], [0, 1], [0, 4], [1, 6], [2, 3], [2, 4, 5], [3, 6, 8]]) 11 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_166

theorem s_COVER_Q3_skew_168 : FcLB (evalCNF [[0, 1], [0, 4], [2, 3], [2, 4, 5], [3, 6, 8], [5, 8, 9]]) 11 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_43

theorem s_COVER_Q3_skew_169 : FcLB (evalCNF [[2, 3], [3, 6], [5, 9], [6, 7], [7, 9], [2, 4, 5]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_21

theorem s_COVER_Q3_skew_170 : FcLB (evalCNF [[0], [2, 3], [3, 6], [5, 9], [6, 7], [7, 9], [2, 4, 5]]) 10 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_169

theorem s_COVER_Q3_skew_171 : FcLB (evalCNF [[0, 1], [0, 4], [1, 7], [5, 9], [7, 9], [2, 4, 5]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_66

theorem s_COVER_Q3_skew_172 : FcLB (evalCNF [[3], [0, 1], [0, 4], [1, 7], [5, 9], [7, 9], [2, 4, 5]]) 10 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_171

theorem s_COVER_Q3_skew_173 : FcLB (evalCNF [[2, 5], [5, 9], [7, 9]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_skew_174 : FcLB (evalCNF [[3], [2, 5], [5, 9], [7, 9]]) 5 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_173

theorem s_COVER_Q3_skew_175 : FcLB (evalCNF [[2, 3], [2, 5], [3, 6], [5, 9], [7, 9]]) 7 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_skew_174 s_COVER_Q3_skew_6

theorem s_COVER_Q3_skew_176 : FcLB (evalCNF [[2, 3], [3, 6], [5, 9], [7, 9], [2, 4, 5]]) 8 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_175

theorem s_COVER_Q3_skew_177 : FcLB (evalCNF [[0, 4], [2, 3], [3, 6], [5, 9], [7, 9], [2, 4, 5]]) 9 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_176

theorem s_COVER_Q3_skew_178 : FcLB (evalCNF [[2, 3], [5, 9], [2, 4, 5]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_skew_179 : FcLB (evalCNF [[0, 4], [5, 9], [2, 4, 5]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_skew_180 : FcLB (evalCNF [[5]]) 0 :=
  cnf_triv [[5]]

theorem s_COVER_Q3_skew_181 : FcLB (evalCNF [[5, 9]]) 1 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_180

theorem s_COVER_Q3_skew_182 : FcLB (evalCNF [[2], [5, 9]]) 2 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_181

theorem s_COVER_Q3_skew_183 : FcLB (evalCNF [[2, 3], [5, 9]]) 3 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_182

theorem s_COVER_Q3_skew_184 : FcLB (evalCNF [[4], [2, 3], [5, 9]]) 4 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_183

theorem s_COVER_Q3_skew_185 : FcLB (evalCNF [[0], [5, 9]]) 2 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_181

theorem s_COVER_Q3_skew_186 : FcLB (evalCNF [[0, 4], [5, 9]]) 3 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_185

theorem s_COVER_Q3_skew_187 : FcLB (evalCNF [[2], [0, 4], [5, 9]]) 4 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_186

theorem s_COVER_Q3_skew_188 : FcLB (evalCNF [[4], [5, 9]]) 2 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_181

theorem s_COVER_Q3_skew_189 : FcLB (evalCNF [[2], [4], [5, 9]]) 3 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_188

theorem s_COVER_Q3_skew_190 : FcLB (evalCNF [[0, 4], [2, 3], [5, 9], [2, 4, 5]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 3) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_skew_178 s_COVER_Q3_skew_179 s_COVER_Q3_skew_184 s_COVER_Q3_skew_187 s_COVER_Q3_skew_189

theorem s_COVER_Q3_skew_191 : FcLB (evalCNF [[0, 4], [2, 3], [5, 9], [7, 9], [2, 4, 5]]) 8 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_190

theorem s_COVER_Q3_skew_192 : FcLB (evalCNF [[0, 1], [0, 4], [2, 3], [5, 9], [7, 9], [2, 4, 5]]) 9 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_191

theorem s_COVER_Q3_skew_193 : FcLB (evalCNF [[0, 1], [0, 4], [2, 3], [3, 6], [5, 9], [7, 9], [1, 6, 7], [2, 4, 5]]) 12 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 6) (a1 := true) (a2 := true)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_skew_170 s_COVER_Q3_skew_172 s_COVER_Q3_skew_177 s_COVER_Q3_skew_192 s_COVER_Q3_skew_191

theorem s_COVER_Q3_skew_194 : FcLB (evalCNF [[0, 1], [0, 4], [2, 3], [5, 8], [2, 4, 5], [3, 6, 8]]) 10 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_42

theorem s_COVER_Q3_skew_195 : FcLB (evalCNF [[7], [0, 1], [0, 4], [2, 3], [5, 8], [2, 4, 5], [3, 6, 8]]) 11 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_194

theorem s_COVER_Q3_skew_196 : FcLB (evalCNF [[0, 1], [0, 4], [2, 3], [2, 4], [1, 6, 7], [3, 6, 8]]) 10 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_165

theorem s_COVER_Q3_skew_197 : FcLB (evalCNF [[0, 1], [0, 4], [2, 3], [1, 6, 7], [2, 4, 5], [3, 6, 8]]) 11 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_196

theorem s_COVER_Q3_skew_198 : FcLB (evalCNF [[0, 1], [0, 4], [2, 3], [7, 9], [1, 6, 7], [2, 4, 5], [3, 6, 8], [5, 8, 9]]) 14 :=
  have hn : isNormCNF [[0, 1], [0, 4], [2, 3], [7, 9], [1, 6, 7], [2, 4, 5], [3, 6, 8], [5, 8, 9]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [0, 4], [2, 3], [7, 9], [1, 6, 7], [2, 4, 5], [3, 6, 8], [5, 8, 9]] 0 false = [[1], [4], [2, 3], [7, 9], [3, 6, 8], [5, 8, 9]] := rfl
  have hn0_0 : isNormCNF [[1], [4], [2, 3], [7, 9], [3, 6, 8], [5, 8, 9]] = true := rfl
  have hr1_0 : restrictCNF [[0, 1], [0, 4], [2, 3], [7, 9], [1, 6, 7], [2, 4, 5], [3, 6, 8], [5, 8, 9]] 0 true = [[2, 3], [7, 9], [1, 6, 7], [2, 4, 5], [3, 6, 8], [5, 8, 9]] := rfl
  have hr0_1 : restrictCNF [[0, 1], [0, 4], [2, 3], [7, 9], [1, 6, 7], [2, 4, 5], [3, 6, 8], [5, 8, 9]] 1 false = [[0], [2, 3], [6, 7], [7, 9], [2, 4, 5], [3, 6, 8], [5, 8, 9]] := rfl
  have hn0_1 : isNormCNF [[0], [2, 3], [6, 7], [7, 9], [2, 4, 5], [3, 6, 8], [5, 8, 9]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [0, 4], [2, 3], [7, 9], [1, 6, 7], [2, 4, 5], [3, 6, 8], [5, 8, 9]] 1 true = [[0, 4], [2, 3], [7, 9], [2, 4, 5], [3, 6, 8], [5, 8, 9]] := rfl
  have hn1_1 : isNormCNF [[0, 4], [2, 3], [7, 9], [2, 4, 5], [3, 6, 8], [5, 8, 9]] = true := rfl
  have hr0_2 : restrictCNF [[0, 1], [0, 4], [2, 3], [7, 9], [1, 6, 7], [2, 4, 5], [3, 6, 8], [5, 8, 9]] 2 false = [[3], [0, 1], [0, 4], [4, 5], [7, 9], [1, 6, 7], [5, 8, 9]] := rfl
  have hn0_2 : isNormCNF [[3], [0, 1], [0, 4], [4, 5], [7, 9], [1, 6, 7], [5, 8, 9]] = true := rfl
  have hr1_2 : restrictCNF [[0, 1], [0, 4], [2, 3], [7, 9], [1, 6, 7], [2, 4, 5], [3, 6, 8], [5, 8, 9]] 2 true = [[0, 1], [0, 4], [7, 9], [1, 6, 7], [3, 6, 8], [5, 8, 9]] := rfl
  have hn1_2 : isNormCNF [[0, 1], [0, 4], [7, 9], [1, 6, 7], [3, 6, 8], [5, 8, 9]] = true := rfl
  have hr0_3 : restrictCNF [[0, 1], [0, 4], [2, 3], [7, 9], [1, 6, 7], [2, 4, 5], [3, 6, 8], [5, 8, 9]] 3 false = [[2], [0, 1], [0, 4], [6, 8], [7, 9], [1, 6, 7], [5, 8, 9]] := rfl
  have hn0_3 : isNormCNF [[2], [0, 1], [0, 4], [6, 8], [7, 9], [1, 6, 7], [5, 8, 9]] = true := rfl
  have hr1_3 : restrictCNF [[0, 1], [0, 4], [2, 3], [7, 9], [1, 6, 7], [2, 4, 5], [3, 6, 8], [5, 8, 9]] 3 true = [[0, 1], [0, 4], [7, 9], [1, 6, 7], [2, 4, 5], [5, 8, 9]] := rfl
  have hn1_3 : isNormCNF [[0, 1], [0, 4], [7, 9], [1, 6, 7], [2, 4, 5], [5, 8, 9]] = true := rfl
  have hr0_4 : restrictCNF [[0, 1], [0, 4], [2, 3], [7, 9], [1, 6, 7], [2, 4, 5], [3, 6, 8], [5, 8, 9]] 4 false = [[0], [2, 3], [2, 5], [7, 9], [1, 6, 7], [3, 6, 8], [5, 8, 9]] := rfl
  have hn0_4 : isNormCNF [[0], [2, 3], [2, 5], [7, 9], [1, 6, 7], [3, 6, 8], [5, 8, 9]] = true := rfl
  have hr1_4 : restrictCNF [[0, 1], [0, 4], [2, 3], [7, 9], [1, 6, 7], [2, 4, 5], [3, 6, 8], [5, 8, 9]] 4 true = [[0, 1], [2, 3], [7, 9], [1, 6, 7], [3, 6, 8], [5, 8, 9]] := rfl
  have hn1_4 : isNormCNF [[0, 1], [2, 3], [7, 9], [1, 6, 7], [3, 6, 8], [5, 8, 9]] = true := rfl
  have hr0_5 : restrictCNF [[0, 1], [0, 4], [2, 3], [7, 9], [1, 6, 7], [2, 4, 5], [3, 6, 8], [5, 8, 9]] 5 false = [[0, 1], [0, 4], [2, 3], [2, 4], [7, 9], [8, 9], [1, 6, 7], [3, 6, 8]] := rfl
  have hn0_5 : isNormCNF [[0, 1], [0, 4], [2, 3], [2, 4], [7, 9], [8, 9], [1, 6, 7], [3, 6, 8]] = true := rfl
  have hr1_5 : restrictCNF [[0, 1], [0, 4], [2, 3], [7, 9], [1, 6, 7], [2, 4, 5], [3, 6, 8], [5, 8, 9]] 5 true = [[0, 1], [0, 4], [2, 3], [7, 9], [1, 6, 7], [3, 6, 8]] := rfl
  have hn1_5 : isNormCNF [[0, 1], [0, 4], [2, 3], [7, 9], [1, 6, 7], [3, 6, 8]] = true := rfl
  have hr0_6 : restrictCNF [[0, 1], [0, 4], [2, 3], [7, 9], [1, 6, 7], [2, 4, 5], [3, 6, 8], [5, 8, 9]] 6 false = [[0, 1], [0, 4], [1, 7], [2, 3], [3, 8], [7, 9], [2, 4, 5], [5, 8, 9]] := rfl
  have hn0_6 : isNormCNF [[0, 1], [0, 4], [1, 7], [2, 3], [3, 8], [7, 9], [2, 4, 5], [5, 8, 9]] = true := rfl
  have hr1_6 : restrictCNF [[0, 1], [0, 4], [2, 3], [7, 9], [1, 6, 7], [2, 4, 5], [3, 6, 8], [5, 8, 9]] 6 true = [[0, 1], [0, 4], [2, 3], [7, 9], [2, 4, 5], [5, 8, 9]] := rfl
  have hn1_6 : isNormCNF [[0, 1], [0, 4], [2, 3], [7, 9], [2, 4, 5], [5, 8, 9]] = true := rfl
  have hr0_7 : restrictCNF [[0, 1], [0, 4], [2, 3], [7, 9], [1, 6, 7], [2, 4, 5], [3, 6, 8], [5, 8, 9]] 7 false = [[9], [0, 1], [0, 4], [1, 6], [2, 3], [2, 4, 5], [3, 6, 8]] := rfl
  have hn0_7 : isNormCNF [[9], [0, 1], [0, 4], [1, 6], [2, 3], [2, 4, 5], [3, 6, 8]] = true := rfl
  have hr1_7 : restrictCNF [[0, 1], [0, 4], [2, 3], [7, 9], [1, 6, 7], [2, 4, 5], [3, 6, 8], [5, 8, 9]] 7 true = [[0, 1], [0, 4], [2, 3], [2, 4, 5], [3, 6, 8], [5, 8, 9]] := rfl
  have hn1_7 : isNormCNF [[0, 1], [0, 4], [2, 3], [2, 4, 5], [3, 6, 8], [5, 8, 9]] = true := rfl
  have hr0_8 : restrictCNF [[0, 1], [0, 4], [2, 3], [7, 9], [1, 6, 7], [2, 4, 5], [3, 6, 8], [5, 8, 9]] 8 false = [[0, 1], [0, 4], [2, 3], [3, 6], [5, 9], [7, 9], [1, 6, 7], [2, 4, 5]] := rfl
  have hn0_8 : isNormCNF [[0, 1], [0, 4], [2, 3], [3, 6], [5, 9], [7, 9], [1, 6, 7], [2, 4, 5]] = true := rfl
  have hr1_8 : restrictCNF [[0, 1], [0, 4], [2, 3], [7, 9], [1, 6, 7], [2, 4, 5], [3, 6, 8], [5, 8, 9]] 8 true = [[0, 1], [0, 4], [2, 3], [7, 9], [1, 6, 7], [2, 4, 5]] := rfl
  have hn1_8 : isNormCNF [[0, 1], [0, 4], [2, 3], [7, 9], [1, 6, 7], [2, 4, 5]] = true := rfl
  have hr0_9 : restrictCNF [[0, 1], [0, 4], [2, 3], [7, 9], [1, 6, 7], [2, 4, 5], [3, 6, 8], [5, 8, 9]] 9 false = [[7], [0, 1], [0, 4], [2, 3], [5, 8], [2, 4, 5], [3, 6, 8]] := rfl
  have hn0_9 : isNormCNF [[7], [0, 1], [0, 4], [2, 3], [5, 8], [2, 4, 5], [3, 6, 8]] = true := rfl
  have hr1_9 : restrictCNF [[0, 1], [0, 4], [2, 3], [7, 9], [1, 6, 7], [2, 4, 5], [3, 6, 8], [5, 8, 9]] 9 true = [[0, 1], [0, 4], [2, 3], [1, 6, 7], [2, 4, 5], [3, 6, 8]] := rfl
  have hn1_9 : isNormCNF [[0, 1], [0, 4], [2, 3], [1, 6, 7], [2, 4, 5], [3, 6, 8]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_24) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_44) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_45) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_45)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_69) (fg_km2_d2 hn hn0_0 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_88) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_45) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_45)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_89) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_90) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_45) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_45)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_92) (fg_km2_d2 hn hn0_0 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_94) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_45) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_45)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_141) (fg_km4 hn hn0_0 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_141) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_45) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_45)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_142) (fg_km4 hn hn0_0 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_142) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_45) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_45)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_167) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_168) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_45) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_45)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_193) (fg_km4 hn hn0_0 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_193) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_45) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_45)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_195) (fg_km2_d2 hn hn0_0 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_197) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_45) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_45)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_24) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_24) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_44) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_44)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_24) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_24) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_44) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_44)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_24) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_24) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_44) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_44)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_24) (fg_km1_d2 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_24) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_44) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_44)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_24) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_24) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_44) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_44)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_24) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_24) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_44) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_44)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_24) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_24) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_44) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_44)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_24) (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_24) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_44) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_44)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_69) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_69) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_88) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_88)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_69) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_69) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_88) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_88)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_69) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_69) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_88) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_88)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_69) (fg_km1_d2 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_69) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_88) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_88)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_69) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_69) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_88) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_88)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_69) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_69) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_88) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_88)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_69) (fg_km1_d2 hn hn1_9 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_69) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_88) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_88)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_89) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_89) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_90) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_90)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_89) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_89) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_90) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_90)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_89) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_89) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_90) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_90)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_89) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_89) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_90) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_90)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_89) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_89) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_90) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_90)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_89) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_89) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_90) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_90)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_92) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_92) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_94) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_94)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_92) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_92) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_94) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_94)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_92) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_92) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_94) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_94)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_92) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_92) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_94) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_94)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_92) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_92) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_94) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_94)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_141) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_141) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_142) (fg_km3 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_141)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_141) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_141) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_167) (fg_km2_d2 hn hn1_5 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_168)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_141) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_141) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_193) (fg_km3 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_141)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_141) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_141) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_195) (fg_km2_d2 hn hn1_5 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_197)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_142) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_142) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_167) (fg_km2_d2 hn hn1_6 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_168)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_142) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_142) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_193) (fg_km3 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_142)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_142) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_142) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_195) (fg_km2_d2 hn hn1_6 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_197)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_167) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_167) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_168) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_168)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_167) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_167) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_168) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_168)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_193) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_193) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_195) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_skew_197)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem cert_COVER_Q3_skew : FcLB (evalCNF [[0, 1], [0, 4], [2, 3], [7, 9], [1, 6, 7], [2, 4, 5], [3, 6, 8], [5, 8, 9]]) 14 :=
  s_COVER_Q3_skew_198

end FcKernel.Certs
