import FcKernel.CertHelpers

namespace FcKernel.Certs

theorem s_COVER_Q3_e_0 : FcLB (evalCNF [[5, 10], [9, 10]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_e_1 : FcLB (evalCNF [[4], [5, 10], [9, 10]]) 3 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_0

theorem s_COVER_Q3_e_2 : FcLB (evalCNF [[3], [4], [5, 10], [9, 10]]) 4 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_1

theorem s_COVER_Q3_e_3 : FcLB (evalCNF [[3, 9], [4, 5], [5, 10], [9, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_e_4 : FcLB (evalCNF [[2, 4], [4, 5], [5, 10], [9, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_e_5 : FcLB (evalCNF [[2, 3], [3, 9], [5, 10], [9, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_e_6 : FcLB (evalCNF [[2, 3], [2, 4], [3, 9], [9, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_e_7 : FcLB (evalCNF [[2, 3], [2, 4], [4, 5], [5, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_e_8 : FcLB (evalCNF [[2, 3], [2, 4], [3, 9], [4, 5]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_e_9 : FcLB (evalCNF [[4, 5], [5, 10]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_e_10 : FcLB (evalCNF [[9], [4, 5], [5, 10]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_9

theorem s_COVER_Q3_e_11 : FcLB (evalCNF [[2], [9], [4, 5], [5, 10]]) 4 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_10

theorem s_COVER_Q3_e_12 : FcLB (evalCNF [[3, 9], [9, 10]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_e_13 : FcLB (evalCNF [[5], [3, 9], [9, 10]]) 3 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_12

theorem s_COVER_Q3_e_14 : FcLB (evalCNF [[2], [5], [3, 9], [9, 10]]) 4 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_13

theorem s_COVER_Q3_e_15 : FcLB (evalCNF [[2, 3], [3, 9]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_e_16 : FcLB (evalCNF [[10], [2, 3], [3, 9]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_15

theorem s_COVER_Q3_e_17 : FcLB (evalCNF [[4], [10], [2, 3], [3, 9]]) 4 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_16

theorem s_COVER_Q3_e_18 : FcLB (evalCNF [[2, 4], [4, 5]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_e_19 : FcLB (evalCNF [[10], [2, 4], [4, 5]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_18

theorem s_COVER_Q3_e_20 : FcLB (evalCNF [[3], [10], [2, 4], [4, 5]]) 4 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_19

theorem s_COVER_Q3_e_21 : FcLB (evalCNF [[2, 3], [2, 4], [3, 9], [4, 5], [5, 10], [9, 10]]) 8 :=
  have hn : isNormCNF [[2, 3], [2, 4], [3, 9], [4, 5], [5, 10], [9, 10]] = true := rfl
  have hr0_2 : restrictCNF [[2, 3], [2, 4], [3, 9], [4, 5], [5, 10], [9, 10]] 2 false = [[3], [4], [5, 10], [9, 10]] := rfl
  have hn0_2 : isNormCNF [[3], [4], [5, 10], [9, 10]] = true := rfl
  have hr1_2 : restrictCNF [[2, 3], [2, 4], [3, 9], [4, 5], [5, 10], [9, 10]] 2 true = [[3, 9], [4, 5], [5, 10], [9, 10]] := rfl
  have hr0_3 : restrictCNF [[2, 3], [2, 4], [3, 9], [4, 5], [5, 10], [9, 10]] 3 false = [[2], [9], [4, 5], [5, 10]] := rfl
  have hn0_3 : isNormCNF [[2], [9], [4, 5], [5, 10]] = true := rfl
  have hr1_3 : restrictCNF [[2, 3], [2, 4], [3, 9], [4, 5], [5, 10], [9, 10]] 3 true = [[2, 4], [4, 5], [5, 10], [9, 10]] := rfl
  have hn1_3 : isNormCNF [[2, 4], [4, 5], [5, 10], [9, 10]] = true := rfl
  have hr0_4 : restrictCNF [[2, 3], [2, 4], [3, 9], [4, 5], [5, 10], [9, 10]] 4 false = [[2], [5], [3, 9], [9, 10]] := rfl
  have hn0_4 : isNormCNF [[2], [5], [3, 9], [9, 10]] = true := rfl
  have hr1_4 : restrictCNF [[2, 3], [2, 4], [3, 9], [4, 5], [5, 10], [9, 10]] 4 true = [[2, 3], [3, 9], [5, 10], [9, 10]] := rfl
  have hn1_4 : isNormCNF [[2, 3], [3, 9], [5, 10], [9, 10]] = true := rfl
  have hr0_5 : restrictCNF [[2, 3], [2, 4], [3, 9], [4, 5], [5, 10], [9, 10]] 5 false = [[4], [10], [2, 3], [3, 9]] := rfl
  have hn0_5 : isNormCNF [[4], [10], [2, 3], [3, 9]] = true := rfl
  have hr1_5 : restrictCNF [[2, 3], [2, 4], [3, 9], [4, 5], [5, 10], [9, 10]] 5 true = [[2, 3], [2, 4], [3, 9], [9, 10]] := rfl
  have hn1_5 : isNormCNF [[2, 3], [2, 4], [3, 9], [9, 10]] = true := rfl
  have hr0_9 : restrictCNF [[2, 3], [2, 4], [3, 9], [4, 5], [5, 10], [9, 10]] 9 false = [[3], [10], [2, 4], [4, 5]] := rfl
  have hn0_9 : isNormCNF [[3], [10], [2, 4], [4, 5]] = true := rfl
  have hr1_9 : restrictCNF [[2, 3], [2, 4], [3, 9], [4, 5], [5, 10], [9, 10]] 9 true = [[2, 3], [2, 4], [4, 5], [5, 10]] := rfl
  have hn1_9 : isNormCNF [[2, 3], [2, 4], [4, 5], [5, 10]] = true := rfl
  have hr0_10 : restrictCNF [[2, 3], [2, 4], [3, 9], [4, 5], [5, 10], [9, 10]] 10 false = [[5], [9], [2, 3], [2, 4]] := rfl
  have hn0_10 : isNormCNF [[5], [9], [2, 3], [2, 4]] = true := rfl
  have hr1_10 : restrictCNF [[2, 3], [2, 4], [3, 9], [4, 5], [5, 10], [9, 10]] 10 true = [[2, 3], [2, 4], [3, 9], [4, 5]] := rfl
  have hn1_10 : isNormCNF [[2, 3], [2, 4], [3, 9], [4, 5]] = true := rfl
  cnf_first_gate (vs := [2, 3, 4, 5, 9, 10]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_2 rfl (le_of_ble rfl) s_COVER_Q3_e_3) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_4) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_3) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_3)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_2 rfl (le_of_ble rfl) s_COVER_Q3_e_3) (fg_km2_d2 hn hn0_2 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_5) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_3) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_3)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_2 rfl (le_of_ble rfl) s_COVER_Q3_e_3) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_6) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_3) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_3)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_2 rfl (le_of_ble rfl) s_COVER_Q3_e_3) (fg_km2_d2 hn hn0_2 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_7) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_3) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_3)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_2 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_2 rfl (le_of_ble rfl) s_COVER_Q3_e_3) (fg_km2_d2 hn hn0_2 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_8) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_3) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_3)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_11 rfl (le_of_ble rfl) s_COVER_Q3_e_4) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_5) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_4) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_4)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_11 rfl (le_of_ble rfl) s_COVER_Q3_e_4) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_6) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_4) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_4)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_11 rfl (le_of_ble rfl) s_COVER_Q3_e_4) (fg_km2_d2 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_7) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_4) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_4)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_11 rfl (le_of_ble rfl) s_COVER_Q3_e_4) (fg_km2_d2 hn hn0_3 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_8) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_4) (fg_km1_d2 hn hn1_10 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_4)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_14 rfl (le_of_ble rfl) s_COVER_Q3_e_5) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_6) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_5) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_5)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_14 rfl (le_of_ble rfl) s_COVER_Q3_e_5) (fg_km2_d2 hn hn0_4 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_7) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_5) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_5)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_4 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_14 rfl (le_of_ble rfl) s_COVER_Q3_e_5) (fg_km2_d2 hn hn0_4 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_8) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_5) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_5)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_17 rfl (le_of_ble rfl) s_COVER_Q3_e_6) (fg_km2_d2 hn hn0_5 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_7) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_6) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_6)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_17 rfl (le_of_ble rfl) s_COVER_Q3_e_6) (fg_km2_d2 hn hn0_5 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_8) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_6) (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_6)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_20 rfl (le_of_ble rfl) s_COVER_Q3_e_7) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_8) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_7) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_7)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_COVER_Q3_e_22 : FcLB (evalCNF [[2, 3], [2, 4], [3, 9], [4, 5], [9, 10], [5, 8, 10]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_21

theorem s_COVER_Q3_e_23 : FcLB (evalCNF [[2, 3], [3, 9], [4, 5], [2, 4, 6], [5, 8, 10], [6, 9, 10]]) 10 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_22

theorem s_COVER_Q3_e_24 : FcLB (evalCNF [[4, 5], [5, 10], [6, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_e_25 : FcLB (evalCNF [[2], [4, 5], [5, 10], [6, 10]]) 5 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_24

theorem s_COVER_Q3_e_26 : FcLB (evalCNF [[4, 5], [5, 10], [6, 10], [2, 4, 6]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_e_27 : FcLB (evalCNF [[2, 3], [4, 5], [5, 10], [6, 10], [2, 4, 6]]) 7 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_e_25 s_COVER_Q3_e_26

theorem s_COVER_Q3_e_28 : FcLB (evalCNF [[4, 5], [6, 10], [2, 4, 6]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_e_29 : FcLB (evalCNF [[2, 3], [6, 10], [2, 4, 6]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_e_30 : FcLB (evalCNF [[6]]) 0 :=
  cnf_triv [[6]]

theorem s_COVER_Q3_e_31 : FcLB (evalCNF [[6, 10]]) 1 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_30

theorem s_COVER_Q3_e_32 : FcLB (evalCNF [[4], [6, 10]]) 2 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_31

theorem s_COVER_Q3_e_33 : FcLB (evalCNF [[4, 5], [6, 10]]) 3 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_32

theorem s_COVER_Q3_e_34 : FcLB (evalCNF [[2], [4, 5], [6, 10]]) 4 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_33

theorem s_COVER_Q3_e_35 : FcLB (evalCNF [[2], [6, 10]]) 2 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_31

theorem s_COVER_Q3_e_36 : FcLB (evalCNF [[2, 3], [6, 10]]) 3 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_35

theorem s_COVER_Q3_e_37 : FcLB (evalCNF [[4], [2, 3], [6, 10]]) 4 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_36

theorem s_COVER_Q3_e_38 : FcLB (evalCNF [[2], [4], [6, 10]]) 3 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_32

theorem s_COVER_Q3_e_39 : FcLB (evalCNF [[2, 3], [4, 5], [6, 10], [2, 4, 6]]) 7 :=
  cnf_f1_pair_cc (v1 := 3) (v2 := 5) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_e_28 s_COVER_Q3_e_29 s_COVER_Q3_e_34 s_COVER_Q3_e_37 s_COVER_Q3_e_38

theorem s_COVER_Q3_e_40 : FcLB (evalCNF [[2, 3], [4, 5], [6, 10], [2, 4, 6], [5, 8, 10]]) 9 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_e_27 s_COVER_Q3_e_39

theorem s_COVER_Q3_e_41 : FcLB (evalCNF [[2, 3], [4, 5], [2, 4, 6], [5, 8, 10], [6, 9, 10]]) 10 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_40

theorem s_COVER_Q3_e_42 : FcLB (evalCNF [[2, 3], [4, 5], [2, 4, 6], [3, 7, 9], [5, 8, 10], [6, 9, 10]]) 12 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_e_23 s_COVER_Q3_e_41

theorem s_COVER_Q3_e_43 : FcLB (evalCNF [[1], [2, 3], [4, 5], [2, 4, 6], [3, 7, 9], [5, 8, 10], [6, 9, 10]]) 13 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_42

theorem s_COVER_Q3_e_44 : FcLB (evalCNF [[7, 8], [8, 10]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_e_45 : FcLB (evalCNF [[6], [7, 8], [8, 10]]) 3 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_44

theorem s_COVER_Q3_e_46 : FcLB (evalCNF [[3], [6], [7, 8], [8, 10]]) 4 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_45

theorem s_COVER_Q3_e_47 : FcLB (evalCNF [[3, 7], [6, 10], [7, 8], [8, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_e_48 : FcLB (evalCNF [[2, 6], [6, 10], [7, 8], [8, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_e_49 : FcLB (evalCNF [[2, 3], [3, 7], [7, 8], [8, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_e_50 : FcLB (evalCNF [[2, 3], [2, 6], [6, 10], [8, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_e_51 : FcLB (evalCNF [[2, 3], [2, 6], [3, 7], [6, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_e_52 : FcLB (evalCNF [[2, 3], [2, 6], [3, 7], [7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_e_53 : FcLB (evalCNF [[6, 10], [8, 10]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_e_54 : FcLB (evalCNF [[7], [6, 10], [8, 10]]) 3 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_53

theorem s_COVER_Q3_e_55 : FcLB (evalCNF [[2], [7], [6, 10], [8, 10]]) 4 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_54

theorem s_COVER_Q3_e_56 : FcLB (evalCNF [[3, 7], [7, 8]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_e_57 : FcLB (evalCNF [[10], [3, 7], [7, 8]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_56

theorem s_COVER_Q3_e_58 : FcLB (evalCNF [[2], [10], [3, 7], [7, 8]]) 4 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_57

theorem s_COVER_Q3_e_59 : FcLB (evalCNF [[2, 6], [6, 10]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_e_60 : FcLB (evalCNF [[8], [2, 6], [6, 10]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_59

theorem s_COVER_Q3_e_61 : FcLB (evalCNF [[3], [8], [2, 6], [6, 10]]) 4 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_60

theorem s_COVER_Q3_e_62 : FcLB (evalCNF [[2, 3], [2, 6]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_e_63 : FcLB (evalCNF [[10], [2, 3], [2, 6]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_62

theorem s_COVER_Q3_e_64 : FcLB (evalCNF [[7], [10], [2, 3], [2, 6]]) 4 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_63

theorem s_COVER_Q3_e_65 : FcLB (evalCNF [[2, 3], [2, 6], [3, 7], [6, 10], [7, 8], [8, 10]]) 8 :=
  have hn : isNormCNF [[2, 3], [2, 6], [3, 7], [6, 10], [7, 8], [8, 10]] = true := rfl
  have hr0_2 : restrictCNF [[2, 3], [2, 6], [3, 7], [6, 10], [7, 8], [8, 10]] 2 false = [[3], [6], [7, 8], [8, 10]] := rfl
  have hn0_2 : isNormCNF [[3], [6], [7, 8], [8, 10]] = true := rfl
  have hr1_2 : restrictCNF [[2, 3], [2, 6], [3, 7], [6, 10], [7, 8], [8, 10]] 2 true = [[3, 7], [6, 10], [7, 8], [8, 10]] := rfl
  have hr0_3 : restrictCNF [[2, 3], [2, 6], [3, 7], [6, 10], [7, 8], [8, 10]] 3 false = [[2], [7], [6, 10], [8, 10]] := rfl
  have hn0_3 : isNormCNF [[2], [7], [6, 10], [8, 10]] = true := rfl
  have hr1_3 : restrictCNF [[2, 3], [2, 6], [3, 7], [6, 10], [7, 8], [8, 10]] 3 true = [[2, 6], [6, 10], [7, 8], [8, 10]] := rfl
  have hn1_3 : isNormCNF [[2, 6], [6, 10], [7, 8], [8, 10]] = true := rfl
  have hr0_6 : restrictCNF [[2, 3], [2, 6], [3, 7], [6, 10], [7, 8], [8, 10]] 6 false = [[2], [10], [3, 7], [7, 8]] := rfl
  have hn0_6 : isNormCNF [[2], [10], [3, 7], [7, 8]] = true := rfl
  have hr1_6 : restrictCNF [[2, 3], [2, 6], [3, 7], [6, 10], [7, 8], [8, 10]] 6 true = [[2, 3], [3, 7], [7, 8], [8, 10]] := rfl
  have hn1_6 : isNormCNF [[2, 3], [3, 7], [7, 8], [8, 10]] = true := rfl
  have hr0_7 : restrictCNF [[2, 3], [2, 6], [3, 7], [6, 10], [7, 8], [8, 10]] 7 false = [[3], [8], [2, 6], [6, 10]] := rfl
  have hn0_7 : isNormCNF [[3], [8], [2, 6], [6, 10]] = true := rfl
  have hr1_7 : restrictCNF [[2, 3], [2, 6], [3, 7], [6, 10], [7, 8], [8, 10]] 7 true = [[2, 3], [2, 6], [6, 10], [8, 10]] := rfl
  have hn1_7 : isNormCNF [[2, 3], [2, 6], [6, 10], [8, 10]] = true := rfl
  have hr0_8 : restrictCNF [[2, 3], [2, 6], [3, 7], [6, 10], [7, 8], [8, 10]] 8 false = [[7], [10], [2, 3], [2, 6]] := rfl
  have hn0_8 : isNormCNF [[7], [10], [2, 3], [2, 6]] = true := rfl
  have hr1_8 : restrictCNF [[2, 3], [2, 6], [3, 7], [6, 10], [7, 8], [8, 10]] 8 true = [[2, 3], [2, 6], [3, 7], [6, 10]] := rfl
  have hn1_8 : isNormCNF [[2, 3], [2, 6], [3, 7], [6, 10]] = true := rfl
  have hr0_10 : restrictCNF [[2, 3], [2, 6], [3, 7], [6, 10], [7, 8], [8, 10]] 10 false = [[6], [8], [2, 3], [3, 7]] := rfl
  have hn0_10 : isNormCNF [[6], [8], [2, 3], [3, 7]] = true := rfl
  have hr1_10 : restrictCNF [[2, 3], [2, 6], [3, 7], [6, 10], [7, 8], [8, 10]] 10 true = [[2, 3], [2, 6], [3, 7], [7, 8]] := rfl
  have hn1_10 : isNormCNF [[2, 3], [2, 6], [3, 7], [7, 8]] = true := rfl
  cnf_first_gate (vs := [2, 3, 6, 7, 8, 10]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_46 rfl (le_of_ble rfl) s_COVER_Q3_e_47) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_48) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_47) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_47)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_46 rfl (le_of_ble rfl) s_COVER_Q3_e_47) (fg_km2_d2 hn hn0_2 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_49) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_47) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_47)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_46 rfl (le_of_ble rfl) s_COVER_Q3_e_47) (fg_km2_d2 hn hn0_2 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_50) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_47) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_47)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_46 rfl (le_of_ble rfl) s_COVER_Q3_e_47) (fg_km2_d2 hn hn0_2 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_51) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_47) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_47)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_2 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_46 rfl (le_of_ble rfl) s_COVER_Q3_e_47) (fg_km2_d2 hn hn0_2 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_52) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_47) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_47)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_55 rfl (le_of_ble rfl) s_COVER_Q3_e_48) (fg_km2_d2 hn hn0_3 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_49) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_48) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_48)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_55 rfl (le_of_ble rfl) s_COVER_Q3_e_48) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_50) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_48) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_48)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_55 rfl (le_of_ble rfl) s_COVER_Q3_e_48) (fg_km2_d2 hn hn0_3 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_51) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_48) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_48)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_55 rfl (le_of_ble rfl) s_COVER_Q3_e_48) (fg_km2_d2 hn hn0_3 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_52) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_48) (fg_km1_d2 hn hn1_10 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_48)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_58 rfl (le_of_ble rfl) s_COVER_Q3_e_49) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_50) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_49) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_49)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_58 rfl (le_of_ble rfl) s_COVER_Q3_e_49) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_51) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_49) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_49)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_58 rfl (le_of_ble rfl) s_COVER_Q3_e_49) (fg_km2_d2 hn hn0_6 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_52) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_49) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_49)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_61 rfl (le_of_ble rfl) s_COVER_Q3_e_50) (fg_km2_d2 hn hn0_7 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_51) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_50) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_50)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_61 rfl (le_of_ble rfl) s_COVER_Q3_e_50) (fg_km2_d2 hn hn0_7 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_52) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_50) (fg_km1_d2 hn hn1_10 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_50)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_64 rfl (le_of_ble rfl) s_COVER_Q3_e_51) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_52) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_51) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_51)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_COVER_Q3_e_66 : FcLB (evalCNF [[2, 3], [2, 6], [7, 8], [8, 10], [3, 7, 9], [6, 9, 10]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_65

theorem s_COVER_Q3_e_67 : FcLB (evalCNF [[2, 3], [2, 6], [7, 8], [3, 7, 9], [5, 8, 10], [6, 9, 10]]) 10 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_66

theorem s_COVER_Q3_e_68 : FcLB (evalCNF [[7, 8], [8, 10], [9, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_e_69 : FcLB (evalCNF [[3], [7, 8], [8, 10], [9, 10]]) 5 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_68

theorem s_COVER_Q3_e_70 : FcLB (evalCNF [[7, 8], [8, 10], [9, 10], [3, 7, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_e_71 : FcLB (evalCNF [[2, 3], [7, 8], [8, 10], [9, 10], [3, 7, 9]]) 7 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_e_69 s_COVER_Q3_e_70

theorem s_COVER_Q3_e_72 : FcLB (evalCNF [[7, 8], [9, 10], [3, 7, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_e_73 : FcLB (evalCNF [[2, 3], [9, 10], [3, 7, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_e_74 : FcLB (evalCNF [[9]]) 0 :=
  cnf_triv [[9]]

theorem s_COVER_Q3_e_75 : FcLB (evalCNF [[9, 10]]) 1 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_74

theorem s_COVER_Q3_e_76 : FcLB (evalCNF [[7], [9, 10]]) 2 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_75

theorem s_COVER_Q3_e_77 : FcLB (evalCNF [[7, 8], [9, 10]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_76

theorem s_COVER_Q3_e_78 : FcLB (evalCNF [[3], [7, 8], [9, 10]]) 4 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_77

theorem s_COVER_Q3_e_79 : FcLB (evalCNF [[2], [9, 10]]) 2 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_75

theorem s_COVER_Q3_e_80 : FcLB (evalCNF [[2, 3], [9, 10]]) 3 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_79

theorem s_COVER_Q3_e_81 : FcLB (evalCNF [[7], [2, 3], [9, 10]]) 4 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_80

theorem s_COVER_Q3_e_82 : FcLB (evalCNF [[3], [7], [9, 10]]) 3 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_76

theorem s_COVER_Q3_e_83 : FcLB (evalCNF [[2, 3], [7, 8], [9, 10], [3, 7, 9]]) 7 :=
  cnf_f1_pair_cc (v1 := 2) (v2 := 8) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_e_72 s_COVER_Q3_e_73 s_COVER_Q3_e_78 s_COVER_Q3_e_81 s_COVER_Q3_e_82

theorem s_COVER_Q3_e_84 : FcLB (evalCNF [[2, 3], [7, 8], [9, 10], [3, 7, 9], [5, 8, 10]]) 9 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_e_71 s_COVER_Q3_e_83

theorem s_COVER_Q3_e_85 : FcLB (evalCNF [[2, 3], [7, 8], [3, 7, 9], [5, 8, 10], [6, 9, 10]]) 10 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_84

theorem s_COVER_Q3_e_86 : FcLB (evalCNF [[2, 3], [7, 8], [2, 4, 6], [3, 7, 9], [5, 8, 10], [6, 9, 10]]) 12 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_e_67 s_COVER_Q3_e_85

theorem s_COVER_Q3_e_87 : FcLB (evalCNF [[2, 3], [1, 7, 8], [2, 4, 6], [3, 7, 9], [5, 8, 10], [6, 9, 10]]) 13 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_86

theorem s_COVER_Q3_e_88 : FcLB (evalCNF [[0], [2, 3], [7, 8], [2, 4, 6], [3, 7, 9], [5, 8, 10], [6, 9, 10]]) 13 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_86

theorem s_COVER_Q3_e_89 : FcLB (evalCNF [[2, 3], [0, 4, 5], [2, 4, 6], [3, 7, 9], [5, 8, 10], [6, 9, 10]]) 13 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_42

theorem s_COVER_Q3_e_90 : FcLB (evalCNF [[4], [6, 10], [8, 10]]) 3 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_53

theorem s_COVER_Q3_e_91 : FcLB (evalCNF [[1], [4], [6, 10], [8, 10]]) 4 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_90

theorem s_COVER_Q3_e_92 : FcLB (evalCNF [[1, 8], [4, 6], [6, 10], [8, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_e_93 : FcLB (evalCNF [[0, 4], [4, 6], [6, 10], [8, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_e_94 : FcLB (evalCNF [[0, 1], [1, 8], [6, 10], [8, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_e_95 : FcLB (evalCNF [[0, 1], [0, 4], [1, 8], [8, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_e_96 : FcLB (evalCNF [[0, 1], [0, 4], [4, 6], [6, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_e_97 : FcLB (evalCNF [[0, 1], [0, 4], [1, 8], [4, 6]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_e_98 : FcLB (evalCNF [[4, 6], [6, 10]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_e_99 : FcLB (evalCNF [[8], [4, 6], [6, 10]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_98

theorem s_COVER_Q3_e_100 : FcLB (evalCNF [[0], [8], [4, 6], [6, 10]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_99

theorem s_COVER_Q3_e_101 : FcLB (evalCNF [[1, 8], [8, 10]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_e_102 : FcLB (evalCNF [[6], [1, 8], [8, 10]]) 3 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_101

theorem s_COVER_Q3_e_103 : FcLB (evalCNF [[0], [6], [1, 8], [8, 10]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_102

theorem s_COVER_Q3_e_104 : FcLB (evalCNF [[0, 1], [1, 8]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_e_105 : FcLB (evalCNF [[10], [0, 1], [1, 8]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_104

theorem s_COVER_Q3_e_106 : FcLB (evalCNF [[4], [10], [0, 1], [1, 8]]) 4 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_105

theorem s_COVER_Q3_e_107 : FcLB (evalCNF [[0, 4], [4, 6]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_e_108 : FcLB (evalCNF [[10], [0, 4], [4, 6]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_107

theorem s_COVER_Q3_e_109 : FcLB (evalCNF [[1], [10], [0, 4], [4, 6]]) 4 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_108

theorem s_COVER_Q3_e_110 : FcLB (evalCNF [[0, 1], [0, 4], [1, 8], [4, 6], [6, 10], [8, 10]]) 8 :=
  have hn : isNormCNF [[0, 1], [0, 4], [1, 8], [4, 6], [6, 10], [8, 10]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [0, 4], [1, 8], [4, 6], [6, 10], [8, 10]] 0 false = [[1], [4], [6, 10], [8, 10]] := rfl
  have hn0_0 : isNormCNF [[1], [4], [6, 10], [8, 10]] = true := rfl
  have hr1_0 : restrictCNF [[0, 1], [0, 4], [1, 8], [4, 6], [6, 10], [8, 10]] 0 true = [[1, 8], [4, 6], [6, 10], [8, 10]] := rfl
  have hr0_1 : restrictCNF [[0, 1], [0, 4], [1, 8], [4, 6], [6, 10], [8, 10]] 1 false = [[0], [8], [4, 6], [6, 10]] := rfl
  have hn0_1 : isNormCNF [[0], [8], [4, 6], [6, 10]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [0, 4], [1, 8], [4, 6], [6, 10], [8, 10]] 1 true = [[0, 4], [4, 6], [6, 10], [8, 10]] := rfl
  have hn1_1 : isNormCNF [[0, 4], [4, 6], [6, 10], [8, 10]] = true := rfl
  have hr0_4 : restrictCNF [[0, 1], [0, 4], [1, 8], [4, 6], [6, 10], [8, 10]] 4 false = [[0], [6], [1, 8], [8, 10]] := rfl
  have hn0_4 : isNormCNF [[0], [6], [1, 8], [8, 10]] = true := rfl
  have hr1_4 : restrictCNF [[0, 1], [0, 4], [1, 8], [4, 6], [6, 10], [8, 10]] 4 true = [[0, 1], [1, 8], [6, 10], [8, 10]] := rfl
  have hn1_4 : isNormCNF [[0, 1], [1, 8], [6, 10], [8, 10]] = true := rfl
  have hr0_6 : restrictCNF [[0, 1], [0, 4], [1, 8], [4, 6], [6, 10], [8, 10]] 6 false = [[4], [10], [0, 1], [1, 8]] := rfl
  have hn0_6 : isNormCNF [[4], [10], [0, 1], [1, 8]] = true := rfl
  have hr1_6 : restrictCNF [[0, 1], [0, 4], [1, 8], [4, 6], [6, 10], [8, 10]] 6 true = [[0, 1], [0, 4], [1, 8], [8, 10]] := rfl
  have hn1_6 : isNormCNF [[0, 1], [0, 4], [1, 8], [8, 10]] = true := rfl
  have hr0_8 : restrictCNF [[0, 1], [0, 4], [1, 8], [4, 6], [6, 10], [8, 10]] 8 false = [[1], [10], [0, 4], [4, 6]] := rfl
  have hn0_8 : isNormCNF [[1], [10], [0, 4], [4, 6]] = true := rfl
  have hr1_8 : restrictCNF [[0, 1], [0, 4], [1, 8], [4, 6], [6, 10], [8, 10]] 8 true = [[0, 1], [0, 4], [4, 6], [6, 10]] := rfl
  have hn1_8 : isNormCNF [[0, 1], [0, 4], [4, 6], [6, 10]] = true := rfl
  have hr0_10 : restrictCNF [[0, 1], [0, 4], [1, 8], [4, 6], [6, 10], [8, 10]] 10 false = [[6], [8], [0, 1], [0, 4]] := rfl
  have hn0_10 : isNormCNF [[6], [8], [0, 1], [0, 4]] = true := rfl
  have hr1_10 : restrictCNF [[0, 1], [0, 4], [1, 8], [4, 6], [6, 10], [8, 10]] 10 true = [[0, 1], [0, 4], [1, 8], [4, 6]] := rfl
  have hn1_10 : isNormCNF [[0, 1], [0, 4], [1, 8], [4, 6]] = true := rfl
  cnf_first_gate (vs := [0, 1, 4, 6, 8, 10]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_1 hr0_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_91 rfl (le_of_ble rfl) s_COVER_Q3_e_92) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_93) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_92) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_92)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_91 rfl (le_of_ble rfl) s_COVER_Q3_e_92) (fg_km2_d2 hn hn0_0 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_94) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_92) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_92)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_91 rfl (le_of_ble rfl) s_COVER_Q3_e_92) (fg_km2_d2 hn hn0_0 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_95) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_92) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_92)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_91 rfl (le_of_ble rfl) s_COVER_Q3_e_92) (fg_km2_d2 hn hn0_0 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_96) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_92) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_92)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_0 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_91 rfl (le_of_ble rfl) s_COVER_Q3_e_92) (fg_km2_d2 hn hn0_0 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_97) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_92) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_92)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_100 rfl (le_of_ble rfl) s_COVER_Q3_e_93) (fg_km2_d2 hn hn0_1 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_94) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_93) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_93)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_100 rfl (le_of_ble rfl) s_COVER_Q3_e_93) (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_95) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_93) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_93)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_100 rfl (le_of_ble rfl) s_COVER_Q3_e_93) (fg_km2_d2 hn hn0_1 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_96) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_93) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_93)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_100 rfl (le_of_ble rfl) s_COVER_Q3_e_93) (fg_km2_d2 hn hn0_1 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_97) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_93) (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_93)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_103 rfl (le_of_ble rfl) s_COVER_Q3_e_94) (fg_km2_d2 hn hn0_4 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_95) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_94) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_94)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_103 rfl (le_of_ble rfl) s_COVER_Q3_e_94) (fg_km2_d2 hn hn0_4 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_96) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_94) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_94)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_4 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_103 rfl (le_of_ble rfl) s_COVER_Q3_e_94) (fg_km2_d2 hn hn0_4 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_97) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_94) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_94)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_106 rfl (le_of_ble rfl) s_COVER_Q3_e_95) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_96) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_95) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_95)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_106 rfl (le_of_ble rfl) s_COVER_Q3_e_95) (fg_km2_d2 hn hn0_6 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_97) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_95) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_95)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_109 rfl (le_of_ble rfl) s_COVER_Q3_e_96) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_97) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_96) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_96)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_COVER_Q3_e_111 : FcLB (evalCNF [[0, 1], [0, 4], [1, 8], [4, 6], [8, 10], [6, 9, 10]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_110

theorem s_COVER_Q3_e_112 : FcLB (evalCNF [[0, 1], [1, 8], [4, 6], [0, 4, 5], [5, 8, 10], [6, 9, 10]]) 10 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_111

theorem s_COVER_Q3_e_113 : FcLB (evalCNF [[4, 6], [5, 10], [6, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_e_114 : FcLB (evalCNF [[0], [4, 6], [5, 10], [6, 10]]) 5 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_113

theorem s_COVER_Q3_e_115 : FcLB (evalCNF [[4, 6], [5, 10], [6, 10], [0, 4, 5]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_e_116 : FcLB (evalCNF [[0, 1], [4, 6], [5, 10], [6, 10], [0, 4, 5]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_e_114 s_COVER_Q3_e_115

theorem s_COVER_Q3_e_117 : FcLB (evalCNF [[4, 6], [5, 10], [0, 4, 5]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_e_118 : FcLB (evalCNF [[0, 1], [5, 10], [0, 4, 5]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_e_119 : FcLB (evalCNF [[5]]) 0 :=
  cnf_triv [[5]]

theorem s_COVER_Q3_e_120 : FcLB (evalCNF [[5, 10]]) 1 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_119

theorem s_COVER_Q3_e_121 : FcLB (evalCNF [[4], [5, 10]]) 2 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_120

theorem s_COVER_Q3_e_122 : FcLB (evalCNF [[4, 6], [5, 10]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_121

theorem s_COVER_Q3_e_123 : FcLB (evalCNF [[0], [4, 6], [5, 10]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_122

theorem s_COVER_Q3_e_124 : FcLB (evalCNF [[0], [5, 10]]) 2 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_120

theorem s_COVER_Q3_e_125 : FcLB (evalCNF [[0, 1], [5, 10]]) 3 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_124

theorem s_COVER_Q3_e_126 : FcLB (evalCNF [[4], [0, 1], [5, 10]]) 4 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_125

theorem s_COVER_Q3_e_127 : FcLB (evalCNF [[0], [4], [5, 10]]) 3 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_121

theorem s_COVER_Q3_e_128 : FcLB (evalCNF [[0, 1], [4, 6], [5, 10], [0, 4, 5]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 6) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_e_117 s_COVER_Q3_e_118 s_COVER_Q3_e_123 s_COVER_Q3_e_126 s_COVER_Q3_e_127

theorem s_COVER_Q3_e_129 : FcLB (evalCNF [[0, 1], [4, 6], [5, 10], [0, 4, 5], [6, 9, 10]]) 9 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_e_116 s_COVER_Q3_e_128

theorem s_COVER_Q3_e_130 : FcLB (evalCNF [[0, 1], [4, 6], [0, 4, 5], [5, 8, 10], [6, 9, 10]]) 10 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_129

theorem s_COVER_Q3_e_131 : FcLB (evalCNF [[0, 1], [4, 6], [0, 4, 5], [1, 7, 8], [5, 8, 10], [6, 9, 10]]) 12 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_e_112 s_COVER_Q3_e_130

theorem s_COVER_Q3_e_132 : FcLB (evalCNF [[3], [0, 1], [4, 6], [0, 4, 5], [1, 7, 8], [5, 8, 10], [6, 9, 10]]) 13 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_131

theorem s_COVER_Q3_e_133 : FcLB (evalCNF [[7, 9], [9, 10]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_e_134 : FcLB (evalCNF [[5], [7, 9], [9, 10]]) 3 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_133

theorem s_COVER_Q3_e_135 : FcLB (evalCNF [[1], [5], [7, 9], [9, 10]]) 4 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_134

theorem s_COVER_Q3_e_136 : FcLB (evalCNF [[1, 7], [5, 10], [7, 9], [9, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_e_137 : FcLB (evalCNF [[0, 5], [5, 10], [7, 9], [9, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_e_138 : FcLB (evalCNF [[0, 1], [1, 7], [7, 9], [9, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_e_139 : FcLB (evalCNF [[0, 1], [0, 5], [5, 10], [9, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_e_140 : FcLB (evalCNF [[0, 1], [0, 5], [1, 7], [5, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_e_141 : FcLB (evalCNF [[0, 1], [0, 5], [1, 7], [7, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_e_142 : FcLB (evalCNF [[7], [5, 10], [9, 10]]) 3 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_0

theorem s_COVER_Q3_e_143 : FcLB (evalCNF [[0], [7], [5, 10], [9, 10]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_142

theorem s_COVER_Q3_e_144 : FcLB (evalCNF [[1, 7], [7, 9]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_e_145 : FcLB (evalCNF [[10], [1, 7], [7, 9]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_144

theorem s_COVER_Q3_e_146 : FcLB (evalCNF [[0], [10], [1, 7], [7, 9]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_145

theorem s_COVER_Q3_e_147 : FcLB (evalCNF [[0, 5], [5, 10]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_e_148 : FcLB (evalCNF [[9], [0, 5], [5, 10]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_147

theorem s_COVER_Q3_e_149 : FcLB (evalCNF [[1], [9], [0, 5], [5, 10]]) 4 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_148

theorem s_COVER_Q3_e_150 : FcLB (evalCNF [[0, 1], [0, 5]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_e_151 : FcLB (evalCNF [[10], [0, 1], [0, 5]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_150

theorem s_COVER_Q3_e_152 : FcLB (evalCNF [[7], [10], [0, 1], [0, 5]]) 4 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_151

theorem s_COVER_Q3_e_153 : FcLB (evalCNF [[0, 1], [0, 5], [1, 7], [5, 10], [7, 9], [9, 10]]) 8 :=
  have hn : isNormCNF [[0, 1], [0, 5], [1, 7], [5, 10], [7, 9], [9, 10]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [0, 5], [1, 7], [5, 10], [7, 9], [9, 10]] 0 false = [[1], [5], [7, 9], [9, 10]] := rfl
  have hn0_0 : isNormCNF [[1], [5], [7, 9], [9, 10]] = true := rfl
  have hr1_0 : restrictCNF [[0, 1], [0, 5], [1, 7], [5, 10], [7, 9], [9, 10]] 0 true = [[1, 7], [5, 10], [7, 9], [9, 10]] := rfl
  have hr0_1 : restrictCNF [[0, 1], [0, 5], [1, 7], [5, 10], [7, 9], [9, 10]] 1 false = [[0], [7], [5, 10], [9, 10]] := rfl
  have hn0_1 : isNormCNF [[0], [7], [5, 10], [9, 10]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [0, 5], [1, 7], [5, 10], [7, 9], [9, 10]] 1 true = [[0, 5], [5, 10], [7, 9], [9, 10]] := rfl
  have hn1_1 : isNormCNF [[0, 5], [5, 10], [7, 9], [9, 10]] = true := rfl
  have hr0_5 : restrictCNF [[0, 1], [0, 5], [1, 7], [5, 10], [7, 9], [9, 10]] 5 false = [[0], [10], [1, 7], [7, 9]] := rfl
  have hn0_5 : isNormCNF [[0], [10], [1, 7], [7, 9]] = true := rfl
  have hr1_5 : restrictCNF [[0, 1], [0, 5], [1, 7], [5, 10], [7, 9], [9, 10]] 5 true = [[0, 1], [1, 7], [7, 9], [9, 10]] := rfl
  have hn1_5 : isNormCNF [[0, 1], [1, 7], [7, 9], [9, 10]] = true := rfl
  have hr0_7 : restrictCNF [[0, 1], [0, 5], [1, 7], [5, 10], [7, 9], [9, 10]] 7 false = [[1], [9], [0, 5], [5, 10]] := rfl
  have hn0_7 : isNormCNF [[1], [9], [0, 5], [5, 10]] = true := rfl
  have hr1_7 : restrictCNF [[0, 1], [0, 5], [1, 7], [5, 10], [7, 9], [9, 10]] 7 true = [[0, 1], [0, 5], [5, 10], [9, 10]] := rfl
  have hn1_7 : isNormCNF [[0, 1], [0, 5], [5, 10], [9, 10]] = true := rfl
  have hr0_9 : restrictCNF [[0, 1], [0, 5], [1, 7], [5, 10], [7, 9], [9, 10]] 9 false = [[7], [10], [0, 1], [0, 5]] := rfl
  have hn0_9 : isNormCNF [[7], [10], [0, 1], [0, 5]] = true := rfl
  have hr1_9 : restrictCNF [[0, 1], [0, 5], [1, 7], [5, 10], [7, 9], [9, 10]] 9 true = [[0, 1], [0, 5], [1, 7], [5, 10]] := rfl
  have hn1_9 : isNormCNF [[0, 1], [0, 5], [1, 7], [5, 10]] = true := rfl
  have hr0_10 : restrictCNF [[0, 1], [0, 5], [1, 7], [5, 10], [7, 9], [9, 10]] 10 false = [[5], [9], [0, 1], [1, 7]] := rfl
  have hn0_10 : isNormCNF [[5], [9], [0, 1], [1, 7]] = true := rfl
  have hr1_10 : restrictCNF [[0, 1], [0, 5], [1, 7], [5, 10], [7, 9], [9, 10]] 10 true = [[0, 1], [0, 5], [1, 7], [7, 9]] := rfl
  have hn1_10 : isNormCNF [[0, 1], [0, 5], [1, 7], [7, 9]] = true := rfl
  cnf_first_gate (vs := [0, 1, 5, 7, 9, 10]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_1 hr0_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_135 rfl (le_of_ble rfl) s_COVER_Q3_e_136) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_137) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_136) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_136)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_135 rfl (le_of_ble rfl) s_COVER_Q3_e_136) (fg_km2_d2 hn hn0_0 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_138) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_136) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_136)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_135 rfl (le_of_ble rfl) s_COVER_Q3_e_136) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_139) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_136) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_136)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_135 rfl (le_of_ble rfl) s_COVER_Q3_e_136) (fg_km2_d2 hn hn0_0 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_140) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_136) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_136)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_0 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_135 rfl (le_of_ble rfl) s_COVER_Q3_e_136) (fg_km2_d2 hn hn0_0 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_141) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_136) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_136)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_143 rfl (le_of_ble rfl) s_COVER_Q3_e_137) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_138) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_137) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_137)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_143 rfl (le_of_ble rfl) s_COVER_Q3_e_137) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_139) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_137) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_137)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_143 rfl (le_of_ble rfl) s_COVER_Q3_e_137) (fg_km2_d2 hn hn0_1 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_140) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_137) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_137)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_143 rfl (le_of_ble rfl) s_COVER_Q3_e_137) (fg_km2_d2 hn hn0_1 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_141) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_137) (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_137)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_146 rfl (le_of_ble rfl) s_COVER_Q3_e_138) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_139) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_138) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_138)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_146 rfl (le_of_ble rfl) s_COVER_Q3_e_138) (fg_km2_d2 hn hn0_5 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_140) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_138) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_138)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_146 rfl (le_of_ble rfl) s_COVER_Q3_e_138) (fg_km2_d2 hn hn0_5 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_141) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_138) (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_138)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_149 rfl (le_of_ble rfl) s_COVER_Q3_e_139) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_140) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_139) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_139)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_149 rfl (le_of_ble rfl) s_COVER_Q3_e_139) (fg_km2_d2 hn hn0_7 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_141) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_139) (fg_km1_d2 hn hn1_10 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_139)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_152 rfl (le_of_ble rfl) s_COVER_Q3_e_140) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_141) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_140) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_140)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_COVER_Q3_e_154 : FcLB (evalCNF [[0, 1], [0, 5], [7, 9], [9, 10], [1, 7, 8], [5, 8, 10]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_153

theorem s_COVER_Q3_e_155 : FcLB (evalCNF [[0, 1], [0, 5], [7, 9], [1, 7, 8], [5, 8, 10], [6, 9, 10]]) 10 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_154

theorem s_COVER_Q3_e_156 : FcLB (evalCNF [[7, 9], [8, 10], [9, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_e_157 : FcLB (evalCNF [[1], [7, 9], [8, 10], [9, 10]]) 5 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_156

theorem s_COVER_Q3_e_158 : FcLB (evalCNF [[7, 9], [8, 10], [9, 10], [1, 7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_e_159 : FcLB (evalCNF [[0, 1], [7, 9], [8, 10], [9, 10], [1, 7, 8]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_e_157 s_COVER_Q3_e_158

theorem s_COVER_Q3_e_160 : FcLB (evalCNF [[7, 9], [8, 10], [1, 7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_e_161 : FcLB (evalCNF [[0, 1], [8, 10], [1, 7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_e_162 : FcLB (evalCNF [[8]]) 0 :=
  cnf_triv [[8]]

theorem s_COVER_Q3_e_163 : FcLB (evalCNF [[8, 10]]) 1 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_162

theorem s_COVER_Q3_e_164 : FcLB (evalCNF [[7], [8, 10]]) 2 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_163

theorem s_COVER_Q3_e_165 : FcLB (evalCNF [[7, 9], [8, 10]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_164

theorem s_COVER_Q3_e_166 : FcLB (evalCNF [[1], [7, 9], [8, 10]]) 4 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_165

theorem s_COVER_Q3_e_167 : FcLB (evalCNF [[0], [8, 10]]) 2 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_163

theorem s_COVER_Q3_e_168 : FcLB (evalCNF [[0, 1], [8, 10]]) 3 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_167

theorem s_COVER_Q3_e_169 : FcLB (evalCNF [[7], [0, 1], [8, 10]]) 4 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_168

theorem s_COVER_Q3_e_170 : FcLB (evalCNF [[1], [7], [8, 10]]) 3 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_164

theorem s_COVER_Q3_e_171 : FcLB (evalCNF [[0, 1], [7, 9], [8, 10], [1, 7, 8]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 9) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_e_160 s_COVER_Q3_e_161 s_COVER_Q3_e_166 s_COVER_Q3_e_169 s_COVER_Q3_e_170

theorem s_COVER_Q3_e_172 : FcLB (evalCNF [[0, 1], [7, 9], [8, 10], [1, 7, 8], [6, 9, 10]]) 9 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_e_159 s_COVER_Q3_e_171

theorem s_COVER_Q3_e_173 : FcLB (evalCNF [[0, 1], [7, 9], [1, 7, 8], [5, 8, 10], [6, 9, 10]]) 10 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_172

theorem s_COVER_Q3_e_174 : FcLB (evalCNF [[0, 1], [7, 9], [0, 4, 5], [1, 7, 8], [5, 8, 10], [6, 9, 10]]) 12 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_e_155 s_COVER_Q3_e_173

theorem s_COVER_Q3_e_175 : FcLB (evalCNF [[0, 1], [0, 4, 5], [1, 7, 8], [3, 7, 9], [5, 8, 10], [6, 9, 10]]) 13 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_174

theorem s_COVER_Q3_e_176 : FcLB (evalCNF [[2], [0, 1], [7, 9], [0, 4, 5], [1, 7, 8], [5, 8, 10], [6, 9, 10]]) 13 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_174

theorem s_COVER_Q3_e_177 : FcLB (evalCNF [[0, 1], [0, 4, 5], [1, 7, 8], [2, 4, 6], [5, 8, 10], [6, 9, 10]]) 13 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_131

theorem s_COVER_Q3_e_178 : FcLB (evalCNF [[5], [2, 3], [2, 6], [3, 7], [6, 10]]) 6 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_51

theorem s_COVER_Q3_e_179 : FcLB (evalCNF [[1], [5], [2, 3], [2, 6], [3, 7], [6, 10]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_178

theorem s_COVER_Q3_e_180 : FcLB (evalCNF [[2, 3], [2, 6], [3, 7]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_e_181 : FcLB (evalCNF [[10], [2, 3], [2, 6], [3, 7]]) 5 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_180

theorem s_COVER_Q3_e_182 : FcLB (evalCNF [[2, 3], [2, 6], [3, 7], [5, 10], [6, 10]]) 7 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_e_181 s_COVER_Q3_e_51

theorem s_COVER_Q3_e_183 : FcLB (evalCNF [[1, 7], [2, 3], [2, 6], [3, 7], [5, 10], [6, 10]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_182

theorem s_COVER_Q3_e_184 : FcLB (evalCNF [[0, 5], [2, 3], [2, 6], [3, 7], [5, 10], [6, 10]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_182

theorem s_COVER_Q3_e_185 : FcLB (evalCNF [[0, 1], [0, 5], [1, 7]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_e_186 : FcLB (evalCNF [[10], [0, 1], [0, 5], [1, 7]]) 5 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_185

theorem s_COVER_Q3_e_187 : FcLB (evalCNF [[0, 1], [0, 5], [1, 7], [5, 10], [6, 10]]) 7 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_e_186 s_COVER_Q3_e_140

theorem s_COVER_Q3_e_188 : FcLB (evalCNF [[0, 1], [0, 5], [1, 7], [3, 7], [5, 10], [6, 10]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_187

theorem s_COVER_Q3_e_189 : FcLB (evalCNF [[0, 1], [0, 5], [1, 7], [2, 6], [5, 10], [6, 10]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_187

theorem s_COVER_Q3_e_190 : FcLB (evalCNF [[2, 3], [2, 6], [6, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_e_191 : FcLB (evalCNF [[7], [2, 3], [2, 6], [6, 10]]) 5 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_190

theorem s_COVER_Q3_e_192 : FcLB (evalCNF [[1, 7], [2, 3], [2, 6], [3, 7], [6, 10]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_e_191 s_COVER_Q3_e_51

theorem s_COVER_Q3_e_193 : FcLB (evalCNF [[0, 1], [1, 7], [2, 3], [2, 6], [3, 7], [6, 10]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_192

theorem s_COVER_Q3_e_194 : FcLB (evalCNF [[0, 1], [0, 5], [5, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_e_195 : FcLB (evalCNF [[7], [0, 1], [0, 5], [5, 10]]) 5 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_194

theorem s_COVER_Q3_e_196 : FcLB (evalCNF [[0, 1], [0, 5], [1, 7], [3, 7], [5, 10]]) 7 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_e_195 s_COVER_Q3_e_140

theorem s_COVER_Q3_e_197 : FcLB (evalCNF [[0, 1], [0, 5], [1, 7], [2, 3], [3, 7], [5, 10]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_196

theorem s_COVER_Q3_e_198 : FcLB (evalCNF [[5], [2, 3], [2, 6], [6, 10]]) 5 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_190

theorem s_COVER_Q3_e_199 : FcLB (evalCNF [[2, 3], [2, 6], [5, 10], [6, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_e_200 : FcLB (evalCNF [[0, 5], [2, 3], [2, 6], [5, 10], [6, 10]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_e_198 s_COVER_Q3_e_199

theorem s_COVER_Q3_e_201 : FcLB (evalCNF [[0, 1], [0, 5], [2, 3], [2, 6], [5, 10], [6, 10]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_200

theorem s_COVER_Q3_e_202 : FcLB (evalCNF [[1], [2, 3], [2, 6], [3, 7]]) 5 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_180

theorem s_COVER_Q3_e_203 : FcLB (evalCNF [[1, 7], [2, 3], [2, 6], [3, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_e_204 : FcLB (evalCNF [[0, 1], [1, 7], [2, 3], [2, 6], [3, 7]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_e_202 s_COVER_Q3_e_203

theorem s_COVER_Q3_e_205 : FcLB (evalCNF [[0, 1], [0, 5], [1, 7], [2, 3], [2, 6], [3, 7]]) 8 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_204

theorem s_COVER_Q3_e_206 : FcLB (evalCNF [[7], [2, 3], [2, 6], [5, 10], [6, 10]]) 6 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_199

theorem s_COVER_Q3_e_207 : FcLB (evalCNF [[0], [7], [2, 3], [2, 6], [5, 10], [6, 10]]) 7 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_206

theorem s_COVER_Q3_e_208 : FcLB (evalCNF [[6], [0, 1], [0, 5], [1, 7], [5, 10]]) 6 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_140

theorem s_COVER_Q3_e_209 : FcLB (evalCNF [[3], [6], [0, 1], [0, 5], [1, 7], [5, 10]]) 7 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_208

theorem s_COVER_Q3_e_210 : FcLB (evalCNF [[0, 1], [0, 5], [5, 10], [6, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_e_211 : FcLB (evalCNF [[7], [0, 1], [0, 5], [5, 10], [6, 10]]) 6 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_210

theorem s_COVER_Q3_e_212 : FcLB (evalCNF [[2], [7], [0, 1], [0, 5], [5, 10], [6, 10]]) 7 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_211

theorem s_COVER_Q3_e_213 : FcLB (evalCNF [[10], [1, 7], [2, 3], [2, 6], [3, 7]]) 6 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_203

theorem s_COVER_Q3_e_214 : FcLB (evalCNF [[0], [10], [1, 7], [2, 3], [2, 6], [3, 7]]) 7 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_213

theorem s_COVER_Q3_e_215 : FcLB (evalCNF [[0, 1], [0, 5], [1, 7], [3, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_e_216 : FcLB (evalCNF [[10], [0, 1], [0, 5], [1, 7], [3, 7]]) 6 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_215

theorem s_COVER_Q3_e_217 : FcLB (evalCNF [[2], [10], [0, 1], [0, 5], [1, 7], [3, 7]]) 7 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_216

theorem s_COVER_Q3_e_218 : FcLB (evalCNF [[0, 5], [2, 6], [5, 10], [6, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_e_219 : FcLB (evalCNF [[3], [0, 5], [2, 6], [5, 10], [6, 10]]) 6 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_218

theorem s_COVER_Q3_e_220 : FcLB (evalCNF [[1], [3], [0, 5], [2, 6], [5, 10], [6, 10]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_219

theorem s_COVER_Q3_e_221 : FcLB (evalCNF [[0, 1], [0, 5], [1, 7], [2, 3], [2, 6], [3, 7], [5, 10], [6, 10]]) 11 :=
  have hn : isNormCNF [[0, 1], [0, 5], [1, 7], [2, 3], [2, 6], [3, 7], [5, 10], [6, 10]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [0, 5], [1, 7], [2, 3], [2, 6], [3, 7], [5, 10], [6, 10]] 0 false = [[1], [5], [2, 3], [2, 6], [3, 7], [6, 10]] := rfl
  have hn0_0 : isNormCNF [[1], [5], [2, 3], [2, 6], [3, 7], [6, 10]] = true := rfl
  have hr1_0 : restrictCNF [[0, 1], [0, 5], [1, 7], [2, 3], [2, 6], [3, 7], [5, 10], [6, 10]] 0 true = [[1, 7], [2, 3], [2, 6], [3, 7], [5, 10], [6, 10]] := rfl
  have hr0_1 : restrictCNF [[0, 1], [0, 5], [1, 7], [2, 3], [2, 6], [3, 7], [5, 10], [6, 10]] 1 false = [[0], [7], [2, 3], [2, 6], [5, 10], [6, 10]] := rfl
  have hn0_1 : isNormCNF [[0], [7], [2, 3], [2, 6], [5, 10], [6, 10]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [0, 5], [1, 7], [2, 3], [2, 6], [3, 7], [5, 10], [6, 10]] 1 true = [[0, 5], [2, 3], [2, 6], [3, 7], [5, 10], [6, 10]] := rfl
  have hn1_1 : isNormCNF [[0, 5], [2, 3], [2, 6], [3, 7], [5, 10], [6, 10]] = true := rfl
  have hr0_2 : restrictCNF [[0, 1], [0, 5], [1, 7], [2, 3], [2, 6], [3, 7], [5, 10], [6, 10]] 2 false = [[3], [6], [0, 1], [0, 5], [1, 7], [5, 10]] := rfl
  have hn0_2 : isNormCNF [[3], [6], [0, 1], [0, 5], [1, 7], [5, 10]] = true := rfl
  have hr1_2 : restrictCNF [[0, 1], [0, 5], [1, 7], [2, 3], [2, 6], [3, 7], [5, 10], [6, 10]] 2 true = [[0, 1], [0, 5], [1, 7], [3, 7], [5, 10], [6, 10]] := rfl
  have hn1_2 : isNormCNF [[0, 1], [0, 5], [1, 7], [3, 7], [5, 10], [6, 10]] = true := rfl
  have hr0_3 : restrictCNF [[0, 1], [0, 5], [1, 7], [2, 3], [2, 6], [3, 7], [5, 10], [6, 10]] 3 false = [[2], [7], [0, 1], [0, 5], [5, 10], [6, 10]] := rfl
  have hn0_3 : isNormCNF [[2], [7], [0, 1], [0, 5], [5, 10], [6, 10]] = true := rfl
  have hr1_3 : restrictCNF [[0, 1], [0, 5], [1, 7], [2, 3], [2, 6], [3, 7], [5, 10], [6, 10]] 3 true = [[0, 1], [0, 5], [1, 7], [2, 6], [5, 10], [6, 10]] := rfl
  have hn1_3 : isNormCNF [[0, 1], [0, 5], [1, 7], [2, 6], [5, 10], [6, 10]] = true := rfl
  have hr0_5 : restrictCNF [[0, 1], [0, 5], [1, 7], [2, 3], [2, 6], [3, 7], [5, 10], [6, 10]] 5 false = [[0], [10], [1, 7], [2, 3], [2, 6], [3, 7]] := rfl
  have hn0_5 : isNormCNF [[0], [10], [1, 7], [2, 3], [2, 6], [3, 7]] = true := rfl
  have hr1_5 : restrictCNF [[0, 1], [0, 5], [1, 7], [2, 3], [2, 6], [3, 7], [5, 10], [6, 10]] 5 true = [[0, 1], [1, 7], [2, 3], [2, 6], [3, 7], [6, 10]] := rfl
  have hn1_5 : isNormCNF [[0, 1], [1, 7], [2, 3], [2, 6], [3, 7], [6, 10]] = true := rfl
  have hr0_6 : restrictCNF [[0, 1], [0, 5], [1, 7], [2, 3], [2, 6], [3, 7], [5, 10], [6, 10]] 6 false = [[2], [10], [0, 1], [0, 5], [1, 7], [3, 7]] := rfl
  have hn0_6 : isNormCNF [[2], [10], [0, 1], [0, 5], [1, 7], [3, 7]] = true := rfl
  have hr1_6 : restrictCNF [[0, 1], [0, 5], [1, 7], [2, 3], [2, 6], [3, 7], [5, 10], [6, 10]] 6 true = [[0, 1], [0, 5], [1, 7], [2, 3], [3, 7], [5, 10]] := rfl
  have hn1_6 : isNormCNF [[0, 1], [0, 5], [1, 7], [2, 3], [3, 7], [5, 10]] = true := rfl
  have hr0_7 : restrictCNF [[0, 1], [0, 5], [1, 7], [2, 3], [2, 6], [3, 7], [5, 10], [6, 10]] 7 false = [[1], [3], [0, 5], [2, 6], [5, 10], [6, 10]] := rfl
  have hn0_7 : isNormCNF [[1], [3], [0, 5], [2, 6], [5, 10], [6, 10]] = true := rfl
  have hr1_7 : restrictCNF [[0, 1], [0, 5], [1, 7], [2, 3], [2, 6], [3, 7], [5, 10], [6, 10]] 7 true = [[0, 1], [0, 5], [2, 3], [2, 6], [5, 10], [6, 10]] := rfl
  have hn1_7 : isNormCNF [[0, 1], [0, 5], [2, 3], [2, 6], [5, 10], [6, 10]] = true := rfl
  have hr0_10 : restrictCNF [[0, 1], [0, 5], [1, 7], [2, 3], [2, 6], [3, 7], [5, 10], [6, 10]] 10 false = [[5], [6], [0, 1], [1, 7], [2, 3], [3, 7]] := rfl
  have hn0_10 : isNormCNF [[5], [6], [0, 1], [1, 7], [2, 3], [3, 7]] = true := rfl
  have hr1_10 : restrictCNF [[0, 1], [0, 5], [1, 7], [2, 3], [2, 6], [3, 7], [5, 10], [6, 10]] 10 true = [[0, 1], [0, 5], [1, 7], [2, 3], [2, 6], [3, 7]] := rfl
  have hn1_10 : isNormCNF [[0, 1], [0, 5], [1, 7], [2, 3], [2, 6], [3, 7]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 5, 6, 7, 10]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_1 hr0_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_179 rfl (le_of_ble rfl) s_COVER_Q3_e_183) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_184) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_183) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_183)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_2 hr0_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_179 rfl (le_of_ble rfl) s_COVER_Q3_e_183) (fg_km2_d2 hn hn0_0 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_188) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_183) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_183)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_179 rfl (le_of_ble rfl) s_COVER_Q3_e_183) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_189) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_183) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_183)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_179 rfl (le_of_ble rfl) s_COVER_Q3_e_183) (fg_km2_d2 hn hn0_0 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_193) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_183) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_183)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_179 rfl (le_of_ble rfl) s_COVER_Q3_e_183) (fg_km2_d2 hn hn0_0 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_197) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_183) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_183)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_179 rfl (le_of_ble rfl) s_COVER_Q3_e_183) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_201) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_183) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_183)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_0 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_179 rfl (le_of_ble rfl) s_COVER_Q3_e_183) (fg_km2_d2 hn hn0_0 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_205) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_183) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_183)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_2 hr0_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_207 rfl (le_of_ble rfl) s_COVER_Q3_e_184) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_188) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_184) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_184)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_207 rfl (le_of_ble rfl) s_COVER_Q3_e_184) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_189) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_184) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_184)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_207 rfl (le_of_ble rfl) s_COVER_Q3_e_184) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_193) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_184) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_184)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_207 rfl (le_of_ble rfl) s_COVER_Q3_e_184) (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_197) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_184) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_184)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_207 rfl (le_of_ble rfl) s_COVER_Q3_e_184) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_201) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_184) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_184)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_207 rfl (le_of_ble rfl) s_COVER_Q3_e_184) (fg_km2_d2 hn hn0_1 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_205) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_184) (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_184)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_209 rfl (le_of_ble rfl) s_COVER_Q3_e_188) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_189) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_188) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_188)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_209 rfl (le_of_ble rfl) s_COVER_Q3_e_188) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_193) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_188) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_188)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_209 rfl (le_of_ble rfl) s_COVER_Q3_e_188) (fg_km2_d2 hn hn0_2 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_197) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_188) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_188)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_209 rfl (le_of_ble rfl) s_COVER_Q3_e_188) (fg_km2_d2 hn hn0_2 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_201) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_188) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_188)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_2 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_209 rfl (le_of_ble rfl) s_COVER_Q3_e_188) (fg_km2_d2 hn hn0_2 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_205) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_188) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_188)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_212 rfl (le_of_ble rfl) s_COVER_Q3_e_189) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_193) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_189) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_189)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_212 rfl (le_of_ble rfl) s_COVER_Q3_e_189) (fg_km2_d2 hn hn0_3 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_197) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_189) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_189)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_212 rfl (le_of_ble rfl) s_COVER_Q3_e_189) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_201) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_189) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_189)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_212 rfl (le_of_ble rfl) s_COVER_Q3_e_189) (fg_km2_d2 hn hn0_3 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_205) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_189) (fg_km1_d2 hn hn1_10 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_189)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_214 rfl (le_of_ble rfl) s_COVER_Q3_e_193) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_197) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_193) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_193)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_214 rfl (le_of_ble rfl) s_COVER_Q3_e_193) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_201) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_193) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_193)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_214 rfl (le_of_ble rfl) s_COVER_Q3_e_193) (fg_km2_d2 hn hn0_5 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_205) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_193) (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_193)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_217 rfl (le_of_ble rfl) s_COVER_Q3_e_197) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_201) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_197) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_197)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_217 rfl (le_of_ble rfl) s_COVER_Q3_e_197) (fg_km2_d2 hn hn0_6 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_205) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_197) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_197)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_220 rfl (le_of_ble rfl) s_COVER_Q3_e_201) (fg_km2_d2 hn hn0_7 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_205) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_201) (fg_km1_d2 hn hn1_10 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_201)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_Q3_e_222 : FcLB (evalCNF [[0, 1], [0, 5], [1, 7], [2, 3], [2, 6], [5, 10], [3, 7, 9], [6, 9, 10]]) 12 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_221

theorem s_COVER_Q3_e_223 : FcLB (evalCNF [[0, 1], [0, 5], [2, 3], [2, 6], [1, 7, 8], [3, 7, 9], [5, 8, 10], [6, 9, 10]]) 13 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_222

theorem s_COVER_Q3_e_224 : FcLB (evalCNF [[2, 3], [7, 8], [8, 10], [2, 4, 6], [3, 7, 9], [6, 9, 10]]) 10 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_66

theorem s_COVER_Q3_e_225 : FcLB (evalCNF [[0], [2, 3], [7, 8], [8, 10], [2, 4, 6], [3, 7, 9], [6, 9, 10]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_224

theorem s_COVER_Q3_e_226 : FcLB (evalCNF [[2, 3], [3, 9], [6, 9]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_e_227 : FcLB (evalCNF [[4], [2, 3], [3, 9], [6, 9]]) 5 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_226

theorem s_COVER_Q3_e_228 : FcLB (evalCNF [[2, 3], [3, 9], [6, 9], [2, 4, 6]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_e_229 : FcLB (evalCNF [[0, 4], [2, 3], [3, 9], [6, 9], [2, 4, 6]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_e_227 s_COVER_Q3_e_228

theorem s_COVER_Q3_e_230 : FcLB (evalCNF [[2, 3], [6, 9], [2, 4, 6]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_e_231 : FcLB (evalCNF [[0, 4], [6, 9], [2, 4, 6]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_e_232 : FcLB (evalCNF [[6]]) 0 :=
  cnf_triv [[6]]

theorem s_COVER_Q3_e_233 : FcLB (evalCNF [[6, 9]]) 1 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_232

theorem s_COVER_Q3_e_234 : FcLB (evalCNF [[2], [6, 9]]) 2 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_233

theorem s_COVER_Q3_e_235 : FcLB (evalCNF [[2, 3], [6, 9]]) 3 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_234

theorem s_COVER_Q3_e_236 : FcLB (evalCNF [[4], [2, 3], [6, 9]]) 4 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_235

theorem s_COVER_Q3_e_237 : FcLB (evalCNF [[0], [6, 9]]) 2 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_233

theorem s_COVER_Q3_e_238 : FcLB (evalCNF [[0, 4], [6, 9]]) 3 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_237

theorem s_COVER_Q3_e_239 : FcLB (evalCNF [[2], [0, 4], [6, 9]]) 4 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_238

theorem s_COVER_Q3_e_240 : FcLB (evalCNF [[4], [6, 9]]) 2 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_233

theorem s_COVER_Q3_e_241 : FcLB (evalCNF [[2], [4], [6, 9]]) 3 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_240

theorem s_COVER_Q3_e_242 : FcLB (evalCNF [[0, 4], [2, 3], [6, 9], [2, 4, 6]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 3) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_e_230 s_COVER_Q3_e_231 s_COVER_Q3_e_236 s_COVER_Q3_e_239 s_COVER_Q3_e_241

theorem s_COVER_Q3_e_243 : FcLB (evalCNF [[0, 4], [2, 3], [6, 9], [2, 4, 6], [3, 7, 9]]) 9 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_e_229 s_COVER_Q3_e_242

theorem s_COVER_Q3_e_244 : FcLB (evalCNF [[0, 4], [2, 3], [2, 4, 6], [3, 7, 9], [6, 9, 10]]) 10 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_243

theorem s_COVER_Q3_e_245 : FcLB (evalCNF [[0, 4], [2, 3], [8, 10], [2, 4, 6], [3, 7, 9], [6, 9, 10]]) 11 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_244

theorem s_COVER_Q3_e_246 : FcLB (evalCNF [[2, 3], [8, 10], [1, 7, 8], [2, 4, 6], [3, 7, 9], [6, 9, 10]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_224

theorem s_COVER_Q3_e_247 : FcLB (evalCNF [[0, 1], [0, 4], [4, 6], [8, 10], [1, 7, 8], [6, 9, 10]]) 10 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_111

theorem s_COVER_Q3_e_248 : FcLB (evalCNF [[3], [0, 1], [0, 4], [4, 6], [8, 10], [1, 7, 8], [6, 9, 10]]) 11 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_247

theorem s_COVER_Q3_e_249 : FcLB (evalCNF [[0, 1], [0, 4], [7, 9], [8, 10], [1, 7, 8], [6, 9, 10]]) 10 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_172

end FcKernel.Certs
