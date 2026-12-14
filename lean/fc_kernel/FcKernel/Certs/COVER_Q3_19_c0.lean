import FcKernel.DagDescent

namespace FcKernel.Certs

theorem s_COVER_Q3_19_0 : FcLB (evalCNF [[6, 11], [10, 11]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_19_1 : FcLB (evalCNF [[5], [6, 11], [10, 11]]) 3 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_0

theorem s_COVER_Q3_19_2 : FcLB (evalCNF [[4], [5], [6, 11], [10, 11]]) 4 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1

theorem s_COVER_Q3_19_3 : FcLB (evalCNF [[4, 10], [5, 6], [6, 11], [10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_4 : FcLB (evalCNF [[3, 5], [5, 6], [6, 11], [10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_5 : FcLB (evalCNF [[3, 4], [4, 10], [6, 11], [10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_6 : FcLB (evalCNF [[3, 4], [3, 5], [4, 10], [10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_7 : FcLB (evalCNF [[3, 4], [3, 5], [5, 6], [6, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_8 : FcLB (evalCNF [[3, 4], [3, 5], [4, 10], [5, 6]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_9 : FcLB (evalCNF [[5, 6], [6, 11]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_19_10 : FcLB (evalCNF [[10], [5, 6], [6, 11]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_9

theorem s_COVER_Q3_19_11 : FcLB (evalCNF [[3], [10], [5, 6], [6, 11]]) 4 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_10

theorem s_COVER_Q3_19_12 : FcLB (evalCNF [[4, 10], [10, 11]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_19_13 : FcLB (evalCNF [[6], [4, 10], [10, 11]]) 3 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_12

theorem s_COVER_Q3_19_14 : FcLB (evalCNF [[3], [6], [4, 10], [10, 11]]) 4 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_13

theorem s_COVER_Q3_19_15 : FcLB (evalCNF [[3, 4], [4, 10]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_19_16 : FcLB (evalCNF [[11], [3, 4], [4, 10]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_15

theorem s_COVER_Q3_19_17 : FcLB (evalCNF [[5], [11], [3, 4], [4, 10]]) 4 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_16

theorem s_COVER_Q3_19_18 : FcLB (evalCNF [[3, 5], [5, 6]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_19_19 : FcLB (evalCNF [[11], [3, 5], [5, 6]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_18

theorem s_COVER_Q3_19_20 : FcLB (evalCNF [[4], [11], [3, 5], [5, 6]]) 4 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_19

theorem s_COVER_Q3_19_21 : FcLB (evalCNF [[3, 4], [3, 5], [4, 10], [5, 6], [6, 11], [10, 11]]) 8 :=
  have hn : isNormCNF [[3, 4], [3, 5], [4, 10], [5, 6], [6, 11], [10, 11]] = true := rfl
  have hr0_3 : restrictCNF [[3, 4], [3, 5], [4, 10], [5, 6], [6, 11], [10, 11]] 3 false = [[4], [5], [6, 11], [10, 11]] := rfl
  have hn0_3 : isNormCNF [[4], [5], [6, 11], [10, 11]] = true := rfl
  have hr1_3 : restrictCNF [[3, 4], [3, 5], [4, 10], [5, 6], [6, 11], [10, 11]] 3 true = [[4, 10], [5, 6], [6, 11], [10, 11]] := rfl
  have hr0_4 : restrictCNF [[3, 4], [3, 5], [4, 10], [5, 6], [6, 11], [10, 11]] 4 false = [[3], [10], [5, 6], [6, 11]] := rfl
  have hn0_4 : isNormCNF [[3], [10], [5, 6], [6, 11]] = true := rfl
  have hr1_4 : restrictCNF [[3, 4], [3, 5], [4, 10], [5, 6], [6, 11], [10, 11]] 4 true = [[3, 5], [5, 6], [6, 11], [10, 11]] := rfl
  have hn1_4 : isNormCNF [[3, 5], [5, 6], [6, 11], [10, 11]] = true := rfl
  have hr0_5 : restrictCNF [[3, 4], [3, 5], [4, 10], [5, 6], [6, 11], [10, 11]] 5 false = [[3], [6], [4, 10], [10, 11]] := rfl
  have hn0_5 : isNormCNF [[3], [6], [4, 10], [10, 11]] = true := rfl
  have hr1_5 : restrictCNF [[3, 4], [3, 5], [4, 10], [5, 6], [6, 11], [10, 11]] 5 true = [[3, 4], [4, 10], [6, 11], [10, 11]] := rfl
  have hn1_5 : isNormCNF [[3, 4], [4, 10], [6, 11], [10, 11]] = true := rfl
  have hr0_6 : restrictCNF [[3, 4], [3, 5], [4, 10], [5, 6], [6, 11], [10, 11]] 6 false = [[5], [11], [3, 4], [4, 10]] := rfl
  have hn0_6 : isNormCNF [[5], [11], [3, 4], [4, 10]] = true := rfl
  have hr1_6 : restrictCNF [[3, 4], [3, 5], [4, 10], [5, 6], [6, 11], [10, 11]] 6 true = [[3, 4], [3, 5], [4, 10], [10, 11]] := rfl
  have hn1_6 : isNormCNF [[3, 4], [3, 5], [4, 10], [10, 11]] = true := rfl
  have hr0_10 : restrictCNF [[3, 4], [3, 5], [4, 10], [5, 6], [6, 11], [10, 11]] 10 false = [[4], [11], [3, 5], [5, 6]] := rfl
  have hn0_10 : isNormCNF [[4], [11], [3, 5], [5, 6]] = true := rfl
  have hr1_10 : restrictCNF [[3, 4], [3, 5], [4, 10], [5, 6], [6, 11], [10, 11]] 10 true = [[3, 4], [3, 5], [5, 6], [6, 11]] := rfl
  have hn1_10 : isNormCNF [[3, 4], [3, 5], [5, 6], [6, 11]] = true := rfl
  have hr0_11 : restrictCNF [[3, 4], [3, 5], [4, 10], [5, 6], [6, 11], [10, 11]] 11 false = [[6], [10], [3, 4], [3, 5]] := rfl
  have hn0_11 : isNormCNF [[6], [10], [3, 4], [3, 5]] = true := rfl
  have hr1_11 : restrictCNF [[3, 4], [3, 5], [4, 10], [5, 6], [6, 11], [10, 11]] 11 true = [[3, 4], [3, 5], [4, 10], [5, 6]] := rfl
  have hn1_11 : isNormCNF [[3, 4], [3, 5], [4, 10], [5, 6]] = true := rfl
  cnf_first_gate (vs := [3, 4, 5, 6, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2 rfl (le_of_ble rfl) s_COVER_Q3_19_3) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_4) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_3) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_3)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2 rfl (le_of_ble rfl) s_COVER_Q3_19_3) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_5) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_3) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_3)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2 rfl (le_of_ble rfl) s_COVER_Q3_19_3) (fg_km2_d2 hn hn0_3 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_6) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_3) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_3)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2 rfl (le_of_ble rfl) s_COVER_Q3_19_3) (fg_km2_d2 hn hn0_3 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_7) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_3) (fg_km1_d2 hn hn1_10 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_3)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_3 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_2 rfl (le_of_ble rfl) s_COVER_Q3_19_3) (fg_km2_d2 hn hn0_3 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_8) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_3) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_3)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_11 rfl (le_of_ble rfl) s_COVER_Q3_19_4) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_5) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_4) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_4)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_11 rfl (le_of_ble rfl) s_COVER_Q3_19_4) (fg_km2_d2 hn hn0_4 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_6) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_4) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_4)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_4 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_11 rfl (le_of_ble rfl) s_COVER_Q3_19_4) (fg_km2_d2 hn hn0_4 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_7) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_4) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_4)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_11 rfl (le_of_ble rfl) s_COVER_Q3_19_4) (fg_km2_d2 hn hn0_4 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_8) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_4) (fg_km1_d2 hn hn1_11 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_4)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_14 rfl (le_of_ble rfl) s_COVER_Q3_19_5) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_6) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_5) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_5)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_14 rfl (le_of_ble rfl) s_COVER_Q3_19_5) (fg_km2_d2 hn hn0_5 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_7) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_5) (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_5)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_14 rfl (le_of_ble rfl) s_COVER_Q3_19_5) (fg_km2_d2 hn hn0_5 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_8) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_5) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_5)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_17 rfl (le_of_ble rfl) s_COVER_Q3_19_6) (fg_km2_d2 hn hn0_6 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_7) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_6) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_6)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_17 rfl (le_of_ble rfl) s_COVER_Q3_19_6) (fg_km2_d2 hn hn0_6 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_8) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_6) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_6)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_20 rfl (le_of_ble rfl) s_COVER_Q3_19_7) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_8) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_7) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_7)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_COVER_Q3_19_22 : FcLB (evalCNF [[3, 4], [3, 5], [4, 10], [5, 6], [10, 11], [6, 9, 11]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_21

theorem s_COVER_Q3_19_23 : FcLB (evalCNF [[3, 4], [4, 10], [5, 6], [3, 5, 7], [6, 9, 11], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_22

theorem s_COVER_Q3_19_24 : FcLB (evalCNF [[5, 6], [6, 11], [7, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_25 : FcLB (evalCNF [[3], [5, 6], [6, 11], [7, 11]]) 5 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_24

theorem s_COVER_Q3_19_26 : FcLB (evalCNF [[5, 6], [6, 11], [7, 11], [3, 5, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_27 : FcLB (evalCNF [[3, 4], [5, 6], [6, 11], [7, 11], [3, 5, 7]]) 7 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_25 s_COVER_Q3_19_26

theorem s_COVER_Q3_19_28 : FcLB (evalCNF [[5, 6], [7, 11], [3, 5, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_29 : FcLB (evalCNF [[3, 4], [7, 11], [3, 5, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_30 : FcLB (evalCNF [[7]]) 0 :=
  cnf_triv [[7]]

theorem s_COVER_Q3_19_31 : FcLB (evalCNF [[7, 11]]) 1 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_30

theorem s_COVER_Q3_19_32 : FcLB (evalCNF [[5], [7, 11]]) 2 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_31

theorem s_COVER_Q3_19_33 : FcLB (evalCNF [[5, 6], [7, 11]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_32

theorem s_COVER_Q3_19_34 : FcLB (evalCNF [[3], [5, 6], [7, 11]]) 4 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_33

theorem s_COVER_Q3_19_35 : FcLB (evalCNF [[3], [7, 11]]) 2 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_31

theorem s_COVER_Q3_19_36 : FcLB (evalCNF [[3, 4], [7, 11]]) 3 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_35

theorem s_COVER_Q3_19_37 : FcLB (evalCNF [[5], [3, 4], [7, 11]]) 4 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_36

theorem s_COVER_Q3_19_38 : FcLB (evalCNF [[3], [5], [7, 11]]) 3 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_32

theorem s_COVER_Q3_19_39 : FcLB (evalCNF [[3, 4], [5, 6], [7, 11], [3, 5, 7]]) 7 :=
  cnf_f1_pair_cc (v1 := 4) (v2 := 6) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_19_28 s_COVER_Q3_19_29 s_COVER_Q3_19_34 s_COVER_Q3_19_37 s_COVER_Q3_19_38

theorem s_COVER_Q3_19_40 : FcLB (evalCNF [[3, 4], [5, 6], [7, 11], [3, 5, 7], [6, 9, 11]]) 9 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_27 s_COVER_Q3_19_39

theorem s_COVER_Q3_19_41 : FcLB (evalCNF [[3, 4], [5, 6], [3, 5, 7], [6, 9, 11], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_40

theorem s_COVER_Q3_19_42 : FcLB (evalCNF [[3, 4], [5, 6], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 12 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_23 s_COVER_Q3_19_41

theorem s_COVER_Q3_19_43 : FcLB (evalCNF [[2], [3, 4], [5, 6], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 13 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_42

theorem s_COVER_Q3_19_44 : FcLB (evalCNF [[8, 9], [9, 11]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_19_45 : FcLB (evalCNF [[7], [8, 9], [9, 11]]) 3 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_44

theorem s_COVER_Q3_19_46 : FcLB (evalCNF [[4], [7], [8, 9], [9, 11]]) 4 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_45

theorem s_COVER_Q3_19_47 : FcLB (evalCNF [[4, 8], [7, 11], [8, 9], [9, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_48 : FcLB (evalCNF [[3, 7], [7, 11], [8, 9], [9, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_49 : FcLB (evalCNF [[3, 4], [4, 8], [8, 9], [9, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_50 : FcLB (evalCNF [[3, 4], [3, 7], [7, 11], [9, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_51 : FcLB (evalCNF [[3, 4], [3, 7], [4, 8], [7, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_52 : FcLB (evalCNF [[3, 4], [3, 7], [4, 8], [8, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_53 : FcLB (evalCNF [[7, 11], [9, 11]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_19_54 : FcLB (evalCNF [[8], [7, 11], [9, 11]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_53

theorem s_COVER_Q3_19_55 : FcLB (evalCNF [[3], [8], [7, 11], [9, 11]]) 4 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_54

theorem s_COVER_Q3_19_56 : FcLB (evalCNF [[4, 8], [8, 9]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_19_57 : FcLB (evalCNF [[11], [4, 8], [8, 9]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_56

theorem s_COVER_Q3_19_58 : FcLB (evalCNF [[3], [11], [4, 8], [8, 9]]) 4 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_57

theorem s_COVER_Q3_19_59 : FcLB (evalCNF [[3, 7], [7, 11]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_19_60 : FcLB (evalCNF [[9], [3, 7], [7, 11]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_59

theorem s_COVER_Q3_19_61 : FcLB (evalCNF [[4], [9], [3, 7], [7, 11]]) 4 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_60

theorem s_COVER_Q3_19_62 : FcLB (evalCNF [[3, 4], [3, 7]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_19_63 : FcLB (evalCNF [[11], [3, 4], [3, 7]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_62

theorem s_COVER_Q3_19_64 : FcLB (evalCNF [[8], [11], [3, 4], [3, 7]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_63

theorem s_COVER_Q3_19_65 : FcLB (evalCNF [[3, 4], [3, 7], [4, 8], [7, 11], [8, 9], [9, 11]]) 8 :=
  have hn : isNormCNF [[3, 4], [3, 7], [4, 8], [7, 11], [8, 9], [9, 11]] = true := rfl
  have hr0_3 : restrictCNF [[3, 4], [3, 7], [4, 8], [7, 11], [8, 9], [9, 11]] 3 false = [[4], [7], [8, 9], [9, 11]] := rfl
  have hn0_3 : isNormCNF [[4], [7], [8, 9], [9, 11]] = true := rfl
  have hr1_3 : restrictCNF [[3, 4], [3, 7], [4, 8], [7, 11], [8, 9], [9, 11]] 3 true = [[4, 8], [7, 11], [8, 9], [9, 11]] := rfl
  have hr0_4 : restrictCNF [[3, 4], [3, 7], [4, 8], [7, 11], [8, 9], [9, 11]] 4 false = [[3], [8], [7, 11], [9, 11]] := rfl
  have hn0_4 : isNormCNF [[3], [8], [7, 11], [9, 11]] = true := rfl
  have hr1_4 : restrictCNF [[3, 4], [3, 7], [4, 8], [7, 11], [8, 9], [9, 11]] 4 true = [[3, 7], [7, 11], [8, 9], [9, 11]] := rfl
  have hn1_4 : isNormCNF [[3, 7], [7, 11], [8, 9], [9, 11]] = true := rfl
  have hr0_7 : restrictCNF [[3, 4], [3, 7], [4, 8], [7, 11], [8, 9], [9, 11]] 7 false = [[3], [11], [4, 8], [8, 9]] := rfl
  have hn0_7 : isNormCNF [[3], [11], [4, 8], [8, 9]] = true := rfl
  have hr1_7 : restrictCNF [[3, 4], [3, 7], [4, 8], [7, 11], [8, 9], [9, 11]] 7 true = [[3, 4], [4, 8], [8, 9], [9, 11]] := rfl
  have hn1_7 : isNormCNF [[3, 4], [4, 8], [8, 9], [9, 11]] = true := rfl
  have hr0_8 : restrictCNF [[3, 4], [3, 7], [4, 8], [7, 11], [8, 9], [9, 11]] 8 false = [[4], [9], [3, 7], [7, 11]] := rfl
  have hn0_8 : isNormCNF [[4], [9], [3, 7], [7, 11]] = true := rfl
  have hr1_8 : restrictCNF [[3, 4], [3, 7], [4, 8], [7, 11], [8, 9], [9, 11]] 8 true = [[3, 4], [3, 7], [7, 11], [9, 11]] := rfl
  have hn1_8 : isNormCNF [[3, 4], [3, 7], [7, 11], [9, 11]] = true := rfl
  have hr0_9 : restrictCNF [[3, 4], [3, 7], [4, 8], [7, 11], [8, 9], [9, 11]] 9 false = [[8], [11], [3, 4], [3, 7]] := rfl
  have hn0_9 : isNormCNF [[8], [11], [3, 4], [3, 7]] = true := rfl
  have hr1_9 : restrictCNF [[3, 4], [3, 7], [4, 8], [7, 11], [8, 9], [9, 11]] 9 true = [[3, 4], [3, 7], [4, 8], [7, 11]] := rfl
  have hn1_9 : isNormCNF [[3, 4], [3, 7], [4, 8], [7, 11]] = true := rfl
  have hr0_11 : restrictCNF [[3, 4], [3, 7], [4, 8], [7, 11], [8, 9], [9, 11]] 11 false = [[7], [9], [3, 4], [4, 8]] := rfl
  have hn0_11 : isNormCNF [[7], [9], [3, 4], [4, 8]] = true := rfl
  have hr1_11 : restrictCNF [[3, 4], [3, 7], [4, 8], [7, 11], [8, 9], [9, 11]] 11 true = [[3, 4], [3, 7], [4, 8], [8, 9]] := rfl
  have hn1_11 : isNormCNF [[3, 4], [3, 7], [4, 8], [8, 9]] = true := rfl
  cnf_first_gate (vs := [3, 4, 7, 8, 9, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_46 rfl (le_of_ble rfl) s_COVER_Q3_19_47) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_48) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_47) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_47)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_46 rfl (le_of_ble rfl) s_COVER_Q3_19_47) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_49) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_47) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_47)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_46 rfl (le_of_ble rfl) s_COVER_Q3_19_47) (fg_km2_d2 hn hn0_3 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_50) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_47) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_47)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_46 rfl (le_of_ble rfl) s_COVER_Q3_19_47) (fg_km2_d2 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_51) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_47) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_47)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_3 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_46 rfl (le_of_ble rfl) s_COVER_Q3_19_47) (fg_km2_d2 hn hn0_3 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_52) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_47) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_47)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_55 rfl (le_of_ble rfl) s_COVER_Q3_19_48) (fg_km2_d2 hn hn0_4 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_49) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_48) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_48)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_55 rfl (le_of_ble rfl) s_COVER_Q3_19_48) (fg_km2_d2 hn hn0_4 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_50) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_48) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_48)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_55 rfl (le_of_ble rfl) s_COVER_Q3_19_48) (fg_km2_d2 hn hn0_4 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_51) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_48) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_48)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_55 rfl (le_of_ble rfl) s_COVER_Q3_19_48) (fg_km2_d2 hn hn0_4 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_52) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_48) (fg_km1_d2 hn hn1_11 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_48)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_58 rfl (le_of_ble rfl) s_COVER_Q3_19_49) (fg_km2_d2 hn hn0_7 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_50) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_49) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_49)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_58 rfl (le_of_ble rfl) s_COVER_Q3_19_49) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_51) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_49) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_49)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_58 rfl (le_of_ble rfl) s_COVER_Q3_19_49) (fg_km2_d2 hn hn0_7 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_52) (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_49) (fg_km1_d2 hn hn1_11 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_49)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_61 rfl (le_of_ble rfl) s_COVER_Q3_19_50) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_51) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_50) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_50)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_61 rfl (le_of_ble rfl) s_COVER_Q3_19_50) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_52) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_50) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_50)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_64 rfl (le_of_ble rfl) s_COVER_Q3_19_51) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_52) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_51) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_51)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_COVER_Q3_19_66 : FcLB (evalCNF [[3, 4], [3, 7], [8, 9], [9, 11], [4, 8, 10], [7, 10, 11]]) 9 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_65

theorem s_COVER_Q3_19_67 : FcLB (evalCNF [[3, 4], [3, 7], [8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_66

theorem s_COVER_Q3_19_68 : FcLB (evalCNF [[8, 9], [9, 11], [10, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_69 : FcLB (evalCNF [[4], [8, 9], [9, 11], [10, 11]]) 5 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_68

theorem s_COVER_Q3_19_70 : FcLB (evalCNF [[8, 9], [9, 11], [10, 11], [4, 8, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_71 : FcLB (evalCNF [[3, 4], [8, 9], [9, 11], [10, 11], [4, 8, 10]]) 7 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_69 s_COVER_Q3_19_70

theorem s_COVER_Q3_19_72 : FcLB (evalCNF [[8, 9], [10, 11], [4, 8, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_73 : FcLB (evalCNF [[3, 4], [10, 11], [4, 8, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_74 : FcLB (evalCNF [[10]]) 0 :=
  cnf_triv [[10]]

theorem s_COVER_Q3_19_75 : FcLB (evalCNF [[10, 11]]) 1 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_74

theorem s_COVER_Q3_19_76 : FcLB (evalCNF [[8], [10, 11]]) 2 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_75

theorem s_COVER_Q3_19_77 : FcLB (evalCNF [[8, 9], [10, 11]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_76

theorem s_COVER_Q3_19_78 : FcLB (evalCNF [[4], [8, 9], [10, 11]]) 4 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_77

theorem s_COVER_Q3_19_79 : FcLB (evalCNF [[3], [10, 11]]) 2 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_75

theorem s_COVER_Q3_19_80 : FcLB (evalCNF [[3, 4], [10, 11]]) 3 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_79

theorem s_COVER_Q3_19_81 : FcLB (evalCNF [[8], [3, 4], [10, 11]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_80

theorem s_COVER_Q3_19_82 : FcLB (evalCNF [[4], [8], [10, 11]]) 3 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_76

theorem s_COVER_Q3_19_83 : FcLB (evalCNF [[3, 4], [8, 9], [10, 11], [4, 8, 10]]) 7 :=
  cnf_f1_pair_cc (v1 := 3) (v2 := 9) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_19_72 s_COVER_Q3_19_73 s_COVER_Q3_19_78 s_COVER_Q3_19_81 s_COVER_Q3_19_82

theorem s_COVER_Q3_19_84 : FcLB (evalCNF [[3, 4], [8, 9], [10, 11], [4, 8, 10], [6, 9, 11]]) 9 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_71 s_COVER_Q3_19_83

theorem s_COVER_Q3_19_85 : FcLB (evalCNF [[3, 4], [8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_84

theorem s_COVER_Q3_19_86 : FcLB (evalCNF [[3, 4], [8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 12 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_67 s_COVER_Q3_19_85

theorem s_COVER_Q3_19_87 : FcLB (evalCNF [[3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 13 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_86

theorem s_COVER_Q3_19_88 : FcLB (evalCNF [[1], [3, 4], [8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 13 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_86

theorem s_COVER_Q3_19_89 : FcLB (evalCNF [[3, 4], [1, 5, 6], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 13 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_42

theorem s_COVER_Q3_19_90 : FcLB (evalCNF [[5], [7, 11], [9, 11]]) 3 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_53

theorem s_COVER_Q3_19_91 : FcLB (evalCNF [[2], [5], [7, 11], [9, 11]]) 4 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_90

theorem s_COVER_Q3_19_92 : FcLB (evalCNF [[2, 9], [5, 7], [7, 11], [9, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_93 : FcLB (evalCNF [[1, 5], [5, 7], [7, 11], [9, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_94 : FcLB (evalCNF [[1, 2], [2, 9], [7, 11], [9, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_95 : FcLB (evalCNF [[1, 2], [1, 5], [2, 9], [9, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_96 : FcLB (evalCNF [[1, 2], [1, 5], [5, 7], [7, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_97 : FcLB (evalCNF [[1, 2], [1, 5], [2, 9], [5, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_98 : FcLB (evalCNF [[5, 7], [7, 11]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_19_99 : FcLB (evalCNF [[9], [5, 7], [7, 11]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_98

theorem s_COVER_Q3_19_100 : FcLB (evalCNF [[1], [9], [5, 7], [7, 11]]) 4 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_99

theorem s_COVER_Q3_19_101 : FcLB (evalCNF [[2, 9], [9, 11]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_19_102 : FcLB (evalCNF [[7], [2, 9], [9, 11]]) 3 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_101

theorem s_COVER_Q3_19_103 : FcLB (evalCNF [[1], [7], [2, 9], [9, 11]]) 4 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_102

theorem s_COVER_Q3_19_104 : FcLB (evalCNF [[1, 2], [2, 9]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_19_105 : FcLB (evalCNF [[11], [1, 2], [2, 9]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_104

theorem s_COVER_Q3_19_106 : FcLB (evalCNF [[5], [11], [1, 2], [2, 9]]) 4 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_105

theorem s_COVER_Q3_19_107 : FcLB (evalCNF [[1, 5], [5, 7]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_19_108 : FcLB (evalCNF [[11], [1, 5], [5, 7]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_107

theorem s_COVER_Q3_19_109 : FcLB (evalCNF [[2], [11], [1, 5], [5, 7]]) 4 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_108

theorem s_COVER_Q3_19_110 : FcLB (evalCNF [[1, 2], [1, 5], [2, 9], [5, 7], [7, 11], [9, 11]]) 8 :=
  have hn : isNormCNF [[1, 2], [1, 5], [2, 9], [5, 7], [7, 11], [9, 11]] = true := rfl
  have hr0_1 : restrictCNF [[1, 2], [1, 5], [2, 9], [5, 7], [7, 11], [9, 11]] 1 false = [[2], [5], [7, 11], [9, 11]] := rfl
  have hn0_1 : isNormCNF [[2], [5], [7, 11], [9, 11]] = true := rfl
  have hr1_1 : restrictCNF [[1, 2], [1, 5], [2, 9], [5, 7], [7, 11], [9, 11]] 1 true = [[2, 9], [5, 7], [7, 11], [9, 11]] := rfl
  have hr0_2 : restrictCNF [[1, 2], [1, 5], [2, 9], [5, 7], [7, 11], [9, 11]] 2 false = [[1], [9], [5, 7], [7, 11]] := rfl
  have hn0_2 : isNormCNF [[1], [9], [5, 7], [7, 11]] = true := rfl
  have hr1_2 : restrictCNF [[1, 2], [1, 5], [2, 9], [5, 7], [7, 11], [9, 11]] 2 true = [[1, 5], [5, 7], [7, 11], [9, 11]] := rfl
  have hn1_2 : isNormCNF [[1, 5], [5, 7], [7, 11], [9, 11]] = true := rfl
  have hr0_5 : restrictCNF [[1, 2], [1, 5], [2, 9], [5, 7], [7, 11], [9, 11]] 5 false = [[1], [7], [2, 9], [9, 11]] := rfl
  have hn0_5 : isNormCNF [[1], [7], [2, 9], [9, 11]] = true := rfl
  have hr1_5 : restrictCNF [[1, 2], [1, 5], [2, 9], [5, 7], [7, 11], [9, 11]] 5 true = [[1, 2], [2, 9], [7, 11], [9, 11]] := rfl
  have hn1_5 : isNormCNF [[1, 2], [2, 9], [7, 11], [9, 11]] = true := rfl
  have hr0_7 : restrictCNF [[1, 2], [1, 5], [2, 9], [5, 7], [7, 11], [9, 11]] 7 false = [[5], [11], [1, 2], [2, 9]] := rfl
  have hn0_7 : isNormCNF [[5], [11], [1, 2], [2, 9]] = true := rfl
  have hr1_7 : restrictCNF [[1, 2], [1, 5], [2, 9], [5, 7], [7, 11], [9, 11]] 7 true = [[1, 2], [1, 5], [2, 9], [9, 11]] := rfl
  have hn1_7 : isNormCNF [[1, 2], [1, 5], [2, 9], [9, 11]] = true := rfl
  have hr0_9 : restrictCNF [[1, 2], [1, 5], [2, 9], [5, 7], [7, 11], [9, 11]] 9 false = [[2], [11], [1, 5], [5, 7]] := rfl
  have hn0_9 : isNormCNF [[2], [11], [1, 5], [5, 7]] = true := rfl
  have hr1_9 : restrictCNF [[1, 2], [1, 5], [2, 9], [5, 7], [7, 11], [9, 11]] 9 true = [[1, 2], [1, 5], [5, 7], [7, 11]] := rfl
  have hn1_9 : isNormCNF [[1, 2], [1, 5], [5, 7], [7, 11]] = true := rfl
  have hr0_11 : restrictCNF [[1, 2], [1, 5], [2, 9], [5, 7], [7, 11], [9, 11]] 11 false = [[7], [9], [1, 2], [1, 5]] := rfl
  have hn0_11 : isNormCNF [[7], [9], [1, 2], [1, 5]] = true := rfl
  have hr1_11 : restrictCNF [[1, 2], [1, 5], [2, 9], [5, 7], [7, 11], [9, 11]] 11 true = [[1, 2], [1, 5], [2, 9], [5, 7]] := rfl
  have hn1_11 : isNormCNF [[1, 2], [1, 5], [2, 9], [5, 7]] = true := rfl
  cnf_first_gate (vs := [1, 2, 5, 7, 9, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_2 hr0_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_91 rfl (le_of_ble rfl) s_COVER_Q3_19_92) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_93) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_92) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_92)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_91 rfl (le_of_ble rfl) s_COVER_Q3_19_92) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_94) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_92) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_92)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_91 rfl (le_of_ble rfl) s_COVER_Q3_19_92) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_95) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_92) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_92)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_91 rfl (le_of_ble rfl) s_COVER_Q3_19_92) (fg_km2_d2 hn hn0_1 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_96) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_92) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_92)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_91 rfl (le_of_ble rfl) s_COVER_Q3_19_92) (fg_km2_d2 hn hn0_1 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_97) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_92) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_92)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_100 rfl (le_of_ble rfl) s_COVER_Q3_19_93) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_94) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_93) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_93)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_100 rfl (le_of_ble rfl) s_COVER_Q3_19_93) (fg_km2_d2 hn hn0_2 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_95) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_93) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_93)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_100 rfl (le_of_ble rfl) s_COVER_Q3_19_93) (fg_km2_d2 hn hn0_2 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_96) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_93) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_93)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_2 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_100 rfl (le_of_ble rfl) s_COVER_Q3_19_93) (fg_km2_d2 hn hn0_2 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_97) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_93) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_93)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_103 rfl (le_of_ble rfl) s_COVER_Q3_19_94) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_95) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_94) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_94)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_103 rfl (le_of_ble rfl) s_COVER_Q3_19_94) (fg_km2_d2 hn hn0_5 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_96) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_94) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_94)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_103 rfl (le_of_ble rfl) s_COVER_Q3_19_94) (fg_km2_d2 hn hn0_5 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_97) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_94) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_94)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_106 rfl (le_of_ble rfl) s_COVER_Q3_19_95) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_96) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_95) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_95)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_106 rfl (le_of_ble rfl) s_COVER_Q3_19_95) (fg_km2_d2 hn hn0_7 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_97) (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_95) (fg_km1_d2 hn hn1_11 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_95)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_109 rfl (le_of_ble rfl) s_COVER_Q3_19_96) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_97) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_96) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_96)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_COVER_Q3_19_111 : FcLB (evalCNF [[1, 2], [1, 5], [2, 9], [5, 7], [9, 11], [7, 10, 11]]) 9 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_110

theorem s_COVER_Q3_19_112 : FcLB (evalCNF [[1, 2], [2, 9], [5, 7], [1, 5, 6], [6, 9, 11], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_111

theorem s_COVER_Q3_19_113 : FcLB (evalCNF [[5, 7], [6, 11], [7, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_114 : FcLB (evalCNF [[1], [5, 7], [6, 11], [7, 11]]) 5 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_113

theorem s_COVER_Q3_19_115 : FcLB (evalCNF [[5, 7], [6, 11], [7, 11], [1, 5, 6]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_116 : FcLB (evalCNF [[1, 2], [5, 7], [6, 11], [7, 11], [1, 5, 6]]) 7 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_114 s_COVER_Q3_19_115

theorem s_COVER_Q3_19_117 : FcLB (evalCNF [[5, 7], [6, 11], [1, 5, 6]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_118 : FcLB (evalCNF [[1, 2], [6, 11], [1, 5, 6]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_119 : FcLB (evalCNF [[6]]) 0 :=
  cnf_triv [[6]]

theorem s_COVER_Q3_19_120 : FcLB (evalCNF [[6, 11]]) 1 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_119

theorem s_COVER_Q3_19_121 : FcLB (evalCNF [[5], [6, 11]]) 2 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_120

theorem s_COVER_Q3_19_122 : FcLB (evalCNF [[5, 7], [6, 11]]) 3 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_121

theorem s_COVER_Q3_19_123 : FcLB (evalCNF [[1], [5, 7], [6, 11]]) 4 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_122

theorem s_COVER_Q3_19_124 : FcLB (evalCNF [[1], [6, 11]]) 2 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_120

theorem s_COVER_Q3_19_125 : FcLB (evalCNF [[1, 2], [6, 11]]) 3 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_124

theorem s_COVER_Q3_19_126 : FcLB (evalCNF [[5], [1, 2], [6, 11]]) 4 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_125

theorem s_COVER_Q3_19_127 : FcLB (evalCNF [[1], [5], [6, 11]]) 3 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_121

theorem s_COVER_Q3_19_128 : FcLB (evalCNF [[1, 2], [5, 7], [6, 11], [1, 5, 6]]) 7 :=
  cnf_f1_pair_cc (v1 := 2) (v2 := 7) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_19_117 s_COVER_Q3_19_118 s_COVER_Q3_19_123 s_COVER_Q3_19_126 s_COVER_Q3_19_127

theorem s_COVER_Q3_19_129 : FcLB (evalCNF [[1, 2], [5, 7], [6, 11], [1, 5, 6], [7, 10, 11]]) 9 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_116 s_COVER_Q3_19_128

theorem s_COVER_Q3_19_130 : FcLB (evalCNF [[1, 2], [5, 7], [1, 5, 6], [6, 9, 11], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_129

theorem s_COVER_Q3_19_131 : FcLB (evalCNF [[1, 2], [5, 7], [1, 5, 6], [2, 8, 9], [6, 9, 11], [7, 10, 11]]) 12 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_112 s_COVER_Q3_19_130

theorem s_COVER_Q3_19_132 : FcLB (evalCNF [[4], [1, 2], [5, 7], [1, 5, 6], [2, 8, 9], [6, 9, 11], [7, 10, 11]]) 13 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_131

theorem s_COVER_Q3_19_133 : FcLB (evalCNF [[8, 10], [10, 11]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_19_134 : FcLB (evalCNF [[6], [8, 10], [10, 11]]) 3 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_133

theorem s_COVER_Q3_19_135 : FcLB (evalCNF [[2], [6], [8, 10], [10, 11]]) 4 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_134

theorem s_COVER_Q3_19_136 : FcLB (evalCNF [[2, 8], [6, 11], [8, 10], [10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_137 : FcLB (evalCNF [[1, 6], [6, 11], [8, 10], [10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_138 : FcLB (evalCNF [[1, 2], [2, 8], [8, 10], [10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_139 : FcLB (evalCNF [[1, 2], [1, 6], [6, 11], [10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_140 : FcLB (evalCNF [[1, 2], [1, 6], [2, 8], [6, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_141 : FcLB (evalCNF [[1, 2], [1, 6], [2, 8], [8, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_142 : FcLB (evalCNF [[8], [6, 11], [10, 11]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_0

theorem s_COVER_Q3_19_143 : FcLB (evalCNF [[1], [8], [6, 11], [10, 11]]) 4 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_142

theorem s_COVER_Q3_19_144 : FcLB (evalCNF [[2, 8], [8, 10]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_19_145 : FcLB (evalCNF [[11], [2, 8], [8, 10]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_144

theorem s_COVER_Q3_19_146 : FcLB (evalCNF [[1], [11], [2, 8], [8, 10]]) 4 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_145

theorem s_COVER_Q3_19_147 : FcLB (evalCNF [[1, 6], [6, 11]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_19_148 : FcLB (evalCNF [[10], [1, 6], [6, 11]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_147

theorem s_COVER_Q3_19_149 : FcLB (evalCNF [[2], [10], [1, 6], [6, 11]]) 4 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_148

theorem s_COVER_Q3_19_150 : FcLB (evalCNF [[1, 2], [1, 6]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_19_151 : FcLB (evalCNF [[11], [1, 2], [1, 6]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_150

theorem s_COVER_Q3_19_152 : FcLB (evalCNF [[8], [11], [1, 2], [1, 6]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_151

theorem s_COVER_Q3_19_153 : FcLB (evalCNF [[1, 2], [1, 6], [2, 8], [6, 11], [8, 10], [10, 11]]) 8 :=
  have hn : isNormCNF [[1, 2], [1, 6], [2, 8], [6, 11], [8, 10], [10, 11]] = true := rfl
  have hr0_1 : restrictCNF [[1, 2], [1, 6], [2, 8], [6, 11], [8, 10], [10, 11]] 1 false = [[2], [6], [8, 10], [10, 11]] := rfl
  have hn0_1 : isNormCNF [[2], [6], [8, 10], [10, 11]] = true := rfl
  have hr1_1 : restrictCNF [[1, 2], [1, 6], [2, 8], [6, 11], [8, 10], [10, 11]] 1 true = [[2, 8], [6, 11], [8, 10], [10, 11]] := rfl
  have hr0_2 : restrictCNF [[1, 2], [1, 6], [2, 8], [6, 11], [8, 10], [10, 11]] 2 false = [[1], [8], [6, 11], [10, 11]] := rfl
  have hn0_2 : isNormCNF [[1], [8], [6, 11], [10, 11]] = true := rfl
  have hr1_2 : restrictCNF [[1, 2], [1, 6], [2, 8], [6, 11], [8, 10], [10, 11]] 2 true = [[1, 6], [6, 11], [8, 10], [10, 11]] := rfl
  have hn1_2 : isNormCNF [[1, 6], [6, 11], [8, 10], [10, 11]] = true := rfl
  have hr0_6 : restrictCNF [[1, 2], [1, 6], [2, 8], [6, 11], [8, 10], [10, 11]] 6 false = [[1], [11], [2, 8], [8, 10]] := rfl
  have hn0_6 : isNormCNF [[1], [11], [2, 8], [8, 10]] = true := rfl
  have hr1_6 : restrictCNF [[1, 2], [1, 6], [2, 8], [6, 11], [8, 10], [10, 11]] 6 true = [[1, 2], [2, 8], [8, 10], [10, 11]] := rfl
  have hn1_6 : isNormCNF [[1, 2], [2, 8], [8, 10], [10, 11]] = true := rfl
  have hr0_8 : restrictCNF [[1, 2], [1, 6], [2, 8], [6, 11], [8, 10], [10, 11]] 8 false = [[2], [10], [1, 6], [6, 11]] := rfl
  have hn0_8 : isNormCNF [[2], [10], [1, 6], [6, 11]] = true := rfl
  have hr1_8 : restrictCNF [[1, 2], [1, 6], [2, 8], [6, 11], [8, 10], [10, 11]] 8 true = [[1, 2], [1, 6], [6, 11], [10, 11]] := rfl
  have hn1_8 : isNormCNF [[1, 2], [1, 6], [6, 11], [10, 11]] = true := rfl
  have hr0_10 : restrictCNF [[1, 2], [1, 6], [2, 8], [6, 11], [8, 10], [10, 11]] 10 false = [[8], [11], [1, 2], [1, 6]] := rfl
  have hn0_10 : isNormCNF [[8], [11], [1, 2], [1, 6]] = true := rfl
  have hr1_10 : restrictCNF [[1, 2], [1, 6], [2, 8], [6, 11], [8, 10], [10, 11]] 10 true = [[1, 2], [1, 6], [2, 8], [6, 11]] := rfl
  have hn1_10 : isNormCNF [[1, 2], [1, 6], [2, 8], [6, 11]] = true := rfl
  have hr0_11 : restrictCNF [[1, 2], [1, 6], [2, 8], [6, 11], [8, 10], [10, 11]] 11 false = [[6], [10], [1, 2], [2, 8]] := rfl
  have hn0_11 : isNormCNF [[6], [10], [1, 2], [2, 8]] = true := rfl
  have hr1_11 : restrictCNF [[1, 2], [1, 6], [2, 8], [6, 11], [8, 10], [10, 11]] 11 true = [[1, 2], [1, 6], [2, 8], [8, 10]] := rfl
  have hn1_11 : isNormCNF [[1, 2], [1, 6], [2, 8], [8, 10]] = true := rfl
  cnf_first_gate (vs := [1, 2, 6, 8, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_2 hr0_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_135 rfl (le_of_ble rfl) s_COVER_Q3_19_136) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_137) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_136) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_136)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_135 rfl (le_of_ble rfl) s_COVER_Q3_19_136) (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_138) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_136) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_136)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_135 rfl (le_of_ble rfl) s_COVER_Q3_19_136) (fg_km2_d2 hn hn0_1 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_139) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_136) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_136)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_135 rfl (le_of_ble rfl) s_COVER_Q3_19_136) (fg_km2_d2 hn hn0_1 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_140) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_136) (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_136)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_135 rfl (le_of_ble rfl) s_COVER_Q3_19_136) (fg_km2_d2 hn hn0_1 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_141) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_136) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_136)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_143 rfl (le_of_ble rfl) s_COVER_Q3_19_137) (fg_km2_d2 hn hn0_2 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_138) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_137) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_137)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_143 rfl (le_of_ble rfl) s_COVER_Q3_19_137) (fg_km2_d2 hn hn0_2 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_139) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_137) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_137)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_2 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_143 rfl (le_of_ble rfl) s_COVER_Q3_19_137) (fg_km2_d2 hn hn0_2 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_140) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_137) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_137)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_2 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_143 rfl (le_of_ble rfl) s_COVER_Q3_19_137) (fg_km2_d2 hn hn0_2 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_141) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_137) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_137)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_146 rfl (le_of_ble rfl) s_COVER_Q3_19_138) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_139) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_138) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_138)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_146 rfl (le_of_ble rfl) s_COVER_Q3_19_138) (fg_km2_d2 hn hn0_6 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_140) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_138) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_138)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_146 rfl (le_of_ble rfl) s_COVER_Q3_19_138) (fg_km2_d2 hn hn0_6 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_141) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_138) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_138)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_149 rfl (le_of_ble rfl) s_COVER_Q3_19_139) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_140) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_139) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_139)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_149 rfl (le_of_ble rfl) s_COVER_Q3_19_139) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_141) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_139) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_139)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_152 rfl (le_of_ble rfl) s_COVER_Q3_19_140) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_141) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_140) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_140)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_COVER_Q3_19_154 : FcLB (evalCNF [[1, 2], [1, 6], [8, 10], [10, 11], [2, 8, 9], [6, 9, 11]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_153

theorem s_COVER_Q3_19_155 : FcLB (evalCNF [[1, 2], [1, 6], [8, 10], [2, 8, 9], [6, 9, 11], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_154

theorem s_COVER_Q3_19_156 : FcLB (evalCNF [[8, 10], [9, 11], [10, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_157 : FcLB (evalCNF [[2], [8, 10], [9, 11], [10, 11]]) 5 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_156

theorem s_COVER_Q3_19_158 : FcLB (evalCNF [[8, 10], [9, 11], [10, 11], [2, 8, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_159 : FcLB (evalCNF [[1, 2], [8, 10], [9, 11], [10, 11], [2, 8, 9]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_157 s_COVER_Q3_19_158

theorem s_COVER_Q3_19_160 : FcLB (evalCNF [[8, 10], [9, 11], [2, 8, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_161 : FcLB (evalCNF [[1, 2], [9, 11], [2, 8, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_162 : FcLB (evalCNF [[9]]) 0 :=
  cnf_triv [[9]]

theorem s_COVER_Q3_19_163 : FcLB (evalCNF [[9, 11]]) 1 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_162

theorem s_COVER_Q3_19_164 : FcLB (evalCNF [[8], [9, 11]]) 2 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_163

theorem s_COVER_Q3_19_165 : FcLB (evalCNF [[8, 10], [9, 11]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_164

theorem s_COVER_Q3_19_166 : FcLB (evalCNF [[2], [8, 10], [9, 11]]) 4 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_165

theorem s_COVER_Q3_19_167 : FcLB (evalCNF [[1], [9, 11]]) 2 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_163

theorem s_COVER_Q3_19_168 : FcLB (evalCNF [[1, 2], [9, 11]]) 3 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_167

theorem s_COVER_Q3_19_169 : FcLB (evalCNF [[8], [1, 2], [9, 11]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_168

theorem s_COVER_Q3_19_170 : FcLB (evalCNF [[2], [8], [9, 11]]) 3 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_164

theorem s_COVER_Q3_19_171 : FcLB (evalCNF [[1, 2], [8, 10], [9, 11], [2, 8, 9]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 10) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_19_160 s_COVER_Q3_19_161 s_COVER_Q3_19_166 s_COVER_Q3_19_169 s_COVER_Q3_19_170

theorem s_COVER_Q3_19_172 : FcLB (evalCNF [[1, 2], [8, 10], [9, 11], [2, 8, 9], [7, 10, 11]]) 9 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_159 s_COVER_Q3_19_171

theorem s_COVER_Q3_19_173 : FcLB (evalCNF [[1, 2], [8, 10], [2, 8, 9], [6, 9, 11], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_172

theorem s_COVER_Q3_19_174 : FcLB (evalCNF [[1, 2], [8, 10], [1, 5, 6], [2, 8, 9], [6, 9, 11], [7, 10, 11]]) 12 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_155 s_COVER_Q3_19_173

theorem s_COVER_Q3_19_175 : FcLB (evalCNF [[1, 2], [1, 5, 6], [2, 8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 13 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_174

theorem s_COVER_Q3_19_176 : FcLB (evalCNF [[3], [1, 2], [8, 10], [1, 5, 6], [2, 8, 9], [6, 9, 11], [7, 10, 11]]) 13 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_174

theorem s_COVER_Q3_19_177 : FcLB (evalCNF [[1, 2], [1, 5, 6], [2, 8, 9], [3, 5, 7], [6, 9, 11], [7, 10, 11]]) 13 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_131

theorem s_COVER_Q3_19_178 : FcLB (evalCNF [[1], [3, 4], [3, 7], [8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_67

theorem s_COVER_Q3_19_179 : FcLB (evalCNF [[3, 4], [3, 7], [4, 10], [7, 10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_180 : FcLB (evalCNF [[3, 4], [3, 7], [7, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_181 : FcLB (evalCNF [[3, 4], [3, 7], [7, 10, 11]]) 5 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_180

theorem s_COVER_Q3_19_182 : FcLB (evalCNF [[3, 4], [3, 7], [4, 8, 10], [7, 10, 11]]) 7 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_179 s_COVER_Q3_19_181

theorem s_COVER_Q3_19_183 : FcLB (evalCNF [[6], [3, 4], [3, 7], [4, 8, 10], [7, 10, 11]]) 8 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_182

theorem s_COVER_Q3_19_184 : FcLB (evalCNF [[3, 4], [3, 7], [6, 11], [4, 8, 10], [7, 10, 11]]) 8 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_182

theorem s_COVER_Q3_19_185 : FcLB (evalCNF [[1, 6], [3, 4], [3, 7], [6, 11], [4, 8, 10], [7, 10, 11]]) 10 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_183 s_COVER_Q3_19_184

theorem s_COVER_Q3_19_186 : FcLB (evalCNF [[1, 6], [3, 4], [3, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_185

theorem s_COVER_Q3_19_187 : FcLB (evalCNF [[3, 4], [3, 7], [2, 8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_67

theorem s_COVER_Q3_19_188 : FcLB (evalCNF [[1, 2], [1, 6], [2, 8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_155

theorem s_COVER_Q3_19_189 : FcLB (evalCNF [[8, 9], [8, 10], [9, 11], [7, 10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_190 : FcLB (evalCNF [[7, 10], [8, 9], [8, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_191 : FcLB (evalCNF [[8, 9], [8, 10], [7, 10, 11]]) 5 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_190

theorem s_COVER_Q3_19_192 : FcLB (evalCNF [[8, 9], [8, 10], [6, 9, 11], [7, 10, 11]]) 7 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_189 s_COVER_Q3_19_191

theorem s_COVER_Q3_19_193 : FcLB (evalCNF [[8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 8 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_192

theorem s_COVER_Q3_19_194 : FcLB (evalCNF [[2, 8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_193

theorem s_COVER_Q3_19_195 : FcLB (evalCNF [[2], [6], [3, 4], [3, 7], [4, 8, 10], [7, 10, 11]]) 9 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_183

theorem s_COVER_Q3_19_196 : FcLB (evalCNF [[3], [1, 2], [1, 6], [8, 10], [2, 8, 9], [6, 9, 11], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_155

theorem s_COVER_Q3_19_197 : FcLB (evalCNF [[1, 2], [1, 6], [2, 9], [6, 9, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_198 : FcLB (evalCNF [[1, 2], [1, 6], [6, 9]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_199 : FcLB (evalCNF [[1, 2], [1, 6], [6, 9, 11]]) 5 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_198

theorem s_COVER_Q3_19_200 : FcLB (evalCNF [[1, 2], [1, 6], [2, 8, 9], [6, 9, 11]]) 7 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_197 s_COVER_Q3_19_199

theorem s_COVER_Q3_19_201 : FcLB (evalCNF [[7], [1, 2], [1, 6], [2, 8, 9], [6, 9, 11]]) 8 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_200

theorem s_COVER_Q3_19_202 : FcLB (evalCNF [[1, 2], [1, 6], [7, 11], [2, 8, 9], [6, 9, 11]]) 8 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_200

theorem s_COVER_Q3_19_203 : FcLB (evalCNF [[1, 2], [1, 6], [3, 7], [7, 11], [2, 8, 9], [6, 9, 11]]) 10 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_201 s_COVER_Q3_19_202

theorem s_COVER_Q3_19_204 : FcLB (evalCNF [[1, 2], [1, 6], [3, 7], [2, 8, 9], [6, 9, 11], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_203

theorem s_COVER_Q3_19_205 : FcLB (evalCNF [[3, 4], [3, 7], [9, 11], [2, 8, 9], [4, 8, 10], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_66

theorem s_COVER_Q3_19_206 : FcLB (evalCNF [[1], [3, 4], [3, 7], [9, 11], [2, 8, 9], [4, 8, 10], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_205

theorem s_COVER_Q3_19_207 : FcLB (evalCNF [[2], [3, 4], [3, 7], [4, 8, 10], [7, 10, 11]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_182

theorem s_COVER_Q3_19_208 : FcLB (evalCNF [[2, 8], [3, 4], [3, 7], [4, 8, 10], [7, 10, 11]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_182

theorem s_COVER_Q3_19_209 : FcLB (evalCNF [[1, 2], [2, 8], [3, 4], [3, 7], [4, 8, 10], [7, 10, 11]]) 10 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_207 s_COVER_Q3_19_208

theorem s_COVER_Q3_19_210 : FcLB (evalCNF [[1, 2], [3, 4], [3, 7], [2, 8, 9], [4, 8, 10], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_209

theorem s_COVER_Q3_19_211 : FcLB (evalCNF [[1, 2], [1, 6], [10, 11], [2, 8, 9], [4, 8, 10], [6, 9, 11]]) 10 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_154

theorem s_COVER_Q3_19_212 : FcLB (evalCNF [[3], [1, 2], [1, 6], [10, 11], [2, 8, 9], [4, 8, 10], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_211

theorem s_COVER_Q3_19_213 : FcLB (evalCNF [[4], [1, 2], [1, 6], [2, 8, 9], [6, 9, 11]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_200

theorem s_COVER_Q3_19_214 : FcLB (evalCNF [[1, 2], [1, 6], [4, 8], [2, 8, 9], [6, 9, 11]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_200

theorem s_COVER_Q3_19_215 : FcLB (evalCNF [[1, 2], [1, 6], [3, 4], [4, 8], [2, 8, 9], [6, 9, 11]]) 10 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_213 s_COVER_Q3_19_214

theorem s_COVER_Q3_19_216 : FcLB (evalCNF [[1, 2], [1, 6], [3, 4], [2, 8, 9], [4, 8, 10], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_215

theorem s_COVER_Q3_19_217 : FcLB (evalCNF [[3, 4], [3, 7], [4, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_218 : FcLB (evalCNF [[11], [3, 4], [3, 7], [4, 10]]) 5 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_217

theorem s_COVER_Q3_19_219 : FcLB (evalCNF [[3, 4], [3, 7], [4, 10], [9, 11], [7, 10, 11]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_218 s_COVER_Q3_19_179

theorem s_COVER_Q3_19_220 : FcLB (evalCNF [[2, 9], [3, 4], [3, 7], [4, 10], [9, 11], [7, 10, 11]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_219

theorem s_COVER_Q3_19_221 : FcLB (evalCNF [[1], [2, 9], [3, 4], [3, 7], [4, 10], [9, 11], [7, 10, 11]]) 9 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_220

theorem s_COVER_Q3_19_222 : FcLB (evalCNF [[3, 4], [3, 7], [4, 10], [6, 11], [7, 10, 11]]) 7 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_218 s_COVER_Q3_19_179

theorem s_COVER_Q3_19_223 : FcLB (evalCNF [[1, 6], [3, 4], [3, 7], [4, 10], [6, 11], [7, 10, 11]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_222

theorem s_COVER_Q3_19_224 : FcLB (evalCNF [[2], [1, 6], [3, 4], [3, 7], [4, 10], [6, 11], [7, 10, 11]]) 9 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_223

theorem s_COVER_Q3_19_225 : FcLB (evalCNF [[1, 2], [2, 9], [3, 4], [3, 7], [4, 10], [7, 10, 11]]) 8 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_226 : FcLB (evalCNF [[1, 2], [1, 6], [3, 4], [3, 7], [4, 10], [7, 10, 11]]) 8 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_227 : FcLB (evalCNF [[1], [3, 4], [3, 7], [4, 10], [7, 10, 11]]) 6 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_179

theorem s_COVER_Q3_19_228 : FcLB (evalCNF [[1, 2], [3, 4], [3, 7], [4, 10], [7, 10, 11]]) 7 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_227

theorem s_COVER_Q3_19_229 : FcLB (evalCNF [[1, 2], [1, 6], [2, 9], [3, 4], [3, 7], [4, 10], [6, 9, 11], [7, 10, 11]]) 11 :=
  cnf_f1_pair_cc (v1 := 6) (v2 := 9) (a1 := true) (a2 := true)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_19_221 s_COVER_Q3_19_224 s_COVER_Q3_19_225 s_COVER_Q3_19_226 s_COVER_Q3_19_228

theorem s_COVER_Q3_19_230 : FcLB (evalCNF [[3, 4], [3, 7], [7, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_231 : FcLB (evalCNF [[6], [3, 4], [3, 7], [7, 11]]) 5 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_230

theorem s_COVER_Q3_19_232 : FcLB (evalCNF [[3, 4], [3, 7], [6, 11], [7, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_233 : FcLB (evalCNF [[1, 6], [3, 4], [3, 7], [6, 11], [7, 11]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_231 s_COVER_Q3_19_232

theorem s_COVER_Q3_19_234 : FcLB (evalCNF [[1, 6], [3, 4], [3, 7], [6, 11], [7, 10, 11]]) 8 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_233

theorem s_COVER_Q3_19_235 : FcLB (evalCNF [[1, 6], [3, 4], [3, 7], [6, 9, 11], [7, 10, 11]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_234

theorem s_COVER_Q3_19_236 : FcLB (evalCNF [[1, 2], [1, 6], [3, 4], [3, 7], [6, 9, 11], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_235

theorem s_COVER_Q3_19_237 : FcLB (evalCNF [[6], [3, 4], [3, 7], [4, 8], [7, 11]]) 6 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_51

theorem s_COVER_Q3_19_238 : FcLB (evalCNF [[2], [6], [3, 4], [3, 7], [4, 8], [7, 11]]) 7 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_237

theorem s_COVER_Q3_19_239 : FcLB (evalCNF [[3, 4], [3, 7], [4, 8]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_240 : FcLB (evalCNF [[11], [3, 4], [3, 7], [4, 8]]) 5 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_239

theorem s_COVER_Q3_19_241 : FcLB (evalCNF [[3, 4], [3, 7], [4, 8], [6, 11], [7, 11]]) 7 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_240 s_COVER_Q3_19_51

theorem s_COVER_Q3_19_242 : FcLB (evalCNF [[2, 8], [3, 4], [3, 7], [4, 8], [6, 11], [7, 11]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_241

theorem s_COVER_Q3_19_243 : FcLB (evalCNF [[1, 6], [3, 4], [3, 7], [4, 8], [6, 11], [7, 11]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_241

theorem s_COVER_Q3_19_244 : FcLB (evalCNF [[1, 2], [1, 6], [2, 8]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_245 : FcLB (evalCNF [[11], [1, 2], [1, 6], [2, 8]]) 5 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_244

theorem s_COVER_Q3_19_246 : FcLB (evalCNF [[1, 2], [1, 6], [2, 8], [6, 11], [7, 11]]) 7 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_245 s_COVER_Q3_19_140

theorem s_COVER_Q3_19_247 : FcLB (evalCNF [[1, 2], [1, 6], [2, 8], [4, 8], [6, 11], [7, 11]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_246

theorem s_COVER_Q3_19_248 : FcLB (evalCNF [[1, 2], [1, 6], [2, 8], [3, 7], [6, 11], [7, 11]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_246

theorem s_COVER_Q3_19_249 : FcLB (evalCNF [[8], [3, 4], [3, 7], [7, 11]]) 5 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_230

end FcKernel.Certs
