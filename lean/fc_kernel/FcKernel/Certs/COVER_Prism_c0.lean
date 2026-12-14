import FcKernel.CertHelpers

namespace FcKernel.Certs

theorem s_COVER_Prism_0 : FcLB (evalCNF [[2, 6], [2, 8], [5, 6], [4, 5, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Prism_1 : FcLB (evalCNF [[2, 6], [2, 8], [4, 8]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Prism_2 : FcLB (evalCNF [[2, 6], [2, 8], [4, 5, 8]]) 5 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_1

theorem s_COVER_Prism_3 : FcLB (evalCNF [[2, 6], [2, 8], [3, 5, 6], [4, 5, 8]]) 7 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Prism_0 s_COVER_Prism_2

theorem s_COVER_Prism_4 : FcLB (evalCNF [[7], [2, 6], [2, 8], [3, 5, 6], [4, 5, 8]]) 8 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_3

theorem s_COVER_Prism_5 : FcLB (evalCNF [[5]]) 0 :=
  cnf_triv [[5]]

theorem s_COVER_Prism_6 : FcLB (evalCNF [[4], [5]]) 1 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_5

theorem s_COVER_Prism_7 : FcLB (evalCNF [[4]]) 0 :=
  cnf_triv [[4]]

theorem s_COVER_Prism_8 : FcLB (evalCNF [[4, 5]]) 1 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_7

theorem s_COVER_Prism_9 : FcLB (evalCNF [[5]]) 0 :=
  cnf_triv [[5]]

theorem s_COVER_Prism_10 : FcLB (evalCNF [[3], [5]]) 1 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_9

theorem s_COVER_Prism_11 : FcLB (evalCNF [[3]]) 0 :=
  cnf_triv [[3]]

theorem s_COVER_Prism_12 : FcLB (evalCNF [[3, 5]]) 1 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_11

theorem s_COVER_Prism_13 : FcLB (evalCNF [[3, 4], [3, 5], [4, 5]]) 4 :=
  have hn : isNormCNF [[3, 4], [3, 5], [4, 5]] = true := rfl
  have hr0_3 : restrictCNF [[3, 4], [3, 5], [4, 5]] 3 false = [[4], [5]] := rfl
  have hr1_3 : restrictCNF [[3, 4], [3, 5], [4, 5]] 3 true = [[4, 5]] := rfl
  have hr0_4 : restrictCNF [[3, 4], [3, 5], [4, 5]] 4 false = [[3], [5]] := rfl
  have hn0_4 : isNormCNF [[3], [5]] = true := rfl
  have hr1_4 : restrictCNF [[3, 4], [3, 5], [4, 5]] 4 true = [[3, 5]] := rfl
  have hn1_4 : isNormCNF [[3, 5]] = true := rfl
  have hr0_5 : restrictCNF [[3, 4], [3, 5], [4, 5]] 5 false = [[3], [4]] := rfl
  have hn0_5 : isNormCNF [[3], [4]] = true := rfl
  have hr1_5 : restrictCNF [[3, 4], [3, 5], [4, 5]] 5 true = [[3, 4]] := rfl
  have hn1_5 : isNormCNF [[3, 4]] = true := rfl
  cnf_first_gate (vs := [3, 4, 5]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_6) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_6) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_8) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_8)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_6) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_6) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_8) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_8)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_10) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_10) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_12) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_12)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩

theorem s_COVER_Prism_14 : FcLB (evalCNF [[3, 4], [3, 5], [4, 5, 8]]) 5 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_13

theorem s_COVER_Prism_15 : FcLB (evalCNF [[3, 5], [3, 4, 7], [4, 5, 8]]) 6 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_14

theorem s_COVER_Prism_16 : FcLB (evalCNF [[3, 4, 7], [3, 5, 6], [4, 5, 8]]) 7 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_15

theorem s_COVER_Prism_17 : FcLB (evalCNF [[2, 6], [3, 4, 7], [3, 5, 6], [4, 5, 8]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_16

theorem s_COVER_Prism_18 : FcLB (evalCNF [[1, 7], [1, 8], [4, 7], [4, 5, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Prism_19 : FcLB (evalCNF [[1, 7], [1, 8], [4, 8]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Prism_20 : FcLB (evalCNF [[1, 7], [1, 8], [4, 5, 8]]) 5 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_19

theorem s_COVER_Prism_21 : FcLB (evalCNF [[1, 7], [1, 8], [3, 4, 7], [4, 5, 8]]) 7 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Prism_18 s_COVER_Prism_20

theorem s_COVER_Prism_22 : FcLB (evalCNF [[6], [1, 7], [1, 8], [3, 4, 7], [4, 5, 8]]) 8 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_21

theorem s_COVER_Prism_23 : FcLB (evalCNF [[1, 7], [3, 4, 7], [3, 5, 6], [4, 5, 8]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_16

theorem s_COVER_Prism_24 : FcLB (evalCNF [[4, 5], [5, 6]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Prism_25 : FcLB (evalCNF [[7], [4, 5], [5, 6]]) 3 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_24

theorem s_COVER_Prism_26 : FcLB (evalCNF [[2], [7], [4, 5], [5, 6]]) 4 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_25

theorem s_COVER_Prism_27 : FcLB (evalCNF [[2, 6], [4, 5], [4, 7], [5, 6]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Prism_28 : FcLB (evalCNF [[1, 7], [4, 5], [4, 7], [5, 6]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Prism_29 : FcLB (evalCNF [[1, 2], [1, 7], [2, 6], [5, 6]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Prism_30 : FcLB (evalCNF [[1, 2], [1, 7], [2, 6], [4, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Prism_31 : FcLB (evalCNF [[1, 2], [1, 7], [4, 5], [4, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Prism_32 : FcLB (evalCNF [[1, 2], [2, 6], [4, 5], [5, 6]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Prism_33 : FcLB (evalCNF [[4, 5], [4, 7]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Prism_34 : FcLB (evalCNF [[6], [4, 5], [4, 7]]) 3 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_33

theorem s_COVER_Prism_35 : FcLB (evalCNF [[1], [6], [4, 5], [4, 7]]) 4 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_34

theorem s_COVER_Prism_36 : FcLB (evalCNF [[1, 2], [2, 6]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Prism_37 : FcLB (evalCNF [[7], [1, 2], [2, 6]]) 3 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_36

theorem s_COVER_Prism_38 : FcLB (evalCNF [[5], [7], [1, 2], [2, 6]]) 4 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_37

theorem s_COVER_Prism_39 : FcLB (evalCNF [[1, 2], [1, 7]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Prism_40 : FcLB (evalCNF [[6], [1, 2], [1, 7]]) 3 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_39

theorem s_COVER_Prism_41 : FcLB (evalCNF [[4], [6], [1, 2], [1, 7]]) 4 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_40

theorem s_COVER_Prism_42 : FcLB (evalCNF [[1, 7], [4, 7]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Prism_43 : FcLB (evalCNF [[5], [1, 7], [4, 7]]) 3 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_42

theorem s_COVER_Prism_44 : FcLB (evalCNF [[2], [5], [1, 7], [4, 7]]) 4 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_43

theorem s_COVER_Prism_45 : FcLB (evalCNF [[1, 2], [1, 7], [2, 6], [4, 5], [4, 7], [5, 6]]) 8 :=
  have hn : isNormCNF [[1, 2], [1, 7], [2, 6], [4, 5], [4, 7], [5, 6]] = true := rfl
  have hr0_1 : restrictCNF [[1, 2], [1, 7], [2, 6], [4, 5], [4, 7], [5, 6]] 1 false = [[2], [7], [4, 5], [5, 6]] := rfl
  have hn0_1 : isNormCNF [[2], [7], [4, 5], [5, 6]] = true := rfl
  have hr1_1 : restrictCNF [[1, 2], [1, 7], [2, 6], [4, 5], [4, 7], [5, 6]] 1 true = [[2, 6], [4, 5], [4, 7], [5, 6]] := rfl
  have hr0_2 : restrictCNF [[1, 2], [1, 7], [2, 6], [4, 5], [4, 7], [5, 6]] 2 false = [[1], [6], [4, 5], [4, 7]] := rfl
  have hn0_2 : isNormCNF [[1], [6], [4, 5], [4, 7]] = true := rfl
  have hr1_2 : restrictCNF [[1, 2], [1, 7], [2, 6], [4, 5], [4, 7], [5, 6]] 2 true = [[1, 7], [4, 5], [4, 7], [5, 6]] := rfl
  have hn1_2 : isNormCNF [[1, 7], [4, 5], [4, 7], [5, 6]] = true := rfl
  have hr0_4 : restrictCNF [[1, 2], [1, 7], [2, 6], [4, 5], [4, 7], [5, 6]] 4 false = [[5], [7], [1, 2], [2, 6]] := rfl
  have hn0_4 : isNormCNF [[5], [7], [1, 2], [2, 6]] = true := rfl
  have hr1_4 : restrictCNF [[1, 2], [1, 7], [2, 6], [4, 5], [4, 7], [5, 6]] 4 true = [[1, 2], [1, 7], [2, 6], [5, 6]] := rfl
  have hn1_4 : isNormCNF [[1, 2], [1, 7], [2, 6], [5, 6]] = true := rfl
  have hr0_5 : restrictCNF [[1, 2], [1, 7], [2, 6], [4, 5], [4, 7], [5, 6]] 5 false = [[4], [6], [1, 2], [1, 7]] := rfl
  have hn0_5 : isNormCNF [[4], [6], [1, 2], [1, 7]] = true := rfl
  have hr1_5 : restrictCNF [[1, 2], [1, 7], [2, 6], [4, 5], [4, 7], [5, 6]] 5 true = [[1, 2], [1, 7], [2, 6], [4, 7]] := rfl
  have hn1_5 : isNormCNF [[1, 2], [1, 7], [2, 6], [4, 7]] = true := rfl
  have hr0_6 : restrictCNF [[1, 2], [1, 7], [2, 6], [4, 5], [4, 7], [5, 6]] 6 false = [[2], [5], [1, 7], [4, 7]] := rfl
  have hn0_6 : isNormCNF [[2], [5], [1, 7], [4, 7]] = true := rfl
  have hr1_6 : restrictCNF [[1, 2], [1, 7], [2, 6], [4, 5], [4, 7], [5, 6]] 6 true = [[1, 2], [1, 7], [4, 5], [4, 7]] := rfl
  have hn1_6 : isNormCNF [[1, 2], [1, 7], [4, 5], [4, 7]] = true := rfl
  have hr0_7 : restrictCNF [[1, 2], [1, 7], [2, 6], [4, 5], [4, 7], [5, 6]] 7 false = [[1], [4], [2, 6], [5, 6]] := rfl
  have hn0_7 : isNormCNF [[1], [4], [2, 6], [5, 6]] = true := rfl
  have hr1_7 : restrictCNF [[1, 2], [1, 7], [2, 6], [4, 5], [4, 7], [5, 6]] 7 true = [[1, 2], [2, 6], [4, 5], [5, 6]] := rfl
  have hn1_7 : isNormCNF [[1, 2], [2, 6], [4, 5], [5, 6]] = true := rfl
  cnf_first_gate (vs := [1, 2, 4, 5, 6, 7]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_2 hr0_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Prism_26 rfl (le_of_ble rfl) s_COVER_Prism_27) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Prism_28) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Prism_27) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Prism_27)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_26 rfl (le_of_ble rfl) s_COVER_Prism_27) (fg_km2_d2 hn hn0_1 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_29) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_27) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_27)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_26 rfl (le_of_ble rfl) s_COVER_Prism_27) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_30) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_27) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_27)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_26 rfl (le_of_ble rfl) s_COVER_Prism_27) (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_31) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_27) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_27)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_26 rfl (le_of_ble rfl) s_COVER_Prism_27) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_32) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_27) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_27)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_35 rfl (le_of_ble rfl) s_COVER_Prism_28) (fg_km2_d2 hn hn0_2 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_29) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_28) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_28)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_35 rfl (le_of_ble rfl) s_COVER_Prism_28) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_30) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_28) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_28)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_35 rfl (le_of_ble rfl) s_COVER_Prism_28) (fg_km2_d2 hn hn0_2 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_31) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_28) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_28)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_35 rfl (le_of_ble rfl) s_COVER_Prism_28) (fg_km2_d2 hn hn0_2 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_32) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_28) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_28)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_38 rfl (le_of_ble rfl) s_COVER_Prism_29) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_30) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_29) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_29)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_38 rfl (le_of_ble rfl) s_COVER_Prism_29) (fg_km2_d2 hn hn0_4 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_31) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_29) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_29)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_38 rfl (le_of_ble rfl) s_COVER_Prism_29) (fg_km2_d2 hn hn0_4 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_32) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_29) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_29)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_41 rfl (le_of_ble rfl) s_COVER_Prism_30) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_31) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_30) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_30)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_41 rfl (le_of_ble rfl) s_COVER_Prism_30) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_32) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_30) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_30)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_44 rfl (le_of_ble rfl) s_COVER_Prism_31) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_32) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_31) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_31)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_COVER_Prism_46 : FcLB (evalCNF [[1, 7], [2, 6], [4, 7], [5, 6], [1, 2, 8], [4, 5, 8]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_45

theorem s_COVER_Prism_47 : FcLB (evalCNF [[1, 7], [2, 6], [1, 2, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Prism_48 : FcLB (evalCNF [[1, 7], [4, 8], [1, 2, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Prism_49 : FcLB (evalCNF [[1]]) 0 :=
  cnf_triv [[1]]

theorem s_COVER_Prism_50 : FcLB (evalCNF [[1, 7]]) 1 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_49

theorem s_COVER_Prism_51 : FcLB (evalCNF [[2], [1, 7]]) 2 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_50

theorem s_COVER_Prism_52 : FcLB (evalCNF [[1, 7], [2, 6]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_51

theorem s_COVER_Prism_53 : FcLB (evalCNF [[8], [1, 7], [2, 6]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_52

theorem s_COVER_Prism_54 : FcLB (evalCNF [[4]]) 0 :=
  cnf_triv [[4]]

theorem s_COVER_Prism_55 : FcLB (evalCNF [[4, 8]]) 1 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_54

theorem s_COVER_Prism_56 : FcLB (evalCNF [[1], [4, 8]]) 2 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_55

theorem s_COVER_Prism_57 : FcLB (evalCNF [[1, 7], [4, 8]]) 3 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_56

theorem s_COVER_Prism_58 : FcLB (evalCNF [[2], [1, 7], [4, 8]]) 4 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_57

theorem s_COVER_Prism_59 : FcLB (evalCNF [[8], [1, 7]]) 2 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_50

theorem s_COVER_Prism_60 : FcLB (evalCNF [[2], [8], [1, 7]]) 3 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_59

theorem s_COVER_Prism_61 : FcLB (evalCNF [[1, 7], [2, 6], [4, 8], [1, 2, 8]]) 7 :=
  cnf_f1_pair_cc (v1 := 4) (v2 := 6) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Prism_47 s_COVER_Prism_48 s_COVER_Prism_53 s_COVER_Prism_58 s_COVER_Prism_60

theorem s_COVER_Prism_62 : FcLB (evalCNF [[1, 7], [2, 6], [1, 2, 8], [4, 5, 8]]) 8 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_61

theorem s_COVER_Prism_63 : FcLB (evalCNF [[2, 6], [2, 8], [5, 8], [3, 5, 6]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Prism_64 : FcLB (evalCNF [[7], [2, 6], [2, 8], [5, 8], [3, 5, 6]]) 6 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_63

theorem s_COVER_Prism_65 : FcLB (evalCNF [[3, 7], [5, 8], [3, 5, 6]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Prism_66 : FcLB (evalCNF [[2, 6], [5, 8], [3, 5, 6]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Prism_67 : FcLB (evalCNF [[5]]) 0 :=
  cnf_triv [[5]]

theorem s_COVER_Prism_68 : FcLB (evalCNF [[5, 8]]) 1 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_67

theorem s_COVER_Prism_69 : FcLB (evalCNF [[3], [5, 8]]) 2 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_68

theorem s_COVER_Prism_70 : FcLB (evalCNF [[3, 7], [5, 8]]) 3 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_69

theorem s_COVER_Prism_71 : FcLB (evalCNF [[6], [3, 7], [5, 8]]) 4 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_70

theorem s_COVER_Prism_72 : FcLB (evalCNF [[2], [5, 8]]) 2 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_68

theorem s_COVER_Prism_73 : FcLB (evalCNF [[2, 6], [5, 8]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_72

theorem s_COVER_Prism_74 : FcLB (evalCNF [[3], [2, 6], [5, 8]]) 4 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_73

theorem s_COVER_Prism_75 : FcLB (evalCNF [[6], [5, 8]]) 2 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_68

theorem s_COVER_Prism_76 : FcLB (evalCNF [[3], [6], [5, 8]]) 3 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_75

theorem s_COVER_Prism_77 : FcLB (evalCNF [[2, 6], [3, 7], [5, 8], [3, 5, 6]]) 7 :=
  cnf_f1_pair_cc (v1 := 2) (v2 := 7) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Prism_65 s_COVER_Prism_66 s_COVER_Prism_71 s_COVER_Prism_74 s_COVER_Prism_76

theorem s_COVER_Prism_78 : FcLB (evalCNF [[1, 7], [1, 8], [3, 7], [5, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Prism_79 : FcLB (evalCNF [[6], [1, 7], [1, 8], [3, 7], [5, 8]]) 6 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_78

theorem s_COVER_Prism_80 : FcLB (evalCNF [[1, 7], [3, 7], [5, 8], [3, 5, 6]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Prism_81 : FcLB (evalCNF [[2, 6], [5, 6], [5, 8], [1, 2, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Prism_82 : FcLB (evalCNF [[7], [2, 6], [5, 6], [5, 8], [1, 2, 8]]) 6 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_81

theorem s_COVER_Prism_83 : FcLB (evalCNF [[1, 7], [5, 8], [1, 2, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Prism_84 : FcLB (evalCNF [[1], [5, 8]]) 2 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_68

theorem s_COVER_Prism_85 : FcLB (evalCNF [[1, 7], [5, 8]]) 3 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_84

theorem s_COVER_Prism_86 : FcLB (evalCNF [[2], [1, 7], [5, 8]]) 4 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_85

theorem s_COVER_Prism_87 : FcLB (evalCNF [[1, 7], [2, 6], [5, 8], [1, 2, 8]]) 7 :=
  cnf_f1_pair_cc (v1 := 5) (v2 := 6) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Prism_47 s_COVER_Prism_83 s_COVER_Prism_53 s_COVER_Prism_86 s_COVER_Prism_60

theorem s_COVER_Prism_88 : FcLB (evalCNF [[1, 7], [2, 6], [3, 6], [3, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Prism_89 : FcLB (evalCNF [[8], [1, 7], [2, 6], [3, 6], [3, 7]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_88

theorem s_COVER_Prism_90 : FcLB (evalCNF [[1, 7], [2, 6], [3, 7], [1, 2, 8]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Prism_91 : FcLB (evalCNF [[1, 7], [3, 5], [3, 7], [5, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Prism_92 : FcLB (evalCNF [[2], [1, 7], [3, 5], [3, 7], [5, 8]]) 6 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_91

theorem s_COVER_Prism_93 : FcLB (evalCNF [[1, 7], [3, 7], [5, 8], [1, 2, 8]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Prism_94 : FcLB (evalCNF [[1, 2], [1, 7], [2, 6], [3, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Prism_95 : FcLB (evalCNF [[5], [1, 2], [1, 7], [2, 6], [3, 7]]) 6 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_94

theorem s_COVER_Prism_96 : FcLB (evalCNF [[1, 7], [2, 6], [3, 7], [3, 5, 6]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Prism_97 : FcLB (evalCNF [[2, 6], [5, 8], [1, 2, 8], [3, 5, 6]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Prism_63 s_COVER_Prism_66

theorem s_COVER_Prism_98 : FcLB (evalCNF [[1, 7], [2, 6], [3, 7], [5, 8], [1, 2, 8], [3, 5, 6]]) 9 :=
  have hn : isNormCNF [[1, 7], [2, 6], [3, 7], [5, 8], [1, 2, 8], [3, 5, 6]] = true := rfl
  have hr0_1 : restrictCNF [[1, 7], [2, 6], [3, 7], [5, 8], [1, 2, 8], [3, 5, 6]] 1 false = [[7], [2, 6], [2, 8], [5, 8], [3, 5, 6]] := rfl
  have hr1_1 : restrictCNF [[1, 7], [2, 6], [3, 7], [5, 8], [1, 2, 8], [3, 5, 6]] 1 true = [[2, 6], [3, 7], [5, 8], [3, 5, 6]] := rfl
  have hr0_2 : restrictCNF [[1, 7], [2, 6], [3, 7], [5, 8], [1, 2, 8], [3, 5, 6]] 2 false = [[6], [1, 7], [1, 8], [3, 7], [5, 8]] := rfl
  have hn0_2 : isNormCNF [[6], [1, 7], [1, 8], [3, 7], [5, 8]] = true := rfl
  have hr1_2 : restrictCNF [[1, 7], [2, 6], [3, 7], [5, 8], [1, 2, 8], [3, 5, 6]] 2 true = [[1, 7], [3, 7], [5, 8], [3, 5, 6]] := rfl
  have hn1_2 : isNormCNF [[1, 7], [3, 7], [5, 8], [3, 5, 6]] = true := rfl
  have hr0_3 : restrictCNF [[1, 7], [2, 6], [3, 7], [5, 8], [1, 2, 8], [3, 5, 6]] 3 false = [[7], [2, 6], [5, 6], [5, 8], [1, 2, 8]] := rfl
  have hn0_3 : isNormCNF [[7], [2, 6], [5, 6], [5, 8], [1, 2, 8]] = true := rfl
  have hr1_3 : restrictCNF [[1, 7], [2, 6], [3, 7], [5, 8], [1, 2, 8], [3, 5, 6]] 3 true = [[1, 7], [2, 6], [5, 8], [1, 2, 8]] := rfl
  have hn1_3 : isNormCNF [[1, 7], [2, 6], [5, 8], [1, 2, 8]] = true := rfl
  have hr0_5 : restrictCNF [[1, 7], [2, 6], [3, 7], [5, 8], [1, 2, 8], [3, 5, 6]] 5 false = [[8], [1, 7], [2, 6], [3, 6], [3, 7]] := rfl
  have hn0_5 : isNormCNF [[8], [1, 7], [2, 6], [3, 6], [3, 7]] = true := rfl
  have hr1_5 : restrictCNF [[1, 7], [2, 6], [3, 7], [5, 8], [1, 2, 8], [3, 5, 6]] 5 true = [[1, 7], [2, 6], [3, 7], [1, 2, 8]] := rfl
  have hn1_5 : isNormCNF [[1, 7], [2, 6], [3, 7], [1, 2, 8]] = true := rfl
  have hr0_6 : restrictCNF [[1, 7], [2, 6], [3, 7], [5, 8], [1, 2, 8], [3, 5, 6]] 6 false = [[2], [1, 7], [3, 5], [3, 7], [5, 8]] := rfl
  have hn0_6 : isNormCNF [[2], [1, 7], [3, 5], [3, 7], [5, 8]] = true := rfl
  have hr1_6 : restrictCNF [[1, 7], [2, 6], [3, 7], [5, 8], [1, 2, 8], [3, 5, 6]] 6 true = [[1, 7], [3, 7], [5, 8], [1, 2, 8]] := rfl
  have hn1_6 : isNormCNF [[1, 7], [3, 7], [5, 8], [1, 2, 8]] = true := rfl
  have hr0_7 : restrictCNF [[1, 7], [2, 6], [3, 7], [5, 8], [1, 2, 8], [3, 5, 6]] 7 false = [[1], [3], [2, 6], [5, 8]] := rfl
  have hn0_7 : isNormCNF [[1], [3], [2, 6], [5, 8]] = true := rfl
  have hr1_7 : restrictCNF [[1, 7], [2, 6], [3, 7], [5, 8], [1, 2, 8], [3, 5, 6]] 7 true = [[2, 6], [5, 8], [1, 2, 8], [3, 5, 6]] := rfl
  have hn1_7 : isNormCNF [[2, 6], [5, 8], [1, 2, 8], [3, 5, 6]] = true := rfl
  have hr0_8 : restrictCNF [[1, 7], [2, 6], [3, 7], [5, 8], [1, 2, 8], [3, 5, 6]] 8 false = [[5], [1, 2], [1, 7], [2, 6], [3, 7]] := rfl
  have hn0_8 : isNormCNF [[5], [1, 2], [1, 7], [2, 6], [3, 7]] = true := rfl
  have hr1_8 : restrictCNF [[1, 7], [2, 6], [3, 7], [5, 8], [1, 2, 8], [3, 5, 6]] 8 true = [[1, 7], [2, 6], [3, 7], [3, 5, 6]] := rfl
  have hn1_8 : isNormCNF [[1, 7], [2, 6], [3, 7], [3, 5, 6]] = true := rfl
  cnf_first_gate (vs := [1, 2, 3, 5, 6, 7, 8]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Prism_64) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Prism_64) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Prism_77) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Prism_77)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_64) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_64) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_77) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_77)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_64) (fg_km1_d2 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_64) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_77) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_77)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_64) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_64) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_77) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_77)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_64) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_64) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_77) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_77)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_64) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_64) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_77) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_77)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_79) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_79) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_80) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_80)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_79) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_79) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_80) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_80)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_79) (fg_km1_d2 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_79) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_80) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_80)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_79) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_79) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_80) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_80)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_79) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_79) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_80) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_80)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_82) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_82) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_87) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_87)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_82) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_82) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_87) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_87)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_82) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_82) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_87) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_87)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_82) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_82) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_87) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_87)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_89) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_89) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_90) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_90)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_89) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_89) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_90) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_90)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_89) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_89) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_90) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_90)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_92) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_92) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_93) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_93)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_92) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_92) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_93) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_93)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_95) (fg_km2_d2 hn hn0_7 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_96) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_97) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_97)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_Prism_99 : FcLB (evalCNF [[2, 6], [2, 8], [3, 6], [4, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Prism_100 : FcLB (evalCNF [[7], [2, 6], [2, 8], [3, 6], [4, 8]]) 6 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_99

theorem s_COVER_Prism_101 : FcLB (evalCNF [[2, 6], [3, 6], [4, 8], [3, 4, 7]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Prism_102 : FcLB (evalCNF [[1, 7], [1, 8], [4, 8], [3, 4, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Prism_103 : FcLB (evalCNF [[6], [1, 7], [1, 8], [4, 8], [3, 4, 7]]) 6 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_102

theorem s_COVER_Prism_104 : FcLB (evalCNF [[3, 6], [4, 8], [3, 4, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Prism_105 : FcLB (evalCNF [[1, 7], [4, 8], [3, 4, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Prism_106 : FcLB (evalCNF [[3], [4, 8]]) 2 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_55

theorem s_COVER_Prism_107 : FcLB (evalCNF [[3, 6], [4, 8]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_106

theorem s_COVER_Prism_108 : FcLB (evalCNF [[7], [3, 6], [4, 8]]) 4 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_107

theorem s_COVER_Prism_109 : FcLB (evalCNF [[3], [1, 7], [4, 8]]) 4 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_57

theorem s_COVER_Prism_110 : FcLB (evalCNF [[7], [4, 8]]) 2 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_55

theorem s_COVER_Prism_111 : FcLB (evalCNF [[3], [7], [4, 8]]) 3 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_110

theorem s_COVER_Prism_112 : FcLB (evalCNF [[1, 7], [3, 6], [4, 8], [3, 4, 7]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 6) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Prism_104 s_COVER_Prism_105 s_COVER_Prism_108 s_COVER_Prism_109 s_COVER_Prism_111

theorem s_COVER_Prism_113 : FcLB (evalCNF [[1, 7], [4, 7], [4, 8], [1, 2, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Prism_114 : FcLB (evalCNF [[6], [1, 7], [4, 7], [4, 8], [1, 2, 8]]) 6 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_113

theorem s_COVER_Prism_115 : FcLB (evalCNF [[1, 7], [2, 6], [3, 6], [1, 2, 8]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Prism_116 : FcLB (evalCNF [[2, 6], [3, 4], [3, 6], [4, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Prism_117 : FcLB (evalCNF [[1], [2, 6], [3, 4], [3, 6], [4, 8]]) 6 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_116

theorem s_COVER_Prism_118 : FcLB (evalCNF [[2, 6], [3, 6], [4, 8], [1, 2, 8]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Prism_119 : FcLB (evalCNF [[1, 7], [4, 8], [1, 2, 8], [3, 4, 7]]) 7 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Prism_102 s_COVER_Prism_105

theorem s_COVER_Prism_120 : FcLB (evalCNF [[1, 2], [1, 7], [2, 6], [3, 6]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Prism_121 : FcLB (evalCNF [[4], [1, 2], [1, 7], [2, 6], [3, 6]]) 6 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_120

theorem s_COVER_Prism_122 : FcLB (evalCNF [[1, 7], [2, 6], [3, 6], [3, 4, 7]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Prism_123 : FcLB (evalCNF [[1, 7], [2, 6], [3, 6], [4, 8], [1, 2, 8], [3, 4, 7]]) 9 :=
  have hn : isNormCNF [[1, 7], [2, 6], [3, 6], [4, 8], [1, 2, 8], [3, 4, 7]] = true := rfl
  have hr0_1 : restrictCNF [[1, 7], [2, 6], [3, 6], [4, 8], [1, 2, 8], [3, 4, 7]] 1 false = [[7], [2, 6], [2, 8], [3, 6], [4, 8]] := rfl
  have hr1_1 : restrictCNF [[1, 7], [2, 6], [3, 6], [4, 8], [1, 2, 8], [3, 4, 7]] 1 true = [[2, 6], [3, 6], [4, 8], [3, 4, 7]] := rfl
  have hr0_2 : restrictCNF [[1, 7], [2, 6], [3, 6], [4, 8], [1, 2, 8], [3, 4, 7]] 2 false = [[6], [1, 7], [1, 8], [4, 8], [3, 4, 7]] := rfl
  have hn0_2 : isNormCNF [[6], [1, 7], [1, 8], [4, 8], [3, 4, 7]] = true := rfl
  have hr1_2 : restrictCNF [[1, 7], [2, 6], [3, 6], [4, 8], [1, 2, 8], [3, 4, 7]] 2 true = [[1, 7], [3, 6], [4, 8], [3, 4, 7]] := rfl
  have hn1_2 : isNormCNF [[1, 7], [3, 6], [4, 8], [3, 4, 7]] = true := rfl
  have hr0_3 : restrictCNF [[1, 7], [2, 6], [3, 6], [4, 8], [1, 2, 8], [3, 4, 7]] 3 false = [[6], [1, 7], [4, 7], [4, 8], [1, 2, 8]] := rfl
  have hn0_3 : isNormCNF [[6], [1, 7], [4, 7], [4, 8], [1, 2, 8]] = true := rfl
  have hr1_3 : restrictCNF [[1, 7], [2, 6], [3, 6], [4, 8], [1, 2, 8], [3, 4, 7]] 3 true = [[1, 7], [2, 6], [4, 8], [1, 2, 8]] := rfl
  have hn1_3 : isNormCNF [[1, 7], [2, 6], [4, 8], [1, 2, 8]] = true := rfl
  have hr0_4 : restrictCNF [[1, 7], [2, 6], [3, 6], [4, 8], [1, 2, 8], [3, 4, 7]] 4 false = [[8], [1, 7], [2, 6], [3, 6], [3, 7]] := rfl
  have hn0_4 : isNormCNF [[8], [1, 7], [2, 6], [3, 6], [3, 7]] = true := rfl
  have hr1_4 : restrictCNF [[1, 7], [2, 6], [3, 6], [4, 8], [1, 2, 8], [3, 4, 7]] 4 true = [[1, 7], [2, 6], [3, 6], [1, 2, 8]] := rfl
  have hn1_4 : isNormCNF [[1, 7], [2, 6], [3, 6], [1, 2, 8]] = true := rfl
  have hr0_6 : restrictCNF [[1, 7], [2, 6], [3, 6], [4, 8], [1, 2, 8], [3, 4, 7]] 6 false = [[2], [3], [1, 7], [4, 8]] := rfl
  have hn0_6 : isNormCNF [[2], [3], [1, 7], [4, 8]] = true := rfl
  have hr1_6 : restrictCNF [[1, 7], [2, 6], [3, 6], [4, 8], [1, 2, 8], [3, 4, 7]] 6 true = [[1, 7], [4, 8], [1, 2, 8], [3, 4, 7]] := rfl
  have hn1_6 : isNormCNF [[1, 7], [4, 8], [1, 2, 8], [3, 4, 7]] = true := rfl
  have hr0_7 : restrictCNF [[1, 7], [2, 6], [3, 6], [4, 8], [1, 2, 8], [3, 4, 7]] 7 false = [[1], [2, 6], [3, 4], [3, 6], [4, 8]] := rfl
  have hn0_7 : isNormCNF [[1], [2, 6], [3, 4], [3, 6], [4, 8]] = true := rfl
  have hr1_7 : restrictCNF [[1, 7], [2, 6], [3, 6], [4, 8], [1, 2, 8], [3, 4, 7]] 7 true = [[2, 6], [3, 6], [4, 8], [1, 2, 8]] := rfl
  have hn1_7 : isNormCNF [[2, 6], [3, 6], [4, 8], [1, 2, 8]] = true := rfl
  have hr0_8 : restrictCNF [[1, 7], [2, 6], [3, 6], [4, 8], [1, 2, 8], [3, 4, 7]] 8 false = [[4], [1, 2], [1, 7], [2, 6], [3, 6]] := rfl
  have hn0_8 : isNormCNF [[4], [1, 2], [1, 7], [2, 6], [3, 6]] = true := rfl
  have hr1_8 : restrictCNF [[1, 7], [2, 6], [3, 6], [4, 8], [1, 2, 8], [3, 4, 7]] 8 true = [[1, 7], [2, 6], [3, 6], [3, 4, 7]] := rfl
  have hn1_8 : isNormCNF [[1, 7], [2, 6], [3, 6], [3, 4, 7]] = true := rfl
  cnf_first_gate (vs := [1, 2, 3, 4, 6, 7, 8]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Prism_100) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Prism_100) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Prism_101) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Prism_101)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_100) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_100) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_101) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_101)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_100) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_100) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_101) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_101)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_100) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_100) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_101) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_101)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_100) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_100) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_101) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_101)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_100) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_100) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_101) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_101)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_103) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_103) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_112) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_112)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_103) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_103) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_112) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_112)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_103) (fg_km1_d2 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_103) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_112) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_112)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_103) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_103) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_112) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_112)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_103) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_103) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_112) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_112)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_114) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_114) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_61) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_61)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_114) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_114) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_61) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_61)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_114) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_114) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_61) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_61)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_114) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_114) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_61) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_61)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_89) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_89) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_115) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_115)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_89) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_89) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_115) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_115)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_89) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_89) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_115) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_115)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_117) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_118) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_119) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_119)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_121) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_122) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_119) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_119)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_117) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_117) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_118) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_118)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_Prism_124 : FcLB (evalCNF [[1, 7], [3, 5], [3, 4, 7], [4, 5, 8]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_15

theorem s_COVER_Prism_125 : FcLB (evalCNF [[2], [1, 7], [3, 5], [3, 4, 7], [4, 5, 8]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_124

theorem s_COVER_Prism_126 : FcLB (evalCNF [[1, 7], [1, 2, 8], [3, 4, 7], [4, 5, 8]]) 8 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_21

theorem s_COVER_Prism_127 : FcLB (evalCNF [[3, 4], [3, 5, 6], [4, 5, 8]]) 6 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_14

theorem s_COVER_Prism_128 : FcLB (evalCNF [[2, 6], [3, 4], [3, 5, 6], [4, 5, 8]]) 7 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_127

theorem s_COVER_Prism_129 : FcLB (evalCNF [[1], [2, 6], [3, 4], [3, 5, 6], [4, 5, 8]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_128

theorem s_COVER_Prism_130 : FcLB (evalCNF [[2, 6], [1, 2, 8], [3, 5, 6], [4, 5, 8]]) 8 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_3

theorem s_COVER_Prism_131 : FcLB (evalCNF [[1, 2], [1, 7], [2, 6], [4, 5], [3, 4, 7], [3, 5, 6]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_45

theorem s_COVER_Prism_132 : FcLB (evalCNF [[1, 7], [2, 6], [1, 2, 8], [3, 4, 7], [3, 5, 6], [4, 5, 8]]) 11 :=
  have hn : isNormCNF [[1, 7], [2, 6], [1, 2, 8], [3, 4, 7], [3, 5, 6], [4, 5, 8]] = true := rfl
  have hr0_1 : restrictCNF [[1, 7], [2, 6], [1, 2, 8], [3, 4, 7], [3, 5, 6], [4, 5, 8]] 1 false = [[7], [2, 6], [2, 8], [3, 5, 6], [4, 5, 8]] := rfl
  have hr1_1 : restrictCNF [[1, 7], [2, 6], [1, 2, 8], [3, 4, 7], [3, 5, 6], [4, 5, 8]] 1 true = [[2, 6], [3, 4, 7], [3, 5, 6], [4, 5, 8]] := rfl
  have hr0_2 : restrictCNF [[1, 7], [2, 6], [1, 2, 8], [3, 4, 7], [3, 5, 6], [4, 5, 8]] 2 false = [[6], [1, 7], [1, 8], [3, 4, 7], [4, 5, 8]] := rfl
  have hn0_2 : isNormCNF [[6], [1, 7], [1, 8], [3, 4, 7], [4, 5, 8]] = true := rfl
  have hr1_2 : restrictCNF [[1, 7], [2, 6], [1, 2, 8], [3, 4, 7], [3, 5, 6], [4, 5, 8]] 2 true = [[1, 7], [3, 4, 7], [3, 5, 6], [4, 5, 8]] := rfl
  have hn1_2 : isNormCNF [[1, 7], [3, 4, 7], [3, 5, 6], [4, 5, 8]] = true := rfl
  have hr0_3 : restrictCNF [[1, 7], [2, 6], [1, 2, 8], [3, 4, 7], [3, 5, 6], [4, 5, 8]] 3 false = [[1, 7], [2, 6], [4, 7], [5, 6], [1, 2, 8], [4, 5, 8]] := rfl
  have hn0_3 : isNormCNF [[1, 7], [2, 6], [4, 7], [5, 6], [1, 2, 8], [4, 5, 8]] = true := rfl
  have hr1_3 : restrictCNF [[1, 7], [2, 6], [1, 2, 8], [3, 4, 7], [3, 5, 6], [4, 5, 8]] 3 true = [[1, 7], [2, 6], [1, 2, 8], [4, 5, 8]] := rfl
  have hn1_3 : isNormCNF [[1, 7], [2, 6], [1, 2, 8], [4, 5, 8]] = true := rfl
  have hr0_4 : restrictCNF [[1, 7], [2, 6], [1, 2, 8], [3, 4, 7], [3, 5, 6], [4, 5, 8]] 4 false = [[1, 7], [2, 6], [3, 7], [5, 8], [1, 2, 8], [3, 5, 6]] := rfl
  have hn0_4 : isNormCNF [[1, 7], [2, 6], [3, 7], [5, 8], [1, 2, 8], [3, 5, 6]] = true := rfl
  have hr1_4 : restrictCNF [[1, 7], [2, 6], [1, 2, 8], [3, 4, 7], [3, 5, 6], [4, 5, 8]] 4 true = [[1, 7], [2, 6], [1, 2, 8], [3, 5, 6]] := rfl
  have hn1_4 : isNormCNF [[1, 7], [2, 6], [1, 2, 8], [3, 5, 6]] = true := rfl
  have hr0_5 : restrictCNF [[1, 7], [2, 6], [1, 2, 8], [3, 4, 7], [3, 5, 6], [4, 5, 8]] 5 false = [[1, 7], [2, 6], [3, 6], [4, 8], [1, 2, 8], [3, 4, 7]] := rfl
  have hn0_5 : isNormCNF [[1, 7], [2, 6], [3, 6], [4, 8], [1, 2, 8], [3, 4, 7]] = true := rfl
  have hr1_5 : restrictCNF [[1, 7], [2, 6], [1, 2, 8], [3, 4, 7], [3, 5, 6], [4, 5, 8]] 5 true = [[1, 7], [2, 6], [1, 2, 8], [3, 4, 7]] := rfl
  have hn1_5 : isNormCNF [[1, 7], [2, 6], [1, 2, 8], [3, 4, 7]] = true := rfl
  have hr0_6 : restrictCNF [[1, 7], [2, 6], [1, 2, 8], [3, 4, 7], [3, 5, 6], [4, 5, 8]] 6 false = [[2], [1, 7], [3, 5], [3, 4, 7], [4, 5, 8]] := rfl
  have hn0_6 : isNormCNF [[2], [1, 7], [3, 5], [3, 4, 7], [4, 5, 8]] = true := rfl
  have hr1_6 : restrictCNF [[1, 7], [2, 6], [1, 2, 8], [3, 4, 7], [3, 5, 6], [4, 5, 8]] 6 true = [[1, 7], [1, 2, 8], [3, 4, 7], [4, 5, 8]] := rfl
  have hn1_6 : isNormCNF [[1, 7], [1, 2, 8], [3, 4, 7], [4, 5, 8]] = true := rfl
  have hr0_7 : restrictCNF [[1, 7], [2, 6], [1, 2, 8], [3, 4, 7], [3, 5, 6], [4, 5, 8]] 7 false = [[1], [2, 6], [3, 4], [3, 5, 6], [4, 5, 8]] := rfl
  have hn0_7 : isNormCNF [[1], [2, 6], [3, 4], [3, 5, 6], [4, 5, 8]] = true := rfl
  have hr1_7 : restrictCNF [[1, 7], [2, 6], [1, 2, 8], [3, 4, 7], [3, 5, 6], [4, 5, 8]] 7 true = [[2, 6], [1, 2, 8], [3, 5, 6], [4, 5, 8]] := rfl
  have hn1_7 : isNormCNF [[2, 6], [1, 2, 8], [3, 5, 6], [4, 5, 8]] = true := rfl
  have hr0_8 : restrictCNF [[1, 7], [2, 6], [1, 2, 8], [3, 4, 7], [3, 5, 6], [4, 5, 8]] 8 false = [[1, 2], [1, 7], [2, 6], [4, 5], [3, 4, 7], [3, 5, 6]] := rfl
  have hn0_8 : isNormCNF [[1, 2], [1, 7], [2, 6], [4, 5], [3, 4, 7], [3, 5, 6]] = true := rfl
  have hr1_8 : restrictCNF [[1, 7], [2, 6], [1, 2, 8], [3, 4, 7], [3, 5, 6], [4, 5, 8]] 8 true = [[1, 7], [2, 6], [3, 4, 7], [3, 5, 6]] := rfl
  have hn1_8 : isNormCNF [[1, 7], [2, 6], [3, 4, 7], [3, 5, 6]] = true := rfl
  cnf_first_gate (vs := [1, 2, 3, 4, 5, 6, 7, 8]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Prism_4) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Prism_4) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Prism_17) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Prism_17)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_4) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_4) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_17) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_17)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_4) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_4) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_17) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_17)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_4) (fg_km1_d2 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_4) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_17) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_17)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_4) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_4) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_17) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_17)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_4) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_4) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_17) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_17)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_4) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_4) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_17) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_17)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_22) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_22) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_23) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_23)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_22) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_22) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_23) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_23)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_22) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_22) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_23) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_23)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_22) (fg_km1_d2 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_22) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_23) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_23)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_22) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_22) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_23) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_23)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_22) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_22) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_23) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_23)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_46) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_46) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_62) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_62)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_46) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_46) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_62) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_62)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_46) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_46) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_62) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_62)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_46) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_46) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_62) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_62)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_46) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_46) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_62) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_62)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_98) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_98) (fg_km2_d2 hn hn1_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_123) (fg_km3 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_98)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_98) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_98) (fg_km2_d2 hn hn1_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_125) (fg_km2_d2 hn hn1_4 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_126)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_98) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_98) (fg_km2_d2 hn hn1_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_129) (fg_km2_d2 hn hn1_4 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_130)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_98) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_98) (fg_km2_d2 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_131) (fg_km3 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_98)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_123) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_123) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_125) (fg_km2_d2 hn hn1_5 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_126)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_123) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_123) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_129) (fg_km2_d2 hn hn1_5 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_130)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_123) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_123) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_131) (fg_km3 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_123)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_125) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_125) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_126) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_126)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_125) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_125) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_126) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_126)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_129) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_129) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_130) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_130)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_Prism_133 : FcLB (evalCNF [[2, 8], [3, 4, 7], [3, 5, 6], [4, 5, 8]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_16

theorem s_COVER_Prism_134 : FcLB (evalCNF [[0, 6], [0, 7], [3, 7], [3, 5, 6]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Prism_135 : FcLB (evalCNF [[0, 6], [0, 7], [3, 6]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Prism_136 : FcLB (evalCNF [[0, 6], [0, 7], [3, 5, 6]]) 5 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_135

theorem s_COVER_Prism_137 : FcLB (evalCNF [[0, 6], [0, 7], [3, 4, 7], [3, 5, 6]]) 7 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Prism_134 s_COVER_Prism_136

theorem s_COVER_Prism_138 : FcLB (evalCNF [[8], [0, 6], [0, 7], [3, 4, 7], [3, 5, 6]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_137

theorem s_COVER_Prism_139 : FcLB (evalCNF [[0, 7], [3, 4, 7], [3, 5, 6], [4, 5, 8]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_16

theorem s_COVER_Prism_140 : FcLB (evalCNF [[7], [2, 6], [2, 8], [5, 6], [4, 5, 8]]) 6 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_0

theorem s_COVER_Prism_141 : FcLB (evalCNF [[4, 7], [5, 6], [4, 5, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Prism_142 : FcLB (evalCNF [[2, 8], [4, 7], [4, 5, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Prism_143 : FcLB (evalCNF [[4]]) 0 :=
  cnf_triv [[4]]

theorem s_COVER_Prism_144 : FcLB (evalCNF [[4, 7]]) 1 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_143

theorem s_COVER_Prism_145 : FcLB (evalCNF [[5], [4, 7]]) 2 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_144

theorem s_COVER_Prism_146 : FcLB (evalCNF [[4, 7], [5, 6]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_145

theorem s_COVER_Prism_147 : FcLB (evalCNF [[8], [4, 7], [5, 6]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_146

theorem s_COVER_Prism_148 : FcLB (evalCNF [[2]]) 0 :=
  cnf_triv [[2]]

theorem s_COVER_Prism_149 : FcLB (evalCNF [[2, 8]]) 1 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_148

theorem s_COVER_Prism_150 : FcLB (evalCNF [[4], [2, 8]]) 2 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_149

theorem s_COVER_Prism_151 : FcLB (evalCNF [[2, 8], [4, 7]]) 3 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_150

theorem s_COVER_Prism_152 : FcLB (evalCNF [[5], [2, 8], [4, 7]]) 4 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_151

theorem s_COVER_Prism_153 : FcLB (evalCNF [[8], [4, 7]]) 2 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_144

theorem s_COVER_Prism_154 : FcLB (evalCNF [[5], [8], [4, 7]]) 3 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_153

theorem s_COVER_Prism_155 : FcLB (evalCNF [[2, 8], [4, 7], [5, 6], [4, 5, 8]]) 7 :=
  cnf_f1_pair_cc (v1 := 2) (v2 := 6) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Prism_141 s_COVER_Prism_142 s_COVER_Prism_147 s_COVER_Prism_152 s_COVER_Prism_154

theorem s_COVER_Prism_156 : FcLB (evalCNF [[0, 6], [0, 7], [4, 7], [5, 6]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Prism_157 : FcLB (evalCNF [[8], [0, 6], [0, 7], [4, 7], [5, 6]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_156

theorem s_COVER_Prism_158 : FcLB (evalCNF [[0, 7], [4, 7], [5, 6], [4, 5, 8]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Prism_159 : FcLB (evalCNF [[2, 8], [5, 6], [5, 8], [0, 2, 6]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Prism_160 : FcLB (evalCNF [[7], [2, 8], [5, 6], [5, 8], [0, 2, 6]]) 6 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_159

theorem s_COVER_Prism_161 : FcLB (evalCNF [[0, 7], [2, 8], [0, 2, 6]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Prism_162 : FcLB (evalCNF [[2, 8], [5, 6], [0, 2, 6]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Prism_163 : FcLB (evalCNF [[0], [2, 8]]) 2 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_149

theorem s_COVER_Prism_164 : FcLB (evalCNF [[0, 7], [2, 8]]) 3 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_163

theorem s_COVER_Prism_165 : FcLB (evalCNF [[6], [0, 7], [2, 8]]) 4 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_164

theorem s_COVER_Prism_166 : FcLB (evalCNF [[5], [2, 8]]) 2 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_149

theorem s_COVER_Prism_167 : FcLB (evalCNF [[2, 8], [5, 6]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_166

theorem s_COVER_Prism_168 : FcLB (evalCNF [[0], [2, 8], [5, 6]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_167

theorem s_COVER_Prism_169 : FcLB (evalCNF [[6], [2, 8]]) 2 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_149

theorem s_COVER_Prism_170 : FcLB (evalCNF [[0], [6], [2, 8]]) 3 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_169

theorem s_COVER_Prism_171 : FcLB (evalCNF [[0, 7], [2, 8], [5, 6], [0, 2, 6]]) 7 :=
  cnf_f1_pair_cc (v1 := 5) (v2 := 7) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Prism_161 s_COVER_Prism_162 s_COVER_Prism_165 s_COVER_Prism_168 s_COVER_Prism_170

theorem s_COVER_Prism_172 : FcLB (evalCNF [[0, 7], [2, 8], [4, 7], [4, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Prism_173 : FcLB (evalCNF [[6], [0, 7], [2, 8], [4, 7], [4, 8]]) 6 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_172

theorem s_COVER_Prism_174 : FcLB (evalCNF [[0, 7], [2, 8], [4, 7], [0, 2, 6]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Prism_175 : FcLB (evalCNF [[0, 2], [0, 7], [2, 8], [4, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Prism_176 : FcLB (evalCNF [[5], [0, 2], [0, 7], [2, 8], [4, 7]]) 6 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_175

theorem s_COVER_Prism_177 : FcLB (evalCNF [[0, 7], [2, 8], [4, 7], [4, 5, 8]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Prism_178 : FcLB (evalCNF [[0, 7], [4, 5], [4, 7], [5, 6]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Prism_179 : FcLB (evalCNF [[2], [0, 7], [4, 5], [4, 7], [5, 6]]) 6 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_178

theorem s_COVER_Prism_180 : FcLB (evalCNF [[0, 7], [4, 7], [5, 6], [0, 2, 6]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Prism_181 : FcLB (evalCNF [[2, 8], [5, 6], [4, 5, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Prism_182 : FcLB (evalCNF [[2, 8], [5, 6], [0, 2, 6], [4, 5, 8]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Prism_0 s_COVER_Prism_181

theorem s_COVER_Prism_183 : FcLB (evalCNF [[0, 7], [2, 8], [4, 7], [5, 6], [0, 2, 6], [4, 5, 8]]) 9 :=
  have hn : isNormCNF [[0, 7], [2, 8], [4, 7], [5, 6], [0, 2, 6], [4, 5, 8]] = true := rfl
  have hr0_0 : restrictCNF [[0, 7], [2, 8], [4, 7], [5, 6], [0, 2, 6], [4, 5, 8]] 0 false = [[7], [2, 6], [2, 8], [5, 6], [4, 5, 8]] := rfl
  have hr1_0 : restrictCNF [[0, 7], [2, 8], [4, 7], [5, 6], [0, 2, 6], [4, 5, 8]] 0 true = [[2, 8], [4, 7], [5, 6], [4, 5, 8]] := rfl
  have hr0_2 : restrictCNF [[0, 7], [2, 8], [4, 7], [5, 6], [0, 2, 6], [4, 5, 8]] 2 false = [[8], [0, 6], [0, 7], [4, 7], [5, 6]] := rfl
  have hn0_2 : isNormCNF [[8], [0, 6], [0, 7], [4, 7], [5, 6]] = true := rfl
  have hr1_2 : restrictCNF [[0, 7], [2, 8], [4, 7], [5, 6], [0, 2, 6], [4, 5, 8]] 2 true = [[0, 7], [4, 7], [5, 6], [4, 5, 8]] := rfl
  have hn1_2 : isNormCNF [[0, 7], [4, 7], [5, 6], [4, 5, 8]] = true := rfl
  have hr0_4 : restrictCNF [[0, 7], [2, 8], [4, 7], [5, 6], [0, 2, 6], [4, 5, 8]] 4 false = [[7], [2, 8], [5, 6], [5, 8], [0, 2, 6]] := rfl
  have hn0_4 : isNormCNF [[7], [2, 8], [5, 6], [5, 8], [0, 2, 6]] = true := rfl
  have hr1_4 : restrictCNF [[0, 7], [2, 8], [4, 7], [5, 6], [0, 2, 6], [4, 5, 8]] 4 true = [[0, 7], [2, 8], [5, 6], [0, 2, 6]] := rfl
  have hn1_4 : isNormCNF [[0, 7], [2, 8], [5, 6], [0, 2, 6]] = true := rfl
  have hr0_5 : restrictCNF [[0, 7], [2, 8], [4, 7], [5, 6], [0, 2, 6], [4, 5, 8]] 5 false = [[6], [0, 7], [2, 8], [4, 7], [4, 8]] := rfl
  have hn0_5 : isNormCNF [[6], [0, 7], [2, 8], [4, 7], [4, 8]] = true := rfl
  have hr1_5 : restrictCNF [[0, 7], [2, 8], [4, 7], [5, 6], [0, 2, 6], [4, 5, 8]] 5 true = [[0, 7], [2, 8], [4, 7], [0, 2, 6]] := rfl
  have hn1_5 : isNormCNF [[0, 7], [2, 8], [4, 7], [0, 2, 6]] = true := rfl
  have hr0_6 : restrictCNF [[0, 7], [2, 8], [4, 7], [5, 6], [0, 2, 6], [4, 5, 8]] 6 false = [[5], [0, 2], [0, 7], [2, 8], [4, 7]] := rfl
  have hn0_6 : isNormCNF [[5], [0, 2], [0, 7], [2, 8], [4, 7]] = true := rfl
  have hr1_6 : restrictCNF [[0, 7], [2, 8], [4, 7], [5, 6], [0, 2, 6], [4, 5, 8]] 6 true = [[0, 7], [2, 8], [4, 7], [4, 5, 8]] := rfl
  have hn1_6 : isNormCNF [[0, 7], [2, 8], [4, 7], [4, 5, 8]] = true := rfl
  have hr0_7 : restrictCNF [[0, 7], [2, 8], [4, 7], [5, 6], [0, 2, 6], [4, 5, 8]] 7 false = [[0], [4], [2, 8], [5, 6]] := rfl
  have hn0_7 : isNormCNF [[0], [4], [2, 8], [5, 6]] = true := rfl
  have hr1_7 : restrictCNF [[0, 7], [2, 8], [4, 7], [5, 6], [0, 2, 6], [4, 5, 8]] 7 true = [[2, 8], [5, 6], [0, 2, 6], [4, 5, 8]] := rfl
  have hn1_7 : isNormCNF [[2, 8], [5, 6], [0, 2, 6], [4, 5, 8]] = true := rfl
  have hr0_8 : restrictCNF [[0, 7], [2, 8], [4, 7], [5, 6], [0, 2, 6], [4, 5, 8]] 8 false = [[2], [0, 7], [4, 5], [4, 7], [5, 6]] := rfl
  have hn0_8 : isNormCNF [[2], [0, 7], [4, 5], [4, 7], [5, 6]] = true := rfl
  have hr1_8 : restrictCNF [[0, 7], [2, 8], [4, 7], [5, 6], [0, 2, 6], [4, 5, 8]] 8 true = [[0, 7], [4, 7], [5, 6], [0, 2, 6]] := rfl
  have hn1_8 : isNormCNF [[0, 7], [4, 7], [5, 6], [0, 2, 6]] = true := rfl
  cnf_first_gate (vs := [0, 2, 4, 5, 6, 7, 8]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Prism_140) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Prism_140) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Prism_155) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Prism_155)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_140) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_140) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_155) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_155)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_140) (fg_km1_d2 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_140) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_155) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_155)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_140) (fg_km1_d2 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_140) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_155) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_155)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_140) (fg_km1_d2 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_140) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_155) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_155)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_140) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_140) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_155) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_155)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_157) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_157) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_158) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_158)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_157) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_157) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_158) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_158)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_157) (fg_km1_d2 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_157) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_158) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_158)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_157) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_157) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_158) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_158)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_157) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_157) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_158) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_158)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_160) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_160) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_171) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_171)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_160) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_160) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_171) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_171)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_160) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_160) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_171) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_171)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_160) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_160) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_171) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_171)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_173) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_173) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_174) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_174)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_173) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_173) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_174) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_174)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_173) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_173) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_174) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_174)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_176) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_176) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_177) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_177)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_176) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_176) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_177) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_177)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_179) (fg_km2_d2 hn hn0_7 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_180) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_182) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_182)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_Prism_184 : FcLB (evalCNF [[3, 5], [5, 8]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Prism_185 : FcLB (evalCNF [[7], [3, 5], [5, 8]]) 3 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_184

theorem s_COVER_Prism_186 : FcLB (evalCNF [[2], [7], [3, 5], [5, 8]]) 4 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_185

theorem s_COVER_Prism_187 : FcLB (evalCNF [[2, 8], [3, 5], [3, 7], [5, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Prism_188 : FcLB (evalCNF [[0, 7], [3, 5], [3, 7], [5, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Prism_189 : FcLB (evalCNF [[0, 2], [0, 7], [2, 8], [5, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Prism_190 : FcLB (evalCNF [[0, 2], [0, 7], [2, 8], [3, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Prism_191 : FcLB (evalCNF [[0, 2], [2, 8], [3, 5], [5, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Prism_192 : FcLB (evalCNF [[0, 2], [0, 7], [3, 5], [3, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Prism_193 : FcLB (evalCNF [[3, 5], [3, 7]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Prism_194 : FcLB (evalCNF [[8], [3, 5], [3, 7]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_193

theorem s_COVER_Prism_195 : FcLB (evalCNF [[0], [8], [3, 5], [3, 7]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_194

theorem s_COVER_Prism_196 : FcLB (evalCNF [[0, 2], [2, 8]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Prism_197 : FcLB (evalCNF [[7], [0, 2], [2, 8]]) 3 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_196

theorem s_COVER_Prism_198 : FcLB (evalCNF [[5], [7], [0, 2], [2, 8]]) 4 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_197

theorem s_COVER_Prism_199 : FcLB (evalCNF [[0, 2], [0, 7]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Prism_200 : FcLB (evalCNF [[8], [0, 2], [0, 7]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_199

theorem s_COVER_Prism_201 : FcLB (evalCNF [[3], [8], [0, 2], [0, 7]]) 4 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_200

theorem s_COVER_Prism_202 : FcLB (evalCNF [[2, 8], [5, 8]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Prism_203 : FcLB (evalCNF [[3], [2, 8], [5, 8]]) 3 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_202

theorem s_COVER_Prism_204 : FcLB (evalCNF [[0], [3], [2, 8], [5, 8]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_203

theorem s_COVER_Prism_205 : FcLB (evalCNF [[0, 2], [0, 7], [2, 8], [3, 5], [3, 7], [5, 8]]) 8 :=
  have hn : isNormCNF [[0, 2], [0, 7], [2, 8], [3, 5], [3, 7], [5, 8]] = true := rfl
  have hr0_0 : restrictCNF [[0, 2], [0, 7], [2, 8], [3, 5], [3, 7], [5, 8]] 0 false = [[2], [7], [3, 5], [5, 8]] := rfl
  have hn0_0 : isNormCNF [[2], [7], [3, 5], [5, 8]] = true := rfl
  have hr1_0 : restrictCNF [[0, 2], [0, 7], [2, 8], [3, 5], [3, 7], [5, 8]] 0 true = [[2, 8], [3, 5], [3, 7], [5, 8]] := rfl
  have hr0_2 : restrictCNF [[0, 2], [0, 7], [2, 8], [3, 5], [3, 7], [5, 8]] 2 false = [[0], [8], [3, 5], [3, 7]] := rfl
  have hn0_2 : isNormCNF [[0], [8], [3, 5], [3, 7]] = true := rfl
  have hr1_2 : restrictCNF [[0, 2], [0, 7], [2, 8], [3, 5], [3, 7], [5, 8]] 2 true = [[0, 7], [3, 5], [3, 7], [5, 8]] := rfl
  have hn1_2 : isNormCNF [[0, 7], [3, 5], [3, 7], [5, 8]] = true := rfl
  have hr0_3 : restrictCNF [[0, 2], [0, 7], [2, 8], [3, 5], [3, 7], [5, 8]] 3 false = [[5], [7], [0, 2], [2, 8]] := rfl
  have hn0_3 : isNormCNF [[5], [7], [0, 2], [2, 8]] = true := rfl
  have hr1_3 : restrictCNF [[0, 2], [0, 7], [2, 8], [3, 5], [3, 7], [5, 8]] 3 true = [[0, 2], [0, 7], [2, 8], [5, 8]] := rfl
  have hn1_3 : isNormCNF [[0, 2], [0, 7], [2, 8], [5, 8]] = true := rfl
  have hr0_5 : restrictCNF [[0, 2], [0, 7], [2, 8], [3, 5], [3, 7], [5, 8]] 5 false = [[3], [8], [0, 2], [0, 7]] := rfl
  have hn0_5 : isNormCNF [[3], [8], [0, 2], [0, 7]] = true := rfl
  have hr1_5 : restrictCNF [[0, 2], [0, 7], [2, 8], [3, 5], [3, 7], [5, 8]] 5 true = [[0, 2], [0, 7], [2, 8], [3, 7]] := rfl
  have hn1_5 : isNormCNF [[0, 2], [0, 7], [2, 8], [3, 7]] = true := rfl
  have hr0_7 : restrictCNF [[0, 2], [0, 7], [2, 8], [3, 5], [3, 7], [5, 8]] 7 false = [[0], [3], [2, 8], [5, 8]] := rfl
  have hn0_7 : isNormCNF [[0], [3], [2, 8], [5, 8]] = true := rfl
  have hr1_7 : restrictCNF [[0, 2], [0, 7], [2, 8], [3, 5], [3, 7], [5, 8]] 7 true = [[0, 2], [2, 8], [3, 5], [5, 8]] := rfl
  have hn1_7 : isNormCNF [[0, 2], [2, 8], [3, 5], [5, 8]] = true := rfl
  have hr0_8 : restrictCNF [[0, 2], [0, 7], [2, 8], [3, 5], [3, 7], [5, 8]] 8 false = [[2], [5], [0, 7], [3, 7]] := rfl
  have hn0_8 : isNormCNF [[2], [5], [0, 7], [3, 7]] = true := rfl
  have hr1_8 : restrictCNF [[0, 2], [0, 7], [2, 8], [3, 5], [3, 7], [5, 8]] 8 true = [[0, 2], [0, 7], [3, 5], [3, 7]] := rfl
  have hn1_8 : isNormCNF [[0, 2], [0, 7], [3, 5], [3, 7]] = true := rfl
  cnf_first_gate (vs := [0, 2, 3, 5, 7, 8]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_2 hr0_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Prism_186 rfl (le_of_ble rfl) s_COVER_Prism_187) (fg_km2_d2 hn hn0_0 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Prism_188) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Prism_187) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Prism_187)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_186 rfl (le_of_ble rfl) s_COVER_Prism_187) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_189) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_187) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_187)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_186 rfl (le_of_ble rfl) s_COVER_Prism_187) (fg_km2_d2 hn hn0_0 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_190) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_187) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_187)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_186 rfl (le_of_ble rfl) s_COVER_Prism_187) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_191) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_187) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_187)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_186 rfl (le_of_ble rfl) s_COVER_Prism_187) (fg_km2_d2 hn hn0_0 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_192) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_187) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_187)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_195 rfl (le_of_ble rfl) s_COVER_Prism_188) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_189) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_188) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_188)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_195 rfl (le_of_ble rfl) s_COVER_Prism_188) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_190) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_188) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_188)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_195 rfl (le_of_ble rfl) s_COVER_Prism_188) (fg_km2_d2 hn hn0_2 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_191) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_188) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_188)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_195 rfl (le_of_ble rfl) s_COVER_Prism_188) (fg_km2_d2 hn hn0_2 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_192) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_188) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_188)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_198 rfl (le_of_ble rfl) s_COVER_Prism_189) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_190) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_189) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_189)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_198 rfl (le_of_ble rfl) s_COVER_Prism_189) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_191) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_189) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_189)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_198 rfl (le_of_ble rfl) s_COVER_Prism_189) (fg_km2_d2 hn hn0_3 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_192) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_189) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_189)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_201 rfl (le_of_ble rfl) s_COVER_Prism_190) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_191) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_190) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_190)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_201 rfl (le_of_ble rfl) s_COVER_Prism_190) (fg_km2_d2 hn hn0_5 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_192) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_190) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_190)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_204 rfl (le_of_ble rfl) s_COVER_Prism_191) (fg_km2_d2 hn hn0_7 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_192) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_191) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_191)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_COVER_Prism_206 : FcLB (evalCNF [[0, 7], [2, 8], [3, 7], [5, 8], [0, 2, 6], [3, 5, 6]]) 9 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_205

theorem s_COVER_Prism_207 : FcLB (evalCNF [[2, 8], [3, 6], [0, 2, 6]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Prism_208 : FcLB (evalCNF [[3], [2, 8]]) 2 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_149

theorem s_COVER_Prism_209 : FcLB (evalCNF [[2, 8], [3, 6]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_208

theorem s_COVER_Prism_210 : FcLB (evalCNF [[0], [2, 8], [3, 6]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_209

theorem s_COVER_Prism_211 : FcLB (evalCNF [[0, 7], [2, 8], [3, 6], [0, 2, 6]]) 7 :=
  cnf_f1_pair_cc (v1 := 3) (v2 := 7) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Prism_161 s_COVER_Prism_207 s_COVER_Prism_165 s_COVER_Prism_210 s_COVER_Prism_170

theorem s_COVER_Prism_212 : FcLB (evalCNF [[0, 7], [2, 8], [0, 2, 6], [3, 5, 6]]) 8 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_211

theorem s_COVER_Prism_213 : FcLB (evalCNF [[2, 8], [3, 6], [4, 8], [3, 4, 7]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Prism_214 : FcLB (evalCNF [[0, 6], [0, 7], [3, 6], [3, 4, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Prism_215 : FcLB (evalCNF [[8], [0, 6], [0, 7], [3, 6], [3, 4, 7]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_214

theorem s_COVER_Prism_216 : FcLB (evalCNF [[0, 7], [4, 8], [3, 4, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Prism_217 : FcLB (evalCNF [[0], [4, 8]]) 2 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_55

theorem s_COVER_Prism_218 : FcLB (evalCNF [[0, 7], [4, 8]]) 3 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_217

theorem s_COVER_Prism_219 : FcLB (evalCNF [[3], [0, 7], [4, 8]]) 4 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_218

theorem s_COVER_Prism_220 : FcLB (evalCNF [[0, 7], [3, 6], [4, 8], [3, 4, 7]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 6) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Prism_104 s_COVER_Prism_216 s_COVER_Prism_108 s_COVER_Prism_219 s_COVER_Prism_111

theorem s_COVER_Prism_221 : FcLB (evalCNF [[0, 7], [2, 8], [4, 8], [0, 2, 6]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Prism_222 : FcLB (evalCNF [[0, 7], [3, 6], [3, 7], [0, 2, 6]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Prism_223 : FcLB (evalCNF [[8], [0, 7], [3, 6], [3, 7], [0, 2, 6]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_222

theorem s_COVER_Prism_224 : FcLB (evalCNF [[0, 2], [0, 7], [2, 8], [4, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Prism_225 : FcLB (evalCNF [[3], [0, 2], [0, 7], [2, 8], [4, 8]]) 6 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_224

theorem s_COVER_Prism_226 : FcLB (evalCNF [[0, 7], [2, 8], [4, 8], [3, 4, 7]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Prism_227 : FcLB (evalCNF [[2, 8], [3, 4], [3, 6], [4, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Prism_228 : FcLB (evalCNF [[0], [2, 8], [3, 4], [3, 6], [4, 8]]) 6 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_227

theorem s_COVER_Prism_229 : FcLB (evalCNF [[2, 8], [3, 6], [4, 8], [0, 2, 6]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Prism_230 : FcLB (evalCNF [[0, 7], [2, 8], [3, 6], [4, 8], [0, 2, 6], [3, 4, 7]]) 9 :=
  have hn : isNormCNF [[0, 7], [2, 8], [3, 6], [4, 8], [0, 2, 6], [3, 4, 7]] = true := rfl
  have hr0_0 : restrictCNF [[0, 7], [2, 8], [3, 6], [4, 8], [0, 2, 6], [3, 4, 7]] 0 false = [[7], [2, 6], [2, 8], [3, 6], [4, 8]] := rfl
  have hr1_0 : restrictCNF [[0, 7], [2, 8], [3, 6], [4, 8], [0, 2, 6], [3, 4, 7]] 0 true = [[2, 8], [3, 6], [4, 8], [3, 4, 7]] := rfl
  have hr0_2 : restrictCNF [[0, 7], [2, 8], [3, 6], [4, 8], [0, 2, 6], [3, 4, 7]] 2 false = [[8], [0, 6], [0, 7], [3, 6], [3, 4, 7]] := rfl
  have hn0_2 : isNormCNF [[8], [0, 6], [0, 7], [3, 6], [3, 4, 7]] = true := rfl
  have hr1_2 : restrictCNF [[0, 7], [2, 8], [3, 6], [4, 8], [0, 2, 6], [3, 4, 7]] 2 true = [[0, 7], [3, 6], [4, 8], [3, 4, 7]] := rfl
  have hn1_2 : isNormCNF [[0, 7], [3, 6], [4, 8], [3, 4, 7]] = true := rfl
  have hr0_3 : restrictCNF [[0, 7], [2, 8], [3, 6], [4, 8], [0, 2, 6], [3, 4, 7]] 3 false = [[6], [0, 7], [2, 8], [4, 7], [4, 8]] := rfl
  have hn0_3 : isNormCNF [[6], [0, 7], [2, 8], [4, 7], [4, 8]] = true := rfl
  have hr1_3 : restrictCNF [[0, 7], [2, 8], [3, 6], [4, 8], [0, 2, 6], [3, 4, 7]] 3 true = [[0, 7], [2, 8], [4, 8], [0, 2, 6]] := rfl
  have hn1_3 : isNormCNF [[0, 7], [2, 8], [4, 8], [0, 2, 6]] = true := rfl
  have hr0_4 : restrictCNF [[0, 7], [2, 8], [3, 6], [4, 8], [0, 2, 6], [3, 4, 7]] 4 false = [[8], [0, 7], [3, 6], [3, 7], [0, 2, 6]] := rfl
  have hn0_4 : isNormCNF [[8], [0, 7], [3, 6], [3, 7], [0, 2, 6]] = true := rfl
  have hr1_4 : restrictCNF [[0, 7], [2, 8], [3, 6], [4, 8], [0, 2, 6], [3, 4, 7]] 4 true = [[0, 7], [2, 8], [3, 6], [0, 2, 6]] := rfl
  have hn1_4 : isNormCNF [[0, 7], [2, 8], [3, 6], [0, 2, 6]] = true := rfl
  have hr0_6 : restrictCNF [[0, 7], [2, 8], [3, 6], [4, 8], [0, 2, 6], [3, 4, 7]] 6 false = [[3], [0, 2], [0, 7], [2, 8], [4, 8]] := rfl
  have hn0_6 : isNormCNF [[3], [0, 2], [0, 7], [2, 8], [4, 8]] = true := rfl
  have hr1_6 : restrictCNF [[0, 7], [2, 8], [3, 6], [4, 8], [0, 2, 6], [3, 4, 7]] 6 true = [[0, 7], [2, 8], [4, 8], [3, 4, 7]] := rfl
  have hn1_6 : isNormCNF [[0, 7], [2, 8], [4, 8], [3, 4, 7]] = true := rfl
  have hr0_7 : restrictCNF [[0, 7], [2, 8], [3, 6], [4, 8], [0, 2, 6], [3, 4, 7]] 7 false = [[0], [2, 8], [3, 4], [3, 6], [4, 8]] := rfl
  have hn0_7 : isNormCNF [[0], [2, 8], [3, 4], [3, 6], [4, 8]] = true := rfl
  have hr1_7 : restrictCNF [[0, 7], [2, 8], [3, 6], [4, 8], [0, 2, 6], [3, 4, 7]] 7 true = [[2, 8], [3, 6], [4, 8], [0, 2, 6]] := rfl
  have hn1_7 : isNormCNF [[2, 8], [3, 6], [4, 8], [0, 2, 6]] = true := rfl
  have hr0_8 : restrictCNF [[0, 7], [2, 8], [3, 6], [4, 8], [0, 2, 6], [3, 4, 7]] 8 false = [[2], [4], [0, 7], [3, 6]] := rfl
  have hn0_8 : isNormCNF [[2], [4], [0, 7], [3, 6]] = true := rfl
  have hr1_8 : restrictCNF [[0, 7], [2, 8], [3, 6], [4, 8], [0, 2, 6], [3, 4, 7]] 8 true = [[0, 7], [3, 6], [0, 2, 6], [3, 4, 7]] := rfl
  have hn1_8 : isNormCNF [[0, 7], [3, 6], [0, 2, 6], [3, 4, 7]] = true := rfl
  cnf_first_gate (vs := [0, 2, 3, 4, 6, 7, 8]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Prism_100) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Prism_100) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Prism_213) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Prism_213)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_100) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_100) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_213) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_213)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_100) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_100) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_213) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_213)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_100) (fg_km1_d2 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_100) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_213) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_213)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_100) (fg_km1_d2 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_100) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_213) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_213)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_100) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_100) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_213) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_213)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_215) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_215) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_220) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_220)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_215) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_215) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_220) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_220)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_215) (fg_km1_d2 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_215) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_220) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_220)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_215) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_215) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_220) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_220)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_215) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_215) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_220) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_220)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_173) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_173) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_221) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_221)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_173) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_173) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_221) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_221)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_173) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_173) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_221) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_221)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_173) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_173) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_221) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_221)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_223) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_223) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_211) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_211)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_223) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_223) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_211) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_211)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_223) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_223) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_211) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_211)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_225) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_225) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_226) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_226)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_225) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_225) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_226) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_226)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_228) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_228) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_229) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_229)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_Prism_231 : FcLB (evalCNF [[0, 2], [0, 7], [2, 8], [3, 5], [3, 4, 7], [4, 5, 8]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_205

theorem s_COVER_Prism_232 : FcLB (evalCNF [[2, 8], [3, 4], [3, 5, 6], [4, 5, 8]]) 7 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_127

theorem s_COVER_Prism_233 : FcLB (evalCNF [[0], [2, 8], [3, 4], [3, 5, 6], [4, 5, 8]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_232

theorem s_COVER_Prism_234 : FcLB (evalCNF [[2, 8], [0, 2, 6], [3, 5, 6], [4, 5, 8]]) 8 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_3

theorem s_COVER_Prism_235 : FcLB (evalCNF [[3, 5], [4, 5], [3, 4, 7]]) 5 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_13

theorem s_COVER_Prism_236 : FcLB (evalCNF [[4, 5], [3, 4, 7], [3, 5, 6]]) 6 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_235

theorem s_COVER_Prism_237 : FcLB (evalCNF [[0, 7], [4, 5], [3, 4, 7], [3, 5, 6]]) 7 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_236

theorem s_COVER_Prism_238 : FcLB (evalCNF [[2], [0, 7], [4, 5], [3, 4, 7], [3, 5, 6]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_237

theorem s_COVER_Prism_239 : FcLB (evalCNF [[0, 7], [0, 2, 6], [3, 4, 7], [3, 5, 6]]) 8 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_137

theorem s_COVER_Prism_240 : FcLB (evalCNF [[0, 7], [2, 8], [0, 2, 6], [3, 4, 7], [3, 5, 6], [4, 5, 8]]) 11 :=
  have hn : isNormCNF [[0, 7], [2, 8], [0, 2, 6], [3, 4, 7], [3, 5, 6], [4, 5, 8]] = true := rfl
  have hr0_0 : restrictCNF [[0, 7], [2, 8], [0, 2, 6], [3, 4, 7], [3, 5, 6], [4, 5, 8]] 0 false = [[7], [2, 6], [2, 8], [3, 5, 6], [4, 5, 8]] := rfl
  have hr1_0 : restrictCNF [[0, 7], [2, 8], [0, 2, 6], [3, 4, 7], [3, 5, 6], [4, 5, 8]] 0 true = [[2, 8], [3, 4, 7], [3, 5, 6], [4, 5, 8]] := rfl
  have hr0_2 : restrictCNF [[0, 7], [2, 8], [0, 2, 6], [3, 4, 7], [3, 5, 6], [4, 5, 8]] 2 false = [[8], [0, 6], [0, 7], [3, 4, 7], [3, 5, 6]] := rfl
  have hn0_2 : isNormCNF [[8], [0, 6], [0, 7], [3, 4, 7], [3, 5, 6]] = true := rfl
  have hr1_2 : restrictCNF [[0, 7], [2, 8], [0, 2, 6], [3, 4, 7], [3, 5, 6], [4, 5, 8]] 2 true = [[0, 7], [3, 4, 7], [3, 5, 6], [4, 5, 8]] := rfl
  have hn1_2 : isNormCNF [[0, 7], [3, 4, 7], [3, 5, 6], [4, 5, 8]] = true := rfl
  have hr0_3 : restrictCNF [[0, 7], [2, 8], [0, 2, 6], [3, 4, 7], [3, 5, 6], [4, 5, 8]] 3 false = [[0, 7], [2, 8], [4, 7], [5, 6], [0, 2, 6], [4, 5, 8]] := rfl
  have hn0_3 : isNormCNF [[0, 7], [2, 8], [4, 7], [5, 6], [0, 2, 6], [4, 5, 8]] = true := rfl
  have hr1_3 : restrictCNF [[0, 7], [2, 8], [0, 2, 6], [3, 4, 7], [3, 5, 6], [4, 5, 8]] 3 true = [[0, 7], [2, 8], [0, 2, 6], [4, 5, 8]] := rfl
  have hn1_3 : isNormCNF [[0, 7], [2, 8], [0, 2, 6], [4, 5, 8]] = true := rfl
  have hr0_4 : restrictCNF [[0, 7], [2, 8], [0, 2, 6], [3, 4, 7], [3, 5, 6], [4, 5, 8]] 4 false = [[0, 7], [2, 8], [3, 7], [5, 8], [0, 2, 6], [3, 5, 6]] := rfl
  have hn0_4 : isNormCNF [[0, 7], [2, 8], [3, 7], [5, 8], [0, 2, 6], [3, 5, 6]] = true := rfl
  have hr1_4 : restrictCNF [[0, 7], [2, 8], [0, 2, 6], [3, 4, 7], [3, 5, 6], [4, 5, 8]] 4 true = [[0, 7], [2, 8], [0, 2, 6], [3, 5, 6]] := rfl
  have hn1_4 : isNormCNF [[0, 7], [2, 8], [0, 2, 6], [3, 5, 6]] = true := rfl
  have hr0_5 : restrictCNF [[0, 7], [2, 8], [0, 2, 6], [3, 4, 7], [3, 5, 6], [4, 5, 8]] 5 false = [[0, 7], [2, 8], [3, 6], [4, 8], [0, 2, 6], [3, 4, 7]] := rfl
  have hn0_5 : isNormCNF [[0, 7], [2, 8], [3, 6], [4, 8], [0, 2, 6], [3, 4, 7]] = true := rfl
  have hr1_5 : restrictCNF [[0, 7], [2, 8], [0, 2, 6], [3, 4, 7], [3, 5, 6], [4, 5, 8]] 5 true = [[0, 7], [2, 8], [0, 2, 6], [3, 4, 7]] := rfl
  have hn1_5 : isNormCNF [[0, 7], [2, 8], [0, 2, 6], [3, 4, 7]] = true := rfl
  have hr0_6 : restrictCNF [[0, 7], [2, 8], [0, 2, 6], [3, 4, 7], [3, 5, 6], [4, 5, 8]] 6 false = [[0, 2], [0, 7], [2, 8], [3, 5], [3, 4, 7], [4, 5, 8]] := rfl
  have hn0_6 : isNormCNF [[0, 2], [0, 7], [2, 8], [3, 5], [3, 4, 7], [4, 5, 8]] = true := rfl
  have hr1_6 : restrictCNF [[0, 7], [2, 8], [0, 2, 6], [3, 4, 7], [3, 5, 6], [4, 5, 8]] 6 true = [[0, 7], [2, 8], [3, 4, 7], [4, 5, 8]] := rfl
  have hn1_6 : isNormCNF [[0, 7], [2, 8], [3, 4, 7], [4, 5, 8]] = true := rfl
  have hr0_7 : restrictCNF [[0, 7], [2, 8], [0, 2, 6], [3, 4, 7], [3, 5, 6], [4, 5, 8]] 7 false = [[0], [2, 8], [3, 4], [3, 5, 6], [4, 5, 8]] := rfl
  have hn0_7 : isNormCNF [[0], [2, 8], [3, 4], [3, 5, 6], [4, 5, 8]] = true := rfl
  have hr1_7 : restrictCNF [[0, 7], [2, 8], [0, 2, 6], [3, 4, 7], [3, 5, 6], [4, 5, 8]] 7 true = [[2, 8], [0, 2, 6], [3, 5, 6], [4, 5, 8]] := rfl
  have hn1_7 : isNormCNF [[2, 8], [0, 2, 6], [3, 5, 6], [4, 5, 8]] = true := rfl
  have hr0_8 : restrictCNF [[0, 7], [2, 8], [0, 2, 6], [3, 4, 7], [3, 5, 6], [4, 5, 8]] 8 false = [[2], [0, 7], [4, 5], [3, 4, 7], [3, 5, 6]] := rfl
  have hn0_8 : isNormCNF [[2], [0, 7], [4, 5], [3, 4, 7], [3, 5, 6]] = true := rfl
  have hr1_8 : restrictCNF [[0, 7], [2, 8], [0, 2, 6], [3, 4, 7], [3, 5, 6], [4, 5, 8]] 8 true = [[0, 7], [0, 2, 6], [3, 4, 7], [3, 5, 6]] := rfl
  have hn1_8 : isNormCNF [[0, 7], [0, 2, 6], [3, 4, 7], [3, 5, 6]] = true := rfl
  cnf_first_gate (vs := [0, 2, 3, 4, 5, 6, 7, 8]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Prism_4) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Prism_4) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Prism_133) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Prism_133)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_4) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_4) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_133) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_133)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_4) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_4) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_133) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_133)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_4) (fg_km1_d2 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_4) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_133) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_133)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_4) (fg_km1_d2 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_4) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_133) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_133)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_4) (fg_km1_d2 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_4) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_133) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_133)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_4) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_4) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_133) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_133)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_138) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_138) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_139) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_139)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_138) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_138) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_139) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_139)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_138) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_138) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_139) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_139)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_138) (fg_km1_d2 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_138) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_139) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_139)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_138) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_138) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_139) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_139)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_138) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_138) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_139) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_139)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_183) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_183) (fg_km2_d2 hn hn1_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_206) (fg_km2_d2 hn hn1_3 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_212)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_183) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_183) (fg_km2_d2 hn hn1_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_230) (fg_km3 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_183)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_183) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_183) (fg_km2_d2 hn hn1_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_231) (fg_km3 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_183)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_183) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_183) (fg_km2_d2 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_233) (fg_km2_d2 hn hn1_3 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_234)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_183) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_183) (fg_km2_d2 hn hn1_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_238) (fg_km2_d2 hn hn1_3 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_239)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_206) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_206) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_212) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_212)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_206) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_206) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_212) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_212)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_206) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_206) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_212) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_212)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_206) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_206) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_212) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_212)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_230) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_230) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_231) (fg_km3 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_230)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_230) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_230) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_233) (fg_km2_d2 hn hn1_5 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_234)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_230) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_230) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_238) (fg_km2_d2 hn hn1_5 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_239)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_231) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_231) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_233) (fg_km2_d2 hn hn1_6 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_234)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_231) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_231) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_238) (fg_km2_d2 hn hn1_6 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_239)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_233) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_233) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_234) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_234)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_Prism_241 : FcLB (evalCNF [[1, 8], [3, 4, 7], [3, 5, 6], [4, 5, 8]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_16

theorem s_COVER_Prism_242 : FcLB (evalCNF [[0, 6], [3, 4, 7], [3, 5, 6], [4, 5, 8]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_16

theorem s_COVER_Prism_243 : FcLB (evalCNF [[6], [1, 7], [1, 8], [4, 7], [4, 5, 8]]) 6 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_18

theorem s_COVER_Prism_244 : FcLB (evalCNF [[1, 8], [4, 7], [4, 5, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Prism_245 : FcLB (evalCNF [[1]]) 0 :=
  cnf_triv [[1]]

theorem s_COVER_Prism_246 : FcLB (evalCNF [[1, 8]]) 1 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_245

theorem s_COVER_Prism_247 : FcLB (evalCNF [[4], [1, 8]]) 2 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_246

theorem s_COVER_Prism_248 : FcLB (evalCNF [[1, 8], [4, 7]]) 3 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_247

theorem s_COVER_Prism_249 : FcLB (evalCNF [[5], [1, 8], [4, 7]]) 4 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_248

end FcKernel.Certs
