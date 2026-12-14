import FcKernel.CertHelpers

namespace FcKernel.Certs

theorem s_COVER_K33_0 : FcLB (evalCNF [[3, 4], [3, 6], [4, 7], [6, 7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_K33_1 : FcLB (evalCNF [[3, 6], [4, 7], [6, 7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_K33_2 : FcLB (evalCNF [[3, 6], [4, 7], [3, 4, 5], [6, 7, 8]]) 7 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_K33_0 s_COVER_K33_1

theorem s_COVER_K33_3 : FcLB (evalCNF [[2], [3, 6], [4, 7], [3, 4, 5], [6, 7, 8]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_2

theorem s_COVER_K33_4 : FcLB (evalCNF [[3, 5], [3, 6], [5, 8], [6, 7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_K33_5 : FcLB (evalCNF [[3, 6], [5, 8], [6, 7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_K33_6 : FcLB (evalCNF [[3, 6], [5, 8], [3, 4, 5], [6, 7, 8]]) 7 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_K33_4 s_COVER_K33_5

theorem s_COVER_K33_7 : FcLB (evalCNF [[3, 6], [2, 5, 8], [3, 4, 5], [6, 7, 8]]) 8 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_6

theorem s_COVER_K33_8 : FcLB (evalCNF [[1], [3, 6], [5, 8], [3, 4, 5], [6, 7, 8]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_6

theorem s_COVER_K33_9 : FcLB (evalCNF [[3, 6], [1, 4, 7], [3, 4, 5], [6, 7, 8]]) 8 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_2

theorem s_COVER_K33_10 : FcLB (evalCNF [[1, 2], [1, 4], [4, 5], [2, 5, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_K33_11 : FcLB (evalCNF [[1, 2], [4, 5], [2, 5, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_K33_12 : FcLB (evalCNF [[1, 2], [4, 5], [1, 4, 7], [2, 5, 8]]) 7 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_K33_10 s_COVER_K33_11

theorem s_COVER_K33_13 : FcLB (evalCNF [[6], [1, 2], [4, 5], [1, 4, 7], [2, 5, 8]]) 8 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_12

theorem s_COVER_K33_14 : FcLB (evalCNF [[1, 2], [1, 7], [2, 8], [6, 7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_K33_15 : FcLB (evalCNF [[1, 2], [1, 7], [6, 7]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_K33_16 : FcLB (evalCNF [[1, 2], [1, 7], [6, 7, 8]]) 5 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_15

theorem s_COVER_K33_17 : FcLB (evalCNF [[1, 2], [1, 7], [2, 5, 8], [6, 7, 8]]) 7 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_K33_14 s_COVER_K33_16

theorem s_COVER_K33_18 : FcLB (evalCNF [[1, 2], [1, 4, 7], [2, 5, 8], [6, 7, 8]]) 8 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_17

theorem s_COVER_K33_19 : FcLB (evalCNF [[3, 5], [3, 6]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_K33_20 : FcLB (evalCNF [[7], [3, 5], [3, 6]]) 3 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_19

theorem s_COVER_K33_21 : FcLB (evalCNF [[2], [7], [3, 5], [3, 6]]) 4 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_20

theorem s_COVER_K33_22 : FcLB (evalCNF [[2, 5], [3, 5], [3, 6], [6, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_K33_23 : FcLB (evalCNF [[1, 7], [3, 5], [3, 6], [6, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_K33_24 : FcLB (evalCNF [[1, 2], [1, 7], [2, 5], [6, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_K33_25 : FcLB (evalCNF [[1, 2], [1, 7], [3, 6], [6, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_K33_26 : FcLB (evalCNF [[1, 2], [1, 7], [2, 5], [3, 5]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_K33_27 : FcLB (evalCNF [[1, 2], [2, 5], [3, 5], [3, 6]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_K33_28 : FcLB (evalCNF [[3, 6], [6, 7]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_K33_29 : FcLB (evalCNF [[5], [3, 6], [6, 7]]) 3 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_28

theorem s_COVER_K33_30 : FcLB (evalCNF [[1], [5], [3, 6], [6, 7]]) 4 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_29

theorem s_COVER_K33_31 : FcLB (evalCNF [[1, 2], [1, 7]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_K33_32 : FcLB (evalCNF [[6], [1, 2], [1, 7]]) 3 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_31

theorem s_COVER_K33_33 : FcLB (evalCNF [[5], [6], [1, 2], [1, 7]]) 4 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_32

theorem s_COVER_K33_34 : FcLB (evalCNF [[1, 7], [6, 7]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_K33_35 : FcLB (evalCNF [[3], [1, 7], [6, 7]]) 3 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_34

theorem s_COVER_K33_36 : FcLB (evalCNF [[2], [3], [1, 7], [6, 7]]) 4 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_35

theorem s_COVER_K33_37 : FcLB (evalCNF [[1, 2], [2, 5]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_K33_38 : FcLB (evalCNF [[7], [1, 2], [2, 5]]) 3 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_37

theorem s_COVER_K33_39 : FcLB (evalCNF [[3], [7], [1, 2], [2, 5]]) 4 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_38

theorem s_COVER_K33_40 : FcLB (evalCNF [[1, 2], [1, 7], [2, 5], [3, 5], [3, 6], [6, 7]]) 8 :=
  have hn : isNormCNF [[1, 2], [1, 7], [2, 5], [3, 5], [3, 6], [6, 7]] = true := rfl
  have hr0_1 : restrictCNF [[1, 2], [1, 7], [2, 5], [3, 5], [3, 6], [6, 7]] 1 false = [[2], [7], [3, 5], [3, 6]] := rfl
  have hn0_1 : isNormCNF [[2], [7], [3, 5], [3, 6]] = true := rfl
  have hr1_1 : restrictCNF [[1, 2], [1, 7], [2, 5], [3, 5], [3, 6], [6, 7]] 1 true = [[2, 5], [3, 5], [3, 6], [6, 7]] := rfl
  have hr0_2 : restrictCNF [[1, 2], [1, 7], [2, 5], [3, 5], [3, 6], [6, 7]] 2 false = [[1], [5], [3, 6], [6, 7]] := rfl
  have hn0_2 : isNormCNF [[1], [5], [3, 6], [6, 7]] = true := rfl
  have hr1_2 : restrictCNF [[1, 2], [1, 7], [2, 5], [3, 5], [3, 6], [6, 7]] 2 true = [[1, 7], [3, 5], [3, 6], [6, 7]] := rfl
  have hn1_2 : isNormCNF [[1, 7], [3, 5], [3, 6], [6, 7]] = true := rfl
  have hr0_3 : restrictCNF [[1, 2], [1, 7], [2, 5], [3, 5], [3, 6], [6, 7]] 3 false = [[5], [6], [1, 2], [1, 7]] := rfl
  have hn0_3 : isNormCNF [[5], [6], [1, 2], [1, 7]] = true := rfl
  have hr1_3 : restrictCNF [[1, 2], [1, 7], [2, 5], [3, 5], [3, 6], [6, 7]] 3 true = [[1, 2], [1, 7], [2, 5], [6, 7]] := rfl
  have hn1_3 : isNormCNF [[1, 2], [1, 7], [2, 5], [6, 7]] = true := rfl
  have hr0_5 : restrictCNF [[1, 2], [1, 7], [2, 5], [3, 5], [3, 6], [6, 7]] 5 false = [[2], [3], [1, 7], [6, 7]] := rfl
  have hn0_5 : isNormCNF [[2], [3], [1, 7], [6, 7]] = true := rfl
  have hr1_5 : restrictCNF [[1, 2], [1, 7], [2, 5], [3, 5], [3, 6], [6, 7]] 5 true = [[1, 2], [1, 7], [3, 6], [6, 7]] := rfl
  have hn1_5 : isNormCNF [[1, 2], [1, 7], [3, 6], [6, 7]] = true := rfl
  have hr0_6 : restrictCNF [[1, 2], [1, 7], [2, 5], [3, 5], [3, 6], [6, 7]] 6 false = [[3], [7], [1, 2], [2, 5]] := rfl
  have hn0_6 : isNormCNF [[3], [7], [1, 2], [2, 5]] = true := rfl
  have hr1_6 : restrictCNF [[1, 2], [1, 7], [2, 5], [3, 5], [3, 6], [6, 7]] 6 true = [[1, 2], [1, 7], [2, 5], [3, 5]] := rfl
  have hn1_6 : isNormCNF [[1, 2], [1, 7], [2, 5], [3, 5]] = true := rfl
  have hr0_7 : restrictCNF [[1, 2], [1, 7], [2, 5], [3, 5], [3, 6], [6, 7]] 7 false = [[1], [6], [2, 5], [3, 5]] := rfl
  have hn0_7 : isNormCNF [[1], [6], [2, 5], [3, 5]] = true := rfl
  have hr1_7 : restrictCNF [[1, 2], [1, 7], [2, 5], [3, 5], [3, 6], [6, 7]] 7 true = [[1, 2], [2, 5], [3, 5], [3, 6]] := rfl
  have hn1_7 : isNormCNF [[1, 2], [2, 5], [3, 5], [3, 6]] = true := rfl
  cnf_first_gate (vs := [1, 2, 3, 5, 6, 7]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_2 hr0_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_K33_21 rfl (le_of_ble rfl) s_COVER_K33_22) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_K33_23) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_K33_22) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_K33_22)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_K33_21 rfl (le_of_ble rfl) s_COVER_K33_22) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_K33_24) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_K33_22) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_K33_22)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K33_21 rfl (le_of_ble rfl) s_COVER_K33_22) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K33_25) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K33_22) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K33_22)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_K33_21 rfl (le_of_ble rfl) s_COVER_K33_22) (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_K33_26) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_K33_22) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_K33_22)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_K33_21 rfl (le_of_ble rfl) s_COVER_K33_22) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_K33_27) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_K33_22) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_K33_22)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_K33_30 rfl (le_of_ble rfl) s_COVER_K33_23) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_K33_24) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_K33_23) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_K33_23)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K33_30 rfl (le_of_ble rfl) s_COVER_K33_23) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K33_25) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K33_23) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K33_23)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_K33_30 rfl (le_of_ble rfl) s_COVER_K33_23) (fg_km2_d2 hn hn0_2 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_K33_26) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_K33_23) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_K33_23)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_K33_30 rfl (le_of_ble rfl) s_COVER_K33_23) (fg_km2_d2 hn hn0_2 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_K33_27) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_K33_23) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_K33_23)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K33_33 rfl (le_of_ble rfl) s_COVER_K33_24) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K33_25) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K33_24) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K33_24)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_K33_33 rfl (le_of_ble rfl) s_COVER_K33_24) (fg_km2_d2 hn hn0_3 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_K33_26) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_K33_24) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_K33_24)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_K33_33 rfl (le_of_ble rfl) s_COVER_K33_24) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_K33_27) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_K33_24) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_K33_24)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_K33_36 rfl (le_of_ble rfl) s_COVER_K33_25) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_K33_26) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_K33_25) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_K33_25)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_K33_36 rfl (le_of_ble rfl) s_COVER_K33_25) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_K33_27) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_K33_25) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_K33_25)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_K33_39 rfl (le_of_ble rfl) s_COVER_K33_26) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_K33_27) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_K33_26) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_K33_26)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_COVER_K33_41 : FcLB (evalCNF [[1, 2], [1, 7], [3, 5], [3, 6], [2, 5, 8], [6, 7, 8]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_40

theorem s_COVER_K33_42 : FcLB (evalCNF [[3, 6], [6, 8]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_K33_43 : FcLB (evalCNF [[4], [3, 6], [6, 8]]) 3 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_42

theorem s_COVER_K33_44 : FcLB (evalCNF [[2], [4], [3, 6], [6, 8]]) 4 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_43

theorem s_COVER_K33_45 : FcLB (evalCNF [[2, 8], [3, 4], [3, 6], [6, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_K33_46 : FcLB (evalCNF [[1, 4], [3, 4], [3, 6], [6, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_K33_47 : FcLB (evalCNF [[1, 2], [1, 4], [2, 8], [6, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_K33_48 : FcLB (evalCNF [[1, 2], [2, 8], [3, 6], [6, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_K33_49 : FcLB (evalCNF [[1, 2], [1, 4], [2, 8], [3, 4]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_K33_50 : FcLB (evalCNF [[1, 2], [1, 4], [3, 4], [3, 6]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_K33_51 : FcLB (evalCNF [[3, 4], [3, 6]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_K33_52 : FcLB (evalCNF [[8], [3, 4], [3, 6]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_51

theorem s_COVER_K33_53 : FcLB (evalCNF [[1], [8], [3, 4], [3, 6]]) 4 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_52

theorem s_COVER_K33_54 : FcLB (evalCNF [[1, 2], [2, 8]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_K33_55 : FcLB (evalCNF [[6], [1, 2], [2, 8]]) 3 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_54

theorem s_COVER_K33_56 : FcLB (evalCNF [[4], [6], [1, 2], [2, 8]]) 4 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_55

theorem s_COVER_K33_57 : FcLB (evalCNF [[2, 8], [6, 8]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_K33_58 : FcLB (evalCNF [[3], [2, 8], [6, 8]]) 3 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_57

theorem s_COVER_K33_59 : FcLB (evalCNF [[1], [3], [2, 8], [6, 8]]) 4 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_58

theorem s_COVER_K33_60 : FcLB (evalCNF [[1, 2], [1, 4]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_K33_61 : FcLB (evalCNF [[8], [1, 2], [1, 4]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_60

theorem s_COVER_K33_62 : FcLB (evalCNF [[3], [8], [1, 2], [1, 4]]) 4 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_61

theorem s_COVER_K33_63 : FcLB (evalCNF [[1, 2], [1, 4], [2, 8], [3, 4], [3, 6], [6, 8]]) 8 :=
  have hn : isNormCNF [[1, 2], [1, 4], [2, 8], [3, 4], [3, 6], [6, 8]] = true := rfl
  have hr0_1 : restrictCNF [[1, 2], [1, 4], [2, 8], [3, 4], [3, 6], [6, 8]] 1 false = [[2], [4], [3, 6], [6, 8]] := rfl
  have hn0_1 : isNormCNF [[2], [4], [3, 6], [6, 8]] = true := rfl
  have hr1_1 : restrictCNF [[1, 2], [1, 4], [2, 8], [3, 4], [3, 6], [6, 8]] 1 true = [[2, 8], [3, 4], [3, 6], [6, 8]] := rfl
  have hr0_2 : restrictCNF [[1, 2], [1, 4], [2, 8], [3, 4], [3, 6], [6, 8]] 2 false = [[1], [8], [3, 4], [3, 6]] := rfl
  have hn0_2 : isNormCNF [[1], [8], [3, 4], [3, 6]] = true := rfl
  have hr1_2 : restrictCNF [[1, 2], [1, 4], [2, 8], [3, 4], [3, 6], [6, 8]] 2 true = [[1, 4], [3, 4], [3, 6], [6, 8]] := rfl
  have hn1_2 : isNormCNF [[1, 4], [3, 4], [3, 6], [6, 8]] = true := rfl
  have hr0_3 : restrictCNF [[1, 2], [1, 4], [2, 8], [3, 4], [3, 6], [6, 8]] 3 false = [[4], [6], [1, 2], [2, 8]] := rfl
  have hn0_3 : isNormCNF [[4], [6], [1, 2], [2, 8]] = true := rfl
  have hr1_3 : restrictCNF [[1, 2], [1, 4], [2, 8], [3, 4], [3, 6], [6, 8]] 3 true = [[1, 2], [1, 4], [2, 8], [6, 8]] := rfl
  have hn1_3 : isNormCNF [[1, 2], [1, 4], [2, 8], [6, 8]] = true := rfl
  have hr0_4 : restrictCNF [[1, 2], [1, 4], [2, 8], [3, 4], [3, 6], [6, 8]] 4 false = [[1], [3], [2, 8], [6, 8]] := rfl
  have hn0_4 : isNormCNF [[1], [3], [2, 8], [6, 8]] = true := rfl
  have hr1_4 : restrictCNF [[1, 2], [1, 4], [2, 8], [3, 4], [3, 6], [6, 8]] 4 true = [[1, 2], [2, 8], [3, 6], [6, 8]] := rfl
  have hn1_4 : isNormCNF [[1, 2], [2, 8], [3, 6], [6, 8]] = true := rfl
  have hr0_6 : restrictCNF [[1, 2], [1, 4], [2, 8], [3, 4], [3, 6], [6, 8]] 6 false = [[3], [8], [1, 2], [1, 4]] := rfl
  have hn0_6 : isNormCNF [[3], [8], [1, 2], [1, 4]] = true := rfl
  have hr1_6 : restrictCNF [[1, 2], [1, 4], [2, 8], [3, 4], [3, 6], [6, 8]] 6 true = [[1, 2], [1, 4], [2, 8], [3, 4]] := rfl
  have hn1_6 : isNormCNF [[1, 2], [1, 4], [2, 8], [3, 4]] = true := rfl
  have hr0_8 : restrictCNF [[1, 2], [1, 4], [2, 8], [3, 4], [3, 6], [6, 8]] 8 false = [[2], [6], [1, 4], [3, 4]] := rfl
  have hn0_8 : isNormCNF [[2], [6], [1, 4], [3, 4]] = true := rfl
  have hr1_8 : restrictCNF [[1, 2], [1, 4], [2, 8], [3, 4], [3, 6], [6, 8]] 8 true = [[1, 2], [1, 4], [3, 4], [3, 6]] := rfl
  have hn1_8 : isNormCNF [[1, 2], [1, 4], [3, 4], [3, 6]] = true := rfl
  cnf_first_gate (vs := [1, 2, 3, 4, 6, 8]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_2 hr0_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_K33_44 rfl (le_of_ble rfl) s_COVER_K33_45) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_K33_46) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_K33_45) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_K33_45)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_K33_44 rfl (le_of_ble rfl) s_COVER_K33_45) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_K33_47) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_K33_45) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_K33_45)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_K33_44 rfl (le_of_ble rfl) s_COVER_K33_45) (fg_km2_d2 hn hn0_1 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_K33_48) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_K33_45) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_K33_45)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_K33_44 rfl (le_of_ble rfl) s_COVER_K33_45) (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_K33_49) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_K33_45) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_K33_45)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_K33_44 rfl (le_of_ble rfl) s_COVER_K33_45) (fg_km2_d2 hn hn0_1 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_K33_50) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_K33_45) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_K33_45)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_K33_53 rfl (le_of_ble rfl) s_COVER_K33_46) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_K33_47) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_K33_46) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_K33_46)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_K33_53 rfl (le_of_ble rfl) s_COVER_K33_46) (fg_km2_d2 hn hn0_2 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_K33_48) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_K33_46) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_K33_46)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_K33_53 rfl (le_of_ble rfl) s_COVER_K33_46) (fg_km2_d2 hn hn0_2 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_K33_49) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_K33_46) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_K33_46)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_K33_53 rfl (le_of_ble rfl) s_COVER_K33_46) (fg_km2_d2 hn hn0_2 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_K33_50) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_K33_46) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_K33_46)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_K33_56 rfl (le_of_ble rfl) s_COVER_K33_47) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_K33_48) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_K33_47) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_K33_47)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_K33_56 rfl (le_of_ble rfl) s_COVER_K33_47) (fg_km2_d2 hn hn0_3 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_K33_49) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_K33_47) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_K33_47)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_K33_56 rfl (le_of_ble rfl) s_COVER_K33_47) (fg_km2_d2 hn hn0_3 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_K33_50) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_K33_47) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_K33_47)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_K33_59 rfl (le_of_ble rfl) s_COVER_K33_48) (fg_km2_d2 hn hn0_4 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_K33_49) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_K33_48) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_K33_48)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_K33_59 rfl (le_of_ble rfl) s_COVER_K33_48) (fg_km2_d2 hn hn0_4 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_K33_50) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_K33_48) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_K33_48)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_K33_62 rfl (le_of_ble rfl) s_COVER_K33_49) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_K33_50) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_K33_49) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_K33_49)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_COVER_K33_64 : FcLB (evalCNF [[1, 2], [2, 8], [3, 4], [3, 6], [1, 4, 7], [6, 7, 8]]) 9 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_63

theorem s_COVER_K33_65 : FcLB (evalCNF [[1, 2], [1, 7], [7, 8], [2, 5, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_K33_66 : FcLB (evalCNF [[1, 2], [7, 8], [2, 5, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_K33_67 : FcLB (evalCNF [[1, 2], [7, 8], [1, 4, 7], [2, 5, 8]]) 7 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_K33_65 s_COVER_K33_66

theorem s_COVER_K33_68 : FcLB (evalCNF [[3], [1, 2], [7, 8], [1, 4, 7], [2, 5, 8]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_67

theorem s_COVER_K33_69 : FcLB (evalCNF [[1, 2], [1, 4, 7], [2, 5, 8], [3, 4, 5]]) 8 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_12

theorem s_COVER_K33_70 : FcLB (evalCNF [[1, 2], [1, 4], [3, 6], [6, 8], [2, 5, 8], [3, 4, 5]]) 9 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_63

theorem s_COVER_K33_71 : FcLB (evalCNF [[1, 2], [2, 5], [3, 6], [6, 7], [1, 4, 7], [3, 4, 5]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_40

theorem s_COVER_K33_72 : FcLB (evalCNF [[1, 2], [3, 6], [1, 4, 7], [2, 5, 8], [3, 4, 5], [6, 7, 8]]) 11 :=
  have hn : isNormCNF [[1, 2], [3, 6], [1, 4, 7], [2, 5, 8], [3, 4, 5], [6, 7, 8]] = true := rfl
  have hr0_1 : restrictCNF [[1, 2], [3, 6], [1, 4, 7], [2, 5, 8], [3, 4, 5], [6, 7, 8]] 1 false = [[2], [3, 6], [4, 7], [3, 4, 5], [6, 7, 8]] := rfl
  have hr1_1 : restrictCNF [[1, 2], [3, 6], [1, 4, 7], [2, 5, 8], [3, 4, 5], [6, 7, 8]] 1 true = [[3, 6], [2, 5, 8], [3, 4, 5], [6, 7, 8]] := rfl
  have hr0_2 : restrictCNF [[1, 2], [3, 6], [1, 4, 7], [2, 5, 8], [3, 4, 5], [6, 7, 8]] 2 false = [[1], [3, 6], [5, 8], [3, 4, 5], [6, 7, 8]] := rfl
  have hn0_2 : isNormCNF [[1], [3, 6], [5, 8], [3, 4, 5], [6, 7, 8]] = true := rfl
  have hr1_2 : restrictCNF [[1, 2], [3, 6], [1, 4, 7], [2, 5, 8], [3, 4, 5], [6, 7, 8]] 2 true = [[3, 6], [1, 4, 7], [3, 4, 5], [6, 7, 8]] := rfl
  have hn1_2 : isNormCNF [[3, 6], [1, 4, 7], [3, 4, 5], [6, 7, 8]] = true := rfl
  have hr0_3 : restrictCNF [[1, 2], [3, 6], [1, 4, 7], [2, 5, 8], [3, 4, 5], [6, 7, 8]] 3 false = [[6], [1, 2], [4, 5], [1, 4, 7], [2, 5, 8]] := rfl
  have hn0_3 : isNormCNF [[6], [1, 2], [4, 5], [1, 4, 7], [2, 5, 8]] = true := rfl
  have hr1_3 : restrictCNF [[1, 2], [3, 6], [1, 4, 7], [2, 5, 8], [3, 4, 5], [6, 7, 8]] 3 true = [[1, 2], [1, 4, 7], [2, 5, 8], [6, 7, 8]] := rfl
  have hn1_3 : isNormCNF [[1, 2], [1, 4, 7], [2, 5, 8], [6, 7, 8]] = true := rfl
  have hr0_4 : restrictCNF [[1, 2], [3, 6], [1, 4, 7], [2, 5, 8], [3, 4, 5], [6, 7, 8]] 4 false = [[1, 2], [1, 7], [3, 5], [3, 6], [2, 5, 8], [6, 7, 8]] := rfl
  have hn0_4 : isNormCNF [[1, 2], [1, 7], [3, 5], [3, 6], [2, 5, 8], [6, 7, 8]] = true := rfl
  have hr1_4 : restrictCNF [[1, 2], [3, 6], [1, 4, 7], [2, 5, 8], [3, 4, 5], [6, 7, 8]] 4 true = [[1, 2], [3, 6], [2, 5, 8], [6, 7, 8]] := rfl
  have hn1_4 : isNormCNF [[1, 2], [3, 6], [2, 5, 8], [6, 7, 8]] = true := rfl
  have hr0_5 : restrictCNF [[1, 2], [3, 6], [1, 4, 7], [2, 5, 8], [3, 4, 5], [6, 7, 8]] 5 false = [[1, 2], [2, 8], [3, 4], [3, 6], [1, 4, 7], [6, 7, 8]] := rfl
  have hn0_5 : isNormCNF [[1, 2], [2, 8], [3, 4], [3, 6], [1, 4, 7], [6, 7, 8]] = true := rfl
  have hr1_5 : restrictCNF [[1, 2], [3, 6], [1, 4, 7], [2, 5, 8], [3, 4, 5], [6, 7, 8]] 5 true = [[1, 2], [3, 6], [1, 4, 7], [6, 7, 8]] := rfl
  have hn1_5 : isNormCNF [[1, 2], [3, 6], [1, 4, 7], [6, 7, 8]] = true := rfl
  have hr0_6 : restrictCNF [[1, 2], [3, 6], [1, 4, 7], [2, 5, 8], [3, 4, 5], [6, 7, 8]] 6 false = [[3], [1, 2], [7, 8], [1, 4, 7], [2, 5, 8]] := rfl
  have hn0_6 : isNormCNF [[3], [1, 2], [7, 8], [1, 4, 7], [2, 5, 8]] = true := rfl
  have hr1_6 : restrictCNF [[1, 2], [3, 6], [1, 4, 7], [2, 5, 8], [3, 4, 5], [6, 7, 8]] 6 true = [[1, 2], [1, 4, 7], [2, 5, 8], [3, 4, 5]] := rfl
  have hn1_6 : isNormCNF [[1, 2], [1, 4, 7], [2, 5, 8], [3, 4, 5]] = true := rfl
  have hr0_7 : restrictCNF [[1, 2], [3, 6], [1, 4, 7], [2, 5, 8], [3, 4, 5], [6, 7, 8]] 7 false = [[1, 2], [1, 4], [3, 6], [6, 8], [2, 5, 8], [3, 4, 5]] := rfl
  have hn0_7 : isNormCNF [[1, 2], [1, 4], [3, 6], [6, 8], [2, 5, 8], [3, 4, 5]] = true := rfl
  have hr1_7 : restrictCNF [[1, 2], [3, 6], [1, 4, 7], [2, 5, 8], [3, 4, 5], [6, 7, 8]] 7 true = [[1, 2], [3, 6], [2, 5, 8], [3, 4, 5]] := rfl
  have hn1_7 : isNormCNF [[1, 2], [3, 6], [2, 5, 8], [3, 4, 5]] = true := rfl
  have hr0_8 : restrictCNF [[1, 2], [3, 6], [1, 4, 7], [2, 5, 8], [3, 4, 5], [6, 7, 8]] 8 false = [[1, 2], [2, 5], [3, 6], [6, 7], [1, 4, 7], [3, 4, 5]] := rfl
  have hn0_8 : isNormCNF [[1, 2], [2, 5], [3, 6], [6, 7], [1, 4, 7], [3, 4, 5]] = true := rfl
  have hr1_8 : restrictCNF [[1, 2], [3, 6], [1, 4, 7], [2, 5, 8], [3, 4, 5], [6, 7, 8]] 8 true = [[1, 2], [3, 6], [1, 4, 7], [3, 4, 5]] := rfl
  have hn1_8 : isNormCNF [[1, 2], [3, 6], [1, 4, 7], [3, 4, 5]] = true := rfl
  cnf_first_gate (vs := [1, 2, 3, 4, 5, 6, 7, 8]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_K33_3) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_K33_3) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_K33_7) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_K33_7)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_K33_3) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_K33_3) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_K33_7) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_K33_7)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_K33_3) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_K33_3) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_K33_7) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_K33_7)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K33_3) (fg_km1_d2 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K33_3) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K33_7) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K33_7)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_K33_3) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_K33_3) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_K33_7) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_K33_7)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_K33_3) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_K33_3) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_K33_7) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_K33_7)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_K33_3) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_K33_3) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_K33_7) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_K33_7)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_K33_8) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_K33_8) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_K33_9) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_K33_9)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_K33_8) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_K33_8) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_K33_9) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_K33_9)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K33_8) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K33_8) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K33_9) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K33_9)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_K33_8) (fg_km1_d2 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_K33_8) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_K33_9) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_K33_9)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_K33_8) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_K33_8) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_K33_9) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_K33_9)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_K33_8) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_K33_8) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_K33_9) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_K33_9)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_K33_13) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_K33_13) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_K33_18) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_K33_18)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K33_13) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K33_13) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K33_18) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K33_18)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_K33_13) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_K33_13) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_K33_18) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_K33_18)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_K33_13) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_K33_13) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_K33_18) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_K33_18)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_K33_13) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_K33_13) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_K33_18) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_K33_18)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K33_41) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K33_41) (fg_km2_d2 hn hn1_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K33_64) (fg_km3 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K33_41)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_K33_41) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_K33_41) (fg_km2_d2 hn hn1_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_K33_68) (fg_km2_d2 hn hn1_4 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_K33_69)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_K33_41) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_K33_41) (fg_km2_d2 hn hn1_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_K33_70) (fg_km3 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_K33_41)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_K33_41) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_K33_41) (fg_km2_d2 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_K33_71) (fg_km3 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_K33_41)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_K33_64) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_K33_64) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_K33_68) (fg_km2_d2 hn hn1_5 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_K33_69)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_K33_64) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_K33_64) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_K33_70) (fg_km3 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_K33_64)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_K33_64) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_K33_64) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_K33_71) (fg_km3 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_K33_64)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_K33_68) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_K33_68) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_K33_69) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_K33_69)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_K33_68) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_K33_68) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_K33_69) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_K33_69)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_K33_70) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_K33_70) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_K33_71) (fg_km3 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_K33_70)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_K33_73 : FcLB (evalCNF [[4, 5], [4, 7], [5, 8], [6, 7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_K33_74 : FcLB (evalCNF [[4, 7], [5, 8], [6, 7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_K33_75 : FcLB (evalCNF [[4, 7], [5, 8], [3, 4, 5], [6, 7, 8]]) 7 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_K33_73 s_COVER_K33_74

theorem s_COVER_K33_76 : FcLB (evalCNF [[4, 7], [2, 5, 8], [3, 4, 5], [6, 7, 8]]) 8 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_75

theorem s_COVER_K33_77 : FcLB (evalCNF [[0], [4, 7], [5, 8], [3, 4, 5], [6, 7, 8]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_75

theorem s_COVER_K33_78 : FcLB (evalCNF [[4, 7], [0, 3, 6], [3, 4, 5], [6, 7, 8]]) 8 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_2

theorem s_COVER_K33_79 : FcLB (evalCNF [[4, 5], [4, 7]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_K33_80 : FcLB (evalCNF [[6], [4, 5], [4, 7]]) 3 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_79

theorem s_COVER_K33_81 : FcLB (evalCNF [[2], [6], [4, 5], [4, 7]]) 4 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_80

theorem s_COVER_K33_82 : FcLB (evalCNF [[2, 5], [4, 5], [4, 7], [6, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_K33_83 : FcLB (evalCNF [[0, 6], [4, 5], [4, 7], [6, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_K33_84 : FcLB (evalCNF [[0, 2], [0, 6], [2, 5], [6, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_K33_85 : FcLB (evalCNF [[0, 2], [0, 6], [4, 7], [6, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_K33_86 : FcLB (evalCNF [[0, 2], [2, 5], [4, 5], [4, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_K33_87 : FcLB (evalCNF [[0, 2], [0, 6], [2, 5], [4, 5]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_K33_88 : FcLB (evalCNF [[4, 7], [6, 7]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_K33_89 : FcLB (evalCNF [[5], [4, 7], [6, 7]]) 3 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_88

theorem s_COVER_K33_90 : FcLB (evalCNF [[0], [5], [4, 7], [6, 7]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_89

theorem s_COVER_K33_91 : FcLB (evalCNF [[0, 2], [0, 6]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_K33_92 : FcLB (evalCNF [[7], [0, 2], [0, 6]]) 3 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_91

theorem s_COVER_K33_93 : FcLB (evalCNF [[5], [7], [0, 2], [0, 6]]) 4 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_92

theorem s_COVER_K33_94 : FcLB (evalCNF [[0, 6], [6, 7]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_K33_95 : FcLB (evalCNF [[4], [0, 6], [6, 7]]) 3 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_94

theorem s_COVER_K33_96 : FcLB (evalCNF [[2], [4], [0, 6], [6, 7]]) 4 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_95

theorem s_COVER_K33_97 : FcLB (evalCNF [[2, 5], [4, 5]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_K33_98 : FcLB (evalCNF [[7], [2, 5], [4, 5]]) 3 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_97

theorem s_COVER_K33_99 : FcLB (evalCNF [[0], [7], [2, 5], [4, 5]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_98

theorem s_COVER_K33_100 : FcLB (evalCNF [[0, 2], [0, 6], [2, 5], [4, 5], [4, 7], [6, 7]]) 8 :=
  have hn : isNormCNF [[0, 2], [0, 6], [2, 5], [4, 5], [4, 7], [6, 7]] = true := rfl
  have hr0_0 : restrictCNF [[0, 2], [0, 6], [2, 5], [4, 5], [4, 7], [6, 7]] 0 false = [[2], [6], [4, 5], [4, 7]] := rfl
  have hn0_0 : isNormCNF [[2], [6], [4, 5], [4, 7]] = true := rfl
  have hr1_0 : restrictCNF [[0, 2], [0, 6], [2, 5], [4, 5], [4, 7], [6, 7]] 0 true = [[2, 5], [4, 5], [4, 7], [6, 7]] := rfl
  have hr0_2 : restrictCNF [[0, 2], [0, 6], [2, 5], [4, 5], [4, 7], [6, 7]] 2 false = [[0], [5], [4, 7], [6, 7]] := rfl
  have hn0_2 : isNormCNF [[0], [5], [4, 7], [6, 7]] = true := rfl
  have hr1_2 : restrictCNF [[0, 2], [0, 6], [2, 5], [4, 5], [4, 7], [6, 7]] 2 true = [[0, 6], [4, 5], [4, 7], [6, 7]] := rfl
  have hn1_2 : isNormCNF [[0, 6], [4, 5], [4, 7], [6, 7]] = true := rfl
  have hr0_4 : restrictCNF [[0, 2], [0, 6], [2, 5], [4, 5], [4, 7], [6, 7]] 4 false = [[5], [7], [0, 2], [0, 6]] := rfl
  have hn0_4 : isNormCNF [[5], [7], [0, 2], [0, 6]] = true := rfl
  have hr1_4 : restrictCNF [[0, 2], [0, 6], [2, 5], [4, 5], [4, 7], [6, 7]] 4 true = [[0, 2], [0, 6], [2, 5], [6, 7]] := rfl
  have hn1_4 : isNormCNF [[0, 2], [0, 6], [2, 5], [6, 7]] = true := rfl
  have hr0_5 : restrictCNF [[0, 2], [0, 6], [2, 5], [4, 5], [4, 7], [6, 7]] 5 false = [[2], [4], [0, 6], [6, 7]] := rfl
  have hn0_5 : isNormCNF [[2], [4], [0, 6], [6, 7]] = true := rfl
  have hr1_5 : restrictCNF [[0, 2], [0, 6], [2, 5], [4, 5], [4, 7], [6, 7]] 5 true = [[0, 2], [0, 6], [4, 7], [6, 7]] := rfl
  have hn1_5 : isNormCNF [[0, 2], [0, 6], [4, 7], [6, 7]] = true := rfl
  have hr0_6 : restrictCNF [[0, 2], [0, 6], [2, 5], [4, 5], [4, 7], [6, 7]] 6 false = [[0], [7], [2, 5], [4, 5]] := rfl
  have hn0_6 : isNormCNF [[0], [7], [2, 5], [4, 5]] = true := rfl
  have hr1_6 : restrictCNF [[0, 2], [0, 6], [2, 5], [4, 5], [4, 7], [6, 7]] 6 true = [[0, 2], [2, 5], [4, 5], [4, 7]] := rfl
  have hn1_6 : isNormCNF [[0, 2], [2, 5], [4, 5], [4, 7]] = true := rfl
  have hr0_7 : restrictCNF [[0, 2], [0, 6], [2, 5], [4, 5], [4, 7], [6, 7]] 7 false = [[4], [6], [0, 2], [2, 5]] := rfl
  have hn0_7 : isNormCNF [[4], [6], [0, 2], [2, 5]] = true := rfl
  have hr1_7 : restrictCNF [[0, 2], [0, 6], [2, 5], [4, 5], [4, 7], [6, 7]] 7 true = [[0, 2], [0, 6], [2, 5], [4, 5]] := rfl
  have hn1_7 : isNormCNF [[0, 2], [0, 6], [2, 5], [4, 5]] = true := rfl
  cnf_first_gate (vs := [0, 2, 4, 5, 6, 7]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_2 hr0_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_K33_81 rfl (le_of_ble rfl) s_COVER_K33_82) (fg_km2_d2 hn hn0_0 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_K33_83) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_K33_82) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_K33_82)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_K33_81 rfl (le_of_ble rfl) s_COVER_K33_82) (fg_km2_d2 hn hn0_0 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_K33_84) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_K33_82) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_K33_82)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K33_81 rfl (le_of_ble rfl) s_COVER_K33_82) (fg_km2_d2 hn hn0_0 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K33_85) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K33_82) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K33_82)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_K33_81 rfl (le_of_ble rfl) s_COVER_K33_82) (fg_km2_d2 hn hn0_0 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_K33_86) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_K33_82) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_K33_82)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_K33_81 rfl (le_of_ble rfl) s_COVER_K33_82) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_K33_87) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_K33_82) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_K33_82)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_K33_90 rfl (le_of_ble rfl) s_COVER_K33_83) (fg_km2_d2 hn hn0_2 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_K33_84) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_K33_83) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_K33_83)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K33_90 rfl (le_of_ble rfl) s_COVER_K33_83) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K33_85) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K33_83) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K33_83)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_K33_90 rfl (le_of_ble rfl) s_COVER_K33_83) (fg_km2_d2 hn hn0_2 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_K33_86) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_K33_83) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_K33_83)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_K33_90 rfl (le_of_ble rfl) s_COVER_K33_83) (fg_km2_d2 hn hn0_2 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_K33_87) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_K33_83) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_K33_83)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K33_93 rfl (le_of_ble rfl) s_COVER_K33_84) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K33_85) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K33_84) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K33_84)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_K33_93 rfl (le_of_ble rfl) s_COVER_K33_84) (fg_km2_d2 hn hn0_4 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_K33_86) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_K33_84) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_K33_84)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_K33_93 rfl (le_of_ble rfl) s_COVER_K33_84) (fg_km2_d2 hn hn0_4 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_K33_87) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_K33_84) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_K33_84)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_K33_96 rfl (le_of_ble rfl) s_COVER_K33_85) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_K33_86) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_K33_85) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_K33_85)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_K33_96 rfl (le_of_ble rfl) s_COVER_K33_85) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_K33_87) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_K33_85) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_K33_85)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_K33_99 rfl (le_of_ble rfl) s_COVER_K33_86) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_K33_87) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_K33_86) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_K33_86)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_COVER_K33_101 : FcLB (evalCNF [[0, 2], [0, 6], [4, 5], [4, 7], [2, 5, 8], [6, 7, 8]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_100

theorem s_COVER_K33_102 : FcLB (evalCNF [[0, 2], [0, 3], [3, 5], [2, 5, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_K33_103 : FcLB (evalCNF [[0, 2], [3, 5], [2, 5, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_K33_104 : FcLB (evalCNF [[0, 2], [3, 5], [0, 3, 6], [2, 5, 8]]) 7 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_K33_102 s_COVER_K33_103

theorem s_COVER_K33_105 : FcLB (evalCNF [[7], [0, 2], [3, 5], [0, 3, 6], [2, 5, 8]]) 8 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_104

theorem s_COVER_K33_106 : FcLB (evalCNF [[0, 2], [0, 6], [2, 8], [6, 7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_K33_107 : FcLB (evalCNF [[0, 2], [0, 6], [6, 7]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_K33_108 : FcLB (evalCNF [[0, 2], [0, 6], [6, 7, 8]]) 5 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_107

theorem s_COVER_K33_109 : FcLB (evalCNF [[0, 2], [0, 6], [2, 5, 8], [6, 7, 8]]) 7 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_K33_106 s_COVER_K33_108

theorem s_COVER_K33_110 : FcLB (evalCNF [[0, 2], [0, 3, 6], [2, 5, 8], [6, 7, 8]]) 8 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_109

theorem s_COVER_K33_111 : FcLB (evalCNF [[4, 7], [7, 8]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_K33_112 : FcLB (evalCNF [[3], [4, 7], [7, 8]]) 3 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_111

theorem s_COVER_K33_113 : FcLB (evalCNF [[2], [3], [4, 7], [7, 8]]) 4 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_112

theorem s_COVER_K33_114 : FcLB (evalCNF [[2, 8], [3, 4], [4, 7], [7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_K33_115 : FcLB (evalCNF [[0, 3], [3, 4], [4, 7], [7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_K33_116 : FcLB (evalCNF [[0, 2], [2, 8], [4, 7], [7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_K33_117 : FcLB (evalCNF [[0, 2], [0, 3], [2, 8], [7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_K33_118 : FcLB (evalCNF [[0, 2], [0, 3], [2, 8], [3, 4]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_K33_119 : FcLB (evalCNF [[0, 2], [0, 3], [3, 4], [4, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_K33_120 : FcLB (evalCNF [[3, 4], [4, 7]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_K33_121 : FcLB (evalCNF [[8], [3, 4], [4, 7]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_120

theorem s_COVER_K33_122 : FcLB (evalCNF [[0], [8], [3, 4], [4, 7]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_121

theorem s_COVER_K33_123 : FcLB (evalCNF [[2, 8], [7, 8]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_K33_124 : FcLB (evalCNF [[4], [2, 8], [7, 8]]) 3 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_123

theorem s_COVER_K33_125 : FcLB (evalCNF [[0], [4], [2, 8], [7, 8]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_124

theorem s_COVER_K33_126 : FcLB (evalCNF [[0, 2], [2, 8]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_K33_127 : FcLB (evalCNF [[7], [0, 2], [2, 8]]) 3 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_126

theorem s_COVER_K33_128 : FcLB (evalCNF [[3], [7], [0, 2], [2, 8]]) 4 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_127

theorem s_COVER_K33_129 : FcLB (evalCNF [[0, 2], [0, 3]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_K33_130 : FcLB (evalCNF [[8], [0, 2], [0, 3]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_129

theorem s_COVER_K33_131 : FcLB (evalCNF [[4], [8], [0, 2], [0, 3]]) 4 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_130

theorem s_COVER_K33_132 : FcLB (evalCNF [[0, 2], [0, 3], [2, 8], [3, 4], [4, 7], [7, 8]]) 8 :=
  have hn : isNormCNF [[0, 2], [0, 3], [2, 8], [3, 4], [4, 7], [7, 8]] = true := rfl
  have hr0_0 : restrictCNF [[0, 2], [0, 3], [2, 8], [3, 4], [4, 7], [7, 8]] 0 false = [[2], [3], [4, 7], [7, 8]] := rfl
  have hn0_0 : isNormCNF [[2], [3], [4, 7], [7, 8]] = true := rfl
  have hr1_0 : restrictCNF [[0, 2], [0, 3], [2, 8], [3, 4], [4, 7], [7, 8]] 0 true = [[2, 8], [3, 4], [4, 7], [7, 8]] := rfl
  have hr0_2 : restrictCNF [[0, 2], [0, 3], [2, 8], [3, 4], [4, 7], [7, 8]] 2 false = [[0], [8], [3, 4], [4, 7]] := rfl
  have hn0_2 : isNormCNF [[0], [8], [3, 4], [4, 7]] = true := rfl
  have hr1_2 : restrictCNF [[0, 2], [0, 3], [2, 8], [3, 4], [4, 7], [7, 8]] 2 true = [[0, 3], [3, 4], [4, 7], [7, 8]] := rfl
  have hn1_2 : isNormCNF [[0, 3], [3, 4], [4, 7], [7, 8]] = true := rfl
  have hr0_3 : restrictCNF [[0, 2], [0, 3], [2, 8], [3, 4], [4, 7], [7, 8]] 3 false = [[0], [4], [2, 8], [7, 8]] := rfl
  have hn0_3 : isNormCNF [[0], [4], [2, 8], [7, 8]] = true := rfl
  have hr1_3 : restrictCNF [[0, 2], [0, 3], [2, 8], [3, 4], [4, 7], [7, 8]] 3 true = [[0, 2], [2, 8], [4, 7], [7, 8]] := rfl
  have hn1_3 : isNormCNF [[0, 2], [2, 8], [4, 7], [7, 8]] = true := rfl
  have hr0_4 : restrictCNF [[0, 2], [0, 3], [2, 8], [3, 4], [4, 7], [7, 8]] 4 false = [[3], [7], [0, 2], [2, 8]] := rfl
  have hn0_4 : isNormCNF [[3], [7], [0, 2], [2, 8]] = true := rfl
  have hr1_4 : restrictCNF [[0, 2], [0, 3], [2, 8], [3, 4], [4, 7], [7, 8]] 4 true = [[0, 2], [0, 3], [2, 8], [7, 8]] := rfl
  have hn1_4 : isNormCNF [[0, 2], [0, 3], [2, 8], [7, 8]] = true := rfl
  have hr0_7 : restrictCNF [[0, 2], [0, 3], [2, 8], [3, 4], [4, 7], [7, 8]] 7 false = [[4], [8], [0, 2], [0, 3]] := rfl
  have hn0_7 : isNormCNF [[4], [8], [0, 2], [0, 3]] = true := rfl
  have hr1_7 : restrictCNF [[0, 2], [0, 3], [2, 8], [3, 4], [4, 7], [7, 8]] 7 true = [[0, 2], [0, 3], [2, 8], [3, 4]] := rfl
  have hn1_7 : isNormCNF [[0, 2], [0, 3], [2, 8], [3, 4]] = true := rfl
  have hr0_8 : restrictCNF [[0, 2], [0, 3], [2, 8], [3, 4], [4, 7], [7, 8]] 8 false = [[2], [7], [0, 3], [3, 4]] := rfl
  have hn0_8 : isNormCNF [[2], [7], [0, 3], [3, 4]] = true := rfl
  have hr1_8 : restrictCNF [[0, 2], [0, 3], [2, 8], [3, 4], [4, 7], [7, 8]] 8 true = [[0, 2], [0, 3], [3, 4], [4, 7]] := rfl
  have hn1_8 : isNormCNF [[0, 2], [0, 3], [3, 4], [4, 7]] = true := rfl
  cnf_first_gate (vs := [0, 2, 3, 4, 7, 8]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_2 hr0_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_K33_113 rfl (le_of_ble rfl) s_COVER_K33_114) (fg_km2_d2 hn hn0_0 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_K33_115) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_K33_114) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_K33_114)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_K33_113 rfl (le_of_ble rfl) s_COVER_K33_114) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_K33_116) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_K33_114) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_K33_114)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_K33_113 rfl (le_of_ble rfl) s_COVER_K33_114) (fg_km2_d2 hn hn0_0 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_K33_117) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_K33_114) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_K33_114)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_K33_113 rfl (le_of_ble rfl) s_COVER_K33_114) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_K33_118) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_K33_114) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_K33_114)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_K33_113 rfl (le_of_ble rfl) s_COVER_K33_114) (fg_km2_d2 hn hn0_0 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_K33_119) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_K33_114) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_K33_114)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_K33_122 rfl (le_of_ble rfl) s_COVER_K33_115) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_K33_116) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_K33_115) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_K33_115)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_K33_122 rfl (le_of_ble rfl) s_COVER_K33_115) (fg_km2_d2 hn hn0_2 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_K33_117) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_K33_115) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_K33_115)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_K33_122 rfl (le_of_ble rfl) s_COVER_K33_115) (fg_km2_d2 hn hn0_2 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_K33_118) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_K33_115) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_K33_115)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_K33_122 rfl (le_of_ble rfl) s_COVER_K33_115) (fg_km2_d2 hn hn0_2 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_K33_119) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_K33_115) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_K33_115)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_K33_125 rfl (le_of_ble rfl) s_COVER_K33_116) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_K33_117) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_K33_116) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_K33_116)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_K33_125 rfl (le_of_ble rfl) s_COVER_K33_116) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_K33_118) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_K33_116) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_K33_116)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_K33_125 rfl (le_of_ble rfl) s_COVER_K33_116) (fg_km2_d2 hn hn0_3 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_K33_119) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_K33_116) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_K33_116)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_K33_128 rfl (le_of_ble rfl) s_COVER_K33_117) (fg_km2_d2 hn hn0_4 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_K33_118) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_K33_117) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_K33_117)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_K33_128 rfl (le_of_ble rfl) s_COVER_K33_117) (fg_km2_d2 hn hn0_4 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_K33_119) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_K33_117) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_K33_117)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_K33_131 rfl (le_of_ble rfl) s_COVER_K33_118) (fg_km2_d2 hn hn0_7 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_K33_119) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_K33_118) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_K33_118)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_COVER_K33_133 : FcLB (evalCNF [[0, 2], [2, 8], [3, 4], [4, 7], [0, 3, 6], [6, 7, 8]]) 9 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_132

theorem s_COVER_K33_134 : FcLB (evalCNF [[0, 2], [0, 3], [4, 7], [7, 8], [2, 5, 8], [3, 4, 5]]) 9 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_132

theorem s_COVER_K33_135 : FcLB (evalCNF [[0, 2], [0, 6], [6, 8], [2, 5, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_K33_136 : FcLB (evalCNF [[0, 2], [6, 8], [2, 5, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_K33_137 : FcLB (evalCNF [[0, 2], [6, 8], [0, 3, 6], [2, 5, 8]]) 7 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_K33_135 s_COVER_K33_136

theorem s_COVER_K33_138 : FcLB (evalCNF [[4], [0, 2], [6, 8], [0, 3, 6], [2, 5, 8]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_137

theorem s_COVER_K33_139 : FcLB (evalCNF [[0, 2], [0, 3, 6], [2, 5, 8], [3, 4, 5]]) 8 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_104

theorem s_COVER_K33_140 : FcLB (evalCNF [[0, 2], [2, 5], [4, 7], [6, 7], [0, 3, 6], [3, 4, 5]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_100

theorem s_COVER_K33_141 : FcLB (evalCNF [[0, 2], [4, 7], [0, 3, 6], [2, 5, 8], [3, 4, 5], [6, 7, 8]]) 11 :=
  have hn : isNormCNF [[0, 2], [4, 7], [0, 3, 6], [2, 5, 8], [3, 4, 5], [6, 7, 8]] = true := rfl
  have hr0_0 : restrictCNF [[0, 2], [4, 7], [0, 3, 6], [2, 5, 8], [3, 4, 5], [6, 7, 8]] 0 false = [[2], [3, 6], [4, 7], [3, 4, 5], [6, 7, 8]] := rfl
  have hr1_0 : restrictCNF [[0, 2], [4, 7], [0, 3, 6], [2, 5, 8], [3, 4, 5], [6, 7, 8]] 0 true = [[4, 7], [2, 5, 8], [3, 4, 5], [6, 7, 8]] := rfl
  have hr0_2 : restrictCNF [[0, 2], [4, 7], [0, 3, 6], [2, 5, 8], [3, 4, 5], [6, 7, 8]] 2 false = [[0], [4, 7], [5, 8], [3, 4, 5], [6, 7, 8]] := rfl
  have hn0_2 : isNormCNF [[0], [4, 7], [5, 8], [3, 4, 5], [6, 7, 8]] = true := rfl
  have hr1_2 : restrictCNF [[0, 2], [4, 7], [0, 3, 6], [2, 5, 8], [3, 4, 5], [6, 7, 8]] 2 true = [[4, 7], [0, 3, 6], [3, 4, 5], [6, 7, 8]] := rfl
  have hn1_2 : isNormCNF [[4, 7], [0, 3, 6], [3, 4, 5], [6, 7, 8]] = true := rfl
  have hr0_3 : restrictCNF [[0, 2], [4, 7], [0, 3, 6], [2, 5, 8], [3, 4, 5], [6, 7, 8]] 3 false = [[0, 2], [0, 6], [4, 5], [4, 7], [2, 5, 8], [6, 7, 8]] := rfl
  have hn0_3 : isNormCNF [[0, 2], [0, 6], [4, 5], [4, 7], [2, 5, 8], [6, 7, 8]] = true := rfl
  have hr1_3 : restrictCNF [[0, 2], [4, 7], [0, 3, 6], [2, 5, 8], [3, 4, 5], [6, 7, 8]] 3 true = [[0, 2], [4, 7], [2, 5, 8], [6, 7, 8]] := rfl
  have hn1_3 : isNormCNF [[0, 2], [4, 7], [2, 5, 8], [6, 7, 8]] = true := rfl
  have hr0_4 : restrictCNF [[0, 2], [4, 7], [0, 3, 6], [2, 5, 8], [3, 4, 5], [6, 7, 8]] 4 false = [[7], [0, 2], [3, 5], [0, 3, 6], [2, 5, 8]] := rfl
  have hn0_4 : isNormCNF [[7], [0, 2], [3, 5], [0, 3, 6], [2, 5, 8]] = true := rfl
  have hr1_4 : restrictCNF [[0, 2], [4, 7], [0, 3, 6], [2, 5, 8], [3, 4, 5], [6, 7, 8]] 4 true = [[0, 2], [0, 3, 6], [2, 5, 8], [6, 7, 8]] := rfl
  have hn1_4 : isNormCNF [[0, 2], [0, 3, 6], [2, 5, 8], [6, 7, 8]] = true := rfl
  have hr0_5 : restrictCNF [[0, 2], [4, 7], [0, 3, 6], [2, 5, 8], [3, 4, 5], [6, 7, 8]] 5 false = [[0, 2], [2, 8], [3, 4], [4, 7], [0, 3, 6], [6, 7, 8]] := rfl
  have hn0_5 : isNormCNF [[0, 2], [2, 8], [3, 4], [4, 7], [0, 3, 6], [6, 7, 8]] = true := rfl
  have hr1_5 : restrictCNF [[0, 2], [4, 7], [0, 3, 6], [2, 5, 8], [3, 4, 5], [6, 7, 8]] 5 true = [[0, 2], [4, 7], [0, 3, 6], [6, 7, 8]] := rfl
  have hn1_5 : isNormCNF [[0, 2], [4, 7], [0, 3, 6], [6, 7, 8]] = true := rfl
  have hr0_6 : restrictCNF [[0, 2], [4, 7], [0, 3, 6], [2, 5, 8], [3, 4, 5], [6, 7, 8]] 6 false = [[0, 2], [0, 3], [4, 7], [7, 8], [2, 5, 8], [3, 4, 5]] := rfl
  have hn0_6 : isNormCNF [[0, 2], [0, 3], [4, 7], [7, 8], [2, 5, 8], [3, 4, 5]] = true := rfl
  have hr1_6 : restrictCNF [[0, 2], [4, 7], [0, 3, 6], [2, 5, 8], [3, 4, 5], [6, 7, 8]] 6 true = [[0, 2], [4, 7], [2, 5, 8], [3, 4, 5]] := rfl
  have hn1_6 : isNormCNF [[0, 2], [4, 7], [2, 5, 8], [3, 4, 5]] = true := rfl
  have hr0_7 : restrictCNF [[0, 2], [4, 7], [0, 3, 6], [2, 5, 8], [3, 4, 5], [6, 7, 8]] 7 false = [[4], [0, 2], [6, 8], [0, 3, 6], [2, 5, 8]] := rfl
  have hn0_7 : isNormCNF [[4], [0, 2], [6, 8], [0, 3, 6], [2, 5, 8]] = true := rfl
  have hr1_7 : restrictCNF [[0, 2], [4, 7], [0, 3, 6], [2, 5, 8], [3, 4, 5], [6, 7, 8]] 7 true = [[0, 2], [0, 3, 6], [2, 5, 8], [3, 4, 5]] := rfl
  have hn1_7 : isNormCNF [[0, 2], [0, 3, 6], [2, 5, 8], [3, 4, 5]] = true := rfl
  have hr0_8 : restrictCNF [[0, 2], [4, 7], [0, 3, 6], [2, 5, 8], [3, 4, 5], [6, 7, 8]] 8 false = [[0, 2], [2, 5], [4, 7], [6, 7], [0, 3, 6], [3, 4, 5]] := rfl
  have hn0_8 : isNormCNF [[0, 2], [2, 5], [4, 7], [6, 7], [0, 3, 6], [3, 4, 5]] = true := rfl
  have hr1_8 : restrictCNF [[0, 2], [4, 7], [0, 3, 6], [2, 5, 8], [3, 4, 5], [6, 7, 8]] 8 true = [[0, 2], [4, 7], [0, 3, 6], [3, 4, 5]] := rfl
  have hn1_8 : isNormCNF [[0, 2], [4, 7], [0, 3, 6], [3, 4, 5]] = true := rfl
  cnf_first_gate (vs := [0, 2, 3, 4, 5, 6, 7, 8]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_K33_3) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_K33_3) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_K33_76) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_K33_76)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_K33_3) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_K33_3) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_K33_76) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_K33_76)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_K33_3) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_K33_3) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_K33_76) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_K33_76)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K33_3) (fg_km1_d2 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K33_3) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K33_76) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K33_76)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_K33_3) (fg_km1_d2 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_K33_3) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_K33_76) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_K33_76)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_K33_3) (fg_km1_d2 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_K33_3) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_K33_76) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_K33_76)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_K33_3) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_K33_3) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_K33_76) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_K33_76)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_K33_77) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_K33_77) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_K33_78) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_K33_78)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_K33_77) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_K33_77) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_K33_78) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_K33_78)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K33_77) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K33_77) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K33_78) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K33_78)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_K33_77) (fg_km1_d2 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_K33_77) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_K33_78) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_K33_78)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_K33_77) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_K33_77) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_K33_78) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_K33_78)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_K33_77) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_K33_77) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_K33_78) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_K33_78)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_K33_101) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_K33_101) (fg_km2_d2 hn hn1_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_K33_105) (fg_km2_d2 hn hn1_3 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_K33_110)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K33_101) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K33_101) (fg_km2_d2 hn hn1_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K33_133) (fg_km3 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K33_101)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_K33_101) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_K33_101) (fg_km2_d2 hn hn1_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_K33_134) (fg_km3 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_K33_101)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_K33_101) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_K33_101) (fg_km2_d2 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_K33_138) (fg_km2_d2 hn hn1_3 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_K33_139)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_K33_101) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_K33_101) (fg_km2_d2 hn hn1_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_K33_140) (fg_km3 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_K33_101)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K33_105) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K33_105) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K33_110) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K33_110)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_K33_105) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_K33_105) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_K33_110) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_K33_110)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_K33_105) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_K33_105) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_K33_110) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_K33_110)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_K33_105) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_K33_105) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_K33_110) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_K33_110)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_K33_133) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_K33_133) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_K33_134) (fg_km3 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_K33_133)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_K33_133) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_K33_133) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_K33_138) (fg_km2_d2 hn hn1_5 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_K33_139)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_K33_133) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_K33_133) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_K33_140) (fg_km3 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_K33_133)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_K33_134) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_K33_134) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_K33_138) (fg_km2_d2 hn hn1_6 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_K33_139)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_K33_134) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_K33_134) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_K33_140) (fg_km3 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_K33_134)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_K33_138) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_K33_138) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_K33_139) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_K33_139)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_K33_142 : FcLB (evalCNF [[5, 8], [1, 4, 7], [3, 4, 5], [6, 7, 8]]) 8 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_75

theorem s_COVER_K33_143 : FcLB (evalCNF [[5, 8], [0, 3, 6], [3, 4, 5], [6, 7, 8]]) 8 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_6

theorem s_COVER_K33_144 : FcLB (evalCNF [[4, 5], [5, 8]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_K33_145 : FcLB (evalCNF [[6], [4, 5], [5, 8]]) 3 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_144

theorem s_COVER_K33_146 : FcLB (evalCNF [[1], [6], [4, 5], [5, 8]]) 4 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_145

theorem s_COVER_K33_147 : FcLB (evalCNF [[1, 4], [4, 5], [5, 8], [6, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_K33_148 : FcLB (evalCNF [[0, 6], [4, 5], [5, 8], [6, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_K33_149 : FcLB (evalCNF [[0, 1], [0, 6], [5, 8], [6, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_K33_150 : FcLB (evalCNF [[0, 1], [0, 6], [1, 4], [6, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_K33_151 : FcLB (evalCNF [[0, 1], [1, 4], [4, 5], [5, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_K33_152 : FcLB (evalCNF [[0, 1], [0, 6], [1, 4], [4, 5]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_K33_153 : FcLB (evalCNF [[5, 8], [6, 8]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_K33_154 : FcLB (evalCNF [[4], [5, 8], [6, 8]]) 3 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_153

theorem s_COVER_K33_155 : FcLB (evalCNF [[0], [4], [5, 8], [6, 8]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_154

theorem s_COVER_K33_156 : FcLB (evalCNF [[0, 6], [6, 8]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_K33_157 : FcLB (evalCNF [[5], [0, 6], [6, 8]]) 3 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_156

theorem s_COVER_K33_158 : FcLB (evalCNF [[1], [5], [0, 6], [6, 8]]) 4 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_157

theorem s_COVER_K33_159 : FcLB (evalCNF [[0, 1], [0, 6]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_K33_160 : FcLB (evalCNF [[8], [0, 1], [0, 6]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_159

theorem s_COVER_K33_161 : FcLB (evalCNF [[4], [8], [0, 1], [0, 6]]) 4 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_160

theorem s_COVER_K33_162 : FcLB (evalCNF [[1, 4], [4, 5]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_K33_163 : FcLB (evalCNF [[8], [1, 4], [4, 5]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_162

theorem s_COVER_K33_164 : FcLB (evalCNF [[0], [8], [1, 4], [4, 5]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_163

theorem s_COVER_K33_165 : FcLB (evalCNF [[0, 1], [0, 6], [1, 4], [4, 5], [5, 8], [6, 8]]) 8 :=
  have hn : isNormCNF [[0, 1], [0, 6], [1, 4], [4, 5], [5, 8], [6, 8]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [0, 6], [1, 4], [4, 5], [5, 8], [6, 8]] 0 false = [[1], [6], [4, 5], [5, 8]] := rfl
  have hn0_0 : isNormCNF [[1], [6], [4, 5], [5, 8]] = true := rfl
  have hr1_0 : restrictCNF [[0, 1], [0, 6], [1, 4], [4, 5], [5, 8], [6, 8]] 0 true = [[1, 4], [4, 5], [5, 8], [6, 8]] := rfl
  have hr0_1 : restrictCNF [[0, 1], [0, 6], [1, 4], [4, 5], [5, 8], [6, 8]] 1 false = [[0], [4], [5, 8], [6, 8]] := rfl
  have hn0_1 : isNormCNF [[0], [4], [5, 8], [6, 8]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [0, 6], [1, 4], [4, 5], [5, 8], [6, 8]] 1 true = [[0, 6], [4, 5], [5, 8], [6, 8]] := rfl
  have hn1_1 : isNormCNF [[0, 6], [4, 5], [5, 8], [6, 8]] = true := rfl
  have hr0_4 : restrictCNF [[0, 1], [0, 6], [1, 4], [4, 5], [5, 8], [6, 8]] 4 false = [[1], [5], [0, 6], [6, 8]] := rfl
  have hn0_4 : isNormCNF [[1], [5], [0, 6], [6, 8]] = true := rfl
  have hr1_4 : restrictCNF [[0, 1], [0, 6], [1, 4], [4, 5], [5, 8], [6, 8]] 4 true = [[0, 1], [0, 6], [5, 8], [6, 8]] := rfl
  have hn1_4 : isNormCNF [[0, 1], [0, 6], [5, 8], [6, 8]] = true := rfl
  have hr0_5 : restrictCNF [[0, 1], [0, 6], [1, 4], [4, 5], [5, 8], [6, 8]] 5 false = [[4], [8], [0, 1], [0, 6]] := rfl
  have hn0_5 : isNormCNF [[4], [8], [0, 1], [0, 6]] = true := rfl
  have hr1_5 : restrictCNF [[0, 1], [0, 6], [1, 4], [4, 5], [5, 8], [6, 8]] 5 true = [[0, 1], [0, 6], [1, 4], [6, 8]] := rfl
  have hn1_5 : isNormCNF [[0, 1], [0, 6], [1, 4], [6, 8]] = true := rfl
  have hr0_6 : restrictCNF [[0, 1], [0, 6], [1, 4], [4, 5], [5, 8], [6, 8]] 6 false = [[0], [8], [1, 4], [4, 5]] := rfl
  have hn0_6 : isNormCNF [[0], [8], [1, 4], [4, 5]] = true := rfl
  have hr1_6 : restrictCNF [[0, 1], [0, 6], [1, 4], [4, 5], [5, 8], [6, 8]] 6 true = [[0, 1], [1, 4], [4, 5], [5, 8]] := rfl
  have hn1_6 : isNormCNF [[0, 1], [1, 4], [4, 5], [5, 8]] = true := rfl
  have hr0_8 : restrictCNF [[0, 1], [0, 6], [1, 4], [4, 5], [5, 8], [6, 8]] 8 false = [[5], [6], [0, 1], [1, 4]] := rfl
  have hn0_8 : isNormCNF [[5], [6], [0, 1], [1, 4]] = true := rfl
  have hr1_8 : restrictCNF [[0, 1], [0, 6], [1, 4], [4, 5], [5, 8], [6, 8]] 8 true = [[0, 1], [0, 6], [1, 4], [4, 5]] := rfl
  have hn1_8 : isNormCNF [[0, 1], [0, 6], [1, 4], [4, 5]] = true := rfl
  cnf_first_gate (vs := [0, 1, 4, 5, 6, 8]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_1 hr0_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_K33_146 rfl (le_of_ble rfl) s_COVER_K33_147) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_K33_148) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_K33_147) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_K33_147)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_K33_146 rfl (le_of_ble rfl) s_COVER_K33_147) (fg_km2_d2 hn hn0_0 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_K33_149) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_K33_147) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_K33_147)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K33_146 rfl (le_of_ble rfl) s_COVER_K33_147) (fg_km2_d2 hn hn0_0 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K33_150) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K33_147) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K33_147)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_K33_146 rfl (le_of_ble rfl) s_COVER_K33_147) (fg_km2_d2 hn hn0_0 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_K33_151) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_K33_147) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_K33_147)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_K33_146 rfl (le_of_ble rfl) s_COVER_K33_147) (fg_km2_d2 hn hn0_0 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_K33_152) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_K33_147) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_K33_147)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_K33_155 rfl (le_of_ble rfl) s_COVER_K33_148) (fg_km2_d2 hn hn0_1 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_K33_149) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_K33_148) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_K33_148)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K33_155 rfl (le_of_ble rfl) s_COVER_K33_148) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K33_150) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K33_148) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K33_148)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_K33_155 rfl (le_of_ble rfl) s_COVER_K33_148) (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_K33_151) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_K33_148) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_K33_148)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_K33_155 rfl (le_of_ble rfl) s_COVER_K33_148) (fg_km2_d2 hn hn0_1 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_K33_152) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_K33_148) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_K33_148)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K33_158 rfl (le_of_ble rfl) s_COVER_K33_149) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K33_150) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K33_149) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K33_149)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_K33_158 rfl (le_of_ble rfl) s_COVER_K33_149) (fg_km2_d2 hn hn0_4 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_K33_151) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_K33_149) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_K33_149)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_K33_158 rfl (le_of_ble rfl) s_COVER_K33_149) (fg_km2_d2 hn hn0_4 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_K33_152) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_K33_149) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_K33_149)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_K33_161 rfl (le_of_ble rfl) s_COVER_K33_150) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_K33_151) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_K33_150) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_K33_150)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_K33_161 rfl (le_of_ble rfl) s_COVER_K33_150) (fg_km2_d2 hn hn0_5 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_K33_152) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_K33_150) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_K33_150)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_K33_164 rfl (le_of_ble rfl) s_COVER_K33_151) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_K33_152) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_K33_151) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_K33_151)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_COVER_K33_166 : FcLB (evalCNF [[0, 1], [0, 6], [4, 5], [5, 8], [1, 4, 7], [6, 7, 8]]) 9 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_165

theorem s_COVER_K33_167 : FcLB (evalCNF [[5, 8], [7, 8]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_K33_168 : FcLB (evalCNF [[3], [5, 8], [7, 8]]) 3 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_167

theorem s_COVER_K33_169 : FcLB (evalCNF [[1], [3], [5, 8], [7, 8]]) 4 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_168

theorem s_COVER_K33_170 : FcLB (evalCNF [[1, 7], [3, 5], [5, 8], [7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_K33_171 : FcLB (evalCNF [[0, 3], [3, 5], [5, 8], [7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_K33_172 : FcLB (evalCNF [[0, 1], [1, 7], [5, 8], [7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_K33_173 : FcLB (evalCNF [[0, 1], [0, 3], [1, 7], [7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_K33_174 : FcLB (evalCNF [[0, 1], [0, 3], [3, 5], [5, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_K33_175 : FcLB (evalCNF [[0, 1], [0, 3], [1, 7], [3, 5]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_K33_176 : FcLB (evalCNF [[3, 5], [5, 8]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_K33_177 : FcLB (evalCNF [[7], [3, 5], [5, 8]]) 3 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_176

theorem s_COVER_K33_178 : FcLB (evalCNF [[0], [7], [3, 5], [5, 8]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_177

theorem s_COVER_K33_179 : FcLB (evalCNF [[1, 7], [7, 8]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_K33_180 : FcLB (evalCNF [[5], [1, 7], [7, 8]]) 3 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_179

theorem s_COVER_K33_181 : FcLB (evalCNF [[0], [5], [1, 7], [7, 8]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_180

theorem s_COVER_K33_182 : FcLB (evalCNF [[0, 1], [1, 7]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_K33_183 : FcLB (evalCNF [[8], [0, 1], [1, 7]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_182

theorem s_COVER_K33_184 : FcLB (evalCNF [[3], [8], [0, 1], [1, 7]]) 4 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_183

theorem s_COVER_K33_185 : FcLB (evalCNF [[0, 3], [3, 5]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_K33_186 : FcLB (evalCNF [[8], [0, 3], [3, 5]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_185

theorem s_COVER_K33_187 : FcLB (evalCNF [[1], [8], [0, 3], [3, 5]]) 4 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_186

theorem s_COVER_K33_188 : FcLB (evalCNF [[0, 1], [0, 3], [1, 7], [3, 5], [5, 8], [7, 8]]) 8 :=
  have hn : isNormCNF [[0, 1], [0, 3], [1, 7], [3, 5], [5, 8], [7, 8]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [0, 3], [1, 7], [3, 5], [5, 8], [7, 8]] 0 false = [[1], [3], [5, 8], [7, 8]] := rfl
  have hn0_0 : isNormCNF [[1], [3], [5, 8], [7, 8]] = true := rfl
  have hr1_0 : restrictCNF [[0, 1], [0, 3], [1, 7], [3, 5], [5, 8], [7, 8]] 0 true = [[1, 7], [3, 5], [5, 8], [7, 8]] := rfl
  have hr0_1 : restrictCNF [[0, 1], [0, 3], [1, 7], [3, 5], [5, 8], [7, 8]] 1 false = [[0], [7], [3, 5], [5, 8]] := rfl
  have hn0_1 : isNormCNF [[0], [7], [3, 5], [5, 8]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [0, 3], [1, 7], [3, 5], [5, 8], [7, 8]] 1 true = [[0, 3], [3, 5], [5, 8], [7, 8]] := rfl
  have hn1_1 : isNormCNF [[0, 3], [3, 5], [5, 8], [7, 8]] = true := rfl
  have hr0_3 : restrictCNF [[0, 1], [0, 3], [1, 7], [3, 5], [5, 8], [7, 8]] 3 false = [[0], [5], [1, 7], [7, 8]] := rfl
  have hn0_3 : isNormCNF [[0], [5], [1, 7], [7, 8]] = true := rfl
  have hr1_3 : restrictCNF [[0, 1], [0, 3], [1, 7], [3, 5], [5, 8], [7, 8]] 3 true = [[0, 1], [1, 7], [5, 8], [7, 8]] := rfl
  have hn1_3 : isNormCNF [[0, 1], [1, 7], [5, 8], [7, 8]] = true := rfl
  have hr0_5 : restrictCNF [[0, 1], [0, 3], [1, 7], [3, 5], [5, 8], [7, 8]] 5 false = [[3], [8], [0, 1], [1, 7]] := rfl
  have hn0_5 : isNormCNF [[3], [8], [0, 1], [1, 7]] = true := rfl
  have hr1_5 : restrictCNF [[0, 1], [0, 3], [1, 7], [3, 5], [5, 8], [7, 8]] 5 true = [[0, 1], [0, 3], [1, 7], [7, 8]] := rfl
  have hn1_5 : isNormCNF [[0, 1], [0, 3], [1, 7], [7, 8]] = true := rfl
  have hr0_7 : restrictCNF [[0, 1], [0, 3], [1, 7], [3, 5], [5, 8], [7, 8]] 7 false = [[1], [8], [0, 3], [3, 5]] := rfl
  have hn0_7 : isNormCNF [[1], [8], [0, 3], [3, 5]] = true := rfl
  have hr1_7 : restrictCNF [[0, 1], [0, 3], [1, 7], [3, 5], [5, 8], [7, 8]] 7 true = [[0, 1], [0, 3], [3, 5], [5, 8]] := rfl
  have hn1_7 : isNormCNF [[0, 1], [0, 3], [3, 5], [5, 8]] = true := rfl
  have hr0_8 : restrictCNF [[0, 1], [0, 3], [1, 7], [3, 5], [5, 8], [7, 8]] 8 false = [[5], [7], [0, 1], [0, 3]] := rfl
  have hn0_8 : isNormCNF [[5], [7], [0, 1], [0, 3]] = true := rfl
  have hr1_8 : restrictCNF [[0, 1], [0, 3], [1, 7], [3, 5], [5, 8], [7, 8]] 8 true = [[0, 1], [0, 3], [1, 7], [3, 5]] := rfl
  have hn1_8 : isNormCNF [[0, 1], [0, 3], [1, 7], [3, 5]] = true := rfl
  cnf_first_gate (vs := [0, 1, 3, 5, 7, 8]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_1 hr0_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_K33_169 rfl (le_of_ble rfl) s_COVER_K33_170) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_K33_171) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_K33_170) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_K33_170)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_K33_169 rfl (le_of_ble rfl) s_COVER_K33_170) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_K33_172) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_K33_170) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_K33_170)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K33_169 rfl (le_of_ble rfl) s_COVER_K33_170) (fg_km2_d2 hn hn0_0 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K33_173) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K33_170) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K33_170)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_K33_169 rfl (le_of_ble rfl) s_COVER_K33_170) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_K33_174) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_K33_170) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_K33_170)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_K33_169 rfl (le_of_ble rfl) s_COVER_K33_170) (fg_km2_d2 hn hn0_0 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_K33_175) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_K33_170) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_K33_170)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_K33_178 rfl (le_of_ble rfl) s_COVER_K33_171) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_K33_172) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_K33_171) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_K33_171)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K33_178 rfl (le_of_ble rfl) s_COVER_K33_171) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K33_173) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K33_171) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K33_171)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_K33_178 rfl (le_of_ble rfl) s_COVER_K33_171) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_K33_174) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_K33_171) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_K33_171)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_K33_178 rfl (le_of_ble rfl) s_COVER_K33_171) (fg_km2_d2 hn hn0_1 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_K33_175) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_K33_171) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_K33_171)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K33_181 rfl (le_of_ble rfl) s_COVER_K33_172) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K33_173) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K33_172) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K33_172)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_K33_181 rfl (le_of_ble rfl) s_COVER_K33_172) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_K33_174) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_K33_172) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_K33_172)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_K33_181 rfl (le_of_ble rfl) s_COVER_K33_172) (fg_km2_d2 hn hn0_3 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_K33_175) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_K33_172) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_K33_172)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_K33_184 rfl (le_of_ble rfl) s_COVER_K33_173) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_K33_174) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_K33_173) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_K33_173)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_K33_184 rfl (le_of_ble rfl) s_COVER_K33_173) (fg_km2_d2 hn hn0_5 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_K33_175) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_K33_173) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_K33_173)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_K33_187 rfl (le_of_ble rfl) s_COVER_K33_174) (fg_km2_d2 hn hn0_7 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_K33_175) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_K33_174) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_K33_174)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_COVER_K33_189 : FcLB (evalCNF [[0, 1], [1, 7], [3, 5], [5, 8], [0, 3, 6], [6, 7, 8]]) 9 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_188

theorem s_COVER_K33_190 : FcLB (evalCNF [[0, 1], [0, 3], [3, 4], [1, 4, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_K33_191 : FcLB (evalCNF [[0, 1], [3, 4], [1, 4, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_K33_192 : FcLB (evalCNF [[0, 1], [3, 4], [0, 3, 6], [1, 4, 7]]) 7 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_K33_190 s_COVER_K33_191

theorem s_COVER_K33_193 : FcLB (evalCNF [[8], [0, 1], [3, 4], [0, 3, 6], [1, 4, 7]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_192

theorem s_COVER_K33_194 : FcLB (evalCNF [[0, 1], [0, 6], [1, 7], [6, 7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_K33_195 : FcLB (evalCNF [[0, 1], [0, 6], [6, 7]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_K33_196 : FcLB (evalCNF [[0, 1], [0, 6], [6, 7, 8]]) 5 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_195

theorem s_COVER_K33_197 : FcLB (evalCNF [[0, 1], [0, 6], [1, 4, 7], [6, 7, 8]]) 7 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_K33_194 s_COVER_K33_196

theorem s_COVER_K33_198 : FcLB (evalCNF [[0, 1], [0, 3, 6], [1, 4, 7], [6, 7, 8]]) 8 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_197

theorem s_COVER_K33_199 : FcLB (evalCNF [[0, 1], [0, 3], [5, 8], [7, 8], [1, 4, 7], [3, 4, 5]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_188

theorem s_COVER_K33_200 : FcLB (evalCNF [[0, 1], [1, 4], [5, 8], [6, 8], [0, 3, 6], [3, 4, 5]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_165

theorem s_COVER_K33_201 : FcLB (evalCNF [[0, 1], [0, 6], [6, 7], [1, 4, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_K33_202 : FcLB (evalCNF [[0, 1], [6, 7], [1, 4, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_K33_203 : FcLB (evalCNF [[0, 1], [6, 7], [0, 3, 6], [1, 4, 7]]) 7 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_K33_201 s_COVER_K33_202

theorem s_COVER_K33_204 : FcLB (evalCNF [[5], [0, 1], [6, 7], [0, 3, 6], [1, 4, 7]]) 8 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_203

theorem s_COVER_K33_205 : FcLB (evalCNF [[0, 1], [0, 3, 6], [1, 4, 7], [3, 4, 5]]) 8 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_192

theorem s_COVER_K33_206 : FcLB (evalCNF [[0, 1], [5, 8], [0, 3, 6], [1, 4, 7], [3, 4, 5], [6, 7, 8]]) 11 :=
  have hn : isNormCNF [[0, 1], [5, 8], [0, 3, 6], [1, 4, 7], [3, 4, 5], [6, 7, 8]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [5, 8], [0, 3, 6], [1, 4, 7], [3, 4, 5], [6, 7, 8]] 0 false = [[1], [3, 6], [5, 8], [3, 4, 5], [6, 7, 8]] := rfl
  have hr1_0 : restrictCNF [[0, 1], [5, 8], [0, 3, 6], [1, 4, 7], [3, 4, 5], [6, 7, 8]] 0 true = [[5, 8], [1, 4, 7], [3, 4, 5], [6, 7, 8]] := rfl
  have hr0_1 : restrictCNF [[0, 1], [5, 8], [0, 3, 6], [1, 4, 7], [3, 4, 5], [6, 7, 8]] 1 false = [[0], [4, 7], [5, 8], [3, 4, 5], [6, 7, 8]] := rfl
  have hn0_1 : isNormCNF [[0], [4, 7], [5, 8], [3, 4, 5], [6, 7, 8]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [5, 8], [0, 3, 6], [1, 4, 7], [3, 4, 5], [6, 7, 8]] 1 true = [[5, 8], [0, 3, 6], [3, 4, 5], [6, 7, 8]] := rfl
  have hn1_1 : isNormCNF [[5, 8], [0, 3, 6], [3, 4, 5], [6, 7, 8]] = true := rfl
  have hr0_3 : restrictCNF [[0, 1], [5, 8], [0, 3, 6], [1, 4, 7], [3, 4, 5], [6, 7, 8]] 3 false = [[0, 1], [0, 6], [4, 5], [5, 8], [1, 4, 7], [6, 7, 8]] := rfl
  have hn0_3 : isNormCNF [[0, 1], [0, 6], [4, 5], [5, 8], [1, 4, 7], [6, 7, 8]] = true := rfl
  have hr1_3 : restrictCNF [[0, 1], [5, 8], [0, 3, 6], [1, 4, 7], [3, 4, 5], [6, 7, 8]] 3 true = [[0, 1], [5, 8], [1, 4, 7], [6, 7, 8]] := rfl
  have hn1_3 : isNormCNF [[0, 1], [5, 8], [1, 4, 7], [6, 7, 8]] = true := rfl
  have hr0_4 : restrictCNF [[0, 1], [5, 8], [0, 3, 6], [1, 4, 7], [3, 4, 5], [6, 7, 8]] 4 false = [[0, 1], [1, 7], [3, 5], [5, 8], [0, 3, 6], [6, 7, 8]] := rfl
  have hn0_4 : isNormCNF [[0, 1], [1, 7], [3, 5], [5, 8], [0, 3, 6], [6, 7, 8]] = true := rfl
  have hr1_4 : restrictCNF [[0, 1], [5, 8], [0, 3, 6], [1, 4, 7], [3, 4, 5], [6, 7, 8]] 4 true = [[0, 1], [5, 8], [0, 3, 6], [6, 7, 8]] := rfl
  have hn1_4 : isNormCNF [[0, 1], [5, 8], [0, 3, 6], [6, 7, 8]] = true := rfl
  have hr0_5 : restrictCNF [[0, 1], [5, 8], [0, 3, 6], [1, 4, 7], [3, 4, 5], [6, 7, 8]] 5 false = [[8], [0, 1], [3, 4], [0, 3, 6], [1, 4, 7]] := rfl
  have hn0_5 : isNormCNF [[8], [0, 1], [3, 4], [0, 3, 6], [1, 4, 7]] = true := rfl
  have hr1_5 : restrictCNF [[0, 1], [5, 8], [0, 3, 6], [1, 4, 7], [3, 4, 5], [6, 7, 8]] 5 true = [[0, 1], [0, 3, 6], [1, 4, 7], [6, 7, 8]] := rfl
  have hn1_5 : isNormCNF [[0, 1], [0, 3, 6], [1, 4, 7], [6, 7, 8]] = true := rfl
  have hr0_6 : restrictCNF [[0, 1], [5, 8], [0, 3, 6], [1, 4, 7], [3, 4, 5], [6, 7, 8]] 6 false = [[0, 1], [0, 3], [5, 8], [7, 8], [1, 4, 7], [3, 4, 5]] := rfl
  have hn0_6 : isNormCNF [[0, 1], [0, 3], [5, 8], [7, 8], [1, 4, 7], [3, 4, 5]] = true := rfl
  have hr1_6 : restrictCNF [[0, 1], [5, 8], [0, 3, 6], [1, 4, 7], [3, 4, 5], [6, 7, 8]] 6 true = [[0, 1], [5, 8], [1, 4, 7], [3, 4, 5]] := rfl
  have hn1_6 : isNormCNF [[0, 1], [5, 8], [1, 4, 7], [3, 4, 5]] = true := rfl
  have hr0_7 : restrictCNF [[0, 1], [5, 8], [0, 3, 6], [1, 4, 7], [3, 4, 5], [6, 7, 8]] 7 false = [[0, 1], [1, 4], [5, 8], [6, 8], [0, 3, 6], [3, 4, 5]] := rfl
  have hn0_7 : isNormCNF [[0, 1], [1, 4], [5, 8], [6, 8], [0, 3, 6], [3, 4, 5]] = true := rfl
  have hr1_7 : restrictCNF [[0, 1], [5, 8], [0, 3, 6], [1, 4, 7], [3, 4, 5], [6, 7, 8]] 7 true = [[0, 1], [5, 8], [0, 3, 6], [3, 4, 5]] := rfl
  have hn1_7 : isNormCNF [[0, 1], [5, 8], [0, 3, 6], [3, 4, 5]] = true := rfl
  have hr0_8 : restrictCNF [[0, 1], [5, 8], [0, 3, 6], [1, 4, 7], [3, 4, 5], [6, 7, 8]] 8 false = [[5], [0, 1], [6, 7], [0, 3, 6], [1, 4, 7]] := rfl
  have hn0_8 : isNormCNF [[5], [0, 1], [6, 7], [0, 3, 6], [1, 4, 7]] = true := rfl
  have hr1_8 : restrictCNF [[0, 1], [5, 8], [0, 3, 6], [1, 4, 7], [3, 4, 5], [6, 7, 8]] 8 true = [[0, 1], [0, 3, 6], [1, 4, 7], [3, 4, 5]] := rfl
  have hn1_8 : isNormCNF [[0, 1], [0, 3, 6], [1, 4, 7], [3, 4, 5]] = true := rfl
  cnf_first_gate (vs := [0, 1, 3, 4, 5, 6, 7, 8]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_K33_8) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_K33_8) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_K33_142) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_K33_142)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_K33_8) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_K33_8) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_K33_142) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_K33_142)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_K33_8) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_K33_8) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_K33_142) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_K33_142)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K33_8) (fg_km1_d2 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K33_8) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K33_142) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K33_142)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_K33_8) (fg_km1_d2 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_K33_8) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_K33_142) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_K33_142)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_K33_8) (fg_km1_d2 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_K33_8) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_K33_142) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_K33_142)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_K33_8) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_K33_8) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_K33_142) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_K33_142)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_K33_77) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_K33_77) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_K33_143) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_K33_143)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_K33_77) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_K33_77) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_K33_143) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_K33_143)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K33_77) (fg_km1_d2 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K33_77) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K33_143) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K33_143)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_K33_77) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_K33_77) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_K33_143) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_K33_143)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_K33_77) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_K33_77) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_K33_143) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_K33_143)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_K33_77) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_K33_77) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_K33_143) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_K33_143)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_K33_166) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_K33_166) (fg_km2_d2 hn hn1_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_K33_189) (fg_km3 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_K33_166)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K33_166) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K33_166) (fg_km2_d2 hn hn1_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K33_193) (fg_km2_d2 hn hn1_3 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K33_198)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_K33_166) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_K33_166) (fg_km2_d2 hn hn1_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_K33_199) (fg_km3 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_K33_166)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_K33_166) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_K33_166) (fg_km2_d2 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_K33_200) (fg_km3 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_K33_166)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_K33_166) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_K33_166) (fg_km2_d2 hn hn1_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_K33_204) (fg_km2_d2 hn hn1_3 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_K33_205)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K33_189) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K33_189) (fg_km2_d2 hn hn1_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K33_193) (fg_km2_d2 hn hn1_4 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K33_198)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_K33_189) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_K33_189) (fg_km2_d2 hn hn1_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_K33_199) (fg_km3 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_K33_189)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_K33_189) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_K33_189) (fg_km2_d2 hn hn1_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_K33_200) (fg_km3 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_K33_189)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_K33_189) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_K33_189) (fg_km2_d2 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_K33_204) (fg_km2_d2 hn hn1_4 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_K33_205)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_K33_193) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_K33_193) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_K33_198) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_K33_198)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_K33_193) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_K33_193) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_K33_198) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_K33_198)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_K33_193) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_K33_193) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_K33_198) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_K33_198)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_K33_199) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_K33_199) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_K33_200) (fg_km3 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_K33_199)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_K33_199) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_K33_199) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_K33_204) (fg_km2_d2 hn hn1_6 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_K33_205)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_K33_200) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_K33_200) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_K33_204) (fg_km2_d2 hn hn1_7 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_K33_205)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_K33_207 : FcLB (evalCNF [[4, 5], [4, 7], [6, 7]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_K33_208 : FcLB (evalCNF [[4, 5], [4, 7], [6, 7, 8]]) 5 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_207

theorem s_COVER_K33_209 : FcLB (evalCNF [[4, 5], [4, 7], [2, 5, 8], [6, 7, 8]]) 7 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_K33_73 s_COVER_K33_208

theorem s_COVER_K33_210 : FcLB (evalCNF [[4, 5], [1, 4, 7], [2, 5, 8], [6, 7, 8]]) 8 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_209

theorem s_COVER_K33_211 : FcLB (evalCNF [[0, 6], [1, 7], [6, 7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_K33_212 : FcLB (evalCNF [[0, 6], [1, 7], [0, 1, 2], [6, 7, 8]]) 7 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_K33_194 s_COVER_K33_211

theorem s_COVER_K33_213 : FcLB (evalCNF [[5], [0, 6], [1, 7], [0, 1, 2], [6, 7, 8]]) 8 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_212

theorem s_COVER_K33_214 : FcLB (evalCNF [[0, 6], [0, 1, 2], [2, 5, 8], [6, 7, 8]]) 8 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_109

theorem s_COVER_K33_215 : FcLB (evalCNF [[0, 6], [2, 8], [6, 7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_K33_216 : FcLB (evalCNF [[0, 6], [2, 8], [0, 1, 2], [6, 7, 8]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_K33_106 s_COVER_K33_215

theorem s_COVER_K33_217 : FcLB (evalCNF [[4], [0, 6], [2, 8], [0, 1, 2], [6, 7, 8]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_216

theorem s_COVER_K33_218 : FcLB (evalCNF [[0, 6], [0, 1, 2], [1, 4, 7], [6, 7, 8]]) 8 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_197

theorem s_COVER_K33_219 : FcLB (evalCNF [[4, 5], [4, 7], [7, 8], [2, 5, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_K33_220 : FcLB (evalCNF [[4, 5], [7, 8], [2, 5, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_K33_221 : FcLB (evalCNF [[4, 5], [7, 8], [1, 4, 7], [2, 5, 8]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_K33_219 s_COVER_K33_220

theorem s_COVER_K33_222 : FcLB (evalCNF [[0], [4, 5], [7, 8], [1, 4, 7], [2, 5, 8]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_221

theorem s_COVER_K33_223 : FcLB (evalCNF [[4, 5], [0, 1, 2], [1, 4, 7], [2, 5, 8]]) 8 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_12

theorem s_COVER_K33_224 : FcLB (evalCNF [[0, 6], [1, 4], [4, 5], [6, 8], [0, 1, 2], [2, 5, 8]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_165

theorem s_COVER_K33_225 : FcLB (evalCNF [[0, 6], [2, 5], [4, 5], [6, 7], [0, 1, 2], [1, 4, 7]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_100

theorem s_COVER_K33_226 : FcLB (evalCNF [[0, 6], [4, 5], [0, 1, 2], [1, 4, 7], [2, 5, 8], [6, 7, 8]]) 11 :=
  have hn : isNormCNF [[0, 6], [4, 5], [0, 1, 2], [1, 4, 7], [2, 5, 8], [6, 7, 8]] = true := rfl
  have hr0_0 : restrictCNF [[0, 6], [4, 5], [0, 1, 2], [1, 4, 7], [2, 5, 8], [6, 7, 8]] 0 false = [[6], [1, 2], [4, 5], [1, 4, 7], [2, 5, 8]] := rfl
  have hr1_0 : restrictCNF [[0, 6], [4, 5], [0, 1, 2], [1, 4, 7], [2, 5, 8], [6, 7, 8]] 0 true = [[4, 5], [1, 4, 7], [2, 5, 8], [6, 7, 8]] := rfl
  have hr0_1 : restrictCNF [[0, 6], [4, 5], [0, 1, 2], [1, 4, 7], [2, 5, 8], [6, 7, 8]] 1 false = [[0, 2], [0, 6], [4, 5], [4, 7], [2, 5, 8], [6, 7, 8]] := rfl
  have hn0_1 : isNormCNF [[0, 2], [0, 6], [4, 5], [4, 7], [2, 5, 8], [6, 7, 8]] = true := rfl
  have hr1_1 : restrictCNF [[0, 6], [4, 5], [0, 1, 2], [1, 4, 7], [2, 5, 8], [6, 7, 8]] 1 true = [[0, 6], [4, 5], [2, 5, 8], [6, 7, 8]] := rfl
  have hn1_1 : isNormCNF [[0, 6], [4, 5], [2, 5, 8], [6, 7, 8]] = true := rfl
  have hr0_2 : restrictCNF [[0, 6], [4, 5], [0, 1, 2], [1, 4, 7], [2, 5, 8], [6, 7, 8]] 2 false = [[0, 1], [0, 6], [4, 5], [5, 8], [1, 4, 7], [6, 7, 8]] := rfl
  have hn0_2 : isNormCNF [[0, 1], [0, 6], [4, 5], [5, 8], [1, 4, 7], [6, 7, 8]] = true := rfl
  have hr1_2 : restrictCNF [[0, 6], [4, 5], [0, 1, 2], [1, 4, 7], [2, 5, 8], [6, 7, 8]] 2 true = [[0, 6], [4, 5], [1, 4, 7], [6, 7, 8]] := rfl
  have hn1_2 : isNormCNF [[0, 6], [4, 5], [1, 4, 7], [6, 7, 8]] = true := rfl
  have hr0_4 : restrictCNF [[0, 6], [4, 5], [0, 1, 2], [1, 4, 7], [2, 5, 8], [6, 7, 8]] 4 false = [[5], [0, 6], [1, 7], [0, 1, 2], [6, 7, 8]] := rfl
  have hn0_4 : isNormCNF [[5], [0, 6], [1, 7], [0, 1, 2], [6, 7, 8]] = true := rfl
  have hr1_4 : restrictCNF [[0, 6], [4, 5], [0, 1, 2], [1, 4, 7], [2, 5, 8], [6, 7, 8]] 4 true = [[0, 6], [0, 1, 2], [2, 5, 8], [6, 7, 8]] := rfl
  have hn1_4 : isNormCNF [[0, 6], [0, 1, 2], [2, 5, 8], [6, 7, 8]] = true := rfl
  have hr0_5 : restrictCNF [[0, 6], [4, 5], [0, 1, 2], [1, 4, 7], [2, 5, 8], [6, 7, 8]] 5 false = [[4], [0, 6], [2, 8], [0, 1, 2], [6, 7, 8]] := rfl
  have hn0_5 : isNormCNF [[4], [0, 6], [2, 8], [0, 1, 2], [6, 7, 8]] = true := rfl
  have hr1_5 : restrictCNF [[0, 6], [4, 5], [0, 1, 2], [1, 4, 7], [2, 5, 8], [6, 7, 8]] 5 true = [[0, 6], [0, 1, 2], [1, 4, 7], [6, 7, 8]] := rfl
  have hn1_5 : isNormCNF [[0, 6], [0, 1, 2], [1, 4, 7], [6, 7, 8]] = true := rfl
  have hr0_6 : restrictCNF [[0, 6], [4, 5], [0, 1, 2], [1, 4, 7], [2, 5, 8], [6, 7, 8]] 6 false = [[0], [4, 5], [7, 8], [1, 4, 7], [2, 5, 8]] := rfl
  have hn0_6 : isNormCNF [[0], [4, 5], [7, 8], [1, 4, 7], [2, 5, 8]] = true := rfl
  have hr1_6 : restrictCNF [[0, 6], [4, 5], [0, 1, 2], [1, 4, 7], [2, 5, 8], [6, 7, 8]] 6 true = [[4, 5], [0, 1, 2], [1, 4, 7], [2, 5, 8]] := rfl
  have hn1_6 : isNormCNF [[4, 5], [0, 1, 2], [1, 4, 7], [2, 5, 8]] = true := rfl
  have hr0_7 : restrictCNF [[0, 6], [4, 5], [0, 1, 2], [1, 4, 7], [2, 5, 8], [6, 7, 8]] 7 false = [[0, 6], [1, 4], [4, 5], [6, 8], [0, 1, 2], [2, 5, 8]] := rfl
  have hn0_7 : isNormCNF [[0, 6], [1, 4], [4, 5], [6, 8], [0, 1, 2], [2, 5, 8]] = true := rfl
  have hr1_7 : restrictCNF [[0, 6], [4, 5], [0, 1, 2], [1, 4, 7], [2, 5, 8], [6, 7, 8]] 7 true = [[0, 6], [4, 5], [0, 1, 2], [2, 5, 8]] := rfl
  have hn1_7 : isNormCNF [[0, 6], [4, 5], [0, 1, 2], [2, 5, 8]] = true := rfl
  have hr0_8 : restrictCNF [[0, 6], [4, 5], [0, 1, 2], [1, 4, 7], [2, 5, 8], [6, 7, 8]] 8 false = [[0, 6], [2, 5], [4, 5], [6, 7], [0, 1, 2], [1, 4, 7]] := rfl
  have hn0_8 : isNormCNF [[0, 6], [2, 5], [4, 5], [6, 7], [0, 1, 2], [1, 4, 7]] = true := rfl
  have hr1_8 : restrictCNF [[0, 6], [4, 5], [0, 1, 2], [1, 4, 7], [2, 5, 8], [6, 7, 8]] 8 true = [[0, 6], [4, 5], [0, 1, 2], [1, 4, 7]] := rfl
  have hn1_8 : isNormCNF [[0, 6], [4, 5], [0, 1, 2], [1, 4, 7]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 4, 5, 6, 7, 8]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_K33_13) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_K33_13) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_K33_210) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_K33_210)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_K33_13) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_K33_13) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_K33_210) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_K33_210)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_K33_13) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_K33_13) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_K33_210) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_K33_210)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K33_13) (fg_km1_d2 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K33_13) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K33_210) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K33_210)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_K33_13) (fg_km1_d2 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_K33_13) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_K33_210) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_K33_210)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_K33_13) (fg_km1_d2 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_K33_13) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_K33_210) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_K33_210)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_K33_13) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_K33_13) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_K33_210) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_K33_210)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_K33_101) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_K33_101) (fg_km2_d2 hn hn1_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_K33_166) (fg_km3 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_K33_101)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_K33_101) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_K33_101) (fg_km2_d2 hn hn1_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_K33_213) (fg_km2_d2 hn hn1_1 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_K33_214)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K33_101) (fg_km1_d2 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K33_101) (fg_km2_d2 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K33_217) (fg_km2_d2 hn hn1_1 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K33_218)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_K33_101) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_K33_101) (fg_km2_d2 hn hn1_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_K33_222) (fg_km2_d2 hn hn1_1 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_K33_223)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_K33_101) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_K33_101) (fg_km2_d2 hn hn1_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_K33_224) (fg_km3 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_K33_101)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_K33_101) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_K33_101) (fg_km2_d2 hn hn1_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_K33_225) (fg_km3 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_K33_101)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_K33_166) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_K33_166) (fg_km2_d2 hn hn1_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_K33_213) (fg_km2_d2 hn hn1_2 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_K33_214)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K33_166) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K33_166) (fg_km2_d2 hn hn1_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K33_217) (fg_km2_d2 hn hn1_2 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K33_218)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_K33_166) (fg_km1_d2 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_K33_166) (fg_km2_d2 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_K33_222) (fg_km2_d2 hn hn1_2 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_K33_223)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_K33_166) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_K33_166) (fg_km2_d2 hn hn1_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_K33_224) (fg_km3 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_K33_166)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_K33_166) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_K33_166) (fg_km2_d2 hn hn1_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_K33_225) (fg_km3 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_K33_166)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K33_213) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K33_213) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K33_214) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K33_214)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_K33_213) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_K33_213) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_K33_214) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_K33_214)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_K33_213) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_K33_213) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_K33_214) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_K33_214)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_K33_213) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_K33_213) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_K33_214) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_K33_214)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_K33_217) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_K33_217) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_K33_218) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_K33_218)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_K33_217) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_K33_217) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_K33_218) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_K33_218)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_K33_217) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_K33_217) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_K33_218) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_K33_218)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_K33_222) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_K33_222) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_K33_223) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_K33_223)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_K33_222) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_K33_222) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_K33_223) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_K33_223)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_K33_224) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_K33_224) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_K33_225) (fg_km3 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_K33_224)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_K33_227 : FcLB (evalCNF [[3, 5], [3, 6], [6, 7]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_K33_228 : FcLB (evalCNF [[3, 5], [3, 6], [6, 7, 8]]) 5 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_227

theorem s_COVER_K33_229 : FcLB (evalCNF [[3, 5], [3, 6], [2, 5, 8], [6, 7, 8]]) 7 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_K33_4 s_COVER_K33_228

theorem s_COVER_K33_230 : FcLB (evalCNF [[3, 5], [0, 3, 6], [2, 5, 8], [6, 7, 8]]) 8 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_229

theorem s_COVER_K33_231 : FcLB (evalCNF [[1, 7], [0, 1, 2], [2, 5, 8], [6, 7, 8]]) 8 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_17

theorem s_COVER_K33_232 : FcLB (evalCNF [[1, 7], [2, 8], [6, 7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_K33_233 : FcLB (evalCNF [[1, 7], [2, 8], [0, 1, 2], [6, 7, 8]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_K33_14 s_COVER_K33_232

theorem s_COVER_K33_234 : FcLB (evalCNF [[3], [1, 7], [2, 8], [0, 1, 2], [6, 7, 8]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_233

theorem s_COVER_K33_235 : FcLB (evalCNF [[0, 1], [1, 7], [6, 7]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_K33_236 : FcLB (evalCNF [[0, 1], [1, 7], [6, 7, 8]]) 5 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_235

theorem s_COVER_K33_237 : FcLB (evalCNF [[0, 1], [1, 7], [0, 3, 6], [6, 7, 8]]) 7 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_K33_194 s_COVER_K33_236

theorem s_COVER_K33_238 : FcLB (evalCNF [[1, 7], [0, 1, 2], [0, 3, 6], [6, 7, 8]]) 8 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_237

theorem s_COVER_K33_239 : FcLB (evalCNF [[0, 3], [1, 7], [3, 5], [7, 8], [0, 1, 2], [2, 5, 8]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_188

theorem s_COVER_K33_240 : FcLB (evalCNF [[3, 5], [3, 6], [6, 8], [2, 5, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_K33_241 : FcLB (evalCNF [[3, 5], [6, 8], [2, 5, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_K33_242 : FcLB (evalCNF [[3, 5], [6, 8], [0, 3, 6], [2, 5, 8]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_K33_240 s_COVER_K33_241

theorem s_COVER_K33_243 : FcLB (evalCNF [[1], [3, 5], [6, 8], [0, 3, 6], [2, 5, 8]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_242

theorem s_COVER_K33_244 : FcLB (evalCNF [[3, 5], [0, 1, 2], [0, 3, 6], [2, 5, 8]]) 8 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_104

theorem s_COVER_K33_245 : FcLB (evalCNF [[1, 7], [2, 5], [3, 5], [6, 7], [0, 1, 2], [0, 3, 6]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_40

theorem s_COVER_K33_246 : FcLB (evalCNF [[1, 7], [3, 5], [0, 1, 2], [0, 3, 6], [2, 5, 8], [6, 7, 8]]) 11 :=
  have hn : isNormCNF [[1, 7], [3, 5], [0, 1, 2], [0, 3, 6], [2, 5, 8], [6, 7, 8]] = true := rfl
  have hr0_0 : restrictCNF [[1, 7], [3, 5], [0, 1, 2], [0, 3, 6], [2, 5, 8], [6, 7, 8]] 0 false = [[1, 2], [1, 7], [3, 5], [3, 6], [2, 5, 8], [6, 7, 8]] := rfl
  have hr1_0 : restrictCNF [[1, 7], [3, 5], [0, 1, 2], [0, 3, 6], [2, 5, 8], [6, 7, 8]] 0 true = [[1, 7], [3, 5], [2, 5, 8], [6, 7, 8]] := rfl
  have hn1_0 : isNormCNF [[1, 7], [3, 5], [2, 5, 8], [6, 7, 8]] = true := rfl
  have hr0_1 : restrictCNF [[1, 7], [3, 5], [0, 1, 2], [0, 3, 6], [2, 5, 8], [6, 7, 8]] 1 false = [[7], [0, 2], [3, 5], [0, 3, 6], [2, 5, 8]] := rfl
  have hn0_1 : isNormCNF [[7], [0, 2], [3, 5], [0, 3, 6], [2, 5, 8]] = true := rfl
  have hr1_1 : restrictCNF [[1, 7], [3, 5], [0, 1, 2], [0, 3, 6], [2, 5, 8], [6, 7, 8]] 1 true = [[3, 5], [0, 3, 6], [2, 5, 8], [6, 7, 8]] := rfl
  have hn1_1 : isNormCNF [[3, 5], [0, 3, 6], [2, 5, 8], [6, 7, 8]] = true := rfl
  have hr0_2 : restrictCNF [[1, 7], [3, 5], [0, 1, 2], [0, 3, 6], [2, 5, 8], [6, 7, 8]] 2 false = [[0, 1], [1, 7], [3, 5], [5, 8], [0, 3, 6], [6, 7, 8]] := rfl
  have hn0_2 : isNormCNF [[0, 1], [1, 7], [3, 5], [5, 8], [0, 3, 6], [6, 7, 8]] = true := rfl
  have hr1_2 : restrictCNF [[1, 7], [3, 5], [0, 1, 2], [0, 3, 6], [2, 5, 8], [6, 7, 8]] 2 true = [[1, 7], [3, 5], [0, 3, 6], [6, 7, 8]] := rfl
  have hn1_2 : isNormCNF [[1, 7], [3, 5], [0, 3, 6], [6, 7, 8]] = true := rfl
  have hr0_3 : restrictCNF [[1, 7], [3, 5], [0, 1, 2], [0, 3, 6], [2, 5, 8], [6, 7, 8]] 3 false = [[5], [0, 6], [1, 7], [0, 1, 2], [6, 7, 8]] := rfl
  have hn0_3 : isNormCNF [[5], [0, 6], [1, 7], [0, 1, 2], [6, 7, 8]] = true := rfl
  have hr1_3 : restrictCNF [[1, 7], [3, 5], [0, 1, 2], [0, 3, 6], [2, 5, 8], [6, 7, 8]] 3 true = [[1, 7], [0, 1, 2], [2, 5, 8], [6, 7, 8]] := rfl
  have hn1_3 : isNormCNF [[1, 7], [0, 1, 2], [2, 5, 8], [6, 7, 8]] = true := rfl
  have hr0_5 : restrictCNF [[1, 7], [3, 5], [0, 1, 2], [0, 3, 6], [2, 5, 8], [6, 7, 8]] 5 false = [[3], [1, 7], [2, 8], [0, 1, 2], [6, 7, 8]] := rfl
  have hn0_5 : isNormCNF [[3], [1, 7], [2, 8], [0, 1, 2], [6, 7, 8]] = true := rfl
  have hr1_5 : restrictCNF [[1, 7], [3, 5], [0, 1, 2], [0, 3, 6], [2, 5, 8], [6, 7, 8]] 5 true = [[1, 7], [0, 1, 2], [0, 3, 6], [6, 7, 8]] := rfl
  have hn1_5 : isNormCNF [[1, 7], [0, 1, 2], [0, 3, 6], [6, 7, 8]] = true := rfl
  have hr0_6 : restrictCNF [[1, 7], [3, 5], [0, 1, 2], [0, 3, 6], [2, 5, 8], [6, 7, 8]] 6 false = [[0, 3], [1, 7], [3, 5], [7, 8], [0, 1, 2], [2, 5, 8]] := rfl
  have hn0_6 : isNormCNF [[0, 3], [1, 7], [3, 5], [7, 8], [0, 1, 2], [2, 5, 8]] = true := rfl
  have hr1_6 : restrictCNF [[1, 7], [3, 5], [0, 1, 2], [0, 3, 6], [2, 5, 8], [6, 7, 8]] 6 true = [[1, 7], [3, 5], [0, 1, 2], [2, 5, 8]] := rfl
  have hn1_6 : isNormCNF [[1, 7], [3, 5], [0, 1, 2], [2, 5, 8]] = true := rfl
  have hr0_7 : restrictCNF [[1, 7], [3, 5], [0, 1, 2], [0, 3, 6], [2, 5, 8], [6, 7, 8]] 7 false = [[1], [3, 5], [6, 8], [0, 3, 6], [2, 5, 8]] := rfl
  have hn0_7 : isNormCNF [[1], [3, 5], [6, 8], [0, 3, 6], [2, 5, 8]] = true := rfl
  have hr1_7 : restrictCNF [[1, 7], [3, 5], [0, 1, 2], [0, 3, 6], [2, 5, 8], [6, 7, 8]] 7 true = [[3, 5], [0, 1, 2], [0, 3, 6], [2, 5, 8]] := rfl
  have hn1_7 : isNormCNF [[3, 5], [0, 1, 2], [0, 3, 6], [2, 5, 8]] = true := rfl
  have hr0_8 : restrictCNF [[1, 7], [3, 5], [0, 1, 2], [0, 3, 6], [2, 5, 8], [6, 7, 8]] 8 false = [[1, 7], [2, 5], [3, 5], [6, 7], [0, 1, 2], [0, 3, 6]] := rfl
  have hn0_8 : isNormCNF [[1, 7], [2, 5], [3, 5], [6, 7], [0, 1, 2], [0, 3, 6]] = true := rfl
  have hr1_8 : restrictCNF [[1, 7], [3, 5], [0, 1, 2], [0, 3, 6], [2, 5, 8], [6, 7, 8]] 8 true = [[1, 7], [3, 5], [0, 1, 2], [0, 3, 6]] := rfl
  have hn1_8 : isNormCNF [[1, 7], [3, 5], [0, 1, 2], [0, 3, 6]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 5, 6, 7, 8]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_K33_41) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_K33_41) (fg_km2_d2 hn hn1_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_K33_105) (fg_km2_d2 hn hn1_0 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_K33_230)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_K33_41) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_K33_41) (fg_km2_d2 hn hn1_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_K33_189) (fg_km3 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_K33_41)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_K33_41) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_K33_41) (fg_km2_d2 hn hn1_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_K33_213) (fg_km2_d2 hn hn1_0 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_K33_231)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K33_41) (fg_km1_d2 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K33_41) (fg_km2_d2 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K33_234) (fg_km2_d2 hn hn1_0 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K33_238)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_K33_41) (fg_km1_d2 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_K33_41) (fg_km2_d2 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_K33_239) (fg_km3 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_K33_41)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_K33_41) (fg_km1_d2 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_K33_41) (fg_km2_d2 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_K33_243) (fg_km2_d2 hn hn1_0 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_K33_244)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_K33_41) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_K33_41) (fg_km2_d2 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_K33_245) (fg_km3 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_K33_41)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_K33_105) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_K33_105) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_K33_230) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_K33_230)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_K33_105) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_K33_105) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_K33_230) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_K33_230)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K33_105) (fg_km1_d2 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K33_105) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K33_230) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K33_230)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_K33_105) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_K33_105) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_K33_230) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_K33_230)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_K33_105) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_K33_105) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_K33_230) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_K33_230)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_K33_105) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_K33_105) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_K33_230) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_K33_230)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_K33_189) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_K33_189) (fg_km2_d2 hn hn1_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_K33_213) (fg_km2_d2 hn hn1_2 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_K33_231)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K33_189) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K33_189) (fg_km2_d2 hn hn1_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K33_234) (fg_km2_d2 hn hn1_2 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K33_238)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_K33_189) (fg_km1_d2 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_K33_189) (fg_km2_d2 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_K33_239) (fg_km3 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_K33_189)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_K33_189) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_K33_189) (fg_km2_d2 hn hn1_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_K33_243) (fg_km2_d2 hn hn1_2 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_K33_244)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_K33_189) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_K33_189) (fg_km2_d2 hn hn1_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_K33_245) (fg_km3 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_K33_189)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K33_213) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K33_213) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K33_231) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K33_231)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_K33_213) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_K33_213) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_K33_231) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_K33_231)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_K33_213) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_K33_213) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_K33_231) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_K33_231)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_K33_213) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_K33_213) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_K33_231) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_K33_231)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_K33_234) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_K33_234) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_K33_238) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_K33_238)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_K33_234) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_K33_234) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_K33_238) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_K33_238)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_K33_234) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_K33_234) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_K33_238) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_K33_238)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_K33_239) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_K33_239) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_K33_243) (fg_km2_d2 hn hn1_6 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_K33_244)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_K33_239) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_K33_239) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_K33_245) (fg_km3 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_K33_239)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_K33_243) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_K33_243) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_K33_244) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_K33_244)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_K33_247 : FcLB (evalCNF [[3, 4], [3, 6], [6, 7]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_K33_248 : FcLB (evalCNF [[3, 4], [3, 6], [6, 7, 8]]) 5 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K33_247

theorem s_COVER_K33_249 : FcLB (evalCNF [[3, 4], [3, 6], [1, 4, 7], [6, 7, 8]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_K33_0 s_COVER_K33_248

end FcKernel.Certs
