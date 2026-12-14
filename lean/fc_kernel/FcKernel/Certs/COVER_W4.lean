import FcKernel.CertHelpers

namespace FcKernel.Certs

theorem s_COVER_W4_0 : FcLB (evalCNF [[4]]) 0 :=
  cnf_triv [[4]]

theorem s_COVER_W4_1 : FcLB (evalCNF [[4, 7]]) 1 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_0

theorem s_COVER_W4_2 : FcLB (evalCNF [[5], [4, 7]]) 2 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_1

theorem s_COVER_W4_3 : FcLB (evalCNF [[3], [5], [4, 7]]) 3 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_2

theorem s_COVER_W4_4 : FcLB (evalCNF [[3, 7], [4, 5], [4, 7]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W4_5 : FcLB (evalCNF [[2, 5], [4, 5], [4, 7]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W4_6 : FcLB (evalCNF [[2, 3], [2, 5], [3, 7]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W4_7 : FcLB (evalCNF [[2, 3], [3, 7], [4, 7]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W4_8 : FcLB (evalCNF [[2, 3], [2, 5], [4, 5]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W4_9 : FcLB (evalCNF [[4]]) 0 :=
  cnf_triv [[4]]

theorem s_COVER_W4_10 : FcLB (evalCNF [[4, 5]]) 1 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_9

theorem s_COVER_W4_11 : FcLB (evalCNF [[7], [4, 5]]) 2 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_10

theorem s_COVER_W4_12 : FcLB (evalCNF [[2], [7], [4, 5]]) 3 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_11

theorem s_COVER_W4_13 : FcLB (evalCNF [[2]]) 0 :=
  cnf_triv [[2]]

theorem s_COVER_W4_14 : FcLB (evalCNF [[2, 3]]) 1 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_13

theorem s_COVER_W4_15 : FcLB (evalCNF [[7], [2, 3]]) 2 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_14

theorem s_COVER_W4_16 : FcLB (evalCNF [[5], [7], [2, 3]]) 3 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_15

theorem s_COVER_W4_17 : FcLB (evalCNF [[3]]) 0 :=
  cnf_triv [[3]]

theorem s_COVER_W4_18 : FcLB (evalCNF [[3, 7]]) 1 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_17

theorem s_COVER_W4_19 : FcLB (evalCNF [[4], [3, 7]]) 2 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_18

theorem s_COVER_W4_20 : FcLB (evalCNF [[2], [4], [3, 7]]) 3 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_19

theorem s_COVER_W4_21 : FcLB (evalCNF [[2, 3], [2, 5], [3, 7], [4, 5], [4, 7]]) 7 :=
  have hn : isNormCNF [[2, 3], [2, 5], [3, 7], [4, 5], [4, 7]] = true := rfl
  have hr0_2 : restrictCNF [[2, 3], [2, 5], [3, 7], [4, 5], [4, 7]] 2 false = [[3], [5], [4, 7]] := rfl
  have hn0_2 : isNormCNF [[3], [5], [4, 7]] = true := rfl
  have hr1_2 : restrictCNF [[2, 3], [2, 5], [3, 7], [4, 5], [4, 7]] 2 true = [[3, 7], [4, 5], [4, 7]] := rfl
  have hr0_3 : restrictCNF [[2, 3], [2, 5], [3, 7], [4, 5], [4, 7]] 3 false = [[2], [7], [4, 5]] := rfl
  have hn0_3 : isNormCNF [[2], [7], [4, 5]] = true := rfl
  have hr1_3 : restrictCNF [[2, 3], [2, 5], [3, 7], [4, 5], [4, 7]] 3 true = [[2, 5], [4, 5], [4, 7]] := rfl
  have hn1_3 : isNormCNF [[2, 5], [4, 5], [4, 7]] = true := rfl
  have hr0_4 : restrictCNF [[2, 3], [2, 5], [3, 7], [4, 5], [4, 7]] 4 false = [[5], [7], [2, 3]] := rfl
  have hn0_4 : isNormCNF [[5], [7], [2, 3]] = true := rfl
  have hr1_4 : restrictCNF [[2, 3], [2, 5], [3, 7], [4, 5], [4, 7]] 4 true = [[2, 3], [2, 5], [3, 7]] := rfl
  have hn1_4 : isNormCNF [[2, 3], [2, 5], [3, 7]] = true := rfl
  have hr0_5 : restrictCNF [[2, 3], [2, 5], [3, 7], [4, 5], [4, 7]] 5 false = [[2], [4], [3, 7]] := rfl
  have hn0_5 : isNormCNF [[2], [4], [3, 7]] = true := rfl
  have hr1_5 : restrictCNF [[2, 3], [2, 5], [3, 7], [4, 5], [4, 7]] 5 true = [[2, 3], [3, 7], [4, 7]] := rfl
  have hn1_5 : isNormCNF [[2, 3], [3, 7], [4, 7]] = true := rfl
  have hr0_7 : restrictCNF [[2, 3], [2, 5], [3, 7], [4, 5], [4, 7]] 7 false = [[3], [4], [2, 5]] := rfl
  have hn0_7 : isNormCNF [[3], [4], [2, 5]] = true := rfl
  have hr1_7 : restrictCNF [[2, 3], [2, 5], [3, 7], [4, 5], [4, 7]] 7 true = [[2, 3], [2, 5], [4, 5]] := rfl
  have hn1_7 : isNormCNF [[2, 3], [2, 5], [4, 5]] = true := rfl
  cnf_first_gate (vs := [2, 3, 4, 5, 7]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W4_3 rfl (le_of_ble rfl) s_COVER_W4_4) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W4_5) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W4_4) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W4_4)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W4_3 rfl (le_of_ble rfl) s_COVER_W4_4) (fg_km2_d2 hn hn0_2 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W4_6) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W4_4) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W4_4)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W4_3 rfl (le_of_ble rfl) s_COVER_W4_4) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W4_7) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W4_4) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W4_4)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_3 rfl (le_of_ble rfl) s_COVER_W4_4) (fg_km2_d2 hn hn0_2 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_8) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_4) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_4)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W4_12 rfl (le_of_ble rfl) s_COVER_W4_5) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W4_6) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W4_5) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W4_5)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W4_12 rfl (le_of_ble rfl) s_COVER_W4_5) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W4_7) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W4_5) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W4_5)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_12 rfl (le_of_ble rfl) s_COVER_W4_5) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_8) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_5) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_5)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W4_16 rfl (le_of_ble rfl) s_COVER_W4_6) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W4_7) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W4_6) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W4_6)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_16 rfl (le_of_ble rfl) s_COVER_W4_6) (fg_km2_d2 hn hn0_4 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_8) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_6) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_6)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_20 rfl (le_of_ble rfl) s_COVER_W4_7) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_8) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_7) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_7)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_COVER_W4_22 : FcLB (evalCNF [[2, 3], [4, 5], [4, 7], [2, 5, 6], [3, 6, 7]]) 8 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_21

theorem s_COVER_W4_23 : FcLB (evalCNF [[4, 5], [4, 7], [5, 6]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W4_24 : FcLB (evalCNF [[3], [4, 5], [4, 7], [5, 6]]) 5 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_23

theorem s_COVER_W4_25 : FcLB (evalCNF [[4, 7], [5, 6], [3, 6, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W4_26 : FcLB (evalCNF [[4, 7], [5, 6], [6, 7]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W4_27 : FcLB (evalCNF [[1], [4, 7], [5, 6], [6, 7]]) 5 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_26

theorem s_COVER_W4_28 : FcLB (evalCNF [[4, 7], [5, 6], [1, 4, 5]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W4_29 : FcLB (evalCNF [[1, 3], [1, 5], [5, 6]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W4_30 : FcLB (evalCNF [[7], [1, 3], [1, 5], [5, 6]]) 5 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_29

theorem s_COVER_W4_31 : FcLB (evalCNF [[1, 3], [5, 6], [3, 6, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W4_32 : FcLB (evalCNF [[1, 3], [1, 4], [4, 7]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W4_33 : FcLB (evalCNF [[6], [1, 3], [1, 4], [4, 7]]) 5 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_32

theorem s_COVER_W4_34 : FcLB (evalCNF [[1, 3], [4, 7], [3, 6, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W4_35 : FcLB (evalCNF [[1, 3], [3, 7], [4, 7]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W4_36 : FcLB (evalCNF [[5], [1, 3], [3, 7], [4, 7]]) 5 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_35

theorem s_COVER_W4_37 : FcLB (evalCNF [[1, 3], [4, 7], [1, 4, 5]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W4_38 : FcLB (evalCNF [[1, 3], [4, 7], [5, 6], [1, 4, 5], [3, 6, 7]]) 8 :=
  have hn : isNormCNF [[1, 3], [4, 7], [5, 6], [1, 4, 5], [3, 6, 7]] = true := rfl
  have hr0_1 : restrictCNF [[1, 3], [4, 7], [5, 6], [1, 4, 5], [3, 6, 7]] 1 false = [[3], [4, 5], [4, 7], [5, 6]] := rfl
  have hr1_1 : restrictCNF [[1, 3], [4, 7], [5, 6], [1, 4, 5], [3, 6, 7]] 1 true = [[4, 7], [5, 6], [3, 6, 7]] := rfl
  have hr0_3 : restrictCNF [[1, 3], [4, 7], [5, 6], [1, 4, 5], [3, 6, 7]] 3 false = [[1], [4, 7], [5, 6], [6, 7]] := rfl
  have hn0_3 : isNormCNF [[1], [4, 7], [5, 6], [6, 7]] = true := rfl
  have hr1_3 : restrictCNF [[1, 3], [4, 7], [5, 6], [1, 4, 5], [3, 6, 7]] 3 true = [[4, 7], [5, 6], [1, 4, 5]] := rfl
  have hn1_3 : isNormCNF [[4, 7], [5, 6], [1, 4, 5]] = true := rfl
  have hr0_4 : restrictCNF [[1, 3], [4, 7], [5, 6], [1, 4, 5], [3, 6, 7]] 4 false = [[7], [1, 3], [1, 5], [5, 6]] := rfl
  have hn0_4 : isNormCNF [[7], [1, 3], [1, 5], [5, 6]] = true := rfl
  have hr1_4 : restrictCNF [[1, 3], [4, 7], [5, 6], [1, 4, 5], [3, 6, 7]] 4 true = [[1, 3], [5, 6], [3, 6, 7]] := rfl
  have hn1_4 : isNormCNF [[1, 3], [5, 6], [3, 6, 7]] = true := rfl
  have hr0_5 : restrictCNF [[1, 3], [4, 7], [5, 6], [1, 4, 5], [3, 6, 7]] 5 false = [[6], [1, 3], [1, 4], [4, 7]] := rfl
  have hn0_5 : isNormCNF [[6], [1, 3], [1, 4], [4, 7]] = true := rfl
  have hr1_5 : restrictCNF [[1, 3], [4, 7], [5, 6], [1, 4, 5], [3, 6, 7]] 5 true = [[1, 3], [4, 7], [3, 6, 7]] := rfl
  have hn1_5 : isNormCNF [[1, 3], [4, 7], [3, 6, 7]] = true := rfl
  have hr0_6 : restrictCNF [[1, 3], [4, 7], [5, 6], [1, 4, 5], [3, 6, 7]] 6 false = [[5], [1, 3], [3, 7], [4, 7]] := rfl
  have hn0_6 : isNormCNF [[5], [1, 3], [3, 7], [4, 7]] = true := rfl
  have hr1_6 : restrictCNF [[1, 3], [4, 7], [5, 6], [1, 4, 5], [3, 6, 7]] 6 true = [[1, 3], [4, 7], [1, 4, 5]] := rfl
  have hn1_6 : isNormCNF [[1, 3], [4, 7], [1, 4, 5]] = true := rfl
  have hr0_7 : restrictCNF [[1, 3], [4, 7], [5, 6], [1, 4, 5], [3, 6, 7]] 7 false = [[4], [1, 3], [3, 6], [5, 6]] := rfl
  have hn0_7 : isNormCNF [[4], [1, 3], [3, 6], [5, 6]] = true := rfl
  have hr1_7 : restrictCNF [[1, 3], [4, 7], [5, 6], [1, 4, 5], [3, 6, 7]] 7 true = [[1, 3], [5, 6], [1, 4, 5]] := rfl
  have hn1_7 : isNormCNF [[1, 3], [5, 6], [1, 4, 5]] = true := rfl
  cnf_first_gate (vs := [1, 3, 4, 5, 6, 7]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W4_24) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W4_24) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W4_25) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W4_25)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W4_24) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W4_24) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W4_25) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W4_25)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W4_24) (fg_km1_d2 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W4_24) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W4_25) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W4_25)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_24) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_24) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_25) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_25)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_24) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_24) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_25) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_25)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W4_27) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W4_27) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W4_28) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W4_28)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W4_27) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W4_27) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W4_28) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W4_28)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_27) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_27) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_28) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_28)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_27) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_27) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_28) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_28)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W4_30) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W4_30) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W4_31) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W4_31)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_30) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_30) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_31) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_31)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_30) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_30) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_31) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_31)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_33) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_33) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_34) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_34)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_33) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_33) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_34) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_34)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_36) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_36) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_37) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_37)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_COVER_W4_39 : FcLB (evalCNF [[6]]) 0 :=
  cnf_triv [[6]]

theorem s_COVER_W4_40 : FcLB (evalCNF [[6, 7]]) 1 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_39

theorem s_COVER_W4_41 : FcLB (evalCNF [[4], [6, 7]]) 2 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_40

theorem s_COVER_W4_42 : FcLB (evalCNF [[2], [4], [6, 7]]) 3 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_41

theorem s_COVER_W4_43 : FcLB (evalCNF [[2, 6], [4, 7], [6, 7]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W4_44 : FcLB (evalCNF [[1, 4], [4, 7], [6, 7]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W4_45 : FcLB (evalCNF [[1, 2], [2, 6], [6, 7]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W4_46 : FcLB (evalCNF [[1, 2], [1, 4], [4, 7]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W4_47 : FcLB (evalCNF [[1, 2], [1, 4], [2, 6]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W4_48 : FcLB (evalCNF [[6], [4, 7]]) 2 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_1

theorem s_COVER_W4_49 : FcLB (evalCNF [[1], [6], [4, 7]]) 3 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_48

theorem s_COVER_W4_50 : FcLB (evalCNF [[2]]) 0 :=
  cnf_triv [[2]]

theorem s_COVER_W4_51 : FcLB (evalCNF [[2, 6]]) 1 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_50

theorem s_COVER_W4_52 : FcLB (evalCNF [[7], [2, 6]]) 2 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_51

theorem s_COVER_W4_53 : FcLB (evalCNF [[1], [7], [2, 6]]) 3 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_52

theorem s_COVER_W4_54 : FcLB (evalCNF [[1]]) 0 :=
  cnf_triv [[1]]

theorem s_COVER_W4_55 : FcLB (evalCNF [[1, 4]]) 1 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_54

theorem s_COVER_W4_56 : FcLB (evalCNF [[7], [1, 4]]) 2 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_55

theorem s_COVER_W4_57 : FcLB (evalCNF [[2], [7], [1, 4]]) 3 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_56

theorem s_COVER_W4_58 : FcLB (evalCNF [[1, 2], [1, 4], [2, 6], [4, 7], [6, 7]]) 7 :=
  have hn : isNormCNF [[1, 2], [1, 4], [2, 6], [4, 7], [6, 7]] = true := rfl
  have hr0_1 : restrictCNF [[1, 2], [1, 4], [2, 6], [4, 7], [6, 7]] 1 false = [[2], [4], [6, 7]] := rfl
  have hn0_1 : isNormCNF [[2], [4], [6, 7]] = true := rfl
  have hr1_1 : restrictCNF [[1, 2], [1, 4], [2, 6], [4, 7], [6, 7]] 1 true = [[2, 6], [4, 7], [6, 7]] := rfl
  have hr0_2 : restrictCNF [[1, 2], [1, 4], [2, 6], [4, 7], [6, 7]] 2 false = [[1], [6], [4, 7]] := rfl
  have hn0_2 : isNormCNF [[1], [6], [4, 7]] = true := rfl
  have hr1_2 : restrictCNF [[1, 2], [1, 4], [2, 6], [4, 7], [6, 7]] 2 true = [[1, 4], [4, 7], [6, 7]] := rfl
  have hn1_2 : isNormCNF [[1, 4], [4, 7], [6, 7]] = true := rfl
  have hr0_4 : restrictCNF [[1, 2], [1, 4], [2, 6], [4, 7], [6, 7]] 4 false = [[1], [7], [2, 6]] := rfl
  have hn0_4 : isNormCNF [[1], [7], [2, 6]] = true := rfl
  have hr1_4 : restrictCNF [[1, 2], [1, 4], [2, 6], [4, 7], [6, 7]] 4 true = [[1, 2], [2, 6], [6, 7]] := rfl
  have hn1_4 : isNormCNF [[1, 2], [2, 6], [6, 7]] = true := rfl
  have hr0_6 : restrictCNF [[1, 2], [1, 4], [2, 6], [4, 7], [6, 7]] 6 false = [[2], [7], [1, 4]] := rfl
  have hn0_6 : isNormCNF [[2], [7], [1, 4]] = true := rfl
  have hr1_6 : restrictCNF [[1, 2], [1, 4], [2, 6], [4, 7], [6, 7]] 6 true = [[1, 2], [1, 4], [4, 7]] := rfl
  have hn1_6 : isNormCNF [[1, 2], [1, 4], [4, 7]] = true := rfl
  have hr0_7 : restrictCNF [[1, 2], [1, 4], [2, 6], [4, 7], [6, 7]] 7 false = [[4], [6], [1, 2]] := rfl
  have hn0_7 : isNormCNF [[4], [6], [1, 2]] = true := rfl
  have hr1_7 : restrictCNF [[1, 2], [1, 4], [2, 6], [4, 7], [6, 7]] 7 true = [[1, 2], [1, 4], [2, 6]] := rfl
  have hn1_7 : isNormCNF [[1, 2], [1, 4], [2, 6]] = true := rfl
  cnf_first_gate (vs := [1, 2, 4, 6, 7]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_2 hr0_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W4_42 rfl (le_of_ble rfl) s_COVER_W4_43) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W4_44) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W4_43) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W4_43)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W4_42 rfl (le_of_ble rfl) s_COVER_W4_43) (fg_km2_d2 hn hn0_1 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W4_45) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W4_43) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W4_43)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_42 rfl (le_of_ble rfl) s_COVER_W4_43) (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_46) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_43) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_43)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_42 rfl (le_of_ble rfl) s_COVER_W4_43) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_47) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_43) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_43)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W4_49 rfl (le_of_ble rfl) s_COVER_W4_44) (fg_km2_d2 hn hn0_2 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W4_45) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W4_44) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W4_44)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_49 rfl (le_of_ble rfl) s_COVER_W4_44) (fg_km2_d2 hn hn0_2 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_46) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_44) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_44)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_49 rfl (le_of_ble rfl) s_COVER_W4_44) (fg_km2_d2 hn hn0_2 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_47) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_44) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_44)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_53 rfl (le_of_ble rfl) s_COVER_W4_45) (fg_km2_d2 hn hn0_4 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_46) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_45) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_45)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_53 rfl (le_of_ble rfl) s_COVER_W4_45) (fg_km2_d2 hn hn0_4 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_47) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_45) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_45)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_57 rfl (le_of_ble rfl) s_COVER_W4_46) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_47) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_46) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_46)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_COVER_W4_59 : FcLB (evalCNF [[1, 2], [4, 7], [6, 7], [1, 4, 5], [2, 5, 6]]) 8 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_58

theorem s_COVER_W4_60 : FcLB (evalCNF [[5]]) 0 :=
  cnf_triv [[5]]

theorem s_COVER_W4_61 : FcLB (evalCNF [[2], [5]]) 1 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_60

theorem s_COVER_W4_62 : FcLB (evalCNF [[2]]) 0 :=
  cnf_triv [[2]]

theorem s_COVER_W4_63 : FcLB (evalCNF [[2, 5]]) 1 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_62

theorem s_COVER_W4_64 : FcLB (evalCNF [[5]]) 0 :=
  cnf_triv [[5]]

theorem s_COVER_W4_65 : FcLB (evalCNF [[1], [5]]) 1 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_64

theorem s_COVER_W4_66 : FcLB (evalCNF [[1]]) 0 :=
  cnf_triv [[1]]

theorem s_COVER_W4_67 : FcLB (evalCNF [[1, 5]]) 1 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_66

theorem s_COVER_W4_68 : FcLB (evalCNF [[1, 2], [1, 5], [2, 5]]) 4 :=
  have hn : isNormCNF [[1, 2], [1, 5], [2, 5]] = true := rfl
  have hr0_1 : restrictCNF [[1, 2], [1, 5], [2, 5]] 1 false = [[2], [5]] := rfl
  have hr1_1 : restrictCNF [[1, 2], [1, 5], [2, 5]] 1 true = [[2, 5]] := rfl
  have hr0_2 : restrictCNF [[1, 2], [1, 5], [2, 5]] 2 false = [[1], [5]] := rfl
  have hn0_2 : isNormCNF [[1], [5]] = true := rfl
  have hr1_2 : restrictCNF [[1, 2], [1, 5], [2, 5]] 2 true = [[1, 5]] := rfl
  have hn1_2 : isNormCNF [[1, 5]] = true := rfl
  have hr0_5 : restrictCNF [[1, 2], [1, 5], [2, 5]] 5 false = [[1], [2]] := rfl
  have hn0_5 : isNormCNF [[1], [2]] = true := rfl
  have hr1_5 : restrictCNF [[1, 2], [1, 5], [2, 5]] 5 true = [[1, 2]] := rfl
  have hn1_5 : isNormCNF [[1, 2]] = true := rfl
  cnf_first_gate (vs := [1, 2, 5]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W4_61) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W4_61) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W4_63) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W4_63)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W4_61) (fg_km1_d2 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W4_61) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W4_63) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W4_63)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W4_65) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W4_65) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W4_67) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W4_67)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩

theorem s_COVER_W4_69 : FcLB (evalCNF [[1, 2], [1, 5], [2, 5, 6]]) 5 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_68

theorem s_COVER_W4_70 : FcLB (evalCNF [[1, 5], [1, 2, 3], [2, 5, 6]]) 6 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_69

theorem s_COVER_W4_71 : FcLB (evalCNF [[7], [1, 5], [1, 2, 3], [2, 5, 6]]) 7 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_70

theorem s_COVER_W4_72 : FcLB (evalCNF [[6]]) 0 :=
  cnf_triv [[6]]

theorem s_COVER_W4_73 : FcLB (evalCNF [[3], [6]]) 1 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_72

theorem s_COVER_W4_74 : FcLB (evalCNF [[3]]) 0 :=
  cnf_triv [[3]]

theorem s_COVER_W4_75 : FcLB (evalCNF [[3, 6]]) 1 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_74

theorem s_COVER_W4_76 : FcLB (evalCNF [[6]]) 0 :=
  cnf_triv [[6]]

theorem s_COVER_W4_77 : FcLB (evalCNF [[2], [6]]) 1 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_76

theorem s_COVER_W4_78 : FcLB (evalCNF [[2, 3], [2, 6], [3, 6]]) 4 :=
  have hn : isNormCNF [[2, 3], [2, 6], [3, 6]] = true := rfl
  have hr0_2 : restrictCNF [[2, 3], [2, 6], [3, 6]] 2 false = [[3], [6]] := rfl
  have hr1_2 : restrictCNF [[2, 3], [2, 6], [3, 6]] 2 true = [[3, 6]] := rfl
  have hr0_3 : restrictCNF [[2, 3], [2, 6], [3, 6]] 3 false = [[2], [6]] := rfl
  have hn0_3 : isNormCNF [[2], [6]] = true := rfl
  have hr1_3 : restrictCNF [[2, 3], [2, 6], [3, 6]] 3 true = [[2, 6]] := rfl
  have hn1_3 : isNormCNF [[2, 6]] = true := rfl
  have hr0_6 : restrictCNF [[2, 3], [2, 6], [3, 6]] 6 false = [[2], [3]] := rfl
  have hn0_6 : isNormCNF [[2], [3]] = true := rfl
  have hr1_6 : restrictCNF [[2, 3], [2, 6], [3, 6]] 6 true = [[2, 3]] := rfl
  have hn1_6 : isNormCNF [[2, 3]] = true := rfl
  cnf_first_gate (vs := [2, 3, 6]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W4_73) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W4_73) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W4_75) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W4_75)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_73) (fg_km1_d2 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_73) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_75) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_75)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_77) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_77) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_51) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_51)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩

theorem s_COVER_W4_79 : FcLB (evalCNF [[2, 3], [2, 6], [3, 6, 7]]) 5 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_78

theorem s_COVER_W4_80 : FcLB (evalCNF [[2, 3], [2, 5, 6], [3, 6, 7]]) 6 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_79

theorem s_COVER_W4_81 : FcLB (evalCNF [[1, 2, 3], [2, 5, 6], [3, 6, 7]]) 7 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_80

theorem s_COVER_W4_82 : FcLB (evalCNF [[1, 4], [2, 6], [4, 7], [1, 2, 3], [3, 6, 7]]) 8 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_58

theorem s_COVER_W4_83 : FcLB (evalCNF [[2, 5], [3, 7], [4, 7], [1, 2, 3], [1, 4, 5]]) 8 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_21

theorem s_COVER_W4_84 : FcLB (evalCNF [[2, 3], [3, 6], [2, 5, 6]]) 5 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_78

theorem s_COVER_W4_85 : FcLB (evalCNF [[3, 6], [1, 2, 3], [2, 5, 6]]) 6 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_84

theorem s_COVER_W4_86 : FcLB (evalCNF [[4], [3, 6], [1, 2, 3], [2, 5, 6]]) 7 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_85

theorem s_COVER_W4_87 : FcLB (evalCNF [[1, 2], [1, 4, 5], [2, 5, 6]]) 6 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_69

theorem s_COVER_W4_88 : FcLB (evalCNF [[1, 2, 3], [1, 4, 5], [2, 5, 6]]) 7 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_87

theorem s_COVER_W4_89 : FcLB (evalCNF [[4, 7], [1, 2, 3], [1, 4, 5], [2, 5, 6], [3, 6, 7]]) 10 :=
  have hn : isNormCNF [[4, 7], [1, 2, 3], [1, 4, 5], [2, 5, 6], [3, 6, 7]] = true := rfl
  have hr0_1 : restrictCNF [[4, 7], [1, 2, 3], [1, 4, 5], [2, 5, 6], [3, 6, 7]] 1 false = [[2, 3], [4, 5], [4, 7], [2, 5, 6], [3, 6, 7]] := rfl
  have hr1_1 : restrictCNF [[4, 7], [1, 2, 3], [1, 4, 5], [2, 5, 6], [3, 6, 7]] 1 true = [[4, 7], [2, 5, 6], [3, 6, 7]] := rfl
  have hn1_1 : isNormCNF [[4, 7], [2, 5, 6], [3, 6, 7]] = true := rfl
  have hr0_2 : restrictCNF [[4, 7], [1, 2, 3], [1, 4, 5], [2, 5, 6], [3, 6, 7]] 2 false = [[1, 3], [4, 7], [5, 6], [1, 4, 5], [3, 6, 7]] := rfl
  have hn0_2 : isNormCNF [[1, 3], [4, 7], [5, 6], [1, 4, 5], [3, 6, 7]] = true := rfl
  have hr1_2 : restrictCNF [[4, 7], [1, 2, 3], [1, 4, 5], [2, 5, 6], [3, 6, 7]] 2 true = [[4, 7], [1, 4, 5], [3, 6, 7]] := rfl
  have hn1_2 : isNormCNF [[4, 7], [1, 4, 5], [3, 6, 7]] = true := rfl
  have hr0_3 : restrictCNF [[4, 7], [1, 2, 3], [1, 4, 5], [2, 5, 6], [3, 6, 7]] 3 false = [[1, 2], [4, 7], [6, 7], [1, 4, 5], [2, 5, 6]] := rfl
  have hn0_3 : isNormCNF [[1, 2], [4, 7], [6, 7], [1, 4, 5], [2, 5, 6]] = true := rfl
  have hr1_3 : restrictCNF [[4, 7], [1, 2, 3], [1, 4, 5], [2, 5, 6], [3, 6, 7]] 3 true = [[4, 7], [1, 4, 5], [2, 5, 6]] := rfl
  have hn1_3 : isNormCNF [[4, 7], [1, 4, 5], [2, 5, 6]] = true := rfl
  have hr0_4 : restrictCNF [[4, 7], [1, 2, 3], [1, 4, 5], [2, 5, 6], [3, 6, 7]] 4 false = [[7], [1, 5], [1, 2, 3], [2, 5, 6]] := rfl
  have hn0_4 : isNormCNF [[7], [1, 5], [1, 2, 3], [2, 5, 6]] = true := rfl
  have hr1_4 : restrictCNF [[4, 7], [1, 2, 3], [1, 4, 5], [2, 5, 6], [3, 6, 7]] 4 true = [[1, 2, 3], [2, 5, 6], [3, 6, 7]] := rfl
  have hn1_4 : isNormCNF [[1, 2, 3], [2, 5, 6], [3, 6, 7]] = true := rfl
  have hr0_5 : restrictCNF [[4, 7], [1, 2, 3], [1, 4, 5], [2, 5, 6], [3, 6, 7]] 5 false = [[1, 4], [2, 6], [4, 7], [1, 2, 3], [3, 6, 7]] := rfl
  have hn0_5 : isNormCNF [[1, 4], [2, 6], [4, 7], [1, 2, 3], [3, 6, 7]] = true := rfl
  have hr1_5 : restrictCNF [[4, 7], [1, 2, 3], [1, 4, 5], [2, 5, 6], [3, 6, 7]] 5 true = [[4, 7], [1, 2, 3], [3, 6, 7]] := rfl
  have hn1_5 : isNormCNF [[4, 7], [1, 2, 3], [3, 6, 7]] = true := rfl
  have hr0_6 : restrictCNF [[4, 7], [1, 2, 3], [1, 4, 5], [2, 5, 6], [3, 6, 7]] 6 false = [[2, 5], [3, 7], [4, 7], [1, 2, 3], [1, 4, 5]] := rfl
  have hn0_6 : isNormCNF [[2, 5], [3, 7], [4, 7], [1, 2, 3], [1, 4, 5]] = true := rfl
  have hr1_6 : restrictCNF [[4, 7], [1, 2, 3], [1, 4, 5], [2, 5, 6], [3, 6, 7]] 6 true = [[4, 7], [1, 2, 3], [1, 4, 5]] := rfl
  have hn1_6 : isNormCNF [[4, 7], [1, 2, 3], [1, 4, 5]] = true := rfl
  have hr0_7 : restrictCNF [[4, 7], [1, 2, 3], [1, 4, 5], [2, 5, 6], [3, 6, 7]] 7 false = [[4], [3, 6], [1, 2, 3], [2, 5, 6]] := rfl
  have hn0_7 : isNormCNF [[4], [3, 6], [1, 2, 3], [2, 5, 6]] = true := rfl
  have hr1_7 : restrictCNF [[4, 7], [1, 2, 3], [1, 4, 5], [2, 5, 6], [3, 6, 7]] 7 true = [[1, 2, 3], [1, 4, 5], [2, 5, 6]] := rfl
  have hn1_7 : isNormCNF [[1, 2, 3], [1, 4, 5], [2, 5, 6]] = true := rfl
  cnf_first_gate (vs := [1, 2, 3, 4, 5, 6, 7]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W4_22) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W4_22) (fg_km2_d2 hn hn1_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W4_38) (fg_km3 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W4_22)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W4_22) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W4_22) (fg_km2_d2 hn hn1_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W4_59) (fg_km3 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W4_22)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W4_22) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W4_22) (fg_km2_d2 hn hn1_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W4_71) (fg_km2_d2 hn hn1_1 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W4_81)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W4_22) (fg_km1_d2 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W4_22) (fg_km2_d2 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W4_82) (fg_km3 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W4_22)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_22) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_22) (fg_km2_d2 hn hn1_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_83) (fg_km3 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_22)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_22) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_22) (fg_km2_d2 hn hn1_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_86) (fg_km2_d2 hn hn1_1 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_88)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W4_38) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W4_38) (fg_km2_d2 hn hn1_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W4_59) (fg_km3 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W4_38)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W4_38) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W4_38) (fg_km2_d2 hn hn1_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W4_71) (fg_km2_d2 hn hn1_2 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W4_81)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W4_38) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W4_38) (fg_km2_d2 hn hn1_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W4_82) (fg_km3 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W4_38)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_38) (fg_km1_d2 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_38) (fg_km2_d2 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_83) (fg_km3 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_38)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_38) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_38) (fg_km2_d2 hn hn1_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_86) (fg_km2_d2 hn hn1_2 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_88)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W4_59) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W4_59) (fg_km2_d2 hn hn1_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W4_71) (fg_km2_d2 hn hn1_3 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W4_81)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W4_59) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W4_59) (fg_km2_d2 hn hn1_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W4_82) (fg_km3 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W4_59)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_59) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_59) (fg_km2_d2 hn hn1_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_83) (fg_km3 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_59)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_59) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_59) (fg_km2_d2 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_86) (fg_km2_d2 hn hn1_3 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_88)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W4_71) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W4_71) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W4_81) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W4_81)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_71) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_71) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_81) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_81)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_71) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_71) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_81) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_81)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_82) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_82) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_83) (fg_km3 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_82)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_82) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_82) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_86) (fg_km2_d2 hn hn1_5 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_88)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_83) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_83) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_86) (fg_km2_d2 hn hn1_6 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_88)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_W4_90 : FcLB (evalCNF [[5]]) 0 :=
  cnf_triv [[5]]

theorem s_COVER_W4_91 : FcLB (evalCNF [[5, 6]]) 1 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_90

theorem s_COVER_W4_92 : FcLB (evalCNF [[4], [5, 6]]) 2 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_91

theorem s_COVER_W4_93 : FcLB (evalCNF [[3], [4], [5, 6]]) 3 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_92

theorem s_COVER_W4_94 : FcLB (evalCNF [[3, 6], [4, 5], [5, 6]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W4_95 : FcLB (evalCNF [[0, 4], [4, 5], [5, 6]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W4_96 : FcLB (evalCNF [[0, 3], [3, 6], [5, 6]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W4_97 : FcLB (evalCNF [[0, 3], [0, 4], [3, 6]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W4_98 : FcLB (evalCNF [[0, 3], [0, 4], [4, 5]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W4_99 : FcLB (evalCNF [[6], [4, 5]]) 2 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_10

theorem s_COVER_W4_100 : FcLB (evalCNF [[0], [6], [4, 5]]) 3 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_99

theorem s_COVER_W4_101 : FcLB (evalCNF [[5], [3, 6]]) 2 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_75

theorem s_COVER_W4_102 : FcLB (evalCNF [[0], [5], [3, 6]]) 3 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_101

theorem s_COVER_W4_103 : FcLB (evalCNF [[0]]) 0 :=
  cnf_triv [[0]]

theorem s_COVER_W4_104 : FcLB (evalCNF [[0, 3]]) 1 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_103

theorem s_COVER_W4_105 : FcLB (evalCNF [[6], [0, 3]]) 2 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_104

theorem s_COVER_W4_106 : FcLB (evalCNF [[4], [6], [0, 3]]) 3 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_105

theorem s_COVER_W4_107 : FcLB (evalCNF [[0, 3], [0, 4], [3, 6], [4, 5], [5, 6]]) 7 :=
  have hn : isNormCNF [[0, 3], [0, 4], [3, 6], [4, 5], [5, 6]] = true := rfl
  have hr0_0 : restrictCNF [[0, 3], [0, 4], [3, 6], [4, 5], [5, 6]] 0 false = [[3], [4], [5, 6]] := rfl
  have hn0_0 : isNormCNF [[3], [4], [5, 6]] = true := rfl
  have hr1_0 : restrictCNF [[0, 3], [0, 4], [3, 6], [4, 5], [5, 6]] 0 true = [[3, 6], [4, 5], [5, 6]] := rfl
  have hr0_3 : restrictCNF [[0, 3], [0, 4], [3, 6], [4, 5], [5, 6]] 3 false = [[0], [6], [4, 5]] := rfl
  have hn0_3 : isNormCNF [[0], [6], [4, 5]] = true := rfl
  have hr1_3 : restrictCNF [[0, 3], [0, 4], [3, 6], [4, 5], [5, 6]] 3 true = [[0, 4], [4, 5], [5, 6]] := rfl
  have hn1_3 : isNormCNF [[0, 4], [4, 5], [5, 6]] = true := rfl
  have hr0_4 : restrictCNF [[0, 3], [0, 4], [3, 6], [4, 5], [5, 6]] 4 false = [[0], [5], [3, 6]] := rfl
  have hn0_4 : isNormCNF [[0], [5], [3, 6]] = true := rfl
  have hr1_4 : restrictCNF [[0, 3], [0, 4], [3, 6], [4, 5], [5, 6]] 4 true = [[0, 3], [3, 6], [5, 6]] := rfl
  have hn1_4 : isNormCNF [[0, 3], [3, 6], [5, 6]] = true := rfl
  have hr0_5 : restrictCNF [[0, 3], [0, 4], [3, 6], [4, 5], [5, 6]] 5 false = [[4], [6], [0, 3]] := rfl
  have hn0_5 : isNormCNF [[4], [6], [0, 3]] = true := rfl
  have hr1_5 : restrictCNF [[0, 3], [0, 4], [3, 6], [4, 5], [5, 6]] 5 true = [[0, 3], [0, 4], [3, 6]] := rfl
  have hn1_5 : isNormCNF [[0, 3], [0, 4], [3, 6]] = true := rfl
  have hr0_6 : restrictCNF [[0, 3], [0, 4], [3, 6], [4, 5], [5, 6]] 6 false = [[3], [5], [0, 4]] := rfl
  have hn0_6 : isNormCNF [[3], [5], [0, 4]] = true := rfl
  have hr1_6 : restrictCNF [[0, 3], [0, 4], [3, 6], [4, 5], [5, 6]] 6 true = [[0, 3], [0, 4], [4, 5]] := rfl
  have hn1_6 : isNormCNF [[0, 3], [0, 4], [4, 5]] = true := rfl
  cnf_first_gate (vs := [0, 3, 4, 5, 6]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W4_93 rfl (le_of_ble rfl) s_COVER_W4_94) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W4_95) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W4_94) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W4_94)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W4_93 rfl (le_of_ble rfl) s_COVER_W4_94) (fg_km2_d2 hn hn0_0 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W4_96) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W4_94) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W4_94)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W4_93 rfl (le_of_ble rfl) s_COVER_W4_94) (fg_km2_d2 hn hn0_0 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W4_97) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W4_94) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W4_94)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_93 rfl (le_of_ble rfl) s_COVER_W4_94) (fg_km2_d2 hn hn0_0 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_98) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_94) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_94)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W4_100 rfl (le_of_ble rfl) s_COVER_W4_95) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W4_96) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W4_95) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W4_95)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W4_100 rfl (le_of_ble rfl) s_COVER_W4_95) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W4_97) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W4_95) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W4_95)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_100 rfl (le_of_ble rfl) s_COVER_W4_95) (fg_km2_d2 hn hn0_3 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_98) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_95) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_95)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W4_102 rfl (le_of_ble rfl) s_COVER_W4_96) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W4_97) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W4_96) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W4_96)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_102 rfl (le_of_ble rfl) s_COVER_W4_96) (fg_km2_d2 hn hn0_4 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_98) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_96) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_96)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_106 rfl (le_of_ble rfl) s_COVER_W4_97) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_98) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_97) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_97)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_COVER_W4_108 : FcLB (evalCNF [[0, 3], [4, 5], [5, 6], [0, 4, 7], [3, 6, 7]]) 8 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_107

theorem s_COVER_W4_109 : FcLB (evalCNF [[4, 5], [4, 7], [6, 7]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W4_110 : FcLB (evalCNF [[2], [4, 5], [4, 7], [6, 7]]) 5 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_109

theorem s_COVER_W4_111 : FcLB (evalCNF [[4, 5], [6, 7], [2, 5, 6]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W4_112 : FcLB (evalCNF [[4, 5], [5, 6], [6, 7]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W4_113 : FcLB (evalCNF [[0], [4, 5], [5, 6], [6, 7]]) 5 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_112

theorem s_COVER_W4_114 : FcLB (evalCNF [[4, 5], [6, 7], [0, 4, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W4_115 : FcLB (evalCNF [[0, 2], [0, 7], [6, 7]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W4_116 : FcLB (evalCNF [[5], [0, 2], [0, 7], [6, 7]]) 5 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_115

theorem s_COVER_W4_117 : FcLB (evalCNF [[0, 2], [6, 7], [2, 5, 6]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W4_118 : FcLB (evalCNF [[0, 2], [2, 6], [6, 7]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W4_119 : FcLB (evalCNF [[4], [0, 2], [2, 6], [6, 7]]) 5 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_118

theorem s_COVER_W4_120 : FcLB (evalCNF [[0, 2], [6, 7], [0, 4, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W4_121 : FcLB (evalCNF [[0, 2], [2, 5], [4, 5]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W4_122 : FcLB (evalCNF [[7], [0, 2], [2, 5], [4, 5]]) 5 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_121

theorem s_COVER_W4_123 : FcLB (evalCNF [[0, 2], [4, 5], [0, 4, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W4_124 : FcLB (evalCNF [[0, 2], [4, 5], [6, 7], [0, 4, 7], [2, 5, 6]]) 8 :=
  have hn : isNormCNF [[0, 2], [4, 5], [6, 7], [0, 4, 7], [2, 5, 6]] = true := rfl
  have hr0_0 : restrictCNF [[0, 2], [4, 5], [6, 7], [0, 4, 7], [2, 5, 6]] 0 false = [[2], [4, 5], [4, 7], [6, 7]] := rfl
  have hr1_0 : restrictCNF [[0, 2], [4, 5], [6, 7], [0, 4, 7], [2, 5, 6]] 0 true = [[4, 5], [6, 7], [2, 5, 6]] := rfl
  have hr0_2 : restrictCNF [[0, 2], [4, 5], [6, 7], [0, 4, 7], [2, 5, 6]] 2 false = [[0], [4, 5], [5, 6], [6, 7]] := rfl
  have hn0_2 : isNormCNF [[0], [4, 5], [5, 6], [6, 7]] = true := rfl
  have hr1_2 : restrictCNF [[0, 2], [4, 5], [6, 7], [0, 4, 7], [2, 5, 6]] 2 true = [[4, 5], [6, 7], [0, 4, 7]] := rfl
  have hn1_2 : isNormCNF [[4, 5], [6, 7], [0, 4, 7]] = true := rfl
  have hr0_4 : restrictCNF [[0, 2], [4, 5], [6, 7], [0, 4, 7], [2, 5, 6]] 4 false = [[5], [0, 2], [0, 7], [6, 7]] := rfl
  have hn0_4 : isNormCNF [[5], [0, 2], [0, 7], [6, 7]] = true := rfl
  have hr1_4 : restrictCNF [[0, 2], [4, 5], [6, 7], [0, 4, 7], [2, 5, 6]] 4 true = [[0, 2], [6, 7], [2, 5, 6]] := rfl
  have hn1_4 : isNormCNF [[0, 2], [6, 7], [2, 5, 6]] = true := rfl
  have hr0_5 : restrictCNF [[0, 2], [4, 5], [6, 7], [0, 4, 7], [2, 5, 6]] 5 false = [[4], [0, 2], [2, 6], [6, 7]] := rfl
  have hn0_5 : isNormCNF [[4], [0, 2], [2, 6], [6, 7]] = true := rfl
  have hr1_5 : restrictCNF [[0, 2], [4, 5], [6, 7], [0, 4, 7], [2, 5, 6]] 5 true = [[0, 2], [6, 7], [0, 4, 7]] := rfl
  have hn1_5 : isNormCNF [[0, 2], [6, 7], [0, 4, 7]] = true := rfl
  have hr0_6 : restrictCNF [[0, 2], [4, 5], [6, 7], [0, 4, 7], [2, 5, 6]] 6 false = [[7], [0, 2], [2, 5], [4, 5]] := rfl
  have hn0_6 : isNormCNF [[7], [0, 2], [2, 5], [4, 5]] = true := rfl
  have hr1_6 : restrictCNF [[0, 2], [4, 5], [6, 7], [0, 4, 7], [2, 5, 6]] 6 true = [[0, 2], [4, 5], [0, 4, 7]] := rfl
  have hn1_6 : isNormCNF [[0, 2], [4, 5], [0, 4, 7]] = true := rfl
  have hr0_7 : restrictCNF [[0, 2], [4, 5], [6, 7], [0, 4, 7], [2, 5, 6]] 7 false = [[6], [0, 2], [0, 4], [4, 5]] := rfl
  have hn0_7 : isNormCNF [[6], [0, 2], [0, 4], [4, 5]] = true := rfl
  have hr1_7 : restrictCNF [[0, 2], [4, 5], [6, 7], [0, 4, 7], [2, 5, 6]] 7 true = [[0, 2], [4, 5], [2, 5, 6]] := rfl
  have hn1_7 : isNormCNF [[0, 2], [4, 5], [2, 5, 6]] = true := rfl
  cnf_first_gate (vs := [0, 2, 4, 5, 6, 7]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W4_110) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W4_110) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W4_111) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W4_111)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W4_110) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W4_110) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W4_111) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W4_111)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W4_110) (fg_km1_d2 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W4_110) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W4_111) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W4_111)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_110) (fg_km1_d2 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_110) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_111) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_111)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_110) (fg_km1_d2 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_110) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_111) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_111)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W4_113) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W4_113) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W4_114) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W4_114)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W4_113) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W4_113) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W4_114) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W4_114)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_113) (fg_km1_d2 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_113) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_114) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_114)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_113) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_113) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_114) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_114)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W4_116) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W4_116) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W4_117) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W4_117)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_116) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_116) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_117) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_117)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_116) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_116) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_117) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_117)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_119) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_119) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_120) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_120)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_119) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_119) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_120) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_120)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_122) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_122) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_123) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_123)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_COVER_W4_125 : FcLB (evalCNF [[7]]) 0 :=
  cnf_triv [[7]]

theorem s_COVER_W4_126 : FcLB (evalCNF [[3], [7]]) 1 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_125

theorem s_COVER_W4_127 : FcLB (evalCNF [[7]]) 0 :=
  cnf_triv [[7]]

theorem s_COVER_W4_128 : FcLB (evalCNF [[0], [7]]) 1 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_127

theorem s_COVER_W4_129 : FcLB (evalCNF [[0]]) 0 :=
  cnf_triv [[0]]

theorem s_COVER_W4_130 : FcLB (evalCNF [[0, 7]]) 1 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_129

theorem s_COVER_W4_131 : FcLB (evalCNF [[0, 3], [0, 7], [3, 7]]) 4 :=
  have hn : isNormCNF [[0, 3], [0, 7], [3, 7]] = true := rfl
  have hr0_0 : restrictCNF [[0, 3], [0, 7], [3, 7]] 0 false = [[3], [7]] := rfl
  have hr1_0 : restrictCNF [[0, 3], [0, 7], [3, 7]] 0 true = [[3, 7]] := rfl
  have hr0_3 : restrictCNF [[0, 3], [0, 7], [3, 7]] 3 false = [[0], [7]] := rfl
  have hn0_3 : isNormCNF [[0], [7]] = true := rfl
  have hr1_3 : restrictCNF [[0, 3], [0, 7], [3, 7]] 3 true = [[0, 7]] := rfl
  have hn1_3 : isNormCNF [[0, 7]] = true := rfl
  have hr0_7 : restrictCNF [[0, 3], [0, 7], [3, 7]] 7 false = [[0], [3]] := rfl
  have hn0_7 : isNormCNF [[0], [3]] = true := rfl
  have hr1_7 : restrictCNF [[0, 3], [0, 7], [3, 7]] 7 true = [[0, 3]] := rfl
  have hn1_7 : isNormCNF [[0, 3]] = true := rfl
  cnf_first_gate (vs := [0, 3, 7]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W4_126) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W4_126) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W4_18) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W4_18)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_126) (fg_km1_d2 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_126) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_18) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_18)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_128) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_128) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_130) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_130)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩

theorem s_COVER_W4_132 : FcLB (evalCNF [[0, 3], [0, 7], [3, 6, 7]]) 5 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_131

theorem s_COVER_W4_133 : FcLB (evalCNF [[0, 7], [0, 2, 3], [3, 6, 7]]) 6 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_132

theorem s_COVER_W4_134 : FcLB (evalCNF [[5], [0, 7], [0, 2, 3], [3, 6, 7]]) 7 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_133

theorem s_COVER_W4_135 : FcLB (evalCNF [[0, 2, 3], [2, 5, 6], [3, 6, 7]]) 7 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_80

theorem s_COVER_W4_136 : FcLB (evalCNF [[2, 6], [0, 2, 3], [3, 6, 7]]) 6 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_79

theorem s_COVER_W4_137 : FcLB (evalCNF [[4], [2, 6], [0, 2, 3], [3, 6, 7]]) 7 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_136

theorem s_COVER_W4_138 : FcLB (evalCNF [[0, 3], [0, 4, 7], [3, 6, 7]]) 6 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_132

theorem s_COVER_W4_139 : FcLB (evalCNF [[0, 2, 3], [0, 4, 7], [3, 6, 7]]) 7 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_138

theorem s_COVER_W4_140 : FcLB (evalCNF [[2, 5], [3, 7], [4, 5], [0, 2, 3], [0, 4, 7]]) 8 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_21

theorem s_COVER_W4_141 : FcLB (evalCNF [[0, 4], [3, 6], [4, 5], [0, 2, 3], [2, 5, 6]]) 8 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_107

theorem s_COVER_W4_142 : FcLB (evalCNF [[4, 5], [0, 2, 3], [0, 4, 7], [2, 5, 6], [3, 6, 7]]) 10 :=
  have hn : isNormCNF [[4, 5], [0, 2, 3], [0, 4, 7], [2, 5, 6], [3, 6, 7]] = true := rfl
  have hr0_0 : restrictCNF [[4, 5], [0, 2, 3], [0, 4, 7], [2, 5, 6], [3, 6, 7]] 0 false = [[2, 3], [4, 5], [4, 7], [2, 5, 6], [3, 6, 7]] := rfl
  have hr1_0 : restrictCNF [[4, 5], [0, 2, 3], [0, 4, 7], [2, 5, 6], [3, 6, 7]] 0 true = [[4, 5], [2, 5, 6], [3, 6, 7]] := rfl
  have hn1_0 : isNormCNF [[4, 5], [2, 5, 6], [3, 6, 7]] = true := rfl
  have hr0_2 : restrictCNF [[4, 5], [0, 2, 3], [0, 4, 7], [2, 5, 6], [3, 6, 7]] 2 false = [[0, 3], [4, 5], [5, 6], [0, 4, 7], [3, 6, 7]] := rfl
  have hn0_2 : isNormCNF [[0, 3], [4, 5], [5, 6], [0, 4, 7], [3, 6, 7]] = true := rfl
  have hr1_2 : restrictCNF [[4, 5], [0, 2, 3], [0, 4, 7], [2, 5, 6], [3, 6, 7]] 2 true = [[4, 5], [0, 4, 7], [3, 6, 7]] := rfl
  have hn1_2 : isNormCNF [[4, 5], [0, 4, 7], [3, 6, 7]] = true := rfl
  have hr0_3 : restrictCNF [[4, 5], [0, 2, 3], [0, 4, 7], [2, 5, 6], [3, 6, 7]] 3 false = [[0, 2], [4, 5], [6, 7], [0, 4, 7], [2, 5, 6]] := rfl
  have hn0_3 : isNormCNF [[0, 2], [4, 5], [6, 7], [0, 4, 7], [2, 5, 6]] = true := rfl
  have hr1_3 : restrictCNF [[4, 5], [0, 2, 3], [0, 4, 7], [2, 5, 6], [3, 6, 7]] 3 true = [[4, 5], [0, 4, 7], [2, 5, 6]] := rfl
  have hn1_3 : isNormCNF [[4, 5], [0, 4, 7], [2, 5, 6]] = true := rfl
  have hr0_4 : restrictCNF [[4, 5], [0, 2, 3], [0, 4, 7], [2, 5, 6], [3, 6, 7]] 4 false = [[5], [0, 7], [0, 2, 3], [3, 6, 7]] := rfl
  have hn0_4 : isNormCNF [[5], [0, 7], [0, 2, 3], [3, 6, 7]] = true := rfl
  have hr1_4 : restrictCNF [[4, 5], [0, 2, 3], [0, 4, 7], [2, 5, 6], [3, 6, 7]] 4 true = [[0, 2, 3], [2, 5, 6], [3, 6, 7]] := rfl
  have hn1_4 : isNormCNF [[0, 2, 3], [2, 5, 6], [3, 6, 7]] = true := rfl
  have hr0_5 : restrictCNF [[4, 5], [0, 2, 3], [0, 4, 7], [2, 5, 6], [3, 6, 7]] 5 false = [[4], [2, 6], [0, 2, 3], [3, 6, 7]] := rfl
  have hn0_5 : isNormCNF [[4], [2, 6], [0, 2, 3], [3, 6, 7]] = true := rfl
  have hr1_5 : restrictCNF [[4, 5], [0, 2, 3], [0, 4, 7], [2, 5, 6], [3, 6, 7]] 5 true = [[0, 2, 3], [0, 4, 7], [3, 6, 7]] := rfl
  have hn1_5 : isNormCNF [[0, 2, 3], [0, 4, 7], [3, 6, 7]] = true := rfl
  have hr0_6 : restrictCNF [[4, 5], [0, 2, 3], [0, 4, 7], [2, 5, 6], [3, 6, 7]] 6 false = [[2, 5], [3, 7], [4, 5], [0, 2, 3], [0, 4, 7]] := rfl
  have hn0_6 : isNormCNF [[2, 5], [3, 7], [4, 5], [0, 2, 3], [0, 4, 7]] = true := rfl
  have hr1_6 : restrictCNF [[4, 5], [0, 2, 3], [0, 4, 7], [2, 5, 6], [3, 6, 7]] 6 true = [[4, 5], [0, 2, 3], [0, 4, 7]] := rfl
  have hn1_6 : isNormCNF [[4, 5], [0, 2, 3], [0, 4, 7]] = true := rfl
  have hr0_7 : restrictCNF [[4, 5], [0, 2, 3], [0, 4, 7], [2, 5, 6], [3, 6, 7]] 7 false = [[0, 4], [3, 6], [4, 5], [0, 2, 3], [2, 5, 6]] := rfl
  have hn0_7 : isNormCNF [[0, 4], [3, 6], [4, 5], [0, 2, 3], [2, 5, 6]] = true := rfl
  have hr1_7 : restrictCNF [[4, 5], [0, 2, 3], [0, 4, 7], [2, 5, 6], [3, 6, 7]] 7 true = [[4, 5], [0, 2, 3], [2, 5, 6]] := rfl
  have hn1_7 : isNormCNF [[4, 5], [0, 2, 3], [2, 5, 6]] = true := rfl
  cnf_first_gate (vs := [0, 2, 3, 4, 5, 6, 7]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W4_22) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W4_22) (fg_km2_d2 hn hn1_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W4_108) (fg_km3 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W4_22)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W4_22) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W4_22) (fg_km2_d2 hn hn1_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W4_124) (fg_km3 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W4_22)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W4_22) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W4_22) (fg_km2_d2 hn hn1_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W4_134) (fg_km2_d2 hn hn1_0 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W4_135)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W4_22) (fg_km1_d2 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W4_22) (fg_km2_d2 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W4_137) (fg_km2_d2 hn hn1_0 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W4_139)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_22) (fg_km1_d2 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_22) (fg_km2_d2 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_140) (fg_km3 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_22)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_22) (fg_km1_d2 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_22) (fg_km2_d2 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_141) (fg_km3 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_22)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W4_108) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W4_108) (fg_km2_d2 hn hn1_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W4_124) (fg_km3 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W4_108)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W4_108) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W4_108) (fg_km2_d2 hn hn1_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W4_134) (fg_km2_d2 hn hn1_2 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W4_135)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W4_108) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W4_108) (fg_km2_d2 hn hn1_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W4_137) (fg_km2_d2 hn hn1_2 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W4_139)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_108) (fg_km1_d2 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_108) (fg_km2_d2 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_140) (fg_km3 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_108)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_108) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_108) (fg_km2_d2 hn hn1_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_141) (fg_km3 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_108)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W4_124) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W4_124) (fg_km2_d2 hn hn1_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W4_134) (fg_km2_d2 hn hn1_3 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W4_135)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W4_124) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W4_124) (fg_km2_d2 hn hn1_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W4_137) (fg_km2_d2 hn hn1_3 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W4_139)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_124) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_124) (fg_km2_d2 hn hn1_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_140) (fg_km3 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_124)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_124) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_124) (fg_km2_d2 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_141) (fg_km3 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_124)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W4_134) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W4_134) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W4_135) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W4_135)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_134) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_134) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_135) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_135)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_134) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_134) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_135) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_135)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_137) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_137) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_139) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_139)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_137) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_137) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_139) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_139)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_140) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_140) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_141) (fg_km3 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_140)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_W4_143 : FcLB (evalCNF [[7], [5, 6]]) 2 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_91

theorem s_COVER_W4_144 : FcLB (evalCNF [[1], [7], [5, 6]]) 3 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_143

theorem s_COVER_W4_145 : FcLB (evalCNF [[1, 5], [5, 6], [6, 7]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W4_146 : FcLB (evalCNF [[0, 7], [5, 6], [6, 7]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W4_147 : FcLB (evalCNF [[0, 1], [0, 7], [6, 7]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W4_148 : FcLB (evalCNF [[0, 1], [0, 7], [1, 5]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W4_149 : FcLB (evalCNF [[0, 1], [1, 5], [5, 6]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W4_150 : FcLB (evalCNF [[5], [6, 7]]) 2 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_40

theorem s_COVER_W4_151 : FcLB (evalCNF [[0], [5], [6, 7]]) 3 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_150

theorem s_COVER_W4_152 : FcLB (evalCNF [[6], [0, 7]]) 2 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_130

theorem s_COVER_W4_153 : FcLB (evalCNF [[1], [6], [0, 7]]) 3 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_152

theorem s_COVER_W4_154 : FcLB (evalCNF [[0]]) 0 :=
  cnf_triv [[0]]

theorem s_COVER_W4_155 : FcLB (evalCNF [[0, 1]]) 1 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_154

theorem s_COVER_W4_156 : FcLB (evalCNF [[7], [0, 1]]) 2 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_155

theorem s_COVER_W4_157 : FcLB (evalCNF [[5], [7], [0, 1]]) 3 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_156

theorem s_COVER_W4_158 : FcLB (evalCNF [[0, 1], [0, 7], [1, 5], [5, 6], [6, 7]]) 7 :=
  have hn : isNormCNF [[0, 1], [0, 7], [1, 5], [5, 6], [6, 7]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [0, 7], [1, 5], [5, 6], [6, 7]] 0 false = [[1], [7], [5, 6]] := rfl
  have hn0_0 : isNormCNF [[1], [7], [5, 6]] = true := rfl
  have hr1_0 : restrictCNF [[0, 1], [0, 7], [1, 5], [5, 6], [6, 7]] 0 true = [[1, 5], [5, 6], [6, 7]] := rfl
  have hr0_1 : restrictCNF [[0, 1], [0, 7], [1, 5], [5, 6], [6, 7]] 1 false = [[0], [5], [6, 7]] := rfl
  have hn0_1 : isNormCNF [[0], [5], [6, 7]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [0, 7], [1, 5], [5, 6], [6, 7]] 1 true = [[0, 7], [5, 6], [6, 7]] := rfl
  have hn1_1 : isNormCNF [[0, 7], [5, 6], [6, 7]] = true := rfl
  have hr0_5 : restrictCNF [[0, 1], [0, 7], [1, 5], [5, 6], [6, 7]] 5 false = [[1], [6], [0, 7]] := rfl
  have hn0_5 : isNormCNF [[1], [6], [0, 7]] = true := rfl
  have hr1_5 : restrictCNF [[0, 1], [0, 7], [1, 5], [5, 6], [6, 7]] 5 true = [[0, 1], [0, 7], [6, 7]] := rfl
  have hn1_5 : isNormCNF [[0, 1], [0, 7], [6, 7]] = true := rfl
  have hr0_6 : restrictCNF [[0, 1], [0, 7], [1, 5], [5, 6], [6, 7]] 6 false = [[5], [7], [0, 1]] := rfl
  have hn0_6 : isNormCNF [[5], [7], [0, 1]] = true := rfl
  have hr1_6 : restrictCNF [[0, 1], [0, 7], [1, 5], [5, 6], [6, 7]] 6 true = [[0, 1], [0, 7], [1, 5]] := rfl
  have hn1_6 : isNormCNF [[0, 1], [0, 7], [1, 5]] = true := rfl
  have hr0_7 : restrictCNF [[0, 1], [0, 7], [1, 5], [5, 6], [6, 7]] 7 false = [[0], [6], [1, 5]] := rfl
  have hn0_7 : isNormCNF [[0], [6], [1, 5]] = true := rfl
  have hr1_7 : restrictCNF [[0, 1], [0, 7], [1, 5], [5, 6], [6, 7]] 7 true = [[0, 1], [1, 5], [5, 6]] := rfl
  have hn1_7 : isNormCNF [[0, 1], [1, 5], [5, 6]] = true := rfl
  cnf_first_gate (vs := [0, 1, 5, 6, 7]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_1 hr0_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W4_144 rfl (le_of_ble rfl) s_COVER_W4_145) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W4_146) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W4_145) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W4_145)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W4_144 rfl (le_of_ble rfl) s_COVER_W4_145) (fg_km2_d2 hn hn0_0 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W4_147) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W4_145) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W4_145)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_144 rfl (le_of_ble rfl) s_COVER_W4_145) (fg_km2_d2 hn hn0_0 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_148) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_145) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_145)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_144 rfl (le_of_ble rfl) s_COVER_W4_145) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_149) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_145) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_145)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W4_151 rfl (le_of_ble rfl) s_COVER_W4_146) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W4_147) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W4_146) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W4_146)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_151 rfl (le_of_ble rfl) s_COVER_W4_146) (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_148) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_146) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_146)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_151 rfl (le_of_ble rfl) s_COVER_W4_146) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_149) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_146) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_146)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_153 rfl (le_of_ble rfl) s_COVER_W4_147) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_148) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_147) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_147)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_153 rfl (le_of_ble rfl) s_COVER_W4_147) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_149) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_147) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_147)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_157 rfl (le_of_ble rfl) s_COVER_W4_148) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_149) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_148) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_148)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_COVER_W4_159 : FcLB (evalCNF [[0, 1], [5, 6], [6, 7], [0, 4, 7], [1, 4, 5]]) 8 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_158

theorem s_COVER_W4_160 : FcLB (evalCNF [[0, 7], [1, 5], [5, 6], [0, 1, 3], [3, 6, 7]]) 8 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_158

theorem s_COVER_W4_161 : FcLB (evalCNF [[4]]) 0 :=
  cnf_triv [[4]]

theorem s_COVER_W4_162 : FcLB (evalCNF [[1], [4]]) 1 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_161

theorem s_COVER_W4_163 : FcLB (evalCNF [[4]]) 0 :=
  cnf_triv [[4]]

theorem s_COVER_W4_164 : FcLB (evalCNF [[0], [4]]) 1 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_163

theorem s_COVER_W4_165 : FcLB (evalCNF [[0]]) 0 :=
  cnf_triv [[0]]

theorem s_COVER_W4_166 : FcLB (evalCNF [[0, 4]]) 1 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_165

theorem s_COVER_W4_167 : FcLB (evalCNF [[0, 1], [0, 4], [1, 4]]) 4 :=
  have hn : isNormCNF [[0, 1], [0, 4], [1, 4]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [0, 4], [1, 4]] 0 false = [[1], [4]] := rfl
  have hr1_0 : restrictCNF [[0, 1], [0, 4], [1, 4]] 0 true = [[1, 4]] := rfl
  have hr0_1 : restrictCNF [[0, 1], [0, 4], [1, 4]] 1 false = [[0], [4]] := rfl
  have hn0_1 : isNormCNF [[0], [4]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [0, 4], [1, 4]] 1 true = [[0, 4]] := rfl
  have hn1_1 : isNormCNF [[0, 4]] = true := rfl
  have hr0_4 : restrictCNF [[0, 1], [0, 4], [1, 4]] 4 false = [[0], [1]] := rfl
  have hn0_4 : isNormCNF [[0], [1]] = true := rfl
  have hr1_4 : restrictCNF [[0, 1], [0, 4], [1, 4]] 4 true = [[0, 1]] := rfl
  have hn1_4 : isNormCNF [[0, 1]] = true := rfl
  cnf_first_gate (vs := [0, 1, 4]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W4_162) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W4_162) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W4_55) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W4_55)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W4_162) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W4_162) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W4_55) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W4_55)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W4_164) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W4_164) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W4_166) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W4_166)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩

theorem s_COVER_W4_168 : FcLB (evalCNF [[0, 1], [1, 4], [0, 4, 7]]) 5 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_167

theorem s_COVER_W4_169 : FcLB (evalCNF [[1, 4], [0, 1, 3], [0, 4, 7]]) 6 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_168

theorem s_COVER_W4_170 : FcLB (evalCNF [[6], [1, 4], [0, 1, 3], [0, 4, 7]]) 7 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_169

theorem s_COVER_W4_171 : FcLB (evalCNF [[0, 1, 3], [0, 4, 7], [3, 6, 7]]) 7 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_138

theorem s_COVER_W4_172 : FcLB (evalCNF [[0, 3], [3, 7], [0, 4, 7]]) 5 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_131

theorem s_COVER_W4_173 : FcLB (evalCNF [[3, 7], [0, 1, 3], [0, 4, 7]]) 6 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_172

theorem s_COVER_W4_174 : FcLB (evalCNF [[5], [3, 7], [0, 1, 3], [0, 4, 7]]) 7 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_173

theorem s_COVER_W4_175 : FcLB (evalCNF [[0, 1], [0, 4, 7], [1, 4, 5]]) 6 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_168

theorem s_COVER_W4_176 : FcLB (evalCNF [[0, 1, 3], [0, 4, 7], [1, 4, 5]]) 7 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_175

theorem s_COVER_W4_177 : FcLB (evalCNF [[0, 4], [3, 6], [5, 6], [0, 1, 3], [1, 4, 5]]) 8 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_107

theorem s_COVER_W4_178 : FcLB (evalCNF [[5, 6], [0, 1, 3], [0, 4, 7], [1, 4, 5], [3, 6, 7]]) 10 :=
  have hn : isNormCNF [[5, 6], [0, 1, 3], [0, 4, 7], [1, 4, 5], [3, 6, 7]] = true := rfl
  have hr0_0 : restrictCNF [[5, 6], [0, 1, 3], [0, 4, 7], [1, 4, 5], [3, 6, 7]] 0 false = [[1, 3], [4, 7], [5, 6], [1, 4, 5], [3, 6, 7]] := rfl
  have hr1_0 : restrictCNF [[5, 6], [0, 1, 3], [0, 4, 7], [1, 4, 5], [3, 6, 7]] 0 true = [[5, 6], [1, 4, 5], [3, 6, 7]] := rfl
  have hn1_0 : isNormCNF [[5, 6], [1, 4, 5], [3, 6, 7]] = true := rfl
  have hr0_1 : restrictCNF [[5, 6], [0, 1, 3], [0, 4, 7], [1, 4, 5], [3, 6, 7]] 1 false = [[0, 3], [4, 5], [5, 6], [0, 4, 7], [3, 6, 7]] := rfl
  have hn0_1 : isNormCNF [[0, 3], [4, 5], [5, 6], [0, 4, 7], [3, 6, 7]] = true := rfl
  have hr1_1 : restrictCNF [[5, 6], [0, 1, 3], [0, 4, 7], [1, 4, 5], [3, 6, 7]] 1 true = [[5, 6], [0, 4, 7], [3, 6, 7]] := rfl
  have hn1_1 : isNormCNF [[5, 6], [0, 4, 7], [3, 6, 7]] = true := rfl
  have hr0_3 : restrictCNF [[5, 6], [0, 1, 3], [0, 4, 7], [1, 4, 5], [3, 6, 7]] 3 false = [[0, 1], [5, 6], [6, 7], [0, 4, 7], [1, 4, 5]] := rfl
  have hn0_3 : isNormCNF [[0, 1], [5, 6], [6, 7], [0, 4, 7], [1, 4, 5]] = true := rfl
  have hr1_3 : restrictCNF [[5, 6], [0, 1, 3], [0, 4, 7], [1, 4, 5], [3, 6, 7]] 3 true = [[5, 6], [0, 4, 7], [1, 4, 5]] := rfl
  have hn1_3 : isNormCNF [[5, 6], [0, 4, 7], [1, 4, 5]] = true := rfl
  have hr0_4 : restrictCNF [[5, 6], [0, 1, 3], [0, 4, 7], [1, 4, 5], [3, 6, 7]] 4 false = [[0, 7], [1, 5], [5, 6], [0, 1, 3], [3, 6, 7]] := rfl
  have hn0_4 : isNormCNF [[0, 7], [1, 5], [5, 6], [0, 1, 3], [3, 6, 7]] = true := rfl
  have hr1_4 : restrictCNF [[5, 6], [0, 1, 3], [0, 4, 7], [1, 4, 5], [3, 6, 7]] 4 true = [[5, 6], [0, 1, 3], [3, 6, 7]] := rfl
  have hn1_4 : isNormCNF [[5, 6], [0, 1, 3], [3, 6, 7]] = true := rfl
  have hr0_5 : restrictCNF [[5, 6], [0, 1, 3], [0, 4, 7], [1, 4, 5], [3, 6, 7]] 5 false = [[6], [1, 4], [0, 1, 3], [0, 4, 7]] := rfl
  have hn0_5 : isNormCNF [[6], [1, 4], [0, 1, 3], [0, 4, 7]] = true := rfl
  have hr1_5 : restrictCNF [[5, 6], [0, 1, 3], [0, 4, 7], [1, 4, 5], [3, 6, 7]] 5 true = [[0, 1, 3], [0, 4, 7], [3, 6, 7]] := rfl
  have hn1_5 : isNormCNF [[0, 1, 3], [0, 4, 7], [3, 6, 7]] = true := rfl
  have hr0_6 : restrictCNF [[5, 6], [0, 1, 3], [0, 4, 7], [1, 4, 5], [3, 6, 7]] 6 false = [[5], [3, 7], [0, 1, 3], [0, 4, 7]] := rfl
  have hn0_6 : isNormCNF [[5], [3, 7], [0, 1, 3], [0, 4, 7]] = true := rfl
  have hr1_6 : restrictCNF [[5, 6], [0, 1, 3], [0, 4, 7], [1, 4, 5], [3, 6, 7]] 6 true = [[0, 1, 3], [0, 4, 7], [1, 4, 5]] := rfl
  have hn1_6 : isNormCNF [[0, 1, 3], [0, 4, 7], [1, 4, 5]] = true := rfl
  have hr0_7 : restrictCNF [[5, 6], [0, 1, 3], [0, 4, 7], [1, 4, 5], [3, 6, 7]] 7 false = [[0, 4], [3, 6], [5, 6], [0, 1, 3], [1, 4, 5]] := rfl
  have hn0_7 : isNormCNF [[0, 4], [3, 6], [5, 6], [0, 1, 3], [1, 4, 5]] = true := rfl
  have hr1_7 : restrictCNF [[5, 6], [0, 1, 3], [0, 4, 7], [1, 4, 5], [3, 6, 7]] 7 true = [[5, 6], [0, 1, 3], [1, 4, 5]] := rfl
  have hn1_7 : isNormCNF [[5, 6], [0, 1, 3], [1, 4, 5]] = true := rfl
  cnf_first_gate (vs := [0, 1, 3, 4, 5, 6, 7]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W4_38) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W4_38) (fg_km2_d2 hn hn1_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W4_108) (fg_km3 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W4_38)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W4_38) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W4_38) (fg_km2_d2 hn hn1_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W4_159) (fg_km3 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W4_38)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W4_38) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W4_38) (fg_km2_d2 hn hn1_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W4_160) (fg_km3 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W4_38)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W4_38) (fg_km1_d2 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W4_38) (fg_km2_d2 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W4_170) (fg_km2_d2 hn hn1_0 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W4_171)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_38) (fg_km1_d2 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_38) (fg_km2_d2 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_174) (fg_km2_d2 hn hn1_0 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_176)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_38) (fg_km1_d2 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_38) (fg_km2_d2 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_177) (fg_km3 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_38)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W4_108) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W4_108) (fg_km2_d2 hn hn1_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W4_159) (fg_km3 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W4_108)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W4_108) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W4_108) (fg_km2_d2 hn hn1_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W4_160) (fg_km3 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W4_108)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W4_108) (fg_km1_d2 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W4_108) (fg_km2_d2 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W4_170) (fg_km2_d2 hn hn1_1 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W4_171)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_108) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_108) (fg_km2_d2 hn hn1_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_174) (fg_km2_d2 hn hn1_1 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_176)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_108) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_108) (fg_km2_d2 hn hn1_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_177) (fg_km3 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_108)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W4_159) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W4_159) (fg_km2_d2 hn hn1_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W4_160) (fg_km3 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W4_159)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W4_159) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W4_159) (fg_km2_d2 hn hn1_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W4_170) (fg_km2_d2 hn hn1_3 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W4_171)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_159) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_159) (fg_km2_d2 hn hn1_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_174) (fg_km2_d2 hn hn1_3 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_176)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_159) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_159) (fg_km2_d2 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_177) (fg_km3 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_159)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W4_160) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W4_160) (fg_km2_d2 hn hn1_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W4_170) (fg_km2_d2 hn hn1_4 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W4_171)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_160) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_160) (fg_km2_d2 hn hn1_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_174) (fg_km2_d2 hn hn1_4 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_176)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_160) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_160) (fg_km2_d2 hn hn1_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_177) (fg_km3 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_160)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_170) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_170) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_171) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_171)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_170) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_170) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_171) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_171)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_174) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_174) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_176) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_176)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_W4_179 : FcLB (evalCNF [[0, 7], [1, 5], [6, 7], [0, 1, 2], [2, 5, 6]]) 8 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_158

theorem s_COVER_W4_180 : FcLB (evalCNF [[1, 4], [2, 6], [6, 7], [0, 1, 2], [0, 4, 7]]) 8 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_58

theorem s_COVER_W4_181 : FcLB (evalCNF [[1, 2], [2, 5], [1, 4, 5]]) 5 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_68

theorem s_COVER_W4_182 : FcLB (evalCNF [[2, 5], [0, 1, 2], [1, 4, 5]]) 6 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_181

theorem s_COVER_W4_183 : FcLB (evalCNF [[7], [2, 5], [0, 1, 2], [1, 4, 5]]) 7 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_182

theorem s_COVER_W4_184 : FcLB (evalCNF [[0, 1, 2], [0, 4, 7], [1, 4, 5]]) 7 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_175

theorem s_COVER_W4_185 : FcLB (evalCNF [[0, 1], [0, 4], [1, 4, 5]]) 5 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_167

theorem s_COVER_W4_186 : FcLB (evalCNF [[0, 4], [0, 1, 2], [1, 4, 5]]) 6 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_185

theorem s_COVER_W4_187 : FcLB (evalCNF [[6], [0, 4], [0, 1, 2], [1, 4, 5]]) 7 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_186

theorem s_COVER_W4_188 : FcLB (evalCNF [[0, 1, 2], [1, 4, 5], [2, 5, 6]]) 7 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_87

theorem s_COVER_W4_189 : FcLB (evalCNF [[6, 7], [0, 1, 2], [0, 4, 7], [1, 4, 5], [2, 5, 6]]) 10 :=
  have hn : isNormCNF [[6, 7], [0, 1, 2], [0, 4, 7], [1, 4, 5], [2, 5, 6]] = true := rfl
  have hr0_0 : restrictCNF [[6, 7], [0, 1, 2], [0, 4, 7], [1, 4, 5], [2, 5, 6]] 0 false = [[1, 2], [4, 7], [6, 7], [1, 4, 5], [2, 5, 6]] := rfl
  have hr1_0 : restrictCNF [[6, 7], [0, 1, 2], [0, 4, 7], [1, 4, 5], [2, 5, 6]] 0 true = [[6, 7], [1, 4, 5], [2, 5, 6]] := rfl
  have hn1_0 : isNormCNF [[6, 7], [1, 4, 5], [2, 5, 6]] = true := rfl
  have hr0_1 : restrictCNF [[6, 7], [0, 1, 2], [0, 4, 7], [1, 4, 5], [2, 5, 6]] 1 false = [[0, 2], [4, 5], [6, 7], [0, 4, 7], [2, 5, 6]] := rfl
  have hn0_1 : isNormCNF [[0, 2], [4, 5], [6, 7], [0, 4, 7], [2, 5, 6]] = true := rfl
  have hr1_1 : restrictCNF [[6, 7], [0, 1, 2], [0, 4, 7], [1, 4, 5], [2, 5, 6]] 1 true = [[6, 7], [0, 4, 7], [2, 5, 6]] := rfl
  have hn1_1 : isNormCNF [[6, 7], [0, 4, 7], [2, 5, 6]] = true := rfl
  have hr0_2 : restrictCNF [[6, 7], [0, 1, 2], [0, 4, 7], [1, 4, 5], [2, 5, 6]] 2 false = [[0, 1], [5, 6], [6, 7], [0, 4, 7], [1, 4, 5]] := rfl
  have hn0_2 : isNormCNF [[0, 1], [5, 6], [6, 7], [0, 4, 7], [1, 4, 5]] = true := rfl
  have hr1_2 : restrictCNF [[6, 7], [0, 1, 2], [0, 4, 7], [1, 4, 5], [2, 5, 6]] 2 true = [[6, 7], [0, 4, 7], [1, 4, 5]] := rfl
  have hn1_2 : isNormCNF [[6, 7], [0, 4, 7], [1, 4, 5]] = true := rfl
  have hr0_4 : restrictCNF [[6, 7], [0, 1, 2], [0, 4, 7], [1, 4, 5], [2, 5, 6]] 4 false = [[0, 7], [1, 5], [6, 7], [0, 1, 2], [2, 5, 6]] := rfl
  have hn0_4 : isNormCNF [[0, 7], [1, 5], [6, 7], [0, 1, 2], [2, 5, 6]] = true := rfl
  have hr1_4 : restrictCNF [[6, 7], [0, 1, 2], [0, 4, 7], [1, 4, 5], [2, 5, 6]] 4 true = [[6, 7], [0, 1, 2], [2, 5, 6]] := rfl
  have hn1_4 : isNormCNF [[6, 7], [0, 1, 2], [2, 5, 6]] = true := rfl
  have hr0_5 : restrictCNF [[6, 7], [0, 1, 2], [0, 4, 7], [1, 4, 5], [2, 5, 6]] 5 false = [[1, 4], [2, 6], [6, 7], [0, 1, 2], [0, 4, 7]] := rfl
  have hn0_5 : isNormCNF [[1, 4], [2, 6], [6, 7], [0, 1, 2], [0, 4, 7]] = true := rfl
  have hr1_5 : restrictCNF [[6, 7], [0, 1, 2], [0, 4, 7], [1, 4, 5], [2, 5, 6]] 5 true = [[6, 7], [0, 1, 2], [0, 4, 7]] := rfl
  have hn1_5 : isNormCNF [[6, 7], [0, 1, 2], [0, 4, 7]] = true := rfl
  have hr0_6 : restrictCNF [[6, 7], [0, 1, 2], [0, 4, 7], [1, 4, 5], [2, 5, 6]] 6 false = [[7], [2, 5], [0, 1, 2], [1, 4, 5]] := rfl
  have hn0_6 : isNormCNF [[7], [2, 5], [0, 1, 2], [1, 4, 5]] = true := rfl
  have hr1_6 : restrictCNF [[6, 7], [0, 1, 2], [0, 4, 7], [1, 4, 5], [2, 5, 6]] 6 true = [[0, 1, 2], [0, 4, 7], [1, 4, 5]] := rfl
  have hn1_6 : isNormCNF [[0, 1, 2], [0, 4, 7], [1, 4, 5]] = true := rfl
  have hr0_7 : restrictCNF [[6, 7], [0, 1, 2], [0, 4, 7], [1, 4, 5], [2, 5, 6]] 7 false = [[6], [0, 4], [0, 1, 2], [1, 4, 5]] := rfl
  have hn0_7 : isNormCNF [[6], [0, 4], [0, 1, 2], [1, 4, 5]] = true := rfl
  have hr1_7 : restrictCNF [[6, 7], [0, 1, 2], [0, 4, 7], [1, 4, 5], [2, 5, 6]] 7 true = [[0, 1, 2], [1, 4, 5], [2, 5, 6]] := rfl
  have hn1_7 : isNormCNF [[0, 1, 2], [1, 4, 5], [2, 5, 6]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 4, 5, 6, 7]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W4_59) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W4_59) (fg_km2_d2 hn hn1_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W4_124) (fg_km3 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W4_59)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W4_59) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W4_59) (fg_km2_d2 hn hn1_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W4_159) (fg_km3 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W4_59)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W4_59) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W4_59) (fg_km2_d2 hn hn1_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W4_179) (fg_km3 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W4_59)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W4_59) (fg_km1_d2 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W4_59) (fg_km2_d2 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W4_180) (fg_km3 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W4_59)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_59) (fg_km1_d2 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_59) (fg_km2_d2 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_183) (fg_km2_d2 hn hn1_0 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_184)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_59) (fg_km1_d2 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_59) (fg_km2_d2 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_187) (fg_km2_d2 hn hn1_0 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_188)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W4_124) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W4_124) (fg_km2_d2 hn hn1_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W4_159) (fg_km3 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W4_124)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W4_124) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W4_124) (fg_km2_d2 hn hn1_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W4_179) (fg_km3 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W4_124)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W4_124) (fg_km1_d2 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W4_124) (fg_km2_d2 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W4_180) (fg_km3 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W4_124)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_124) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_124) (fg_km2_d2 hn hn1_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_183) (fg_km2_d2 hn hn1_1 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_184)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_124) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_124) (fg_km2_d2 hn hn1_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_187) (fg_km2_d2 hn hn1_1 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_188)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W4_159) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W4_159) (fg_km2_d2 hn hn1_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W4_179) (fg_km3 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W4_159)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W4_159) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W4_159) (fg_km2_d2 hn hn1_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W4_180) (fg_km3 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W4_159)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_159) (fg_km1_d2 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_159) (fg_km2_d2 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_183) (fg_km2_d2 hn hn1_2 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_184)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_159) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_159) (fg_km2_d2 hn hn1_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_187) (fg_km2_d2 hn hn1_2 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_188)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W4_179) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W4_179) (fg_km2_d2 hn hn1_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W4_180) (fg_km3 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W4_179)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_179) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_179) (fg_km2_d2 hn hn1_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_183) (fg_km2_d2 hn hn1_4 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_184)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_179) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_179) (fg_km2_d2 hn hn1_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_187) (fg_km2_d2 hn hn1_4 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_188)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_180) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_180) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_183) (fg_km2_d2 hn hn1_5 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_184)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_180) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_180) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_187) (fg_km2_d2 hn hn1_5 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_188)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_183) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_183) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_184) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_184)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_W4_190 : FcLB (evalCNF [[1, 5], [3, 6], [2, 5, 6]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W4_191 : FcLB (evalCNF [[1, 5], [2, 5, 6], [3, 6, 7]]) 6 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_190

theorem s_COVER_W4_192 : FcLB (evalCNF [[0, 7], [0, 1, 3], [3, 6, 7]]) 6 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_132

theorem s_COVER_W4_193 : FcLB (evalCNF [[0, 7], [3, 6, 7], [0, 1, 2, 3]]) 7 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_192

theorem s_COVER_W4_194 : FcLB (evalCNF [[1, 5], [2, 5], [1, 2, 3]]) 5 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_68

theorem s_COVER_W4_195 : FcLB (evalCNF [[7], [1, 5], [2, 5], [1, 2, 3]]) 6 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_194

theorem s_COVER_W4_196 : FcLB (evalCNF [[0, 7], [3, 7], [0, 2, 3]]) 5 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_131

theorem s_COVER_W4_197 : FcLB (evalCNF [[5], [0, 7], [3, 7], [0, 2, 3]]) 6 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_196

theorem s_COVER_W4_198 : FcLB (evalCNF [[0, 7], [3, 7], [0, 1, 3]]) 5 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_131

theorem s_COVER_W4_199 : FcLB (evalCNF [[5], [0, 7], [3, 7], [0, 1, 3]]) 6 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_198

theorem s_COVER_W4_200 : FcLB (evalCNF [[1, 5], [2, 5], [0, 1, 2]]) 5 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_68

theorem s_COVER_W4_201 : FcLB (evalCNF [[7], [1, 5], [2, 5], [0, 1, 2]]) 6 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_200

theorem s_COVER_W4_202 : FcLB (evalCNF [[0, 7], [3, 7], [0, 1, 2, 3]]) 6 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_198

theorem s_COVER_W4_203 : FcLB (evalCNF [[1, 5], [2, 5], [0, 1, 2, 3]]) 6 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_200

theorem s_COVER_W4_204 : FcLB (evalCNF [[0, 7], [1, 5], [2, 5], [3, 7], [0, 1, 2, 3]]) 8 :=
  have hn : isNormCNF [[0, 7], [1, 5], [2, 5], [3, 7], [0, 1, 2, 3]] = true := rfl
  have hr0_0 : restrictCNF [[0, 7], [1, 5], [2, 5], [3, 7], [0, 1, 2, 3]] 0 false = [[7], [1, 5], [2, 5], [1, 2, 3]] := rfl
  have hr1_0 : restrictCNF [[0, 7], [1, 5], [2, 5], [3, 7], [0, 1, 2, 3]] 0 true = [[1, 5], [2, 5], [3, 7]] := rfl
  have hn1_0 : isNormCNF [[1, 5], [2, 5], [3, 7]] = true := rfl
  have hr0_1 : restrictCNF [[0, 7], [1, 5], [2, 5], [3, 7], [0, 1, 2, 3]] 1 false = [[5], [0, 7], [3, 7], [0, 2, 3]] := rfl
  have hn0_1 : isNormCNF [[5], [0, 7], [3, 7], [0, 2, 3]] = true := rfl
  have hr1_1 : restrictCNF [[0, 7], [1, 5], [2, 5], [3, 7], [0, 1, 2, 3]] 1 true = [[0, 7], [2, 5], [3, 7]] := rfl
  have hn1_1 : isNormCNF [[0, 7], [2, 5], [3, 7]] = true := rfl
  have hr0_2 : restrictCNF [[0, 7], [1, 5], [2, 5], [3, 7], [0, 1, 2, 3]] 2 false = [[5], [0, 7], [3, 7], [0, 1, 3]] := rfl
  have hn0_2 : isNormCNF [[5], [0, 7], [3, 7], [0, 1, 3]] = true := rfl
  have hr1_2 : restrictCNF [[0, 7], [1, 5], [2, 5], [3, 7], [0, 1, 2, 3]] 2 true = [[0, 7], [1, 5], [3, 7]] := rfl
  have hn1_2 : isNormCNF [[0, 7], [1, 5], [3, 7]] = true := rfl
  have hr0_3 : restrictCNF [[0, 7], [1, 5], [2, 5], [3, 7], [0, 1, 2, 3]] 3 false = [[7], [1, 5], [2, 5], [0, 1, 2]] := rfl
  have hn0_3 : isNormCNF [[7], [1, 5], [2, 5], [0, 1, 2]] = true := rfl
  have hr1_3 : restrictCNF [[0, 7], [1, 5], [2, 5], [3, 7], [0, 1, 2, 3]] 3 true = [[0, 7], [1, 5], [2, 5]] := rfl
  have hn1_3 : isNormCNF [[0, 7], [1, 5], [2, 5]] = true := rfl
  have hr0_5 : restrictCNF [[0, 7], [1, 5], [2, 5], [3, 7], [0, 1, 2, 3]] 5 false = [[1], [2], [0, 7], [3, 7]] := rfl
  have hn0_5 : isNormCNF [[1], [2], [0, 7], [3, 7]] = true := rfl
  have hr1_5 : restrictCNF [[0, 7], [1, 5], [2, 5], [3, 7], [0, 1, 2, 3]] 5 true = [[0, 7], [3, 7], [0, 1, 2, 3]] := rfl
  have hn1_5 : isNormCNF [[0, 7], [3, 7], [0, 1, 2, 3]] = true := rfl
  have hr0_7 : restrictCNF [[0, 7], [1, 5], [2, 5], [3, 7], [0, 1, 2, 3]] 7 false = [[0], [3], [1, 5], [2, 5]] := rfl
  have hn0_7 : isNormCNF [[0], [3], [1, 5], [2, 5]] = true := rfl
  have hr1_7 : restrictCNF [[0, 7], [1, 5], [2, 5], [3, 7], [0, 1, 2, 3]] 7 true = [[1, 5], [2, 5], [0, 1, 2, 3]] := rfl
  have hn1_7 : isNormCNF [[1, 5], [2, 5], [0, 1, 2, 3]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 5, 7]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W4_195) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W4_195) (fg_km2_d2 hn hn1_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W4_197) (fg_km3 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W4_195)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W4_195) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W4_195) (fg_km2_d2 hn hn1_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W4_199) (fg_km3 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W4_195)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W4_195) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W4_195) (fg_km2_d2 hn hn1_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W4_201) (fg_km3 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W4_195)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W4_195) (fg_km1_d2 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W4_195) (fg_km3 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W4_195) (fg_km2_d2 hn hn1_0 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W4_202)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_195) (fg_km1_d2 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_195) (fg_km3 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_195) (fg_km2_d2 hn hn1_0 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_203)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W4_197) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W4_197) (fg_km2_d2 hn hn1_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W4_199) (fg_km3 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W4_197)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W4_197) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W4_197) (fg_km2_d2 hn hn1_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W4_201) (fg_km3 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W4_197)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W4_197) (fg_km1_d2 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W4_197) (fg_km3 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W4_197) (fg_km2_d2 hn hn1_1 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W4_202)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_197) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_197) (fg_km3 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_197) (fg_km2_d2 hn hn1_1 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_203)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W4_199) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W4_199) (fg_km2_d2 hn hn1_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W4_201) (fg_km3 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W4_199)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W4_199) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W4_199) (fg_km3 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W4_199) (fg_km2_d2 hn hn1_2 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W4_202)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_199) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_199) (fg_km3 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_199) (fg_km2_d2 hn hn1_2 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_203)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W4_201) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W4_201) (fg_km3 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W4_201) (fg_km2_d2 hn hn1_3 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W4_202)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_201) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_201) (fg_km3 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_201) (fg_km2_d2 hn hn1_3 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_203)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km3 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_202) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_203) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_202) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_202)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_COVER_W4_205 : FcLB (evalCNF [[1, 5], [0, 1, 2], [2, 5, 6]]) 6 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_69

theorem s_COVER_W4_206 : FcLB (evalCNF [[1, 5], [2, 5, 6], [0, 1, 2, 3]]) 7 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_205

theorem s_COVER_W4_207 : FcLB (evalCNF [[0, 7], [2, 6], [3, 6, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W4_208 : FcLB (evalCNF [[0, 7], [2, 5, 6], [3, 6, 7]]) 6 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_207

theorem s_COVER_W4_209 : FcLB (evalCNF [[1], [0, 7], [2, 6], [3, 6, 7]]) 6 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_207

theorem s_COVER_W4_210 : FcLB (evalCNF [[0, 7], [1, 5], [2, 5, 6], [3, 6, 7], [0, 1, 2, 3]]) 10 :=
  have hn : isNormCNF [[0, 7], [1, 5], [2, 5, 6], [3, 6, 7], [0, 1, 2, 3]] = true := rfl
  have hr0_0 : restrictCNF [[0, 7], [1, 5], [2, 5, 6], [3, 6, 7], [0, 1, 2, 3]] 0 false = [[7], [1, 5], [1, 2, 3], [2, 5, 6]] := rfl
  have hr1_0 : restrictCNF [[0, 7], [1, 5], [2, 5, 6], [3, 6, 7], [0, 1, 2, 3]] 0 true = [[1, 5], [2, 5, 6], [3, 6, 7]] := rfl
  have hn1_0 : isNormCNF [[1, 5], [2, 5, 6], [3, 6, 7]] = true := rfl
  have hr0_1 : restrictCNF [[0, 7], [1, 5], [2, 5, 6], [3, 6, 7], [0, 1, 2, 3]] 1 false = [[5], [0, 7], [0, 2, 3], [3, 6, 7]] := rfl
  have hn0_1 : isNormCNF [[5], [0, 7], [0, 2, 3], [3, 6, 7]] = true := rfl
  have hr1_1 : restrictCNF [[0, 7], [1, 5], [2, 5, 6], [3, 6, 7], [0, 1, 2, 3]] 1 true = [[0, 7], [2, 5, 6], [3, 6, 7]] := rfl
  have hn1_1 : isNormCNF [[0, 7], [2, 5, 6], [3, 6, 7]] = true := rfl
  have hr0_2 : restrictCNF [[0, 7], [1, 5], [2, 5, 6], [3, 6, 7], [0, 1, 2, 3]] 2 false = [[0, 7], [1, 5], [5, 6], [0, 1, 3], [3, 6, 7]] := rfl
  have hn0_2 : isNormCNF [[0, 7], [1, 5], [5, 6], [0, 1, 3], [3, 6, 7]] = true := rfl
  have hr1_2 : restrictCNF [[0, 7], [1, 5], [2, 5, 6], [3, 6, 7], [0, 1, 2, 3]] 2 true = [[0, 7], [1, 5], [3, 6, 7]] := rfl
  have hn1_2 : isNormCNF [[0, 7], [1, 5], [3, 6, 7]] = true := rfl
  have hr0_3 : restrictCNF [[0, 7], [1, 5], [2, 5, 6], [3, 6, 7], [0, 1, 2, 3]] 3 false = [[0, 7], [1, 5], [6, 7], [0, 1, 2], [2, 5, 6]] := rfl
  have hn0_3 : isNormCNF [[0, 7], [1, 5], [6, 7], [0, 1, 2], [2, 5, 6]] = true := rfl
  have hr1_3 : restrictCNF [[0, 7], [1, 5], [2, 5, 6], [3, 6, 7], [0, 1, 2, 3]] 3 true = [[0, 7], [1, 5], [2, 5, 6]] := rfl
  have hn1_3 : isNormCNF [[0, 7], [1, 5], [2, 5, 6]] = true := rfl
  have hr0_5 : restrictCNF [[0, 7], [1, 5], [2, 5, 6], [3, 6, 7], [0, 1, 2, 3]] 5 false = [[1], [0, 7], [2, 6], [3, 6, 7]] := rfl
  have hn0_5 : isNormCNF [[1], [0, 7], [2, 6], [3, 6, 7]] = true := rfl
  have hr1_5 : restrictCNF [[0, 7], [1, 5], [2, 5, 6], [3, 6, 7], [0, 1, 2, 3]] 5 true = [[0, 7], [3, 6, 7], [0, 1, 2, 3]] := rfl
  have hn1_5 : isNormCNF [[0, 7], [3, 6, 7], [0, 1, 2, 3]] = true := rfl
  have hr0_6 : restrictCNF [[0, 7], [1, 5], [2, 5, 6], [3, 6, 7], [0, 1, 2, 3]] 6 false = [[0, 7], [1, 5], [2, 5], [3, 7], [0, 1, 2, 3]] := rfl
  have hn0_6 : isNormCNF [[0, 7], [1, 5], [2, 5], [3, 7], [0, 1, 2, 3]] = true := rfl
  have hr1_6 : restrictCNF [[0, 7], [1, 5], [2, 5, 6], [3, 6, 7], [0, 1, 2, 3]] 6 true = [[0, 7], [1, 5], [0, 1, 2, 3]] := rfl
  have hn1_6 : isNormCNF [[0, 7], [1, 5], [0, 1, 2, 3]] = true := rfl
  have hr0_7 : restrictCNF [[0, 7], [1, 5], [2, 5, 6], [3, 6, 7], [0, 1, 2, 3]] 7 false = [[0], [1, 5], [3, 6], [2, 5, 6]] := rfl
  have hn0_7 : isNormCNF [[0], [1, 5], [3, 6], [2, 5, 6]] = true := rfl
  have hr1_7 : restrictCNF [[0, 7], [1, 5], [2, 5, 6], [3, 6, 7], [0, 1, 2, 3]] 7 true = [[1, 5], [2, 5, 6], [0, 1, 2, 3]] := rfl
  have hn1_7 : isNormCNF [[1, 5], [2, 5, 6], [0, 1, 2, 3]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 5, 6, 7]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W4_71) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W4_71) (fg_km2_d2 hn hn1_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W4_134) (fg_km5 hn hn1_1 hr1_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W4_191 rfl (le_of_ble rfl) s_COVER_W4_71)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W4_71) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W4_71) (fg_km2_d2 hn hn1_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W4_160) (fg_km4 hn hn1_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W4_160)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W4_71) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W4_71) (fg_km2_d2 hn hn1_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W4_179) (fg_km4 hn hn1_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W4_179)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W4_71) (fg_km1_d2 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W4_71) (fg_km5 hn hn0_5 hr1_0 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W4_191 rfl (le_of_ble rfl) s_COVER_W4_71) (fg_km2_d2 hn hn1_0 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W4_193)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_71) (fg_km1_d2 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_71) (fg_km2_d2 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_204) (fg_km4 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_204)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_71) (fg_km1_d2 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_71) (fg_km5 hn hn0_7 hr1_0 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_191 rfl (le_of_ble rfl) s_COVER_W4_71) (fg_km2_d2 hn hn1_0 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_206)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W4_134) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W4_134) (fg_km2_d2 hn hn1_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W4_160) (fg_km4 hn hn1_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W4_160)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W4_134) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W4_134) (fg_km2_d2 hn hn1_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W4_179) (fg_km4 hn hn1_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W4_179)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W4_134) (fg_km1_d2 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W4_134) (fg_km5 hn hn0_5 hr1_1 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W4_208 rfl (le_of_ble rfl) s_COVER_W4_134) (fg_km2_d2 hn hn1_1 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W4_193)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_134) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_134) (fg_km2_d2 hn hn1_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_204) (fg_km4 hn hn1_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_204)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_134) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_134) (fg_km5 hn hn0_7 hr1_1 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_208 rfl (le_of_ble rfl) s_COVER_W4_134) (fg_km2_d2 hn hn1_1 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_206)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W4_160) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W4_160) (fg_km2_d2 hn hn1_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W4_179) (fg_km3 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W4_160)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W4_160) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W4_160) (fg_km3 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W4_160) (fg_km2_d2 hn hn1_2 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W4_193)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_160) (fg_km1_d2 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_160) (fg_km2_d2 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_204) (fg_km3 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_160)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_160) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_160) (fg_km3 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_160) (fg_km2_d2 hn hn1_2 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_206)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W4_179) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W4_179) (fg_km3 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W4_179) (fg_km2_d2 hn hn1_3 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W4_193)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_179) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_179) (fg_km2_d2 hn hn1_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_204) (fg_km3 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_179)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_179) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_179) (fg_km3 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_179) (fg_km2_d2 hn hn1_3 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_206)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_204) (fg_km4 hn hn0_5 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_204) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_193) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_193)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_209 rfl (le_of_ble rfl) s_COVER_W4_193) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_206) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_193) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_193)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_204) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_204) (fg_km3 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_204) (fg_km2_d2 hn hn1_6 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_206)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_W4_211 : FcLB (evalCNF [[2, 6], [3, 6, 7], [0, 1, 2, 3]]) 7 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_136

theorem s_COVER_W4_212 : FcLB (evalCNF [[1, 4], [0, 1, 2], [0, 4, 7]]) 6 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_168

theorem s_COVER_W4_213 : FcLB (evalCNF [[1, 4], [0, 4, 7], [0, 1, 2, 3]]) 7 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_212

theorem s_COVER_W4_214 : FcLB (evalCNF [[2, 6], [3, 6], [1, 2, 3]]) 5 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_78

theorem s_COVER_W4_215 : FcLB (evalCNF [[4], [2, 6], [3, 6], [1, 2, 3]]) 6 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_214

theorem s_COVER_W4_216 : FcLB (evalCNF [[2, 6], [3, 6], [0, 2, 3]]) 5 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_78

theorem s_COVER_W4_217 : FcLB (evalCNF [[4], [2, 6], [3, 6], [0, 2, 3]]) 6 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_216

theorem s_COVER_W4_218 : FcLB (evalCNF [[0, 4], [1, 4], [0, 1, 3]]) 5 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_167

theorem s_COVER_W4_219 : FcLB (evalCNF [[6], [0, 4], [1, 4], [0, 1, 3]]) 6 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_218

theorem s_COVER_W4_220 : FcLB (evalCNF [[0, 4], [1, 4], [0, 1, 2]]) 5 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_167

theorem s_COVER_W4_221 : FcLB (evalCNF [[6], [0, 4], [1, 4], [0, 1, 2]]) 6 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_220

theorem s_COVER_W4_222 : FcLB (evalCNF [[2, 6], [3, 6], [0, 1, 2, 3]]) 6 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_216

theorem s_COVER_W4_223 : FcLB (evalCNF [[0, 4], [1, 4], [0, 1, 2, 3]]) 6 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_220

theorem s_COVER_W4_224 : FcLB (evalCNF [[0, 4], [1, 4], [2, 6], [3, 6], [0, 1, 2, 3]]) 8 :=
  have hn : isNormCNF [[0, 4], [1, 4], [2, 6], [3, 6], [0, 1, 2, 3]] = true := rfl
  have hr0_0 : restrictCNF [[0, 4], [1, 4], [2, 6], [3, 6], [0, 1, 2, 3]] 0 false = [[4], [2, 6], [3, 6], [1, 2, 3]] := rfl
  have hr1_0 : restrictCNF [[0, 4], [1, 4], [2, 6], [3, 6], [0, 1, 2, 3]] 0 true = [[1, 4], [2, 6], [3, 6]] := rfl
  have hn1_0 : isNormCNF [[1, 4], [2, 6], [3, 6]] = true := rfl
  have hr0_1 : restrictCNF [[0, 4], [1, 4], [2, 6], [3, 6], [0, 1, 2, 3]] 1 false = [[4], [2, 6], [3, 6], [0, 2, 3]] := rfl
  have hn0_1 : isNormCNF [[4], [2, 6], [3, 6], [0, 2, 3]] = true := rfl
  have hr1_1 : restrictCNF [[0, 4], [1, 4], [2, 6], [3, 6], [0, 1, 2, 3]] 1 true = [[0, 4], [2, 6], [3, 6]] := rfl
  have hn1_1 : isNormCNF [[0, 4], [2, 6], [3, 6]] = true := rfl
  have hr0_2 : restrictCNF [[0, 4], [1, 4], [2, 6], [3, 6], [0, 1, 2, 3]] 2 false = [[6], [0, 4], [1, 4], [0, 1, 3]] := rfl
  have hn0_2 : isNormCNF [[6], [0, 4], [1, 4], [0, 1, 3]] = true := rfl
  have hr1_2 : restrictCNF [[0, 4], [1, 4], [2, 6], [3, 6], [0, 1, 2, 3]] 2 true = [[0, 4], [1, 4], [3, 6]] := rfl
  have hn1_2 : isNormCNF [[0, 4], [1, 4], [3, 6]] = true := rfl
  have hr0_3 : restrictCNF [[0, 4], [1, 4], [2, 6], [3, 6], [0, 1, 2, 3]] 3 false = [[6], [0, 4], [1, 4], [0, 1, 2]] := rfl
  have hn0_3 : isNormCNF [[6], [0, 4], [1, 4], [0, 1, 2]] = true := rfl
  have hr1_3 : restrictCNF [[0, 4], [1, 4], [2, 6], [3, 6], [0, 1, 2, 3]] 3 true = [[0, 4], [1, 4], [2, 6]] := rfl
  have hn1_3 : isNormCNF [[0, 4], [1, 4], [2, 6]] = true := rfl
  have hr0_4 : restrictCNF [[0, 4], [1, 4], [2, 6], [3, 6], [0, 1, 2, 3]] 4 false = [[0], [1], [2, 6], [3, 6]] := rfl
  have hn0_4 : isNormCNF [[0], [1], [2, 6], [3, 6]] = true := rfl
  have hr1_4 : restrictCNF [[0, 4], [1, 4], [2, 6], [3, 6], [0, 1, 2, 3]] 4 true = [[2, 6], [3, 6], [0, 1, 2, 3]] := rfl
  have hn1_4 : isNormCNF [[2, 6], [3, 6], [0, 1, 2, 3]] = true := rfl
  have hr0_6 : restrictCNF [[0, 4], [1, 4], [2, 6], [3, 6], [0, 1, 2, 3]] 6 false = [[2], [3], [0, 4], [1, 4]] := rfl
  have hn0_6 : isNormCNF [[2], [3], [0, 4], [1, 4]] = true := rfl
  have hr1_6 : restrictCNF [[0, 4], [1, 4], [2, 6], [3, 6], [0, 1, 2, 3]] 6 true = [[0, 4], [1, 4], [0, 1, 2, 3]] := rfl
  have hn1_6 : isNormCNF [[0, 4], [1, 4], [0, 1, 2, 3]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 4, 6]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W4_215) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W4_215) (fg_km2_d2 hn hn1_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W4_217) (fg_km3 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W4_215)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W4_215) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W4_215) (fg_km2_d2 hn hn1_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W4_219) (fg_km3 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W4_215)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W4_215) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W4_215) (fg_km2_d2 hn hn1_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W4_221) (fg_km3 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W4_215)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W4_215) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W4_215) (fg_km3 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W4_215) (fg_km2_d2 hn hn1_0 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W4_222)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_215) (fg_km1_d2 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_215) (fg_km3 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_215) (fg_km2_d2 hn hn1_0 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_223)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W4_217) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W4_217) (fg_km2_d2 hn hn1_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W4_219) (fg_km3 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W4_217)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W4_217) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W4_217) (fg_km2_d2 hn hn1_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W4_221) (fg_km3 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W4_217)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W4_217) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W4_217) (fg_km3 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W4_217) (fg_km2_d2 hn hn1_1 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W4_222)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_217) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_217) (fg_km3 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_217) (fg_km2_d2 hn hn1_1 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_223)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W4_219) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W4_219) (fg_km2_d2 hn hn1_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W4_221) (fg_km3 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W4_219)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W4_219) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W4_219) (fg_km3 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W4_219) (fg_km2_d2 hn hn1_2 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W4_222)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_219) (fg_km1_d2 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_219) (fg_km3 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_219) (fg_km2_d2 hn hn1_2 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_223)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W4_221) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W4_221) (fg_km3 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W4_221) (fg_km2_d2 hn hn1_3 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W4_222)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_221) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_221) (fg_km3 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_221) (fg_km2_d2 hn hn1_3 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_223)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km3 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_222) (fg_km2_d2 hn hn0_4 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_223) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_222) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_222)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_COVER_W4_225 : FcLB (evalCNF [[2, 6], [0, 4, 7], [3, 6, 7]]) 6 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_207

theorem s_COVER_W4_226 : FcLB (evalCNF [[1, 4], [3, 7], [0, 4, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W4_227 : FcLB (evalCNF [[1, 4], [0, 4, 7], [3, 6, 7]]) 6 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_226

theorem s_COVER_W4_228 : FcLB (evalCNF [[1, 4], [2, 6], [0, 4, 7], [3, 6, 7], [0, 1, 2, 3]]) 10 :=
  have hn : isNormCNF [[1, 4], [2, 6], [0, 4, 7], [3, 6, 7], [0, 1, 2, 3]] = true := rfl
  have hr0_0 : restrictCNF [[1, 4], [2, 6], [0, 4, 7], [3, 6, 7], [0, 1, 2, 3]] 0 false = [[1, 4], [2, 6], [4, 7], [1, 2, 3], [3, 6, 7]] := rfl
  have hr1_0 : restrictCNF [[1, 4], [2, 6], [0, 4, 7], [3, 6, 7], [0, 1, 2, 3]] 0 true = [[1, 4], [2, 6], [3, 6, 7]] := rfl
  have hn1_0 : isNormCNF [[1, 4], [2, 6], [3, 6, 7]] = true := rfl
  have hr0_1 : restrictCNF [[1, 4], [2, 6], [0, 4, 7], [3, 6, 7], [0, 1, 2, 3]] 1 false = [[4], [2, 6], [0, 2, 3], [3, 6, 7]] := rfl
  have hn0_1 : isNormCNF [[4], [2, 6], [0, 2, 3], [3, 6, 7]] = true := rfl
  have hr1_1 : restrictCNF [[1, 4], [2, 6], [0, 4, 7], [3, 6, 7], [0, 1, 2, 3]] 1 true = [[2, 6], [0, 4, 7], [3, 6, 7]] := rfl
  have hn1_1 : isNormCNF [[2, 6], [0, 4, 7], [3, 6, 7]] = true := rfl
  have hr0_2 : restrictCNF [[1, 4], [2, 6], [0, 4, 7], [3, 6, 7], [0, 1, 2, 3]] 2 false = [[6], [1, 4], [0, 1, 3], [0, 4, 7]] := rfl
  have hn0_2 : isNormCNF [[6], [1, 4], [0, 1, 3], [0, 4, 7]] = true := rfl
  have hr1_2 : restrictCNF [[1, 4], [2, 6], [0, 4, 7], [3, 6, 7], [0, 1, 2, 3]] 2 true = [[1, 4], [0, 4, 7], [3, 6, 7]] := rfl
  have hn1_2 : isNormCNF [[1, 4], [0, 4, 7], [3, 6, 7]] = true := rfl
  have hr0_3 : restrictCNF [[1, 4], [2, 6], [0, 4, 7], [3, 6, 7], [0, 1, 2, 3]] 3 false = [[1, 4], [2, 6], [6, 7], [0, 1, 2], [0, 4, 7]] := rfl
  have hn0_3 : isNormCNF [[1, 4], [2, 6], [6, 7], [0, 1, 2], [0, 4, 7]] = true := rfl
  have hr1_3 : restrictCNF [[1, 4], [2, 6], [0, 4, 7], [3, 6, 7], [0, 1, 2, 3]] 3 true = [[1, 4], [2, 6], [0, 4, 7]] := rfl
  have hn1_3 : isNormCNF [[1, 4], [2, 6], [0, 4, 7]] = true := rfl
  have hr0_4 : restrictCNF [[1, 4], [2, 6], [0, 4, 7], [3, 6, 7], [0, 1, 2, 3]] 4 false = [[1], [0, 7], [2, 6], [3, 6, 7]] := rfl
  have hn0_4 : isNormCNF [[1], [0, 7], [2, 6], [3, 6, 7]] = true := rfl
  have hr1_4 : restrictCNF [[1, 4], [2, 6], [0, 4, 7], [3, 6, 7], [0, 1, 2, 3]] 4 true = [[2, 6], [3, 6, 7], [0, 1, 2, 3]] := rfl
  have hn1_4 : isNormCNF [[2, 6], [3, 6, 7], [0, 1, 2, 3]] = true := rfl
  have hr0_6 : restrictCNF [[1, 4], [2, 6], [0, 4, 7], [3, 6, 7], [0, 1, 2, 3]] 6 false = [[2], [1, 4], [3, 7], [0, 4, 7]] := rfl
  have hn0_6 : isNormCNF [[2], [1, 4], [3, 7], [0, 4, 7]] = true := rfl
  have hr1_6 : restrictCNF [[1, 4], [2, 6], [0, 4, 7], [3, 6, 7], [0, 1, 2, 3]] 6 true = [[1, 4], [0, 4, 7], [0, 1, 2, 3]] := rfl
  have hn1_6 : isNormCNF [[1, 4], [0, 4, 7], [0, 1, 2, 3]] = true := rfl
  have hr0_7 : restrictCNF [[1, 4], [2, 6], [0, 4, 7], [3, 6, 7], [0, 1, 2, 3]] 7 false = [[0, 4], [1, 4], [2, 6], [3, 6], [0, 1, 2, 3]] := rfl
  have hn0_7 : isNormCNF [[0, 4], [1, 4], [2, 6], [3, 6], [0, 1, 2, 3]] = true := rfl
  have hr1_7 : restrictCNF [[1, 4], [2, 6], [0, 4, 7], [3, 6, 7], [0, 1, 2, 3]] 7 true = [[1, 4], [2, 6], [0, 1, 2, 3]] := rfl
  have hn1_7 : isNormCNF [[1, 4], [2, 6], [0, 1, 2, 3]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 4, 6, 7]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W4_82) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W4_82) (fg_km2_d2 hn hn1_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W4_137) (fg_km3 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W4_82)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W4_82) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W4_82) (fg_km2_d2 hn hn1_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W4_170) (fg_km3 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W4_82)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W4_82) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W4_82) (fg_km2_d2 hn hn1_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W4_180) (fg_km3 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W4_82)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W4_82) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W4_82) (fg_km3 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W4_82) (fg_km2_d2 hn hn1_0 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W4_211)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_82) (fg_km1_d2 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_82) (fg_km3 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_82) (fg_km2_d2 hn hn1_0 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_213)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_82) (fg_km1_d2 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_82) (fg_km2_d2 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_224) (fg_km3 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_82)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W4_137) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W4_137) (fg_km2_d2 hn hn1_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W4_170) (fg_km5 hn hn1_2 hr1_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W4_225 rfl (le_of_ble rfl) s_COVER_W4_137)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W4_137) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W4_137) (fg_km2_d2 hn hn1_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W4_180) (fg_km4 hn hn1_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W4_180)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W4_137) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W4_137) (fg_km5 hn hn0_4 hr1_1 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W4_225 rfl (le_of_ble rfl) s_COVER_W4_137) (fg_km2_d2 hn hn1_1 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W4_211)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_137) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_137) (fg_km5 hn hn0_6 hr1_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_225 rfl (le_of_ble rfl) s_COVER_W4_137) (fg_km2_d2 hn hn1_1 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_213)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_137) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_137) (fg_km2_d2 hn hn1_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_224) (fg_km4 hn hn1_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_224)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W4_170) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W4_170) (fg_km2_d2 hn hn1_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W4_180) (fg_km4 hn hn1_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W4_180)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W4_170) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W4_170) (fg_km5 hn hn0_4 hr1_2 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W4_227 rfl (le_of_ble rfl) s_COVER_W4_170) (fg_km2_d2 hn hn1_2 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W4_211)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_170) (fg_km1_d2 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_170) (fg_km5 hn hn0_6 hr1_2 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_227 rfl (le_of_ble rfl) s_COVER_W4_170) (fg_km2_d2 hn hn1_2 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_213)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_170) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_170) (fg_km2_d2 hn hn1_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_224) (fg_km4 hn hn1_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_224)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W4_180) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W4_180) (fg_km3 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W4_180) (fg_km2_d2 hn hn1_3 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W4_211)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_180) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_180) (fg_km3 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_180) (fg_km2_d2 hn hn1_3 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_213)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_180) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_180) (fg_km2_d2 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_224) (fg_km3 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_180)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_209 rfl (le_of_ble rfl) s_COVER_W4_211) (fg_km2_d2 hn hn0_4 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_213) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_211) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_211)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_224) (fg_km4 hn hn0_4 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_224) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_211) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_211)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_224) (fg_km4 hn hn0_6 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_224) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_213) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_213)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_W4_229 : FcLB (evalCNF [[3, 7], [0, 4, 7], [0, 1, 2, 3]]) 7 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_173

theorem s_COVER_W4_230 : FcLB (evalCNF [[2, 5], [1, 4, 5], [0, 1, 2, 3]]) 7 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_182

theorem s_COVER_W4_231 : FcLB (evalCNF [[3, 7], [0, 4, 7], [1, 4, 5]]) 6 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_226

theorem s_COVER_W4_232 : FcLB (evalCNF [[0, 4], [2, 5], [1, 4, 5]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W4_233 : FcLB (evalCNF [[2, 5], [0, 4, 7], [1, 4, 5]]) 6 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_232

theorem s_COVER_W4_234 : FcLB (evalCNF [[2], [1, 4], [3, 7], [0, 4, 7]]) 6 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_226

theorem s_COVER_W4_235 : FcLB (evalCNF [[2, 5], [3, 7], [0, 4, 7], [1, 4, 5], [0, 1, 2, 3]]) 10 :=
  have hn : isNormCNF [[2, 5], [3, 7], [0, 4, 7], [1, 4, 5], [0, 1, 2, 3]] = true := rfl
  have hr0_0 : restrictCNF [[2, 5], [3, 7], [0, 4, 7], [1, 4, 5], [0, 1, 2, 3]] 0 false = [[2, 5], [3, 7], [4, 7], [1, 2, 3], [1, 4, 5]] := rfl
  have hr1_0 : restrictCNF [[2, 5], [3, 7], [0, 4, 7], [1, 4, 5], [0, 1, 2, 3]] 0 true = [[2, 5], [3, 7], [1, 4, 5]] := rfl
  have hn1_0 : isNormCNF [[2, 5], [3, 7], [1, 4, 5]] = true := rfl
  have hr0_1 : restrictCNF [[2, 5], [3, 7], [0, 4, 7], [1, 4, 5], [0, 1, 2, 3]] 1 false = [[2, 5], [3, 7], [4, 5], [0, 2, 3], [0, 4, 7]] := rfl
  have hn0_1 : isNormCNF [[2, 5], [3, 7], [4, 5], [0, 2, 3], [0, 4, 7]] = true := rfl
  have hr1_1 : restrictCNF [[2, 5], [3, 7], [0, 4, 7], [1, 4, 5], [0, 1, 2, 3]] 1 true = [[2, 5], [3, 7], [0, 4, 7]] := rfl
  have hn1_1 : isNormCNF [[2, 5], [3, 7], [0, 4, 7]] = true := rfl
  have hr0_2 : restrictCNF [[2, 5], [3, 7], [0, 4, 7], [1, 4, 5], [0, 1, 2, 3]] 2 false = [[5], [3, 7], [0, 1, 3], [0, 4, 7]] := rfl
  have hn0_2 : isNormCNF [[5], [3, 7], [0, 1, 3], [0, 4, 7]] = true := rfl
  have hr1_2 : restrictCNF [[2, 5], [3, 7], [0, 4, 7], [1, 4, 5], [0, 1, 2, 3]] 2 true = [[3, 7], [0, 4, 7], [1, 4, 5]] := rfl
  have hn1_2 : isNormCNF [[3, 7], [0, 4, 7], [1, 4, 5]] = true := rfl
  have hr0_3 : restrictCNF [[2, 5], [3, 7], [0, 4, 7], [1, 4, 5], [0, 1, 2, 3]] 3 false = [[7], [2, 5], [0, 1, 2], [1, 4, 5]] := rfl
  have hn0_3 : isNormCNF [[7], [2, 5], [0, 1, 2], [1, 4, 5]] = true := rfl
  have hr1_3 : restrictCNF [[2, 5], [3, 7], [0, 4, 7], [1, 4, 5], [0, 1, 2, 3]] 3 true = [[2, 5], [0, 4, 7], [1, 4, 5]] := rfl
  have hn1_3 : isNormCNF [[2, 5], [0, 4, 7], [1, 4, 5]] = true := rfl
  have hr0_4 : restrictCNF [[2, 5], [3, 7], [0, 4, 7], [1, 4, 5], [0, 1, 2, 3]] 4 false = [[0, 7], [1, 5], [2, 5], [3, 7], [0, 1, 2, 3]] := rfl
  have hn0_4 : isNormCNF [[0, 7], [1, 5], [2, 5], [3, 7], [0, 1, 2, 3]] = true := rfl
  have hr1_4 : restrictCNF [[2, 5], [3, 7], [0, 4, 7], [1, 4, 5], [0, 1, 2, 3]] 4 true = [[2, 5], [3, 7], [0, 1, 2, 3]] := rfl
  have hn1_4 : isNormCNF [[2, 5], [3, 7], [0, 1, 2, 3]] = true := rfl
  have hr0_5 : restrictCNF [[2, 5], [3, 7], [0, 4, 7], [1, 4, 5], [0, 1, 2, 3]] 5 false = [[2], [1, 4], [3, 7], [0, 4, 7]] := rfl
  have hn0_5 : isNormCNF [[2], [1, 4], [3, 7], [0, 4, 7]] = true := rfl
  have hr1_5 : restrictCNF [[2, 5], [3, 7], [0, 4, 7], [1, 4, 5], [0, 1, 2, 3]] 5 true = [[3, 7], [0, 4, 7], [0, 1, 2, 3]] := rfl
  have hn1_5 : isNormCNF [[3, 7], [0, 4, 7], [0, 1, 2, 3]] = true := rfl
  have hr0_7 : restrictCNF [[2, 5], [3, 7], [0, 4, 7], [1, 4, 5], [0, 1, 2, 3]] 7 false = [[3], [0, 4], [2, 5], [1, 4, 5]] := rfl
  have hn0_7 : isNormCNF [[3], [0, 4], [2, 5], [1, 4, 5]] = true := rfl
  have hr1_7 : restrictCNF [[2, 5], [3, 7], [0, 4, 7], [1, 4, 5], [0, 1, 2, 3]] 7 true = [[2, 5], [1, 4, 5], [0, 1, 2, 3]] := rfl
  have hn1_7 : isNormCNF [[2, 5], [1, 4, 5], [0, 1, 2, 3]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 4, 5, 7]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W4_83) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W4_83) (fg_km2_d2 hn hn1_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W4_140) (fg_km3 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W4_83)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W4_83) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W4_83) (fg_km2_d2 hn hn1_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W4_174) (fg_km3 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W4_83)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W4_83) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W4_83) (fg_km2_d2 hn hn1_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W4_183) (fg_km3 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W4_83)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W4_83) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W4_83) (fg_km2_d2 hn hn1_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W4_204) (fg_km3 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W4_83)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W4_83) (fg_km1_d2 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W4_83) (fg_km3 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W4_83) (fg_km2_d2 hn hn1_0 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W4_229)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_83) (fg_km1_d2 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_83) (fg_km3 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_83) (fg_km2_d2 hn hn1_0 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_230)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W4_140) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W4_140) (fg_km2_d2 hn hn1_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W4_174) (fg_km3 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W4_140)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W4_140) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W4_140) (fg_km2_d2 hn hn1_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W4_183) (fg_km3 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W4_140)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W4_140) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W4_140) (fg_km2_d2 hn hn1_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W4_204) (fg_km3 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W4_140)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W4_140) (fg_km1_d2 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W4_140) (fg_km3 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W4_140) (fg_km2_d2 hn hn1_1 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W4_229)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_140) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_140) (fg_km3 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_140) (fg_km2_d2 hn hn1_1 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_230)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W4_174) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W4_174) (fg_km2_d2 hn hn1_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W4_183) (fg_km5 hn hn1_3 hr1_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W4_231 rfl (le_of_ble rfl) s_COVER_W4_174)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W4_174) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W4_174) (fg_km2_d2 hn hn1_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W4_204) (fg_km4 hn hn1_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W4_204)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W4_174) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W4_174) (fg_km5 hn hn0_5 hr1_2 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W4_231 rfl (le_of_ble rfl) s_COVER_W4_174) (fg_km2_d2 hn hn1_2 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W4_229)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_174) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_174) (fg_km5 hn hn0_7 hr1_2 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_231 rfl (le_of_ble rfl) s_COVER_W4_174) (fg_km2_d2 hn hn1_2 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_230)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W4_183) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W4_183) (fg_km2_d2 hn hn1_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W4_204) (fg_km4 hn hn1_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W4_204)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W4_183) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W4_183) (fg_km5 hn hn0_5 hr1_3 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W4_233 rfl (le_of_ble rfl) s_COVER_W4_183) (fg_km2_d2 hn hn1_3 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W4_229)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_183) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_183) (fg_km5 hn hn0_7 hr1_3 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_233 rfl (le_of_ble rfl) s_COVER_W4_183) (fg_km2_d2 hn hn1_3 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_230)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W4_204) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W4_204) (fg_km3 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W4_204) (fg_km2_d2 hn hn1_4 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W4_229)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_204) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_204) (fg_km3 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_204) (fg_km2_d2 hn hn1_4 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_230)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_234 rfl (le_of_ble rfl) s_COVER_W4_229) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_230) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_229) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_229)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_W4_236 : FcLB (evalCNF [[3, 6], [1, 4, 5], [2, 5, 6]]) 6 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_190

theorem s_COVER_W4_237 : FcLB (evalCNF [[3, 6], [0, 2, 3], [2, 5, 6]]) 6 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_84

theorem s_COVER_W4_238 : FcLB (evalCNF [[3, 6], [2, 5, 6], [0, 1, 2, 3]]) 7 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_237

theorem s_COVER_W4_239 : FcLB (evalCNF [[0, 4], [1, 4, 5], [0, 1, 2, 3]]) 7 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_186

theorem s_COVER_W4_240 : FcLB (evalCNF [[0, 4], [1, 4, 5], [2, 5, 6]]) 6 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_232

theorem s_COVER_W4_241 : FcLB (evalCNF [[0], [1, 5], [3, 6], [2, 5, 6]]) 6 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W4_190

theorem s_COVER_W4_242 : FcLB (evalCNF [[0, 4], [3, 6], [1, 4, 5], [2, 5, 6], [0, 1, 2, 3]]) 10 :=
  have hn : isNormCNF [[0, 4], [3, 6], [1, 4, 5], [2, 5, 6], [0, 1, 2, 3]] = true := rfl
  have hr0_0 : restrictCNF [[0, 4], [3, 6], [1, 4, 5], [2, 5, 6], [0, 1, 2, 3]] 0 false = [[4], [3, 6], [1, 2, 3], [2, 5, 6]] := rfl
  have hr1_0 : restrictCNF [[0, 4], [3, 6], [1, 4, 5], [2, 5, 6], [0, 1, 2, 3]] 0 true = [[3, 6], [1, 4, 5], [2, 5, 6]] := rfl
  have hn1_0 : isNormCNF [[3, 6], [1, 4, 5], [2, 5, 6]] = true := rfl
  have hr0_1 : restrictCNF [[0, 4], [3, 6], [1, 4, 5], [2, 5, 6], [0, 1, 2, 3]] 1 false = [[0, 4], [3, 6], [4, 5], [0, 2, 3], [2, 5, 6]] := rfl
  have hn0_1 : isNormCNF [[0, 4], [3, 6], [4, 5], [0, 2, 3], [2, 5, 6]] = true := rfl
  have hr1_1 : restrictCNF [[0, 4], [3, 6], [1, 4, 5], [2, 5, 6], [0, 1, 2, 3]] 1 true = [[0, 4], [3, 6], [2, 5, 6]] := rfl
  have hn1_1 : isNormCNF [[0, 4], [3, 6], [2, 5, 6]] = true := rfl
  have hr0_2 : restrictCNF [[0, 4], [3, 6], [1, 4, 5], [2, 5, 6], [0, 1, 2, 3]] 2 false = [[0, 4], [3, 6], [5, 6], [0, 1, 3], [1, 4, 5]] := rfl
  have hn0_2 : isNormCNF [[0, 4], [3, 6], [5, 6], [0, 1, 3], [1, 4, 5]] = true := rfl
  have hr1_2 : restrictCNF [[0, 4], [3, 6], [1, 4, 5], [2, 5, 6], [0, 1, 2, 3]] 2 true = [[0, 4], [3, 6], [1, 4, 5]] := rfl
  have hn1_2 : isNormCNF [[0, 4], [3, 6], [1, 4, 5]] = true := rfl
  have hr0_3 : restrictCNF [[0, 4], [3, 6], [1, 4, 5], [2, 5, 6], [0, 1, 2, 3]] 3 false = [[6], [0, 4], [0, 1, 2], [1, 4, 5]] := rfl
  have hn0_3 : isNormCNF [[6], [0, 4], [0, 1, 2], [1, 4, 5]] = true := rfl
  have hr1_3 : restrictCNF [[0, 4], [3, 6], [1, 4, 5], [2, 5, 6], [0, 1, 2, 3]] 3 true = [[0, 4], [1, 4, 5], [2, 5, 6]] := rfl
  have hn1_3 : isNormCNF [[0, 4], [1, 4, 5], [2, 5, 6]] = true := rfl
  have hr0_4 : restrictCNF [[0, 4], [3, 6], [1, 4, 5], [2, 5, 6], [0, 1, 2, 3]] 4 false = [[0], [1, 5], [3, 6], [2, 5, 6]] := rfl
  have hn0_4 : isNormCNF [[0], [1, 5], [3, 6], [2, 5, 6]] = true := rfl
  have hr1_4 : restrictCNF [[0, 4], [3, 6], [1, 4, 5], [2, 5, 6], [0, 1, 2, 3]] 4 true = [[3, 6], [2, 5, 6], [0, 1, 2, 3]] := rfl
  have hn1_4 : isNormCNF [[3, 6], [2, 5, 6], [0, 1, 2, 3]] = true := rfl
  have hr0_5 : restrictCNF [[0, 4], [3, 6], [1, 4, 5], [2, 5, 6], [0, 1, 2, 3]] 5 false = [[0, 4], [1, 4], [2, 6], [3, 6], [0, 1, 2, 3]] := rfl
  have hn0_5 : isNormCNF [[0, 4], [1, 4], [2, 6], [3, 6], [0, 1, 2, 3]] = true := rfl
  have hr1_5 : restrictCNF [[0, 4], [3, 6], [1, 4, 5], [2, 5, 6], [0, 1, 2, 3]] 5 true = [[0, 4], [3, 6], [0, 1, 2, 3]] := rfl
  have hn1_5 : isNormCNF [[0, 4], [3, 6], [0, 1, 2, 3]] = true := rfl
  have hr0_6 : restrictCNF [[0, 4], [3, 6], [1, 4, 5], [2, 5, 6], [0, 1, 2, 3]] 6 false = [[3], [0, 4], [2, 5], [1, 4, 5]] := rfl
  have hn0_6 : isNormCNF [[3], [0, 4], [2, 5], [1, 4, 5]] = true := rfl
  have hr1_6 : restrictCNF [[0, 4], [3, 6], [1, 4, 5], [2, 5, 6], [0, 1, 2, 3]] 6 true = [[0, 4], [1, 4, 5], [0, 1, 2, 3]] := rfl
  have hn1_6 : isNormCNF [[0, 4], [1, 4, 5], [0, 1, 2, 3]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 4, 5, 6]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W4_86) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W4_86) (fg_km2_d2 hn hn1_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W4_141) (fg_km4 hn hn1_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W4_141)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W4_86) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W4_86) (fg_km2_d2 hn hn1_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W4_177) (fg_km4 hn hn1_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W4_177)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W4_86) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W4_86) (fg_km2_d2 hn hn1_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W4_187) (fg_km5 hn hn1_3 hr1_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W4_236 rfl (le_of_ble rfl) s_COVER_W4_86)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W4_86) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W4_86) (fg_km5 hn hn0_4 hr1_0 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W4_236 rfl (le_of_ble rfl) s_COVER_W4_86) (fg_km2_d2 hn hn1_0 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W4_238)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W4_86) (fg_km1_d2 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W4_86) (fg_km2_d2 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W4_224) (fg_km4 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W4_224)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_86) (fg_km1_d2 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_86) (fg_km5 hn hn0_6 hr1_0 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_236 rfl (le_of_ble rfl) s_COVER_W4_86) (fg_km2_d2 hn hn1_0 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_239)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W4_141) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W4_141) (fg_km2_d2 hn hn1_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W4_177) (fg_km3 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W4_141)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W4_141) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W4_141) (fg_km2_d2 hn hn1_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W4_187) (fg_km3 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W4_141)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W4_141) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W4_141) (fg_km3 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W4_141) (fg_km2_d2 hn hn1_1 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W4_238)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W4_141) (fg_km1_d2 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W4_141) (fg_km2_d2 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W4_224) (fg_km3 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W4_141)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_141) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_141) (fg_km3 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_141) (fg_km2_d2 hn hn1_1 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_239)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W4_177) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W4_177) (fg_km2_d2 hn hn1_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W4_187) (fg_km3 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W4_177)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W4_177) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W4_177) (fg_km3 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W4_177) (fg_km2_d2 hn hn1_2 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W4_238)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W4_177) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W4_177) (fg_km2_d2 hn hn1_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W4_224) (fg_km3 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W4_177)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_177) (fg_km1_d2 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_177) (fg_km3 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_177) (fg_km2_d2 hn hn1_2 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_239)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W4_187) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W4_187) (fg_km5 hn hn0_4 hr1_3 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W4_240 rfl (le_of_ble rfl) s_COVER_W4_187) (fg_km2_d2 hn hn1_3 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W4_238)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W4_187) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W4_187) (fg_km2_d2 hn hn1_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W4_224) (fg_km4 hn hn1_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W4_224)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_187) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_187) (fg_km5 hn hn0_6 hr1_3 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_240 rfl (le_of_ble rfl) s_COVER_W4_187) (fg_km2_d2 hn hn1_3 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_239)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W4_224) (fg_km4 hn hn0_4 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W4_224) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W4_238) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W4_238)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_241 rfl (le_of_ble rfl) s_COVER_W4_238) (fg_km2_d2 hn hn0_4 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_239) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_238) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_238)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_224) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_224) (fg_km3 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_224) (fg_km2_d2 hn hn1_5 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_239)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_W4_243 : FcLB (evalCNF [[0, 4, 7], [1, 4, 5], [2, 5, 6], [3, 6, 7], [0, 1, 2, 3]]) 12 :=
  have hn : isNormCNF [[0, 4, 7], [1, 4, 5], [2, 5, 6], [3, 6, 7], [0, 1, 2, 3]] = true := rfl
  have hr0_0 : restrictCNF [[0, 4, 7], [1, 4, 5], [2, 5, 6], [3, 6, 7], [0, 1, 2, 3]] 0 false = [[4, 7], [1, 2, 3], [1, 4, 5], [2, 5, 6], [3, 6, 7]] := rfl
  have hr1_0 : restrictCNF [[0, 4, 7], [1, 4, 5], [2, 5, 6], [3, 6, 7], [0, 1, 2, 3]] 0 true = [[1, 4, 5], [2, 5, 6], [3, 6, 7]] := rfl
  have hn1_0 : isNormCNF [[1, 4, 5], [2, 5, 6], [3, 6, 7]] = true := rfl
  have hr0_1 : restrictCNF [[0, 4, 7], [1, 4, 5], [2, 5, 6], [3, 6, 7], [0, 1, 2, 3]] 1 false = [[4, 5], [0, 2, 3], [0, 4, 7], [2, 5, 6], [3, 6, 7]] := rfl
  have hn0_1 : isNormCNF [[4, 5], [0, 2, 3], [0, 4, 7], [2, 5, 6], [3, 6, 7]] = true := rfl
  have hr1_1 : restrictCNF [[0, 4, 7], [1, 4, 5], [2, 5, 6], [3, 6, 7], [0, 1, 2, 3]] 1 true = [[0, 4, 7], [2, 5, 6], [3, 6, 7]] := rfl
  have hn1_1 : isNormCNF [[0, 4, 7], [2, 5, 6], [3, 6, 7]] = true := rfl
  have hr0_2 : restrictCNF [[0, 4, 7], [1, 4, 5], [2, 5, 6], [3, 6, 7], [0, 1, 2, 3]] 2 false = [[5, 6], [0, 1, 3], [0, 4, 7], [1, 4, 5], [3, 6, 7]] := rfl
  have hn0_2 : isNormCNF [[5, 6], [0, 1, 3], [0, 4, 7], [1, 4, 5], [3, 6, 7]] = true := rfl
  have hr1_2 : restrictCNF [[0, 4, 7], [1, 4, 5], [2, 5, 6], [3, 6, 7], [0, 1, 2, 3]] 2 true = [[0, 4, 7], [1, 4, 5], [3, 6, 7]] := rfl
  have hn1_2 : isNormCNF [[0, 4, 7], [1, 4, 5], [3, 6, 7]] = true := rfl
  have hr0_3 : restrictCNF [[0, 4, 7], [1, 4, 5], [2, 5, 6], [3, 6, 7], [0, 1, 2, 3]] 3 false = [[6, 7], [0, 1, 2], [0, 4, 7], [1, 4, 5], [2, 5, 6]] := rfl
  have hn0_3 : isNormCNF [[6, 7], [0, 1, 2], [0, 4, 7], [1, 4, 5], [2, 5, 6]] = true := rfl
  have hr1_3 : restrictCNF [[0, 4, 7], [1, 4, 5], [2, 5, 6], [3, 6, 7], [0, 1, 2, 3]] 3 true = [[0, 4, 7], [1, 4, 5], [2, 5, 6]] := rfl
  have hn1_3 : isNormCNF [[0, 4, 7], [1, 4, 5], [2, 5, 6]] = true := rfl
  have hr0_4 : restrictCNF [[0, 4, 7], [1, 4, 5], [2, 5, 6], [3, 6, 7], [0, 1, 2, 3]] 4 false = [[0, 7], [1, 5], [2, 5, 6], [3, 6, 7], [0, 1, 2, 3]] := rfl
  have hn0_4 : isNormCNF [[0, 7], [1, 5], [2, 5, 6], [3, 6, 7], [0, 1, 2, 3]] = true := rfl
  have hr1_4 : restrictCNF [[0, 4, 7], [1, 4, 5], [2, 5, 6], [3, 6, 7], [0, 1, 2, 3]] 4 true = [[2, 5, 6], [3, 6, 7], [0, 1, 2, 3]] := rfl
  have hn1_4 : isNormCNF [[2, 5, 6], [3, 6, 7], [0, 1, 2, 3]] = true := rfl
  have hr0_5 : restrictCNF [[0, 4, 7], [1, 4, 5], [2, 5, 6], [3, 6, 7], [0, 1, 2, 3]] 5 false = [[1, 4], [2, 6], [0, 4, 7], [3, 6, 7], [0, 1, 2, 3]] := rfl
  have hn0_5 : isNormCNF [[1, 4], [2, 6], [0, 4, 7], [3, 6, 7], [0, 1, 2, 3]] = true := rfl
  have hr1_5 : restrictCNF [[0, 4, 7], [1, 4, 5], [2, 5, 6], [3, 6, 7], [0, 1, 2, 3]] 5 true = [[0, 4, 7], [3, 6, 7], [0, 1, 2, 3]] := rfl
  have hn1_5 : isNormCNF [[0, 4, 7], [3, 6, 7], [0, 1, 2, 3]] = true := rfl
  have hr0_6 : restrictCNF [[0, 4, 7], [1, 4, 5], [2, 5, 6], [3, 6, 7], [0, 1, 2, 3]] 6 false = [[2, 5], [3, 7], [0, 4, 7], [1, 4, 5], [0, 1, 2, 3]] := rfl
  have hn0_6 : isNormCNF [[2, 5], [3, 7], [0, 4, 7], [1, 4, 5], [0, 1, 2, 3]] = true := rfl
  have hr1_6 : restrictCNF [[0, 4, 7], [1, 4, 5], [2, 5, 6], [3, 6, 7], [0, 1, 2, 3]] 6 true = [[0, 4, 7], [1, 4, 5], [0, 1, 2, 3]] := rfl
  have hn1_6 : isNormCNF [[0, 4, 7], [1, 4, 5], [0, 1, 2, 3]] = true := rfl
  have hr0_7 : restrictCNF [[0, 4, 7], [1, 4, 5], [2, 5, 6], [3, 6, 7], [0, 1, 2, 3]] 7 false = [[0, 4], [3, 6], [1, 4, 5], [2, 5, 6], [0, 1, 2, 3]] := rfl
  have hn0_7 : isNormCNF [[0, 4], [3, 6], [1, 4, 5], [2, 5, 6], [0, 1, 2, 3]] = true := rfl
  have hr1_7 : restrictCNF [[0, 4, 7], [1, 4, 5], [2, 5, 6], [3, 6, 7], [0, 1, 2, 3]] 7 true = [[1, 4, 5], [2, 5, 6], [0, 1, 2, 3]] := rfl
  have hn1_7 : isNormCNF [[1, 4, 5], [2, 5, 6], [0, 1, 2, 3]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 4, 5, 6, 7]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W4_89) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W4_89) (fg_km2_d2 hn hn1_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W4_142) (fg_km3 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W4_89)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W4_89) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W4_89) (fg_km2_d2 hn hn1_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W4_178) (fg_km3 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W4_89)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W4_89) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W4_89) (fg_km2_d2 hn hn1_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W4_189) (fg_km3 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W4_89)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W4_89) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W4_89) (fg_km2_d2 hn hn1_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W4_210) (fg_km3 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W4_89)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W4_89) (fg_km1_d2 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W4_89) (fg_km2_d2 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W4_228) (fg_km3 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W4_89)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_89) (fg_km1_d2 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_89) (fg_km2_d2 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_235) (fg_km3 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_89)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_89) (fg_km1_d2 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_89) (fg_km2_d2 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_242) (fg_km3 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_89)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W4_142) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W4_142) (fg_km2_d2 hn hn1_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W4_178) (fg_km3 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W4_142)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W4_142) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W4_142) (fg_km2_d2 hn hn1_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W4_189) (fg_km3 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W4_142)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W4_142) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W4_142) (fg_km2_d2 hn hn1_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W4_210) (fg_km3 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W4_142)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W4_142) (fg_km1_d2 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W4_142) (fg_km2_d2 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W4_228) (fg_km3 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W4_142)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_142) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_142) (fg_km2_d2 hn hn1_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_235) (fg_km3 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_142)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_142) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_142) (fg_km2_d2 hn hn1_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_242) (fg_km3 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_142)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W4_178) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W4_178) (fg_km2_d2 hn hn1_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W4_189) (fg_km3 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W4_178)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W4_178) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W4_178) (fg_km2_d2 hn hn1_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W4_210) (fg_km3 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W4_178)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W4_178) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W4_178) (fg_km2_d2 hn hn1_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W4_228) (fg_km3 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W4_178)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_178) (fg_km1_d2 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_178) (fg_km2_d2 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_235) (fg_km3 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_178)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_178) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_178) (fg_km2_d2 hn hn1_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_242) (fg_km3 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_178)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W4_189) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W4_189) (fg_km2_d2 hn hn1_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W4_210) (fg_km3 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W4_189)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W4_189) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W4_189) (fg_km2_d2 hn hn1_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W4_228) (fg_km3 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W4_189)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_189) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_189) (fg_km2_d2 hn hn1_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_235) (fg_km3 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_189)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_189) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_189) (fg_km2_d2 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_242) (fg_km3 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_189)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W4_210) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W4_210) (fg_km2_d2 hn hn1_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W4_228) (fg_km3 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W4_210)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_210) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_210) (fg_km2_d2 hn hn1_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_235) (fg_km3 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_210)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_210) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_210) (fg_km2_d2 hn hn1_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_242) (fg_km3 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_210)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_228) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_228) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W4_235) (fg_km3 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W4_228)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_228) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_228) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_242) (fg_km3 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_228)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_235) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_235) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W4_242) (fg_km3 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W4_235)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem cert_COVER_W4 : FcLB (evalCNF [[0, 4, 7], [1, 4, 5], [2, 5, 6], [3, 6, 7], [0, 1, 2, 3]]) 12 :=
  s_COVER_W4_243

end FcKernel.Certs
