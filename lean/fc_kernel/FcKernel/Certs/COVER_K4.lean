import FcKernel.CertHelpers

namespace FcKernel.Certs

theorem s_COVER_K4_0 : FcLB (evalCNF [[3, 4], [3, 5]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_K4_1 : FcLB (evalCNF [[2], [3, 4], [3, 5]]) 3 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K4_0

theorem s_COVER_K4_2 : FcLB (evalCNF [[2, 4], [3, 4]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_K4_3 : FcLB (evalCNF [[3, 4], [2, 4, 5]]) 3 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K4_2

theorem s_COVER_K4_4 : FcLB (evalCNF [[3, 4], [4, 5]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_K4_5 : FcLB (evalCNF [[1], [3, 4], [4, 5]]) 3 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K4_4

theorem s_COVER_K4_6 : FcLB (evalCNF [[1, 3], [3, 4]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_K4_7 : FcLB (evalCNF [[3, 4], [1, 3, 5]]) 3 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K4_6

theorem s_COVER_K4_8 : FcLB (evalCNF [[1, 2], [1, 5]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_K4_9 : FcLB (evalCNF [[4], [1, 2], [1, 5]]) 3 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K4_8

theorem s_COVER_K4_10 : FcLB (evalCNF [[1, 2], [2, 4]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_K4_11 : FcLB (evalCNF [[1, 2], [2, 4, 5]]) 3 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K4_10

theorem s_COVER_K4_12 : FcLB (evalCNF [[1, 2], [2, 5]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_K4_13 : FcLB (evalCNF [[3], [1, 2], [2, 5]]) 3 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K4_12

theorem s_COVER_K4_14 : FcLB (evalCNF [[1, 2], [1, 3]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_K4_15 : FcLB (evalCNF [[1, 2], [1, 3, 5]]) 3 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K4_14

theorem s_COVER_K4_16 : FcLB (evalCNF [[1, 2], [3, 4], [1, 3, 5], [2, 4, 5]]) 6 :=
  have hn : isNormCNF [[1, 2], [3, 4], [1, 3, 5], [2, 4, 5]] = true := rfl
  have hr0_1 : restrictCNF [[1, 2], [3, 4], [1, 3, 5], [2, 4, 5]] 1 false = [[2], [3, 4], [3, 5]] := rfl
  have hr1_1 : restrictCNF [[1, 2], [3, 4], [1, 3, 5], [2, 4, 5]] 1 true = [[3, 4], [2, 4, 5]] := rfl
  have hr0_2 : restrictCNF [[1, 2], [3, 4], [1, 3, 5], [2, 4, 5]] 2 false = [[1], [3, 4], [4, 5]] := rfl
  have hn0_2 : isNormCNF [[1], [3, 4], [4, 5]] = true := rfl
  have hr1_2 : restrictCNF [[1, 2], [3, 4], [1, 3, 5], [2, 4, 5]] 2 true = [[3, 4], [1, 3, 5]] := rfl
  have hn1_2 : isNormCNF [[3, 4], [1, 3, 5]] = true := rfl
  have hr0_3 : restrictCNF [[1, 2], [3, 4], [1, 3, 5], [2, 4, 5]] 3 false = [[4], [1, 2], [1, 5]] := rfl
  have hn0_3 : isNormCNF [[4], [1, 2], [1, 5]] = true := rfl
  have hr1_3 : restrictCNF [[1, 2], [3, 4], [1, 3, 5], [2, 4, 5]] 3 true = [[1, 2], [2, 4, 5]] := rfl
  have hn1_3 : isNormCNF [[1, 2], [2, 4, 5]] = true := rfl
  have hr0_4 : restrictCNF [[1, 2], [3, 4], [1, 3, 5], [2, 4, 5]] 4 false = [[3], [1, 2], [2, 5]] := rfl
  have hn0_4 : isNormCNF [[3], [1, 2], [2, 5]] = true := rfl
  have hr1_4 : restrictCNF [[1, 2], [3, 4], [1, 3, 5], [2, 4, 5]] 4 true = [[1, 2], [1, 3, 5]] := rfl
  have hn1_4 : isNormCNF [[1, 2], [1, 3, 5]] = true := rfl
  have hr0_5 : restrictCNF [[1, 2], [3, 4], [1, 3, 5], [2, 4, 5]] 5 false = [[1, 2], [1, 3], [2, 4], [3, 4]] := rfl
  have hn0_5 : isNormCNF [[1, 2], [1, 3], [2, 4], [3, 4]] = true := rfl
  have hr1_5 : restrictCNF [[1, 2], [3, 4], [1, 3, 5], [2, 4, 5]] 5 true = [[1, 2], [3, 4]] := rfl
  have hn1_5 : isNormCNF [[1, 2], [3, 4]] = true := rfl
  cnf_first_gate (vs := [1, 2, 3, 4, 5]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_K4_1) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_K4_1) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_K4_3) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_K4_3)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_K4_1) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_K4_1) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_K4_3) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_K4_3)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_K4_1) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_K4_1) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_K4_3) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_K4_3)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K4_1) (fg_km1_d2 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K4_1) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K4_3) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K4_3)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_K4_5) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_K4_5) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_K4_7) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_K4_7)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_K4_5) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_K4_5) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_K4_7) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_K4_7)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K4_5) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K4_5) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K4_7) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K4_7)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_K4_9) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_K4_9) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_K4_11) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_K4_11)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K4_9) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K4_9) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K4_11) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K4_11)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K4_13) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K4_13) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K4_15) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K4_15)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_COVER_K4_17 : FcLB (evalCNF [[2, 5], [3, 5]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_K4_18 : FcLB (evalCNF [[3, 5], [2, 4, 5]]) 3 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K4_17

theorem s_COVER_K4_19 : FcLB (evalCNF [[3, 5], [4, 5]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_K4_20 : FcLB (evalCNF [[0], [3, 5], [4, 5]]) 3 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K4_19

theorem s_COVER_K4_21 : FcLB (evalCNF [[0, 3], [3, 5]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_K4_22 : FcLB (evalCNF [[3, 5], [0, 3, 4]]) 3 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K4_21

theorem s_COVER_K4_23 : FcLB (evalCNF [[0, 2], [0, 4]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_K4_24 : FcLB (evalCNF [[5], [0, 2], [0, 4]]) 3 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K4_23

theorem s_COVER_K4_25 : FcLB (evalCNF [[0, 2], [2, 4]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_K4_26 : FcLB (evalCNF [[0, 2], [2, 4, 5]]) 3 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K4_25

theorem s_COVER_K4_27 : FcLB (evalCNF [[0, 2], [0, 3], [2, 5], [3, 5]]) 3 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_K4_28 : FcLB (evalCNF [[3]]) 0 :=
  cnf_triv [[3]]

theorem s_COVER_K4_29 : FcLB (evalCNF [[3, 5]]) 1 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K4_28

theorem s_COVER_K4_30 : FcLB (evalCNF [[0], [3, 5]]) 2 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K4_29

theorem s_COVER_K4_31 : FcLB (evalCNF [[0, 2], [3, 5]]) 3 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K4_30

theorem s_COVER_K4_32 : FcLB (evalCNF [[0, 2], [3, 5], [0, 3, 4], [2, 4, 5]]) 6 :=
  have hn : isNormCNF [[0, 2], [3, 5], [0, 3, 4], [2, 4, 5]] = true := rfl
  have hr0_0 : restrictCNF [[0, 2], [3, 5], [0, 3, 4], [2, 4, 5]] 0 false = [[2], [3, 4], [3, 5]] := rfl
  have hr1_0 : restrictCNF [[0, 2], [3, 5], [0, 3, 4], [2, 4, 5]] 0 true = [[3, 5], [2, 4, 5]] := rfl
  have hr0_2 : restrictCNF [[0, 2], [3, 5], [0, 3, 4], [2, 4, 5]] 2 false = [[0], [3, 5], [4, 5]] := rfl
  have hn0_2 : isNormCNF [[0], [3, 5], [4, 5]] = true := rfl
  have hr1_2 : restrictCNF [[0, 2], [3, 5], [0, 3, 4], [2, 4, 5]] 2 true = [[3, 5], [0, 3, 4]] := rfl
  have hn1_2 : isNormCNF [[3, 5], [0, 3, 4]] = true := rfl
  have hr0_3 : restrictCNF [[0, 2], [3, 5], [0, 3, 4], [2, 4, 5]] 3 false = [[5], [0, 2], [0, 4]] := rfl
  have hn0_3 : isNormCNF [[5], [0, 2], [0, 4]] = true := rfl
  have hr1_3 : restrictCNF [[0, 2], [3, 5], [0, 3, 4], [2, 4, 5]] 3 true = [[0, 2], [2, 4, 5]] := rfl
  have hn1_3 : isNormCNF [[0, 2], [2, 4, 5]] = true := rfl
  have hr0_4 : restrictCNF [[0, 2], [3, 5], [0, 3, 4], [2, 4, 5]] 4 false = [[0, 2], [0, 3], [2, 5], [3, 5]] := rfl
  have hn0_4 : isNormCNF [[0, 2], [0, 3], [2, 5], [3, 5]] = true := rfl
  have hr1_4 : restrictCNF [[0, 2], [3, 5], [0, 3, 4], [2, 4, 5]] 4 true = [[0, 2], [3, 5]] := rfl
  have hn1_4 : isNormCNF [[0, 2], [3, 5]] = true := rfl
  have hr0_5 : restrictCNF [[0, 2], [3, 5], [0, 3, 4], [2, 4, 5]] 5 false = [[3], [0, 2], [2, 4]] := rfl
  have hn0_5 : isNormCNF [[3], [0, 2], [2, 4]] = true := rfl
  have hr1_5 : restrictCNF [[0, 2], [3, 5], [0, 3, 4], [2, 4, 5]] 5 true = [[0, 2], [0, 3, 4]] := rfl
  have hn1_5 : isNormCNF [[0, 2], [0, 3, 4]] = true := rfl
  cnf_first_gate (vs := [0, 2, 3, 4, 5]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_K4_1) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_K4_1) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_K4_18) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_K4_18)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_K4_1) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_K4_1) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_K4_18) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_K4_18)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_K4_1) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_K4_1) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_K4_18) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_K4_18)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K4_1) (fg_km1_d2 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K4_1) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K4_18) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K4_18)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_K4_20) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_K4_20) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_K4_22) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_K4_22)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_K4_20) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_K4_20) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_K4_22) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_K4_22)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K4_20) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K4_20) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K4_22) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K4_22)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_K4_24) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_K4_24) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_K4_26) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_K4_26)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K4_24) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K4_24) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K4_26) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K4_26)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K4_27) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K4_27) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K4_31) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K4_31)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_COVER_K4_33 : FcLB (evalCNF [[1, 5], [4, 5]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_K4_34 : FcLB (evalCNF [[4, 5], [1, 3, 5]]) 3 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K4_33

theorem s_COVER_K4_35 : FcLB (evalCNF [[0, 4], [4, 5]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_K4_36 : FcLB (evalCNF [[4, 5], [0, 3, 4]]) 3 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K4_35

theorem s_COVER_K4_37 : FcLB (evalCNF [[0, 1], [0, 4], [1, 5], [4, 5]]) 3 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_K4_38 : FcLB (evalCNF [[4]]) 0 :=
  cnf_triv [[4]]

theorem s_COVER_K4_39 : FcLB (evalCNF [[4, 5]]) 1 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K4_38

theorem s_COVER_K4_40 : FcLB (evalCNF [[0], [4, 5]]) 2 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K4_39

theorem s_COVER_K4_41 : FcLB (evalCNF [[0, 1], [4, 5]]) 3 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K4_40

theorem s_COVER_K4_42 : FcLB (evalCNF [[0, 1], [0, 3]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_K4_43 : FcLB (evalCNF [[5], [0, 1], [0, 3]]) 3 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K4_42

theorem s_COVER_K4_44 : FcLB (evalCNF [[0, 1], [1, 3]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_K4_45 : FcLB (evalCNF [[0, 1], [1, 3, 5]]) 3 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K4_44

theorem s_COVER_K4_46 : FcLB (evalCNF [[0, 1], [4, 5], [0, 3, 4], [1, 3, 5]]) 6 :=
  have hn : isNormCNF [[0, 1], [4, 5], [0, 3, 4], [1, 3, 5]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [4, 5], [0, 3, 4], [1, 3, 5]] 0 false = [[1], [3, 4], [4, 5]] := rfl
  have hr1_0 : restrictCNF [[0, 1], [4, 5], [0, 3, 4], [1, 3, 5]] 0 true = [[4, 5], [1, 3, 5]] := rfl
  have hr0_1 : restrictCNF [[0, 1], [4, 5], [0, 3, 4], [1, 3, 5]] 1 false = [[0], [3, 5], [4, 5]] := rfl
  have hn0_1 : isNormCNF [[0], [3, 5], [4, 5]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [4, 5], [0, 3, 4], [1, 3, 5]] 1 true = [[4, 5], [0, 3, 4]] := rfl
  have hn1_1 : isNormCNF [[4, 5], [0, 3, 4]] = true := rfl
  have hr0_3 : restrictCNF [[0, 1], [4, 5], [0, 3, 4], [1, 3, 5]] 3 false = [[0, 1], [0, 4], [1, 5], [4, 5]] := rfl
  have hn0_3 : isNormCNF [[0, 1], [0, 4], [1, 5], [4, 5]] = true := rfl
  have hr1_3 : restrictCNF [[0, 1], [4, 5], [0, 3, 4], [1, 3, 5]] 3 true = [[0, 1], [4, 5]] := rfl
  have hn1_3 : isNormCNF [[0, 1], [4, 5]] = true := rfl
  have hr0_4 : restrictCNF [[0, 1], [4, 5], [0, 3, 4], [1, 3, 5]] 4 false = [[5], [0, 1], [0, 3]] := rfl
  have hn0_4 : isNormCNF [[5], [0, 1], [0, 3]] = true := rfl
  have hr1_4 : restrictCNF [[0, 1], [4, 5], [0, 3, 4], [1, 3, 5]] 4 true = [[0, 1], [1, 3, 5]] := rfl
  have hn1_4 : isNormCNF [[0, 1], [1, 3, 5]] = true := rfl
  have hr0_5 : restrictCNF [[0, 1], [4, 5], [0, 3, 4], [1, 3, 5]] 5 false = [[4], [0, 1], [1, 3]] := rfl
  have hn0_5 : isNormCNF [[4], [0, 1], [1, 3]] = true := rfl
  have hr1_5 : restrictCNF [[0, 1], [4, 5], [0, 3, 4], [1, 3, 5]] 5 true = [[0, 1], [0, 3, 4]] := rfl
  have hn1_5 : isNormCNF [[0, 1], [0, 3, 4]] = true := rfl
  cnf_first_gate (vs := [0, 1, 3, 4, 5]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_K4_5) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_K4_5) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_K4_34) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_K4_34)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_K4_5) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_K4_5) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_K4_34) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_K4_34)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_K4_5) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_K4_5) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_K4_34) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_K4_34)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K4_5) (fg_km1_d2 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K4_5) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K4_34) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K4_34)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_K4_20) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_K4_20) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_K4_36) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_K4_36)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_K4_20) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_K4_20) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_K4_36) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_K4_36)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K4_20) (fg_km1_d2 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K4_20) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K4_36) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K4_36)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_K4_37) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_K4_37) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_K4_41) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_K4_41)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K4_37) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K4_37) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K4_41) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K4_41)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K4_43) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K4_43) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K4_45) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K4_45)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_COVER_K4_47 : FcLB (evalCNF [[1, 5], [2, 5]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_K4_48 : FcLB (evalCNF [[1, 5], [2, 4, 5]]) 3 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K4_47

theorem s_COVER_K4_49 : FcLB (evalCNF [[0, 4], [2, 4]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_K4_50 : FcLB (evalCNF [[0, 4], [2, 4, 5]]) 3 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K4_49

theorem s_COVER_K4_51 : FcLB (evalCNF [[1]]) 0 :=
  cnf_triv [[1]]

theorem s_COVER_K4_52 : FcLB (evalCNF [[1, 5]]) 1 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K4_51

theorem s_COVER_K4_53 : FcLB (evalCNF [[0], [1, 5]]) 2 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K4_52

theorem s_COVER_K4_54 : FcLB (evalCNF [[0, 4], [1, 5]]) 3 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K4_53

theorem s_COVER_K4_55 : FcLB (evalCNF [[0], [1, 5], [2, 5]]) 3 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K4_47

theorem s_COVER_K4_56 : FcLB (evalCNF [[0, 1], [1, 5]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_K4_57 : FcLB (evalCNF [[1, 5], [0, 1, 2]]) 3 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K4_56

theorem s_COVER_K4_58 : FcLB (evalCNF [[0, 4], [1, 5], [0, 1, 2], [2, 4, 5]]) 6 :=
  have hn : isNormCNF [[0, 4], [1, 5], [0, 1, 2], [2, 4, 5]] = true := rfl
  have hr0_0 : restrictCNF [[0, 4], [1, 5], [0, 1, 2], [2, 4, 5]] 0 false = [[4], [1, 2], [1, 5]] := rfl
  have hr1_0 : restrictCNF [[0, 4], [1, 5], [0, 1, 2], [2, 4, 5]] 0 true = [[1, 5], [2, 4, 5]] := rfl
  have hr0_1 : restrictCNF [[0, 4], [1, 5], [0, 1, 2], [2, 4, 5]] 1 false = [[5], [0, 2], [0, 4]] := rfl
  have hn0_1 : isNormCNF [[5], [0, 2], [0, 4]] = true := rfl
  have hr1_1 : restrictCNF [[0, 4], [1, 5], [0, 1, 2], [2, 4, 5]] 1 true = [[0, 4], [2, 4, 5]] := rfl
  have hn1_1 : isNormCNF [[0, 4], [2, 4, 5]] = true := rfl
  have hr0_2 : restrictCNF [[0, 4], [1, 5], [0, 1, 2], [2, 4, 5]] 2 false = [[0, 1], [0, 4], [1, 5], [4, 5]] := rfl
  have hn0_2 : isNormCNF [[0, 1], [0, 4], [1, 5], [4, 5]] = true := rfl
  have hr1_2 : restrictCNF [[0, 4], [1, 5], [0, 1, 2], [2, 4, 5]] 2 true = [[0, 4], [1, 5]] := rfl
  have hn1_2 : isNormCNF [[0, 4], [1, 5]] = true := rfl
  have hr0_4 : restrictCNF [[0, 4], [1, 5], [0, 1, 2], [2, 4, 5]] 4 false = [[0], [1, 5], [2, 5]] := rfl
  have hn0_4 : isNormCNF [[0], [1, 5], [2, 5]] = true := rfl
  have hr1_4 : restrictCNF [[0, 4], [1, 5], [0, 1, 2], [2, 4, 5]] 4 true = [[1, 5], [0, 1, 2]] := rfl
  have hn1_4 : isNormCNF [[1, 5], [0, 1, 2]] = true := rfl
  have hr0_5 : restrictCNF [[0, 4], [1, 5], [0, 1, 2], [2, 4, 5]] 5 false = [[1], [0, 4], [2, 4]] := rfl
  have hn0_5 : isNormCNF [[1], [0, 4], [2, 4]] = true := rfl
  have hr1_5 : restrictCNF [[0, 4], [1, 5], [0, 1, 2], [2, 4, 5]] 5 true = [[0, 4], [0, 1, 2]] := rfl
  have hn1_5 : isNormCNF [[0, 4], [0, 1, 2]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 4, 5]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_K4_9) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_K4_9) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_K4_48) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_K4_48)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_K4_9) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_K4_9) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_K4_48) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_K4_48)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_K4_9) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_K4_9) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_K4_48) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_K4_48)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K4_9) (fg_km1_d2 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K4_9) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K4_48) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K4_48)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_K4_24) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_K4_24) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_K4_50) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_K4_50)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_K4_24) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_K4_24) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_K4_50) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_K4_50)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K4_24) (fg_km1_d2 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K4_24) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K4_50) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K4_50)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_K4_37) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_K4_37) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_K4_54) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_K4_54)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K4_37) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K4_37) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K4_54) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K4_54)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K4_55) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K4_55) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K4_57) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K4_57)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_COVER_K4_59 : FcLB (evalCNF [[2, 5], [1, 3, 5]]) 3 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K4_47

theorem s_COVER_K4_60 : FcLB (evalCNF [[2]]) 0 :=
  cnf_triv [[2]]

theorem s_COVER_K4_61 : FcLB (evalCNF [[2, 5]]) 1 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K4_60

theorem s_COVER_K4_62 : FcLB (evalCNF [[0], [2, 5]]) 2 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K4_61

theorem s_COVER_K4_63 : FcLB (evalCNF [[0, 3], [2, 5]]) 3 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K4_62

theorem s_COVER_K4_64 : FcLB (evalCNF [[0, 3], [1, 3]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_K4_65 : FcLB (evalCNF [[0, 3], [1, 3, 5]]) 3 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K4_64

theorem s_COVER_K4_66 : FcLB (evalCNF [[0, 2], [2, 5]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_K4_67 : FcLB (evalCNF [[2, 5], [0, 1, 2]]) 3 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K4_66

theorem s_COVER_K4_68 : FcLB (evalCNF [[0, 3], [2, 5], [0, 1, 2], [1, 3, 5]]) 6 :=
  have hn : isNormCNF [[0, 3], [2, 5], [0, 1, 2], [1, 3, 5]] = true := rfl
  have hr0_0 : restrictCNF [[0, 3], [2, 5], [0, 1, 2], [1, 3, 5]] 0 false = [[3], [1, 2], [2, 5]] := rfl
  have hr1_0 : restrictCNF [[0, 3], [2, 5], [0, 1, 2], [1, 3, 5]] 0 true = [[2, 5], [1, 3, 5]] := rfl
  have hr0_1 : restrictCNF [[0, 3], [2, 5], [0, 1, 2], [1, 3, 5]] 1 false = [[0, 2], [0, 3], [2, 5], [3, 5]] := rfl
  have hn0_1 : isNormCNF [[0, 2], [0, 3], [2, 5], [3, 5]] = true := rfl
  have hr1_1 : restrictCNF [[0, 3], [2, 5], [0, 1, 2], [1, 3, 5]] 1 true = [[0, 3], [2, 5]] := rfl
  have hn1_1 : isNormCNF [[0, 3], [2, 5]] = true := rfl
  have hr0_2 : restrictCNF [[0, 3], [2, 5], [0, 1, 2], [1, 3, 5]] 2 false = [[5], [0, 1], [0, 3]] := rfl
  have hn0_2 : isNormCNF [[5], [0, 1], [0, 3]] = true := rfl
  have hr1_2 : restrictCNF [[0, 3], [2, 5], [0, 1, 2], [1, 3, 5]] 2 true = [[0, 3], [1, 3, 5]] := rfl
  have hn1_2 : isNormCNF [[0, 3], [1, 3, 5]] = true := rfl
  have hr0_3 : restrictCNF [[0, 3], [2, 5], [0, 1, 2], [1, 3, 5]] 3 false = [[0], [1, 5], [2, 5]] := rfl
  have hn0_3 : isNormCNF [[0], [1, 5], [2, 5]] = true := rfl
  have hr1_3 : restrictCNF [[0, 3], [2, 5], [0, 1, 2], [1, 3, 5]] 3 true = [[2, 5], [0, 1, 2]] := rfl
  have hn1_3 : isNormCNF [[2, 5], [0, 1, 2]] = true := rfl
  have hr0_5 : restrictCNF [[0, 3], [2, 5], [0, 1, 2], [1, 3, 5]] 5 false = [[2], [0, 3], [1, 3]] := rfl
  have hn0_5 : isNormCNF [[2], [0, 3], [1, 3]] = true := rfl
  have hr1_5 : restrictCNF [[0, 3], [2, 5], [0, 1, 2], [1, 3, 5]] 5 true = [[0, 3], [0, 1, 2]] := rfl
  have hn1_5 : isNormCNF [[0, 3], [0, 1, 2]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 5]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_K4_13) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_K4_13) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_K4_59) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_K4_59)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_K4_13) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_K4_13) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_K4_59) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_K4_59)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_K4_13) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_K4_13) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_K4_59) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_K4_59)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K4_13) (fg_km1_d2 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K4_13) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K4_59) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K4_59)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_K4_27) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_K4_27) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_K4_63) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_K4_63)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_K4_27) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_K4_27) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_K4_63) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_K4_63)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K4_27) (fg_km1_d2 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K4_27) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K4_63) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K4_63)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_K4_43) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_K4_43) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_K4_65) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_K4_65)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K4_43) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K4_43) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K4_65) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K4_65)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K4_55) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K4_55) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K4_67) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K4_67)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_COVER_K4_69 : FcLB (evalCNF [[1, 2], [1, 3], [2, 4], [3, 4]]) 3 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_K4_70 : FcLB (evalCNF [[2]]) 0 :=
  cnf_triv [[2]]

theorem s_COVER_K4_71 : FcLB (evalCNF [[2, 4]]) 1 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K4_70

theorem s_COVER_K4_72 : FcLB (evalCNF [[1], [2, 4]]) 2 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K4_71

theorem s_COVER_K4_73 : FcLB (evalCNF [[1, 3], [2, 4]]) 3 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K4_72

theorem s_COVER_K4_74 : FcLB (evalCNF [[3], [0, 2], [2, 4]]) 3 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K4_25

theorem s_COVER_K4_75 : FcLB (evalCNF [[2, 4], [0, 3, 4]]) 3 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K4_49

theorem s_COVER_K4_76 : FcLB (evalCNF [[4], [0, 1], [1, 3]]) 3 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K4_44

theorem s_COVER_K4_77 : FcLB (evalCNF [[1, 3], [0, 3, 4]]) 3 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K4_64

theorem s_COVER_K4_78 : FcLB (evalCNF [[1], [0, 4], [2, 4]]) 3 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K4_49

theorem s_COVER_K4_79 : FcLB (evalCNF [[2, 4], [0, 1, 2]]) 3 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K4_25

theorem s_COVER_K4_80 : FcLB (evalCNF [[1, 3], [2, 4], [0, 1, 2], [0, 3, 4]]) 6 :=
  have hn : isNormCNF [[1, 3], [2, 4], [0, 1, 2], [0, 3, 4]] = true := rfl
  have hr0_0 : restrictCNF [[1, 3], [2, 4], [0, 1, 2], [0, 3, 4]] 0 false = [[1, 2], [1, 3], [2, 4], [3, 4]] := rfl
  have hr1_0 : restrictCNF [[1, 3], [2, 4], [0, 1, 2], [0, 3, 4]] 0 true = [[1, 3], [2, 4]] := rfl
  have hr0_1 : restrictCNF [[1, 3], [2, 4], [0, 1, 2], [0, 3, 4]] 1 false = [[3], [0, 2], [2, 4]] := rfl
  have hn0_1 : isNormCNF [[3], [0, 2], [2, 4]] = true := rfl
  have hr1_1 : restrictCNF [[1, 3], [2, 4], [0, 1, 2], [0, 3, 4]] 1 true = [[2, 4], [0, 3, 4]] := rfl
  have hn1_1 : isNormCNF [[2, 4], [0, 3, 4]] = true := rfl
  have hr0_2 : restrictCNF [[1, 3], [2, 4], [0, 1, 2], [0, 3, 4]] 2 false = [[4], [0, 1], [1, 3]] := rfl
  have hn0_2 : isNormCNF [[4], [0, 1], [1, 3]] = true := rfl
  have hr1_2 : restrictCNF [[1, 3], [2, 4], [0, 1, 2], [0, 3, 4]] 2 true = [[1, 3], [0, 3, 4]] := rfl
  have hn1_2 : isNormCNF [[1, 3], [0, 3, 4]] = true := rfl
  have hr0_3 : restrictCNF [[1, 3], [2, 4], [0, 1, 2], [0, 3, 4]] 3 false = [[1], [0, 4], [2, 4]] := rfl
  have hn0_3 : isNormCNF [[1], [0, 4], [2, 4]] = true := rfl
  have hr1_3 : restrictCNF [[1, 3], [2, 4], [0, 1, 2], [0, 3, 4]] 3 true = [[2, 4], [0, 1, 2]] := rfl
  have hn1_3 : isNormCNF [[2, 4], [0, 1, 2]] = true := rfl
  have hr0_4 : restrictCNF [[1, 3], [2, 4], [0, 1, 2], [0, 3, 4]] 4 false = [[2], [0, 3], [1, 3]] := rfl
  have hn0_4 : isNormCNF [[2], [0, 3], [1, 3]] = true := rfl
  have hr1_4 : restrictCNF [[1, 3], [2, 4], [0, 1, 2], [0, 3, 4]] 4 true = [[1, 3], [0, 1, 2]] := rfl
  have hn1_4 : isNormCNF [[1, 3], [0, 1, 2]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 4]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_K4_69) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_K4_69) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_K4_73) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_K4_73)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_K4_69) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_K4_69) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_K4_73) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_K4_73)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_K4_69) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_K4_69) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_K4_73) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_K4_73)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_K4_69) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_K4_69) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_K4_73) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_K4_73)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_K4_74) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_K4_74) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_K4_75) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_K4_75)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_K4_74) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_K4_74) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_K4_75) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_K4_75)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_K4_74) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_K4_74) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_K4_75) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_K4_75)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_K4_76) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_K4_76) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_K4_77) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_K4_77)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_K4_76) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_K4_76) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_K4_77) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_K4_77)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_K4_78) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_K4_78) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_K4_79) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_K4_79)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_COVER_K4_81 : FcLB (evalCNF [[0, 1, 2], [0, 3, 4], [1, 3, 5], [2, 4, 5]]) 8 :=
  have hn : isNormCNF [[0, 1, 2], [0, 3, 4], [1, 3, 5], [2, 4, 5]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1, 2], [0, 3, 4], [1, 3, 5], [2, 4, 5]] 0 false = [[1, 2], [3, 4], [1, 3, 5], [2, 4, 5]] := rfl
  have hr1_0 : restrictCNF [[0, 1, 2], [0, 3, 4], [1, 3, 5], [2, 4, 5]] 0 true = [[1, 3, 5], [2, 4, 5]] := rfl
  have hn1_0 : isNormCNF [[1, 3, 5], [2, 4, 5]] = true := rfl
  have hr0_1 : restrictCNF [[0, 1, 2], [0, 3, 4], [1, 3, 5], [2, 4, 5]] 1 false = [[0, 2], [3, 5], [0, 3, 4], [2, 4, 5]] := rfl
  have hn0_1 : isNormCNF [[0, 2], [3, 5], [0, 3, 4], [2, 4, 5]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1, 2], [0, 3, 4], [1, 3, 5], [2, 4, 5]] 1 true = [[0, 3, 4], [2, 4, 5]] := rfl
  have hn1_1 : isNormCNF [[0, 3, 4], [2, 4, 5]] = true := rfl
  have hr0_2 : restrictCNF [[0, 1, 2], [0, 3, 4], [1, 3, 5], [2, 4, 5]] 2 false = [[0, 1], [4, 5], [0, 3, 4], [1, 3, 5]] := rfl
  have hn0_2 : isNormCNF [[0, 1], [4, 5], [0, 3, 4], [1, 3, 5]] = true := rfl
  have hr1_2 : restrictCNF [[0, 1, 2], [0, 3, 4], [1, 3, 5], [2, 4, 5]] 2 true = [[0, 3, 4], [1, 3, 5]] := rfl
  have hn1_2 : isNormCNF [[0, 3, 4], [1, 3, 5]] = true := rfl
  have hr0_3 : restrictCNF [[0, 1, 2], [0, 3, 4], [1, 3, 5], [2, 4, 5]] 3 false = [[0, 4], [1, 5], [0, 1, 2], [2, 4, 5]] := rfl
  have hn0_3 : isNormCNF [[0, 4], [1, 5], [0, 1, 2], [2, 4, 5]] = true := rfl
  have hr1_3 : restrictCNF [[0, 1, 2], [0, 3, 4], [1, 3, 5], [2, 4, 5]] 3 true = [[0, 1, 2], [2, 4, 5]] := rfl
  have hn1_3 : isNormCNF [[0, 1, 2], [2, 4, 5]] = true := rfl
  have hr0_4 : restrictCNF [[0, 1, 2], [0, 3, 4], [1, 3, 5], [2, 4, 5]] 4 false = [[0, 3], [2, 5], [0, 1, 2], [1, 3, 5]] := rfl
  have hn0_4 : isNormCNF [[0, 3], [2, 5], [0, 1, 2], [1, 3, 5]] = true := rfl
  have hr1_4 : restrictCNF [[0, 1, 2], [0, 3, 4], [1, 3, 5], [2, 4, 5]] 4 true = [[0, 1, 2], [1, 3, 5]] := rfl
  have hn1_4 : isNormCNF [[0, 1, 2], [1, 3, 5]] = true := rfl
  have hr0_5 : restrictCNF [[0, 1, 2], [0, 3, 4], [1, 3, 5], [2, 4, 5]] 5 false = [[1, 3], [2, 4], [0, 1, 2], [0, 3, 4]] := rfl
  have hn0_5 : isNormCNF [[1, 3], [2, 4], [0, 1, 2], [0, 3, 4]] = true := rfl
  have hr1_5 : restrictCNF [[0, 1, 2], [0, 3, 4], [1, 3, 5], [2, 4, 5]] 5 true = [[0, 1, 2], [0, 3, 4]] := rfl
  have hn1_5 : isNormCNF [[0, 1, 2], [0, 3, 4]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 4, 5]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_K4_16) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_K4_16) (fg_km2_d2 hn hn1_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_K4_32) (fg_km3 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_K4_16)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_K4_16) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_K4_16) (fg_km2_d2 hn hn1_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_K4_46) (fg_km3 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_K4_16)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_K4_16) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_K4_16) (fg_km2_d2 hn hn1_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_K4_58) (fg_km3 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_K4_16)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_K4_16) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_K4_16) (fg_km2_d2 hn hn1_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_K4_68) (fg_km3 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_K4_16)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K4_16) (fg_km1_d2 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K4_16) (fg_km2_d2 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K4_80) (fg_km3 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K4_16)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_K4_32) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_K4_32) (fg_km2_d2 hn hn1_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_K4_46) (fg_km3 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_K4_32)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_K4_32) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_K4_32) (fg_km2_d2 hn hn1_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_K4_58) (fg_km3 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_K4_32)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_K4_32) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_K4_32) (fg_km2_d2 hn hn1_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_K4_68) (fg_km3 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_K4_32)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K4_32) (fg_km1_d2 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K4_32) (fg_km2_d2 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K4_80) (fg_km3 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K4_32)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_K4_46) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_K4_46) (fg_km2_d2 hn hn1_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_K4_58) (fg_km3 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_K4_46)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_K4_46) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_K4_46) (fg_km2_d2 hn hn1_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_K4_68) (fg_km3 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_K4_46)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K4_46) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K4_46) (fg_km2_d2 hn hn1_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K4_80) (fg_km3 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K4_46)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_K4_58) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_K4_58) (fg_km2_d2 hn hn1_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_K4_68) (fg_km3 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_K4_58)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K4_58) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K4_58) (fg_km2_d2 hn hn1_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K4_80) (fg_km3 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K4_58)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K4_68) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K4_68) (fg_km2_d2 hn hn1_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K4_80) (fg_km3 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K4_68)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem cert_COVER_K4 : FcLB (evalCNF [[0, 1, 2], [0, 3, 4], [1, 3, 5], [2, 4, 5]]) 8 :=
  s_COVER_K4_81

end FcKernel.Certs
