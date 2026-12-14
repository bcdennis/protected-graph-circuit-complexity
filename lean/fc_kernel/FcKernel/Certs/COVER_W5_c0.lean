import FcKernel.CertHelpers

namespace FcKernel.Certs

theorem s_COVER_W5_0 : FcLB (evalCNF [[4]]) 0 :=
  cnf_triv [[4]]

theorem s_COVER_W5_1 : FcLB (evalCNF [[3, 4]]) 1 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_0

theorem s_COVER_W5_2 : FcLB (evalCNF [[0], [3, 4]]) 2 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1

theorem s_COVER_W5_3 : FcLB (evalCNF [[0, 1], [3, 4]]) 3 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_2

theorem s_COVER_W5_4 : FcLB (evalCNF [[2, 4], [3, 4]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_W5_5 : FcLB (evalCNF [[3, 4], [0, 2, 4]]) 3 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_4

theorem s_COVER_W5_6 : FcLB (evalCNF [[2, 3], [3, 4]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_W5_7 : FcLB (evalCNF [[3, 4], [1, 2, 3]]) 3 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_6

theorem s_COVER_W5_8 : FcLB (evalCNF [[0, 1], [0, 4]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_W5_9 : FcLB (evalCNF [[0, 1], [0, 2, 4]]) 3 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_8

theorem s_COVER_W5_10 : FcLB (evalCNF [[2, 4], [3, 4]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_W5_11 : FcLB (evalCNF [[1], [2, 4], [3, 4]]) 3 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_10

theorem s_COVER_W5_12 : FcLB (evalCNF [[0], [2, 3], [3, 4]]) 3 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_6

theorem s_COVER_W5_13 : FcLB (evalCNF [[0, 1], [1, 2]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_W5_14 : FcLB (evalCNF [[4], [0, 1], [1, 2]]) 3 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_13

theorem s_COVER_W5_15 : FcLB (evalCNF [[0, 1], [0, 4], [1, 3], [3, 4]]) 3 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_W5_16 : FcLB (evalCNF [[0, 1], [3, 4], [0, 2, 4], [1, 2, 3]]) 6 :=
  have hn : isNormCNF [[0, 1], [3, 4], [0, 2, 4], [1, 2, 3]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [3, 4], [0, 2, 4], [1, 2, 3]] 0 false = [[1], [2, 4], [3, 4]] := rfl
  have hn0_0 : isNormCNF [[1], [2, 4], [3, 4]] = true := rfl
  have hr1_0 : restrictCNF [[0, 1], [3, 4], [0, 2, 4], [1, 2, 3]] 0 true = [[3, 4], [1, 2, 3]] := rfl
  have hn1_0 : isNormCNF [[3, 4], [1, 2, 3]] = true := rfl
  have hr0_1 : restrictCNF [[0, 1], [3, 4], [0, 2, 4], [1, 2, 3]] 1 false = [[0], [2, 3], [3, 4]] := rfl
  have hr1_1 : restrictCNF [[0, 1], [3, 4], [0, 2, 4], [1, 2, 3]] 1 true = [[3, 4], [0, 2, 4]] := rfl
  have hr0_2 : restrictCNF [[0, 1], [3, 4], [0, 2, 4], [1, 2, 3]] 2 false = [[0, 1], [0, 4], [1, 3], [3, 4]] := rfl
  have hn0_2 : isNormCNF [[0, 1], [0, 4], [1, 3], [3, 4]] = true := rfl
  have hr1_2 : restrictCNF [[0, 1], [3, 4], [0, 2, 4], [1, 2, 3]] 2 true = [[0, 1], [3, 4]] := rfl
  have hn1_2 : isNormCNF [[0, 1], [3, 4]] = true := rfl
  have hr0_3 : restrictCNF [[0, 1], [3, 4], [0, 2, 4], [1, 2, 3]] 3 false = [[4], [0, 1], [1, 2]] := rfl
  have hn0_3 : isNormCNF [[4], [0, 1], [1, 2]] = true := rfl
  have hr1_3 : restrictCNF [[0, 1], [3, 4], [0, 2, 4], [1, 2, 3]] 3 true = [[0, 1], [0, 2, 4]] := rfl
  have hn1_3 : isNormCNF [[0, 1], [0, 2, 4]] = true := rfl
  have hr0_4 : restrictCNF [[0, 1], [3, 4], [0, 2, 4], [1, 2, 3]] 4 false = [[3], [0, 1], [0, 2]] := rfl
  have hn0_4 : isNormCNF [[3], [0, 1], [0, 2]] = true := rfl
  have hr1_4 : restrictCNF [[0, 1], [3, 4], [0, 2, 4], [1, 2, 3]] 4 true = [[0, 1], [1, 2, 3]] := rfl
  have hn1_4 : isNormCNF [[0, 1], [1, 2, 3]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 4]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W5_12) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W5_5) (fg_km2_d2 hn hn1_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W5_12) (fg_km2_d2 hn hn1_0 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W5_5)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_11) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_11) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_7) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_7)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_11) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_11) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_7) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_7)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_11) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_11) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_7) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_7)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_12) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_12) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_5) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_5)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_12) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_12) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_5) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_5)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_12) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_12) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_5) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_5)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_14) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_9) (fg_km2_d2 hn hn1_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_14) (fg_km2_d2 hn hn1_2 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_9)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_15) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_15) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_3) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_3)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_14) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_14) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_9) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_9)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_COVER_W5_17 : FcLB (evalCNF [[2]]) 0 :=
  cnf_triv [[2]]

theorem s_COVER_W5_18 : FcLB (evalCNF [[0, 2]]) 1 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_17

theorem s_COVER_W5_19 : FcLB (evalCNF [[1]]) 0 :=
  cnf_triv [[1]]

theorem s_COVER_W5_20 : FcLB (evalCNF [[0, 1]]) 1 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_19

theorem s_COVER_W5_21 : FcLB (evalCNF [[2]]) 0 :=
  cnf_triv [[2]]

theorem s_COVER_W5_22 : FcLB (evalCNF [[0], [2]]) 1 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_21

theorem s_COVER_W5_23 : FcLB (evalCNF [[1]]) 0 :=
  cnf_triv [[1]]

theorem s_COVER_W5_24 : FcLB (evalCNF [[0], [1]]) 1 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_23

theorem s_COVER_W5_25 : FcLB (evalCNF [[0, 1], [0, 2], [1, 2]]) 4 :=
  have hn : isNormCNF [[0, 1], [0, 2], [1, 2]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [0, 2], [1, 2]] 0 false = [[1], [2]] := rfl
  have hn0_0 : isNormCNF [[1], [2]] = true := rfl
  have hr1_0 : restrictCNF [[0, 1], [0, 2], [1, 2]] 0 true = [[1, 2]] := rfl
  have hn1_0 : isNormCNF [[1, 2]] = true := rfl
  have hr0_1 : restrictCNF [[0, 1], [0, 2], [1, 2]] 1 false = [[0], [2]] := rfl
  have hr1_1 : restrictCNF [[0, 1], [0, 2], [1, 2]] 1 true = [[0, 2]] := rfl
  have hr0_2 : restrictCNF [[0, 1], [0, 2], [1, 2]] 2 false = [[0], [1]] := rfl
  have hn0_2 : isNormCNF [[0], [1]] = true := rfl
  have hr1_2 : restrictCNF [[0, 1], [0, 2], [1, 2]] 2 true = [[0, 1]] := rfl
  have hn1_2 : isNormCNF [[0, 1]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W5_22) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W5_18) (fg_km2_d2 hn hn1_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W5_22) (fg_km2_d2 hn hn1_0 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W5_18)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_24) (fg_km2_d2 hn hn0_0 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_20) (fg_km2_d2 hn hn1_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_24) (fg_km2_d2 hn hn1_0 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_20)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_22) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_22) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_18) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_18)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩

theorem s_COVER_W5_26 : FcLB (evalCNF [[0, 1], [1, 2], [0, 2, 4]]) 5 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_25

theorem s_COVER_W5_27 : FcLB (evalCNF [[0, 1], [0, 2, 4], [1, 2, 3]]) 6 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_26

theorem s_COVER_W5_28 : FcLB (evalCNF [[0, 1], [0, 2, 4], [1, 2, 3], [3, 4, 5]]) 8 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_W5_16 s_COVER_W5_27

theorem s_COVER_W5_29 : FcLB (evalCNF [[0, 1], [1, 2, 3], [3, 4, 5], [0, 2, 4, 6]]) 9 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_28

theorem s_COVER_W5_30 : FcLB (evalCNF [[0, 1, 9], [1, 2, 3], [3, 4, 5], [0, 2, 4, 6]]) 10 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_29

theorem s_COVER_W5_31 : FcLB (evalCNF [[0, 1, 9], [1, 2, 3], [3, 4, 5], [0, 2, 4, 6, 8]]) 11 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_30

theorem s_COVER_W5_32 : FcLB (evalCNF [[1, 2]]) 1 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_17

theorem s_COVER_W5_33 : FcLB (evalCNF [[8], [1, 2]]) 2 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_32

theorem s_COVER_W5_34 : FcLB (evalCNF [[1, 2], [8, 9]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_33

theorem s_COVER_W5_35 : FcLB (evalCNF [[0, 2], [1, 2]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_W5_36 : FcLB (evalCNF [[1, 2], [0, 2, 8]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_35

theorem s_COVER_W5_37 : FcLB (evalCNF [[1, 2], [0, 1, 9]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_13

theorem s_COVER_W5_38 : FcLB (evalCNF [[2, 8], [8, 9]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_W5_39 : FcLB (evalCNF [[8, 9], [0, 2, 8]]) 3 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_38

theorem s_COVER_W5_40 : FcLB (evalCNF [[0, 2], [1, 2]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_W5_41 : FcLB (evalCNF [[9], [0, 2], [1, 2]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_40

theorem s_COVER_W5_42 : FcLB (evalCNF [[8], [0, 1], [1, 2]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_13

theorem s_COVER_W5_43 : FcLB (evalCNF [[0, 9], [8, 9]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_W5_44 : FcLB (evalCNF [[2], [0, 9], [8, 9]]) 3 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_43

theorem s_COVER_W5_45 : FcLB (evalCNF [[1, 2], [1, 9], [2, 8], [8, 9]]) 3 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_W5_46 : FcLB (evalCNF [[1, 2], [8, 9], [0, 1, 9], [0, 2, 8]]) 6 :=
  have hn : isNormCNF [[1, 2], [8, 9], [0, 1, 9], [0, 2, 8]] = true := rfl
  have hr0_0 : restrictCNF [[1, 2], [8, 9], [0, 1, 9], [0, 2, 8]] 0 false = [[1, 2], [1, 9], [2, 8], [8, 9]] := rfl
  have hn0_0 : isNormCNF [[1, 2], [1, 9], [2, 8], [8, 9]] = true := rfl
  have hr1_0 : restrictCNF [[1, 2], [8, 9], [0, 1, 9], [0, 2, 8]] 0 true = [[1, 2], [8, 9]] := rfl
  have hn1_0 : isNormCNF [[1, 2], [8, 9]] = true := rfl
  have hr0_1 : restrictCNF [[1, 2], [8, 9], [0, 1, 9], [0, 2, 8]] 1 false = [[2], [0, 9], [8, 9]] := rfl
  have hn0_1 : isNormCNF [[2], [0, 9], [8, 9]] = true := rfl
  have hr1_1 : restrictCNF [[1, 2], [8, 9], [0, 1, 9], [0, 2, 8]] 1 true = [[8, 9], [0, 2, 8]] := rfl
  have hn1_1 : isNormCNF [[8, 9], [0, 2, 8]] = true := rfl
  have hr0_2 : restrictCNF [[1, 2], [8, 9], [0, 1, 9], [0, 2, 8]] 2 false = [[1], [0, 8], [8, 9]] := rfl
  have hn0_2 : isNormCNF [[1], [0, 8], [8, 9]] = true := rfl
  have hr1_2 : restrictCNF [[1, 2], [8, 9], [0, 1, 9], [0, 2, 8]] 2 true = [[8, 9], [0, 1, 9]] := rfl
  have hn1_2 : isNormCNF [[8, 9], [0, 1, 9]] = true := rfl
  have hr0_8 : restrictCNF [[1, 2], [8, 9], [0, 1, 9], [0, 2, 8]] 8 false = [[9], [0, 2], [1, 2]] := rfl
  have hn0_8 : isNormCNF [[9], [0, 2], [1, 2]] = true := rfl
  have hr1_8 : restrictCNF [[1, 2], [8, 9], [0, 1, 9], [0, 2, 8]] 8 true = [[1, 2], [0, 1, 9]] := rfl
  have hn1_8 : isNormCNF [[1, 2], [0, 1, 9]] = true := rfl
  have hr0_9 : restrictCNF [[1, 2], [8, 9], [0, 1, 9], [0, 2, 8]] 9 false = [[8], [0, 1], [1, 2]] := rfl
  have hr1_9 : restrictCNF [[1, 2], [8, 9], [0, 1, 9], [0, 2, 8]] 9 true = [[1, 2], [0, 2, 8]] := rfl
  cnf_first_gate (vs := [0, 1, 2, 8, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W5_44) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W5_39) (fg_km2_d2 hn hn1_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W5_44) (fg_km2_d2 hn hn1_0 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W5_39)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_45) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_45) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_34) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_34)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_41) (fg_km2_d2 hn hn0_0 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_37) (fg_km2_d2 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_41) (fg_km2_d2 hn hn1_0 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_37)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_42) (fg_km2_d2 hn hn0_0 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_36) (fg_km2_d2 hn hn1_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_42) (fg_km2_d2 hn hn1_0 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_36)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_44) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_44) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_39) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_39)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_41) (fg_km2_d2 hn hn0_1 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_37) (fg_km2_d2 hn hn1_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_41) (fg_km2_d2 hn hn1_1 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_37)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_42) (fg_km2_d2 hn hn0_1 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_36) (fg_km2_d2 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_42) (fg_km2_d2 hn hn1_1 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_36)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_41) (fg_km2_d2 hn hn0_2 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_37) (fg_km2_d2 hn hn1_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_41) (fg_km2_d2 hn hn1_2 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_37)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_42) (fg_km2_d2 hn hn0_2 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_36) (fg_km2_d2 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_42) (fg_km2_d2 hn hn1_2 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_36)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_42) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_36) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_42) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_36)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_COVER_W5_47 : FcLB (evalCNF [[0]]) 0 :=
  cnf_triv [[0]]

theorem s_COVER_W5_48 : FcLB (evalCNF [[0, 8]]) 1 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_47

theorem s_COVER_W5_49 : FcLB (evalCNF [[9]]) 0 :=
  cnf_triv [[9]]

theorem s_COVER_W5_50 : FcLB (evalCNF [[8, 9]]) 1 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_49

theorem s_COVER_W5_51 : FcLB (evalCNF [[0]]) 0 :=
  cnf_triv [[0]]

theorem s_COVER_W5_52 : FcLB (evalCNF [[0], [8]]) 1 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_51

theorem s_COVER_W5_53 : FcLB (evalCNF [[9]]) 0 :=
  cnf_triv [[9]]

theorem s_COVER_W5_54 : FcLB (evalCNF [[8], [9]]) 1 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_53

theorem s_COVER_W5_55 : FcLB (evalCNF [[0, 8], [0, 9], [8, 9]]) 4 :=
  have hn : isNormCNF [[0, 8], [0, 9], [8, 9]] = true := rfl
  have hr0_0 : restrictCNF [[0, 8], [0, 9], [8, 9]] 0 false = [[8], [9]] := rfl
  have hn0_0 : isNormCNF [[8], [9]] = true := rfl
  have hr1_0 : restrictCNF [[0, 8], [0, 9], [8, 9]] 0 true = [[8, 9]] := rfl
  have hn1_0 : isNormCNF [[8, 9]] = true := rfl
  have hr0_8 : restrictCNF [[0, 8], [0, 9], [8, 9]] 8 false = [[0], [9]] := rfl
  have hn0_8 : isNormCNF [[0], [9]] = true := rfl
  have hr1_8 : restrictCNF [[0, 8], [0, 9], [8, 9]] 8 true = [[0, 9]] := rfl
  have hn1_8 : isNormCNF [[0, 9]] = true := rfl
  have hr0_9 : restrictCNF [[0, 8], [0, 9], [8, 9]] 9 false = [[0], [8]] := rfl
  have hr1_9 : restrictCNF [[0, 8], [0, 9], [8, 9]] 9 true = [[0, 8]] := rfl
  cnf_first_gate (vs := [0, 8, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_54) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_54) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_50) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_50)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_52) (fg_km2_d2 hn hn0_0 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_48) (fg_km2_d2 hn hn1_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_52) (fg_km2_d2 hn hn1_0 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_48)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_52) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_48) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_52) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_48)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩

theorem s_COVER_W5_56 : FcLB (evalCNF [[0, 9], [8, 9], [0, 2, 8]]) 5 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_55

theorem s_COVER_W5_57 : FcLB (evalCNF [[8, 9], [0, 1, 9], [0, 2, 8]]) 6 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_56

theorem s_COVER_W5_58 : FcLB (evalCNF [[8, 9], [0, 1, 9], [0, 2, 8], [1, 2, 3]]) 8 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_W5_46 s_COVER_W5_57

theorem s_COVER_W5_59 : FcLB (evalCNF [[8, 9], [0, 1, 9], [1, 2, 3], [0, 2, 6, 8]]) 9 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_58

theorem s_COVER_W5_60 : FcLB (evalCNF [[2, 3], [3, 5], [5, 6], [2, 6, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_61 : FcLB (evalCNF [[2, 6], [3, 5], [5, 6]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_62 : FcLB (evalCNF [[3, 5], [5, 6], [2, 6, 8]]) 5 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_61

theorem s_COVER_W5_63 : FcLB (evalCNF [[3, 5], [5, 6], [1, 2, 3], [2, 6, 8]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_W5_60 s_COVER_W5_62

theorem s_COVER_W5_64 : FcLB (evalCNF [[3, 5], [5, 6], [1, 2, 3], [0, 2, 6, 8]]) 8 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_63

theorem s_COVER_W5_65 : FcLB (evalCNF [[3, 5], [5, 6], [6, 8], [8, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_66 : FcLB (evalCNF [[1, 3], [1, 9], [3, 5], [8, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_67 : FcLB (evalCNF [[1, 3], [1, 9], [3, 5], [5, 6]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_68 : FcLB (evalCNF [[1, 3], [1, 9], [6, 8], [8, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_69 : FcLB (evalCNF [[1, 9], [5, 6], [6, 8], [8, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_70 : FcLB (evalCNF [[1, 3], [3, 5], [5, 6], [6, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_71 : FcLB (evalCNF [[1, 3], [3, 5]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_W5_72 : FcLB (evalCNF [[6], [1, 3], [3, 5]]) 3 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_71

theorem s_COVER_W5_73 : FcLB (evalCNF [[6], [9], [1, 3], [3, 5]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_72

theorem s_COVER_W5_74 : FcLB (evalCNF [[5, 6], [6, 8]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_W5_75 : FcLB (evalCNF [[3], [5, 6], [6, 8]]) 3 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_74

theorem s_COVER_W5_76 : FcLB (evalCNF [[3], [9], [5, 6], [6, 8]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_75

theorem s_COVER_W5_77 : FcLB (evalCNF [[1, 3], [1, 9]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_W5_78 : FcLB (evalCNF [[8], [1, 3], [1, 9]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_77

theorem s_COVER_W5_79 : FcLB (evalCNF [[5], [8], [1, 3], [1, 9]]) 4 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_78

theorem s_COVER_W5_80 : FcLB (evalCNF [[6, 8], [8, 9]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_W5_81 : FcLB (evalCNF [[1], [6, 8], [8, 9]]) 3 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_80

theorem s_COVER_W5_82 : FcLB (evalCNF [[1], [5], [6, 8], [8, 9]]) 4 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_81

theorem s_COVER_W5_83 : FcLB (evalCNF [[1, 9], [8, 9]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_W5_84 : FcLB (evalCNF [[6], [1, 9], [8, 9]]) 3 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_83

theorem s_COVER_W5_85 : FcLB (evalCNF [[3], [6], [1, 9], [8, 9]]) 4 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_84

theorem s_COVER_W5_86 : FcLB (evalCNF [[1, 3], [1, 9], [3, 5], [5, 6], [6, 8], [8, 9]]) 8 :=
  have hn : isNormCNF [[1, 3], [1, 9], [3, 5], [5, 6], [6, 8], [8, 9]] = true := rfl
  have hr0_1 : restrictCNF [[1, 3], [1, 9], [3, 5], [5, 6], [6, 8], [8, 9]] 1 false = [[3], [9], [5, 6], [6, 8]] := rfl
  have hn0_1 : isNormCNF [[3], [9], [5, 6], [6, 8]] = true := rfl
  have hr1_1 : restrictCNF [[1, 3], [1, 9], [3, 5], [5, 6], [6, 8], [8, 9]] 1 true = [[3, 5], [5, 6], [6, 8], [8, 9]] := rfl
  have hr0_3 : restrictCNF [[1, 3], [1, 9], [3, 5], [5, 6], [6, 8], [8, 9]] 3 false = [[1], [5], [6, 8], [8, 9]] := rfl
  have hn0_3 : isNormCNF [[1], [5], [6, 8], [8, 9]] = true := rfl
  have hr1_3 : restrictCNF [[1, 3], [1, 9], [3, 5], [5, 6], [6, 8], [8, 9]] 3 true = [[1, 9], [5, 6], [6, 8], [8, 9]] := rfl
  have hn1_3 : isNormCNF [[1, 9], [5, 6], [6, 8], [8, 9]] = true := rfl
  have hr0_5 : restrictCNF [[1, 3], [1, 9], [3, 5], [5, 6], [6, 8], [8, 9]] 5 false = [[3], [6], [1, 9], [8, 9]] := rfl
  have hn0_5 : isNormCNF [[3], [6], [1, 9], [8, 9]] = true := rfl
  have hr1_5 : restrictCNF [[1, 3], [1, 9], [3, 5], [5, 6], [6, 8], [8, 9]] 5 true = [[1, 3], [1, 9], [6, 8], [8, 9]] := rfl
  have hn1_5 : isNormCNF [[1, 3], [1, 9], [6, 8], [8, 9]] = true := rfl
  have hr0_6 : restrictCNF [[1, 3], [1, 9], [3, 5], [5, 6], [6, 8], [8, 9]] 6 false = [[5], [8], [1, 3], [1, 9]] := rfl
  have hn0_6 : isNormCNF [[5], [8], [1, 3], [1, 9]] = true := rfl
  have hr1_6 : restrictCNF [[1, 3], [1, 9], [3, 5], [5, 6], [6, 8], [8, 9]] 6 true = [[1, 3], [1, 9], [3, 5], [8, 9]] := rfl
  have hn1_6 : isNormCNF [[1, 3], [1, 9], [3, 5], [8, 9]] = true := rfl
  have hr0_8 : restrictCNF [[1, 3], [1, 9], [3, 5], [5, 6], [6, 8], [8, 9]] 8 false = [[6], [9], [1, 3], [3, 5]] := rfl
  have hn0_8 : isNormCNF [[6], [9], [1, 3], [3, 5]] = true := rfl
  have hr1_8 : restrictCNF [[1, 3], [1, 9], [3, 5], [5, 6], [6, 8], [8, 9]] 8 true = [[1, 3], [1, 9], [3, 5], [5, 6]] := rfl
  have hn1_8 : isNormCNF [[1, 3], [1, 9], [3, 5], [5, 6]] = true := rfl
  have hr0_9 : restrictCNF [[1, 3], [1, 9], [3, 5], [5, 6], [6, 8], [8, 9]] 9 false = [[1], [8], [3, 5], [5, 6]] := rfl
  have hn0_9 : isNormCNF [[1], [8], [3, 5], [5, 6]] = true := rfl
  have hr1_9 : restrictCNF [[1, 3], [1, 9], [3, 5], [5, 6], [6, 8], [8, 9]] 9 true = [[1, 3], [3, 5], [5, 6], [6, 8]] := rfl
  have hn1_9 : isNormCNF [[1, 3], [3, 5], [5, 6], [6, 8]] = true := rfl
  cnf_first_gate (vs := [1, 3, 5, 6, 8, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_76 rfl (le_of_ble rfl) s_COVER_W5_65) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_69) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_65) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_65)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_76 rfl (le_of_ble rfl) s_COVER_W5_65) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_68) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_65) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_65)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_76 rfl (le_of_ble rfl) s_COVER_W5_65) (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_66) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_65) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_65)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_76 rfl (le_of_ble rfl) s_COVER_W5_65) (fg_km2_d2 hn hn0_1 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_67) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_65) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_65)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_76 rfl (le_of_ble rfl) s_COVER_W5_65) (fg_km2_d2 hn hn0_1 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_70) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_65) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_65)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_85 rfl (le_of_ble rfl) s_COVER_W5_68) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_68) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_69) (fg_km2_d2 hn hn1_3 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_68)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_79 rfl (le_of_ble rfl) s_COVER_W5_66) (fg_km2_d2 hn hn0_3 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_66) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_69) (fg_km2_d2 hn hn1_3 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_66)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_73 rfl (le_of_ble rfl) s_COVER_W5_67) (fg_km2_d2 hn hn0_3 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_67) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_69) (fg_km2_d2 hn hn1_3 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_67)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_82 rfl (le_of_ble rfl) s_COVER_W5_69) (fg_km2_d2 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_70) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_69) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_69)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_79 rfl (le_of_ble rfl) s_COVER_W5_66) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_66) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_68) (fg_km2_d2 hn hn1_5 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_66)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_73 rfl (le_of_ble rfl) s_COVER_W5_67) (fg_km2_d2 hn hn0_5 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_67) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_68) (fg_km2_d2 hn hn1_5 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_67)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_85 rfl (le_of_ble rfl) s_COVER_W5_68) (fg_km2_d2 hn hn0_5 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_70) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_68) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_68)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_79 rfl (le_of_ble rfl) s_COVER_W5_66) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_67) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_66) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_66)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_79 rfl (le_of_ble rfl) s_COVER_W5_66) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_70) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_66) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_66)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_73 rfl (le_of_ble rfl) s_COVER_W5_67) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_70) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_67) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_67)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_COVER_W5_87 : FcLB (evalCNF [[1, 3], [3, 5], [5, 6], [8, 9], [0, 1, 9], [0, 6, 8]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_86

theorem s_COVER_W5_88 : FcLB (evalCNF [[0, 9]]) 1 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_47

theorem s_COVER_W5_89 : FcLB (evalCNF [[8]]) 0 :=
  cnf_triv [[8]]

theorem s_COVER_W5_90 : FcLB (evalCNF [[8, 9]]) 1 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_89

theorem s_COVER_W5_91 : FcLB (evalCNF [[0], [9]]) 1 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_51

theorem s_COVER_W5_92 : FcLB (evalCNF [[8]]) 0 :=
  cnf_triv [[8]]

theorem s_COVER_W5_93 : FcLB (evalCNF [[8], [9]]) 1 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_92

theorem s_COVER_W5_94 : FcLB (evalCNF [[0, 8], [0, 9], [8, 9]]) 4 :=
  have hn : isNormCNF [[0, 8], [0, 9], [8, 9]] = true := rfl
  have hr0_0 : restrictCNF [[0, 8], [0, 9], [8, 9]] 0 false = [[8], [9]] := rfl
  have hn0_0 : isNormCNF [[8], [9]] = true := rfl
  have hr1_0 : restrictCNF [[0, 8], [0, 9], [8, 9]] 0 true = [[8, 9]] := rfl
  have hn1_0 : isNormCNF [[8, 9]] = true := rfl
  have hr0_8 : restrictCNF [[0, 8], [0, 9], [8, 9]] 8 false = [[0], [9]] := rfl
  have hr1_8 : restrictCNF [[0, 8], [0, 9], [8, 9]] 8 true = [[0, 9]] := rfl
  have hr0_9 : restrictCNF [[0, 8], [0, 9], [8, 9]] 9 false = [[0], [8]] := rfl
  have hn0_9 : isNormCNF [[0], [8]] = true := rfl
  have hr1_9 : restrictCNF [[0, 8], [0, 9], [8, 9]] 9 true = [[0, 8]] := rfl
  have hn1_9 : isNormCNF [[0, 8]] = true := rfl
  cnf_first_gate (vs := [0, 8, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_91) (fg_km2_d2 hn hn0_0 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_88) (fg_km2_d2 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_91) (fg_km2_d2 hn hn1_0 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_88)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_93) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_93) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_90) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_90)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_91) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_91) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_88) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_88)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩

theorem s_COVER_W5_95 : FcLB (evalCNF [[0, 8], [8, 9], [0, 1, 9]]) 5 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_94

theorem s_COVER_W5_96 : FcLB (evalCNF [[8, 9], [0, 1, 9], [0, 2, 8]]) 6 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_95

theorem s_COVER_W5_97 : FcLB (evalCNF [[8, 9], [0, 1, 9], [0, 2, 6, 8]]) 7 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_96

theorem s_COVER_W5_98 : FcLB (evalCNF [[5, 6], [8, 9], [0, 1, 9], [0, 2, 6, 8]]) 8 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_97

theorem s_COVER_W5_99 : FcLB (evalCNF [[2, 3], [3, 5], [5, 6], [2, 6, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_100 : FcLB (evalCNF [[2, 3], [3, 5], [5, 6], [0, 2, 6, 8]]) 6 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_99

theorem s_COVER_W5_101 : FcLB (evalCNF [[0, 9], [8, 9], [0, 2, 6, 8]]) 6 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_56

theorem s_COVER_W5_102 : FcLB (evalCNF [[0, 9], [5, 6], [8, 9], [0, 2, 6, 8]]) 7 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_101

theorem s_COVER_W5_103 : FcLB (evalCNF [[2, 3], [3, 5], [5, 6]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_104 : FcLB (evalCNF [[0], [2, 3], [3, 5], [5, 6]]) 5 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_103

theorem s_COVER_W5_105 : FcLB (evalCNF [[0, 9], [2, 3], [3, 5], [5, 6]]) 6 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_104

theorem s_COVER_W5_106 : FcLB (evalCNF [[0, 9], [8, 9], [0, 6, 8]]) 5 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_55

theorem s_COVER_W5_107 : FcLB (evalCNF [[0, 9], [8, 9], [0, 2, 6, 8]]) 6 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_106

theorem s_COVER_W5_108 : FcLB (evalCNF [[0, 9], [2, 3], [8, 9], [0, 2, 6, 8]]) 7 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_107

theorem s_COVER_W5_109 : FcLB (evalCNF [[8], [2, 3], [3, 5], [5, 6]]) 5 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_103

theorem s_COVER_W5_110 : FcLB (evalCNF [[2, 3], [3, 5], [5, 6], [8, 9]]) 6 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_109

theorem s_COVER_W5_111 : FcLB (evalCNF [[0, 8]]) 1 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_89

theorem s_COVER_W5_112 : FcLB (evalCNF [[0, 9]]) 1 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_49

theorem s_COVER_W5_113 : FcLB (evalCNF [[0], [8]]) 1 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_92

theorem s_COVER_W5_114 : FcLB (evalCNF [[0], [9]]) 1 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_53

theorem s_COVER_W5_115 : FcLB (evalCNF [[0, 8], [0, 9], [8, 9]]) 4 :=
  have hn : isNormCNF [[0, 8], [0, 9], [8, 9]] = true := rfl
  have hr0_0 : restrictCNF [[0, 8], [0, 9], [8, 9]] 0 false = [[8], [9]] := rfl
  have hn0_0 : isNormCNF [[8], [9]] = true := rfl
  have hr1_0 : restrictCNF [[0, 8], [0, 9], [8, 9]] 0 true = [[8, 9]] := rfl
  have hn1_0 : isNormCNF [[8, 9]] = true := rfl
  have hr0_8 : restrictCNF [[0, 8], [0, 9], [8, 9]] 8 false = [[0], [9]] := rfl
  have hn0_8 : isNormCNF [[0], [9]] = true := rfl
  have hr1_8 : restrictCNF [[0, 8], [0, 9], [8, 9]] 8 true = [[0, 9]] := rfl
  have hn1_8 : isNormCNF [[0, 9]] = true := rfl
  have hr0_9 : restrictCNF [[0, 8], [0, 9], [8, 9]] 9 false = [[0], [8]] := rfl
  have hr1_9 : restrictCNF [[0, 8], [0, 9], [8, 9]] 9 true = [[0, 8]] := rfl
  cnf_first_gate (vs := [0, 8, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_114) (fg_km2_d2 hn hn0_0 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_112) (fg_km2_d2 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_114) (fg_km2_d2 hn hn1_0 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_112)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_113) (fg_km2_d2 hn hn0_0 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_111) (fg_km2_d2 hn hn1_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_113) (fg_km2_d2 hn hn1_0 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_111)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_113) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_111) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_113) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_111)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩

theorem s_COVER_W5_116 : FcLB (evalCNF [[0, 9], [8, 9], [0, 2, 8]]) 5 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_115

theorem s_COVER_W5_117 : FcLB (evalCNF [[0, 9], [2, 3], [8, 9], [0, 2, 8]]) 6 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_116

theorem s_COVER_W5_118 : FcLB (evalCNF [[5], [0, 9], [2, 3], [8, 9], [0, 2, 8]]) 7 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_117

theorem s_COVER_W5_119 : FcLB (evalCNF [[0, 9], [8, 9], [0, 6, 8]]) 5 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_115

theorem s_COVER_W5_120 : FcLB (evalCNF [[0, 9], [5, 6], [8, 9], [0, 6, 8]]) 6 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_119

theorem s_COVER_W5_121 : FcLB (evalCNF [[3], [0, 9], [5, 6], [8, 9], [0, 6, 8]]) 7 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_120

theorem s_COVER_W5_122 : FcLB (evalCNF [[0], [8], [2, 3], [3, 5], [5, 6]]) 6 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_109

theorem s_COVER_W5_123 : FcLB (evalCNF [[2, 3], [3, 5], [5, 6], [0, 2, 6]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_124 : FcLB (evalCNF [[9], [2, 3], [3, 5], [5, 6], [0, 2, 6]]) 6 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_123

theorem s_COVER_W5_125 : FcLB (evalCNF [[9], [2, 3], [3, 5], [5, 6], [2, 6, 8]]) 6 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_60

theorem s_COVER_W5_126 : FcLB (evalCNF [[0, 9], [2, 3], [3, 5], [5, 6], [8, 9], [0, 2, 6, 8]]) 9 :=
  have hn : isNormCNF [[0, 9], [2, 3], [3, 5], [5, 6], [8, 9], [0, 2, 6, 8]] = true := rfl
  have hr0_0 : restrictCNF [[0, 9], [2, 3], [3, 5], [5, 6], [8, 9], [0, 2, 6, 8]] 0 false = [[9], [2, 3], [3, 5], [5, 6], [2, 6, 8]] := rfl
  have hn0_0 : isNormCNF [[9], [2, 3], [3, 5], [5, 6], [2, 6, 8]] = true := rfl
  have hr1_0 : restrictCNF [[0, 9], [2, 3], [3, 5], [5, 6], [8, 9], [0, 2, 6, 8]] 0 true = [[2, 3], [3, 5], [5, 6], [8, 9]] := rfl
  have hn1_0 : isNormCNF [[2, 3], [3, 5], [5, 6], [8, 9]] = true := rfl
  have hr0_2 : restrictCNF [[0, 9], [2, 3], [3, 5], [5, 6], [8, 9], [0, 2, 6, 8]] 2 false = [[3], [0, 9], [5, 6], [8, 9], [0, 6, 8]] := rfl
  have hn0_2 : isNormCNF [[3], [0, 9], [5, 6], [8, 9], [0, 6, 8]] = true := rfl
  have hr1_2 : restrictCNF [[0, 9], [2, 3], [3, 5], [5, 6], [8, 9], [0, 2, 6, 8]] 2 true = [[0, 9], [3, 5], [5, 6], [8, 9]] := rfl
  have hn1_2 : isNormCNF [[0, 9], [3, 5], [5, 6], [8, 9]] = true := rfl
  have hr0_3 : restrictCNF [[0, 9], [2, 3], [3, 5], [5, 6], [8, 9], [0, 2, 6, 8]] 3 false = [[2], [5], [0, 9], [8, 9]] := rfl
  have hn0_3 : isNormCNF [[2], [5], [0, 9], [8, 9]] = true := rfl
  have hr1_3 : restrictCNF [[0, 9], [2, 3], [3, 5], [5, 6], [8, 9], [0, 2, 6, 8]] 3 true = [[0, 9], [5, 6], [8, 9], [0, 2, 6, 8]] := rfl
  have hn1_3 : isNormCNF [[0, 9], [5, 6], [8, 9], [0, 2, 6, 8]] = true := rfl
  have hr0_5 : restrictCNF [[0, 9], [2, 3], [3, 5], [5, 6], [8, 9], [0, 2, 6, 8]] 5 false = [[3], [6], [0, 9], [8, 9]] := rfl
  have hn0_5 : isNormCNF [[3], [6], [0, 9], [8, 9]] = true := rfl
  have hr1_5 : restrictCNF [[0, 9], [2, 3], [3, 5], [5, 6], [8, 9], [0, 2, 6, 8]] 5 true = [[0, 9], [2, 3], [8, 9], [0, 2, 6, 8]] := rfl
  have hn1_5 : isNormCNF [[0, 9], [2, 3], [8, 9], [0, 2, 6, 8]] = true := rfl
  have hr0_6 : restrictCNF [[0, 9], [2, 3], [3, 5], [5, 6], [8, 9], [0, 2, 6, 8]] 6 false = [[5], [0, 9], [2, 3], [8, 9], [0, 2, 8]] := rfl
  have hr1_6 : restrictCNF [[0, 9], [2, 3], [3, 5], [5, 6], [8, 9], [0, 2, 6, 8]] 6 true = [[0, 9], [2, 3], [3, 5], [8, 9]] := rfl
  have hn1_6 : isNormCNF [[0, 9], [2, 3], [3, 5], [8, 9]] = true := rfl
  have hr0_8 : restrictCNF [[0, 9], [2, 3], [3, 5], [5, 6], [8, 9], [0, 2, 6, 8]] 8 false = [[9], [2, 3], [3, 5], [5, 6], [0, 2, 6]] := rfl
  have hn0_8 : isNormCNF [[9], [2, 3], [3, 5], [5, 6], [0, 2, 6]] = true := rfl
  have hr1_8 : restrictCNF [[0, 9], [2, 3], [3, 5], [5, 6], [8, 9], [0, 2, 6, 8]] 8 true = [[0, 9], [2, 3], [3, 5], [5, 6]] := rfl
  have hn1_8 : isNormCNF [[0, 9], [2, 3], [3, 5], [5, 6]] = true := rfl
  have hr0_9 : restrictCNF [[0, 9], [2, 3], [3, 5], [5, 6], [8, 9], [0, 2, 6, 8]] 9 false = [[0], [8], [2, 3], [3, 5], [5, 6]] := rfl
  have hn0_9 : isNormCNF [[0], [8], [2, 3], [3, 5], [5, 6]] = true := rfl
  have hr1_9 : restrictCNF [[0, 9], [2, 3], [3, 5], [5, 6], [8, 9], [0, 2, 6, 8]] 9 true = [[2, 3], [3, 5], [5, 6], [0, 2, 6, 8]] := rfl
  have hn1_9 : isNormCNF [[2, 3], [3, 5], [5, 6], [0, 2, 6, 8]] = true := rfl
  cnf_first_gate (vs := [0, 2, 3, 5, 6, 8, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_121) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_125) (fg_km2_d2 hn hn1_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_121) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_110)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_125) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_102) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_110) (fg_km2_d2 hn hn1_0 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_102)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_125) (fg_km2_d2 hn hn0_0 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_108) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_110) (fg_km2_d2 hn hn1_0 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_108)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_118) (fg_km1_d2 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_125) (fg_km2_d2 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_118) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_110)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_124) (fg_km2_d2 hn hn0_0 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_105) (fg_km2_d2 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_124) (fg_km2_d2 hn hn1_0 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_105)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_122) (fg_km2_d2 hn hn0_0 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_100) (fg_km2_d2 hn hn1_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_122) (fg_km2_d2 hn hn1_0 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_100)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_121) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_102) (fg_km4 hn hn1_2 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_102) (fg_km2_d2 hn hn1_2 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_102)) (forall_mem_cons (forall_bool2 (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_COVER_W5_121) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_121) (fg_km4 hn hn1_2 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_108) (fg_km2_d2 hn hn1_2 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_108)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_118) (fg_km1_d2 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_121) (fg_km2_d2 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_118) (fg_km4 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_118)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_121) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_121) (fg_km2_d2 hn hn1_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_124) (fg_km2_d2 hn hn1_2 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_105)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_121) (fg_km1_d2 hn hn1_9 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_121) (fg_km2_d2 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_122) (fg_km2_d2 hn hn1_2 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_100)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km3 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_102) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_108) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_102) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_102)) (forall_mem_cons (forall_bool2 (fg_km2_d1 hn hr0_6 rfl (le_of_ble rfl) s_COVER_W5_118) (fg_km3 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_102) (fg_km2_d2 hn hn1_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_118) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_102)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_124) (fg_km2_d2 hn hn0_3 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_105) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_102) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_102)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_122) (fg_km2_d2 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_100) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_102) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_102)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_118) (fg_km4 hn hn0_5 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_118) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_118) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_108)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_124) (fg_km2_d2 hn hn0_5 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_105) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_124) (fg_km2_d2 hn hn1_5 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_105)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_122) (fg_km2_d2 hn hn0_5 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_100) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_122) (fg_km2_d2 hn hn1_5 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_100)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_118) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_118) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_124) (fg_km2_d2 hn hn1_6 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_105)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_118) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_118) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_122) (fg_km2_d2 hn hn1_6 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_100)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_122) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_100) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_122) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_100)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_W5_127 : FcLB (evalCNF [[5], [8, 9], [0, 1, 9], [0, 2, 8], [1, 2, 3]]) 9 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_58

theorem s_COVER_W5_128 : FcLB (evalCNF [[1, 3], [1, 9], [3, 5], [5, 6]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_129 : FcLB (evalCNF [[1, 9], [5, 6], [6, 8], [8, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_130 : FcLB (evalCNF [[1, 3], [1, 9], [6, 8], [8, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_131 : FcLB (evalCNF [[1, 3], [3, 5], [5, 6], [6, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_132 : FcLB (evalCNF [[1, 9], [8, 9]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_W5_133 : FcLB (evalCNF [[3], [1, 9], [8, 9]]) 3 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_132

theorem s_COVER_W5_134 : FcLB (evalCNF [[3], [6], [1, 9], [8, 9]]) 4 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_133

theorem s_COVER_W5_135 : FcLB (evalCNF [[1, 3], [3, 5]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_W5_136 : FcLB (evalCNF [[9], [1, 3], [3, 5]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_135

theorem s_COVER_W5_137 : FcLB (evalCNF [[6], [9], [1, 3], [3, 5]]) 4 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_136

theorem s_COVER_W5_138 : FcLB (evalCNF [[6, 8], [8, 9]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_W5_139 : FcLB (evalCNF [[5], [6, 8], [8, 9]]) 3 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_138

theorem s_COVER_W5_140 : FcLB (evalCNF [[1], [5], [6, 8], [8, 9]]) 4 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_139

theorem s_COVER_W5_141 : FcLB (evalCNF [[3, 5], [5, 6]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_W5_142 : FcLB (evalCNF [[8], [3, 5], [5, 6]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_141

theorem s_COVER_W5_143 : FcLB (evalCNF [[1], [8], [3, 5], [5, 6]]) 4 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_142

theorem s_COVER_W5_144 : FcLB (evalCNF [[1, 3], [1, 9], [3, 5], [5, 6], [6, 8], [8, 9]]) 8 :=
  have hn : isNormCNF [[1, 3], [1, 9], [3, 5], [5, 6], [6, 8], [8, 9]] = true := rfl
  have hr0_1 : restrictCNF [[1, 3], [1, 9], [3, 5], [5, 6], [6, 8], [8, 9]] 1 false = [[3], [9], [5, 6], [6, 8]] := rfl
  have hn0_1 : isNormCNF [[3], [9], [5, 6], [6, 8]] = true := rfl
  have hr1_1 : restrictCNF [[1, 3], [1, 9], [3, 5], [5, 6], [6, 8], [8, 9]] 1 true = [[3, 5], [5, 6], [6, 8], [8, 9]] := rfl
  have hn1_1 : isNormCNF [[3, 5], [5, 6], [6, 8], [8, 9]] = true := rfl
  have hr0_3 : restrictCNF [[1, 3], [1, 9], [3, 5], [5, 6], [6, 8], [8, 9]] 3 false = [[1], [5], [6, 8], [8, 9]] := rfl
  have hn0_3 : isNormCNF [[1], [5], [6, 8], [8, 9]] = true := rfl
  have hr1_3 : restrictCNF [[1, 3], [1, 9], [3, 5], [5, 6], [6, 8], [8, 9]] 3 true = [[1, 9], [5, 6], [6, 8], [8, 9]] := rfl
  have hn1_3 : isNormCNF [[1, 9], [5, 6], [6, 8], [8, 9]] = true := rfl
  have hr0_5 : restrictCNF [[1, 3], [1, 9], [3, 5], [5, 6], [6, 8], [8, 9]] 5 false = [[3], [6], [1, 9], [8, 9]] := rfl
  have hn0_5 : isNormCNF [[3], [6], [1, 9], [8, 9]] = true := rfl
  have hr1_5 : restrictCNF [[1, 3], [1, 9], [3, 5], [5, 6], [6, 8], [8, 9]] 5 true = [[1, 3], [1, 9], [6, 8], [8, 9]] := rfl
  have hn1_5 : isNormCNF [[1, 3], [1, 9], [6, 8], [8, 9]] = true := rfl
  have hr0_6 : restrictCNF [[1, 3], [1, 9], [3, 5], [5, 6], [6, 8], [8, 9]] 6 false = [[5], [8], [1, 3], [1, 9]] := rfl
  have hn0_6 : isNormCNF [[5], [8], [1, 3], [1, 9]] = true := rfl
  have hr1_6 : restrictCNF [[1, 3], [1, 9], [3, 5], [5, 6], [6, 8], [8, 9]] 6 true = [[1, 3], [1, 9], [3, 5], [8, 9]] := rfl
  have hn1_6 : isNormCNF [[1, 3], [1, 9], [3, 5], [8, 9]] = true := rfl
  have hr0_8 : restrictCNF [[1, 3], [1, 9], [3, 5], [5, 6], [6, 8], [8, 9]] 8 false = [[6], [9], [1, 3], [3, 5]] := rfl
  have hn0_8 : isNormCNF [[6], [9], [1, 3], [3, 5]] = true := rfl
  have hr1_8 : restrictCNF [[1, 3], [1, 9], [3, 5], [5, 6], [6, 8], [8, 9]] 8 true = [[1, 3], [1, 9], [3, 5], [5, 6]] := rfl
  have hr0_9 : restrictCNF [[1, 3], [1, 9], [3, 5], [5, 6], [6, 8], [8, 9]] 9 false = [[1], [8], [3, 5], [5, 6]] := rfl
  have hn0_9 : isNormCNF [[1], [8], [3, 5], [5, 6]] = true := rfl
  have hr1_9 : restrictCNF [[1, 3], [1, 9], [3, 5], [5, 6], [6, 8], [8, 9]] 9 true = [[1, 3], [3, 5], [5, 6], [6, 8]] := rfl
  have hn1_9 : isNormCNF [[1, 3], [3, 5], [5, 6], [6, 8]] = true := rfl
  cnf_first_gate (vs := [1, 3, 5, 6, 8, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_3 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_140 rfl (le_of_ble rfl) s_COVER_W5_129) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_129) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_65) (fg_km2_d2 hn hn1_1 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_129)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_134 rfl (le_of_ble rfl) s_COVER_W5_130) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_130) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_65) (fg_km2_d2 hn hn1_1 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_130)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_76 rfl (le_of_ble rfl) s_COVER_W5_65) (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_66) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_65) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_65)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_137 rfl (le_of_ble rfl) s_COVER_W5_128) (fg_km2_d2 hn hn0_1 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_128) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_65) (fg_km2_d2 hn hn1_1 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_128)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_76 rfl (le_of_ble rfl) s_COVER_W5_65) (fg_km2_d2 hn hn0_1 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_131) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_65) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_65)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_140 rfl (le_of_ble rfl) s_COVER_W5_129) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_130) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_129) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_129)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_140 rfl (le_of_ble rfl) s_COVER_W5_129) (fg_km2_d2 hn hn0_3 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_66) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_129) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_129)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_137 rfl (le_of_ble rfl) s_COVER_W5_128) (fg_km2_d2 hn hn0_3 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_128) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_129) (fg_km2_d2 hn hn1_3 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_128)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_140 rfl (le_of_ble rfl) s_COVER_W5_129) (fg_km2_d2 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_131) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_129) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_129)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_134 rfl (le_of_ble rfl) s_COVER_W5_130) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_66) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_130) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_130)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_137 rfl (le_of_ble rfl) s_COVER_W5_128) (fg_km2_d2 hn hn0_5 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_128) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_130) (fg_km2_d2 hn hn1_5 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_128)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_134 rfl (le_of_ble rfl) s_COVER_W5_130) (fg_km2_d2 hn hn0_5 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_131) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_130) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_130)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_137 rfl (le_of_ble rfl) s_COVER_W5_128) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_128) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_66) (fg_km2_d2 hn hn1_6 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_128)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_143 rfl (le_of_ble rfl) s_COVER_W5_131) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_131) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_66) (fg_km2_d2 hn hn1_6 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_131)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_137 rfl (le_of_ble rfl) s_COVER_W5_128) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_131) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_128) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_128)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_COVER_W5_145 : FcLB (evalCNF [[1, 9], [3, 5], [5, 6], [8, 9], [1, 2, 3], [2, 6, 8]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_144

theorem s_COVER_W5_146 : FcLB (evalCNF [[1, 2]]) 1 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_19

theorem s_COVER_W5_147 : FcLB (evalCNF [[9], [1, 2]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_146

theorem s_COVER_W5_148 : FcLB (evalCNF [[1, 2], [8, 9]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_147

theorem s_COVER_W5_149 : FcLB (evalCNF [[8, 9], [0, 1, 9]]) 3 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_132

theorem s_COVER_W5_150 : FcLB (evalCNF [[0, 1], [1, 2]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_W5_151 : FcLB (evalCNF [[8], [0, 1], [1, 2]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_150

theorem s_COVER_W5_152 : FcLB (evalCNF [[9], [0, 2], [1, 2]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_35

theorem s_COVER_W5_153 : FcLB (evalCNF [[0, 8], [8, 9]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_W5_154 : FcLB (evalCNF [[1], [0, 8], [8, 9]]) 3 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_153

theorem s_COVER_W5_155 : FcLB (evalCNF [[1, 2], [1, 9], [2, 8], [8, 9]]) 3 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_W5_156 : FcLB (evalCNF [[1, 2], [8, 9], [0, 1, 9], [0, 2, 8]]) 6 :=
  have hn : isNormCNF [[1, 2], [8, 9], [0, 1, 9], [0, 2, 8]] = true := rfl
  have hr0_0 : restrictCNF [[1, 2], [8, 9], [0, 1, 9], [0, 2, 8]] 0 false = [[1, 2], [1, 9], [2, 8], [8, 9]] := rfl
  have hn0_0 : isNormCNF [[1, 2], [1, 9], [2, 8], [8, 9]] = true := rfl
  have hr1_0 : restrictCNF [[1, 2], [8, 9], [0, 1, 9], [0, 2, 8]] 0 true = [[1, 2], [8, 9]] := rfl
  have hn1_0 : isNormCNF [[1, 2], [8, 9]] = true := rfl
  have hr0_1 : restrictCNF [[1, 2], [8, 9], [0, 1, 9], [0, 2, 8]] 1 false = [[2], [0, 9], [8, 9]] := rfl
  have hn0_1 : isNormCNF [[2], [0, 9], [8, 9]] = true := rfl
  have hr1_1 : restrictCNF [[1, 2], [8, 9], [0, 1, 9], [0, 2, 8]] 1 true = [[8, 9], [0, 2, 8]] := rfl
  have hn1_1 : isNormCNF [[8, 9], [0, 2, 8]] = true := rfl
  have hr0_2 : restrictCNF [[1, 2], [8, 9], [0, 1, 9], [0, 2, 8]] 2 false = [[1], [0, 8], [8, 9]] := rfl
  have hn0_2 : isNormCNF [[1], [0, 8], [8, 9]] = true := rfl
  have hr1_2 : restrictCNF [[1, 2], [8, 9], [0, 1, 9], [0, 2, 8]] 2 true = [[8, 9], [0, 1, 9]] := rfl
  have hn1_2 : isNormCNF [[8, 9], [0, 1, 9]] = true := rfl
  have hr0_8 : restrictCNF [[1, 2], [8, 9], [0, 1, 9], [0, 2, 8]] 8 false = [[9], [0, 2], [1, 2]] := rfl
  have hr1_8 : restrictCNF [[1, 2], [8, 9], [0, 1, 9], [0, 2, 8]] 8 true = [[1, 2], [0, 1, 9]] := rfl
  have hr0_9 : restrictCNF [[1, 2], [8, 9], [0, 1, 9], [0, 2, 8]] 9 false = [[8], [0, 1], [1, 2]] := rfl
  have hn0_9 : isNormCNF [[8], [0, 1], [1, 2]] = true := rfl
  have hr1_9 : restrictCNF [[1, 2], [8, 9], [0, 1, 9], [0, 2, 8]] 9 true = [[1, 2], [0, 2, 8]] := rfl
  have hn1_9 : isNormCNF [[1, 2], [0, 2, 8]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 8, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W5_155) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W5_155) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W5_148) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W5_148)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_154) (fg_km2_d2 hn hn0_0 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_149) (fg_km2_d2 hn hn1_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_154) (fg_km2_d2 hn hn1_0 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_149)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_152) (fg_km2_d2 hn hn0_0 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_37) (fg_km2_d2 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_152) (fg_km2_d2 hn hn1_0 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_37)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_151) (fg_km2_d2 hn hn0_0 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_36) (fg_km2_d2 hn hn1_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_151) (fg_km2_d2 hn hn1_0 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_36)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_154) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_149) (fg_km2_d2 hn hn1_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_154) (fg_km2_d2 hn hn1_1 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_149)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_152) (fg_km2_d2 hn hn0_1 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_37) (fg_km2_d2 hn hn1_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_152) (fg_km2_d2 hn hn1_1 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_37)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_151) (fg_km2_d2 hn hn0_1 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_36) (fg_km2_d2 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_151) (fg_km2_d2 hn hn1_1 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_36)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_152) (fg_km2_d2 hn hn0_2 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_37) (fg_km2_d2 hn hn1_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_152) (fg_km2_d2 hn hn1_2 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_37)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_151) (fg_km2_d2 hn hn0_2 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_36) (fg_km2_d2 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_151) (fg_km2_d2 hn hn1_2 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_36)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_152) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_152) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_37) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_37)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_COVER_W5_157 : FcLB (evalCNF [[1, 2], [8, 9], [0, 1, 9], [0, 2, 6, 8]]) 7 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_156

theorem s_COVER_W5_158 : FcLB (evalCNF [[5], [1, 2], [8, 9], [0, 1, 9], [0, 2, 6, 8]]) 8 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_157

theorem s_COVER_W5_159 : FcLB (evalCNF [[3, 5], [5, 6], [0, 2, 6]]) 5 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_61

theorem s_COVER_W5_160 : FcLB (evalCNF [[3, 5], [5, 6], [0, 2, 6], [1, 2, 3]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_W5_123 s_COVER_W5_159

theorem s_COVER_W5_161 : FcLB (evalCNF [[9], [3, 5], [5, 6], [0, 2, 6], [1, 2, 3]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_160

theorem s_COVER_W5_162 : FcLB (evalCNF [[0, 1], [3, 5], [5, 6], [1, 2, 3]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_163 : FcLB (evalCNF [[8], [0, 1], [3, 5], [5, 6], [1, 2, 3]]) 7 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_162

theorem s_COVER_W5_164 : FcLB (evalCNF [[3, 5], [5, 6], [8, 9], [0, 1, 9], [1, 2, 3], [0, 2, 6, 8]]) 11 :=
  have hn : isNormCNF [[3, 5], [5, 6], [8, 9], [0, 1, 9], [1, 2, 3], [0, 2, 6, 8]] = true := rfl
  have hr0_0 : restrictCNF [[3, 5], [5, 6], [8, 9], [0, 1, 9], [1, 2, 3], [0, 2, 6, 8]] 0 false = [[1, 9], [3, 5], [5, 6], [8, 9], [1, 2, 3], [2, 6, 8]] := rfl
  have hn0_0 : isNormCNF [[1, 9], [3, 5], [5, 6], [8, 9], [1, 2, 3], [2, 6, 8]] = true := rfl
  have hr1_0 : restrictCNF [[3, 5], [5, 6], [8, 9], [0, 1, 9], [1, 2, 3], [0, 2, 6, 8]] 0 true = [[3, 5], [5, 6], [8, 9], [1, 2, 3]] := rfl
  have hn1_0 : isNormCNF [[3, 5], [5, 6], [8, 9], [1, 2, 3]] = true := rfl
  have hr0_1 : restrictCNF [[3, 5], [5, 6], [8, 9], [0, 1, 9], [1, 2, 3], [0, 2, 6, 8]] 1 false = [[0, 9], [2, 3], [3, 5], [5, 6], [8, 9], [0, 2, 6, 8]] := rfl
  have hr1_1 : restrictCNF [[3, 5], [5, 6], [8, 9], [0, 1, 9], [1, 2, 3], [0, 2, 6, 8]] 1 true = [[3, 5], [5, 6], [8, 9], [0, 2, 6, 8]] := rfl
  have hn1_1 : isNormCNF [[3, 5], [5, 6], [8, 9], [0, 2, 6, 8]] = true := rfl
  have hr0_2 : restrictCNF [[3, 5], [5, 6], [8, 9], [0, 1, 9], [1, 2, 3], [0, 2, 6, 8]] 2 false = [[1, 3], [3, 5], [5, 6], [8, 9], [0, 1, 9], [0, 6, 8]] := rfl
  have hn0_2 : isNormCNF [[1, 3], [3, 5], [5, 6], [8, 9], [0, 1, 9], [0, 6, 8]] = true := rfl
  have hr1_2 : restrictCNF [[3, 5], [5, 6], [8, 9], [0, 1, 9], [1, 2, 3], [0, 2, 6, 8]] 2 true = [[3, 5], [5, 6], [8, 9], [0, 1, 9]] := rfl
  have hn1_2 : isNormCNF [[3, 5], [5, 6], [8, 9], [0, 1, 9]] = true := rfl
  have hr0_3 : restrictCNF [[3, 5], [5, 6], [8, 9], [0, 1, 9], [1, 2, 3], [0, 2, 6, 8]] 3 false = [[5], [1, 2], [8, 9], [0, 1, 9], [0, 2, 6, 8]] := rfl
  have hn0_3 : isNormCNF [[5], [1, 2], [8, 9], [0, 1, 9], [0, 2, 6, 8]] = true := rfl
  have hr1_3 : restrictCNF [[3, 5], [5, 6], [8, 9], [0, 1, 9], [1, 2, 3], [0, 2, 6, 8]] 3 true = [[5, 6], [8, 9], [0, 1, 9], [0, 2, 6, 8]] := rfl
  have hn1_3 : isNormCNF [[5, 6], [8, 9], [0, 1, 9], [0, 2, 6, 8]] = true := rfl
  have hr0_5 : restrictCNF [[3, 5], [5, 6], [8, 9], [0, 1, 9], [1, 2, 3], [0, 2, 6, 8]] 5 false = [[3], [6], [8, 9], [0, 1, 9]] := rfl
  have hn0_5 : isNormCNF [[3], [6], [8, 9], [0, 1, 9]] = true := rfl
  have hr1_5 : restrictCNF [[3, 5], [5, 6], [8, 9], [0, 1, 9], [1, 2, 3], [0, 2, 6, 8]] 5 true = [[8, 9], [0, 1, 9], [1, 2, 3], [0, 2, 6, 8]] := rfl
  have hn1_5 : isNormCNF [[8, 9], [0, 1, 9], [1, 2, 3], [0, 2, 6, 8]] = true := rfl
  have hr0_6 : restrictCNF [[3, 5], [5, 6], [8, 9], [0, 1, 9], [1, 2, 3], [0, 2, 6, 8]] 6 false = [[5], [8, 9], [0, 1, 9], [0, 2, 8], [1, 2, 3]] := rfl
  have hn0_6 : isNormCNF [[5], [8, 9], [0, 1, 9], [0, 2, 8], [1, 2, 3]] = true := rfl
  have hr1_6 : restrictCNF [[3, 5], [5, 6], [8, 9], [0, 1, 9], [1, 2, 3], [0, 2, 6, 8]] 6 true = [[3, 5], [8, 9], [0, 1, 9], [1, 2, 3]] := rfl
  have hn1_6 : isNormCNF [[3, 5], [8, 9], [0, 1, 9], [1, 2, 3]] = true := rfl
  have hr0_8 : restrictCNF [[3, 5], [5, 6], [8, 9], [0, 1, 9], [1, 2, 3], [0, 2, 6, 8]] 8 false = [[9], [3, 5], [5, 6], [0, 2, 6], [1, 2, 3]] := rfl
  have hn0_8 : isNormCNF [[9], [3, 5], [5, 6], [0, 2, 6], [1, 2, 3]] = true := rfl
  have hr1_8 : restrictCNF [[3, 5], [5, 6], [8, 9], [0, 1, 9], [1, 2, 3], [0, 2, 6, 8]] 8 true = [[3, 5], [5, 6], [0, 1, 9], [1, 2, 3]] := rfl
  have hn1_8 : isNormCNF [[3, 5], [5, 6], [0, 1, 9], [1, 2, 3]] = true := rfl
  have hr0_9 : restrictCNF [[3, 5], [5, 6], [8, 9], [0, 1, 9], [1, 2, 3], [0, 2, 6, 8]] 9 false = [[8], [0, 1], [3, 5], [5, 6], [1, 2, 3]] := rfl
  have hn0_9 : isNormCNF [[8], [0, 1], [3, 5], [5, 6], [1, 2, 3]] = true := rfl
  have hr1_9 : restrictCNF [[3, 5], [5, 6], [8, 9], [0, 1, 9], [1, 2, 3], [0, 2, 6, 8]] 9 true = [[3, 5], [5, 6], [1, 2, 3], [0, 2, 6, 8]] := rfl
  have hn1_9 : isNormCNF [[3, 5], [5, 6], [1, 2, 3], [0, 2, 6, 8]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 5, 6, 8, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W5_126) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W5_145) (fg_km2_d2 hn hn1_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W5_126) (fg_km4 hn hn1_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W5_126)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_87) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_145) (fg_km2_d2 hn hn1_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_87) (fg_km4 hn hn1_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_87)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_158) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_98) (fg_km2_d2 hn hn1_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_158) (fg_km2_d2 hn hn1_0 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_98)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_145) (fg_km2_d2 hn hn0_0 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_59) (fg_km4 hn hn1_0 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_59) (fg_km2_d2 hn hn1_0 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_59)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_127) (fg_km1_d2 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_145) (fg_km2_d2 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_127) (fg_km4 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_127)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_161) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_145) (fg_km2_d2 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_161) (fg_km3 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_145)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_145) (fg_km2_d2 hn hn0_0 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_64) (fg_km3 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_145) (fg_km2_d2 hn hn1_0 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_64)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_126) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_126) (fg_km2_d2 hn hn1_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_87) (fg_km3 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_126)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_126) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_126) (fg_km2_d2 hn hn1_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_158) (fg_km2_d2 hn hn1_1 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_98)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_126) (fg_km1_d2 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_126) (fg_km3 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_126) (fg_km2_d2 hn hn1_1 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_59)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_126) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_126) (fg_km2_d2 hn hn1_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_127) (fg_km3 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_126)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_126) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_126) (fg_km2_d2 hn hn1_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_161) (fg_km3 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_126)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_126) (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_126) (fg_km3 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_126) (fg_km2_d2 hn hn1_1 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_64)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_87) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_87) (fg_km2_d2 hn hn1_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_158) (fg_km2_d2 hn hn1_2 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_98)) (forall_mem_cons (forall_bool2 (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_COVER_W5_87) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_87) (fg_km4 hn hn1_2 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_59) (fg_km2_d2 hn hn1_2 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_59)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_87) (fg_km1_d2 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_87) (fg_km2_d2 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_127) (fg_km3 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_87)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_87) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_87) (fg_km2_d2 hn hn1_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_161) (fg_km3 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_87)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_87) (fg_km1_d2 hn hn1_9 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_87) (fg_km3 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_87) (fg_km2_d2 hn hn1_2 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_64)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_158) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_158) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_98) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_98)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_158) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_158) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_98) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_98)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_158) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_158) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_98) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_98)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_158) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_158) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_98) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_98)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_127) (fg_km4 hn hn0_5 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_127) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_127) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_59)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_161) (fg_km3 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_59) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_59) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_59)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_59) (fg_km2_d2 hn hn0_5 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_64) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_59) (fg_km2_d2 hn hn1_5 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_64)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_127) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_127) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_161) (fg_km3 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_127)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_127) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_64) (fg_km3 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_127) (fg_km2_d2 hn hn1_6 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_64)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_161) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_64) (fg_km6 hn hn1_8 hr1_8 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_163 rfl (le_of_ble rfl) s_COVER_W5_64) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_64)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_W5_165 : FcLB (evalCNF [[5, 6], [8, 9], [0, 1, 9], [1, 2, 3], [3, 4, 5], [0, 2, 4, 6, 8]]) 12 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_164

theorem s_COVER_W5_166 : FcLB (evalCNF [[6]]) 0 :=
  cnf_triv [[6]]

theorem s_COVER_W5_167 : FcLB (evalCNF [[5, 6]]) 1 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_166

theorem s_COVER_W5_168 : FcLB (evalCNF [[2], [5, 6]]) 2 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_167

theorem s_COVER_W5_169 : FcLB (evalCNF [[2, 3], [5, 6]]) 3 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_168

theorem s_COVER_W5_170 : FcLB (evalCNF [[4, 6], [5, 6]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_W5_171 : FcLB (evalCNF [[5, 6], [2, 4, 6]]) 3 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_170

theorem s_COVER_W5_172 : FcLB (evalCNF [[4, 5], [5, 6]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_W5_173 : FcLB (evalCNF [[5, 6], [3, 4, 5]]) 3 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_172

theorem s_COVER_W5_174 : FcLB (evalCNF [[2, 3], [2, 6]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_W5_175 : FcLB (evalCNF [[2, 3], [2, 4, 6]]) 3 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_174

theorem s_COVER_W5_176 : FcLB (evalCNF [[4, 6], [5, 6]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_W5_177 : FcLB (evalCNF [[3], [4, 6], [5, 6]]) 3 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_176

theorem s_COVER_W5_178 : FcLB (evalCNF [[2], [4, 5], [5, 6]]) 3 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_172

theorem s_COVER_W5_179 : FcLB (evalCNF [[6], [2, 3], [3, 4]]) 3 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_6

theorem s_COVER_W5_180 : FcLB (evalCNF [[2, 3], [2, 6], [3, 5], [5, 6]]) 3 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_W5_181 : FcLB (evalCNF [[2, 3], [5, 6], [2, 4, 6], [3, 4, 5]]) 6 :=
  have hn : isNormCNF [[2, 3], [5, 6], [2, 4, 6], [3, 4, 5]] = true := rfl
  have hr0_2 : restrictCNF [[2, 3], [5, 6], [2, 4, 6], [3, 4, 5]] 2 false = [[3], [4, 6], [5, 6]] := rfl
  have hn0_2 : isNormCNF [[3], [4, 6], [5, 6]] = true := rfl
  have hr1_2 : restrictCNF [[2, 3], [5, 6], [2, 4, 6], [3, 4, 5]] 2 true = [[5, 6], [3, 4, 5]] := rfl
  have hn1_2 : isNormCNF [[5, 6], [3, 4, 5]] = true := rfl
  have hr0_3 : restrictCNF [[2, 3], [5, 6], [2, 4, 6], [3, 4, 5]] 3 false = [[2], [4, 5], [5, 6]] := rfl
  have hr1_3 : restrictCNF [[2, 3], [5, 6], [2, 4, 6], [3, 4, 5]] 3 true = [[5, 6], [2, 4, 6]] := rfl
  have hr0_4 : restrictCNF [[2, 3], [5, 6], [2, 4, 6], [3, 4, 5]] 4 false = [[2, 3], [2, 6], [3, 5], [5, 6]] := rfl
  have hn0_4 : isNormCNF [[2, 3], [2, 6], [3, 5], [5, 6]] = true := rfl
  have hr1_4 : restrictCNF [[2, 3], [5, 6], [2, 4, 6], [3, 4, 5]] 4 true = [[2, 3], [5, 6]] := rfl
  have hn1_4 : isNormCNF [[2, 3], [5, 6]] = true := rfl
  have hr0_5 : restrictCNF [[2, 3], [5, 6], [2, 4, 6], [3, 4, 5]] 5 false = [[6], [2, 3], [3, 4]] := rfl
  have hn0_5 : isNormCNF [[6], [2, 3], [3, 4]] = true := rfl
  have hr1_5 : restrictCNF [[2, 3], [5, 6], [2, 4, 6], [3, 4, 5]] 5 true = [[2, 3], [2, 4, 6]] := rfl
  have hn1_5 : isNormCNF [[2, 3], [2, 4, 6]] = true := rfl
  have hr0_6 : restrictCNF [[2, 3], [5, 6], [2, 4, 6], [3, 4, 5]] 6 false = [[5], [2, 3], [2, 4]] := rfl
  have hn0_6 : isNormCNF [[5], [2, 3], [2, 4]] = true := rfl
  have hr1_6 : restrictCNF [[2, 3], [5, 6], [2, 4, 6], [3, 4, 5]] 6 true = [[2, 3], [3, 4, 5]] := rfl
  have hn1_6 : isNormCNF [[2, 3], [3, 4, 5]] = true := rfl
  cnf_first_gate (vs := [2, 3, 4, 5, 6]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_178) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_171) (fg_km2_d2 hn hn1_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_178) (fg_km2_d2 hn hn1_2 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_171)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_177) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_177) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_173) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_173)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_177) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_177) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_173) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_173)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_177) (fg_km1_d2 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_177) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_173) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_173)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_178) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_178) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_171) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_171)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_178) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_178) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_171) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_171)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_178) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_178) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_171) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_171)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_179) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_175) (fg_km2_d2 hn hn1_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_179) (fg_km2_d2 hn hn1_4 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_175)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_180) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_180) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_169) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_169)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_179) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_179) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_175) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_175)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_COVER_W5_182 : FcLB (evalCNF [[2, 4]]) 1 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_0

theorem s_COVER_W5_183 : FcLB (evalCNF [[3]]) 0 :=
  cnf_triv [[3]]

theorem s_COVER_W5_184 : FcLB (evalCNF [[2, 3]]) 1 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_183

theorem s_COVER_W5_185 : FcLB (evalCNF [[4]]) 0 :=
  cnf_triv [[4]]

theorem s_COVER_W5_186 : FcLB (evalCNF [[2], [4]]) 1 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_185

theorem s_COVER_W5_187 : FcLB (evalCNF [[3]]) 0 :=
  cnf_triv [[3]]

theorem s_COVER_W5_188 : FcLB (evalCNF [[2], [3]]) 1 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_187

theorem s_COVER_W5_189 : FcLB (evalCNF [[2, 3], [2, 4], [3, 4]]) 4 :=
  have hn : isNormCNF [[2, 3], [2, 4], [3, 4]] = true := rfl
  have hr0_2 : restrictCNF [[2, 3], [2, 4], [3, 4]] 2 false = [[3], [4]] := rfl
  have hn0_2 : isNormCNF [[3], [4]] = true := rfl
  have hr1_2 : restrictCNF [[2, 3], [2, 4], [3, 4]] 2 true = [[3, 4]] := rfl
  have hn1_2 : isNormCNF [[3, 4]] = true := rfl
  have hr0_3 : restrictCNF [[2, 3], [2, 4], [3, 4]] 3 false = [[2], [4]] := rfl
  have hr1_3 : restrictCNF [[2, 3], [2, 4], [3, 4]] 3 true = [[2, 4]] := rfl
  have hr0_4 : restrictCNF [[2, 3], [2, 4], [3, 4]] 4 false = [[2], [3]] := rfl
  have hn0_4 : isNormCNF [[2], [3]] = true := rfl
  have hr1_4 : restrictCNF [[2, 3], [2, 4], [3, 4]] 4 true = [[2, 3]] := rfl
  have hn1_4 : isNormCNF [[2, 3]] = true := rfl
  cnf_first_gate (vs := [2, 3, 4]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_186) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_182) (fg_km2_d2 hn hn1_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_186) (fg_km2_d2 hn hn1_2 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_182)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_188) (fg_km2_d2 hn hn0_2 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_184) (fg_km2_d2 hn hn1_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_188) (fg_km2_d2 hn hn1_2 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_184)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_186) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_186) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_182) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_182)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩

theorem s_COVER_W5_190 : FcLB (evalCNF [[2, 3], [3, 4], [2, 4, 6]]) 5 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_189

theorem s_COVER_W5_191 : FcLB (evalCNF [[2, 3], [2, 4, 6], [3, 4, 5]]) 6 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_190

theorem s_COVER_W5_192 : FcLB (evalCNF [[2, 3], [2, 4, 6], [3, 4, 5], [5, 6, 7]]) 8 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_W5_181 s_COVER_W5_191

theorem s_COVER_W5_193 : FcLB (evalCNF [[2, 3], [3, 4, 5], [5, 6, 7], [0, 2, 4, 6]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_192

theorem s_COVER_W5_194 : FcLB (evalCNF [[1, 2, 3], [3, 4, 5], [5, 6, 7], [0, 2, 4, 6]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_193

theorem s_COVER_W5_195 : FcLB (evalCNF [[0, 9], [6, 7], [7, 9], [0, 2, 6]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_196 : FcLB (evalCNF [[0, 6], [0, 9], [7, 9]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_197 : FcLB (evalCNF [[0, 9], [7, 9], [0, 2, 6]]) 5 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_196

theorem s_COVER_W5_198 : FcLB (evalCNF [[0, 9], [7, 9], [0, 2, 6], [5, 6, 7]]) 7 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_W5_195 s_COVER_W5_197

theorem s_COVER_W5_199 : FcLB (evalCNF [[0, 9], [7, 9], [5, 6, 7], [0, 2, 4, 6]]) 8 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_198

theorem s_COVER_W5_200 : FcLB (evalCNF [[0, 2], [0, 9], [2, 3], [7, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_201 : FcLB (evalCNF [[2, 3], [3, 5], [5, 7], [7, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_202 : FcLB (evalCNF [[0, 9], [3, 5], [5, 7], [7, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_203 : FcLB (evalCNF [[0, 2], [2, 3], [3, 5], [5, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_204 : FcLB (evalCNF [[0, 2], [0, 9], [2, 3], [3, 5]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_205 : FcLB (evalCNF [[0, 2], [0, 9], [5, 7], [7, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_206 : FcLB (evalCNF [[5, 7], [7, 9]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_W5_207 : FcLB (evalCNF [[0], [5, 7], [7, 9]]) 3 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_206

theorem s_COVER_W5_208 : FcLB (evalCNF [[0], [3], [5, 7], [7, 9]]) 4 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_207

theorem s_COVER_W5_209 : FcLB (evalCNF [[0, 2], [0, 9]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_W5_210 : FcLB (evalCNF [[7], [0, 2], [0, 9]]) 3 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_209

theorem s_COVER_W5_211 : FcLB (evalCNF [[3], [7], [0, 2], [0, 9]]) 4 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_210

theorem s_COVER_W5_212 : FcLB (evalCNF [[3, 5], [5, 7]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_W5_213 : FcLB (evalCNF [[2], [3, 5], [5, 7]]) 3 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_212

theorem s_COVER_W5_214 : FcLB (evalCNF [[2], [9], [3, 5], [5, 7]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_213

theorem s_COVER_W5_215 : FcLB (evalCNF [[0, 2], [2, 3]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_W5_216 : FcLB (evalCNF [[5], [0, 2], [2, 3]]) 3 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_215

theorem s_COVER_W5_217 : FcLB (evalCNF [[5], [9], [0, 2], [2, 3]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_216

theorem s_COVER_W5_218 : FcLB (evalCNF [[2, 3], [3, 5]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_W5_219 : FcLB (evalCNF [[0], [2, 3], [3, 5]]) 3 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_218

theorem s_COVER_W5_220 : FcLB (evalCNF [[0], [7], [2, 3], [3, 5]]) 4 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_219

theorem s_COVER_W5_221 : FcLB (evalCNF [[0, 2], [0, 9], [2, 3], [3, 5], [5, 7], [7, 9]]) 8 :=
  have hn : isNormCNF [[0, 2], [0, 9], [2, 3], [3, 5], [5, 7], [7, 9]] = true := rfl
  have hr0_0 : restrictCNF [[0, 2], [0, 9], [2, 3], [3, 5], [5, 7], [7, 9]] 0 false = [[2], [9], [3, 5], [5, 7]] := rfl
  have hn0_0 : isNormCNF [[2], [9], [3, 5], [5, 7]] = true := rfl
  have hr1_0 : restrictCNF [[0, 2], [0, 9], [2, 3], [3, 5], [5, 7], [7, 9]] 0 true = [[2, 3], [3, 5], [5, 7], [7, 9]] := rfl
  have hn1_0 : isNormCNF [[2, 3], [3, 5], [5, 7], [7, 9]] = true := rfl
  have hr0_2 : restrictCNF [[0, 2], [0, 9], [2, 3], [3, 5], [5, 7], [7, 9]] 2 false = [[0], [3], [5, 7], [7, 9]] := rfl
  have hn0_2 : isNormCNF [[0], [3], [5, 7], [7, 9]] = true := rfl
  have hr1_2 : restrictCNF [[0, 2], [0, 9], [2, 3], [3, 5], [5, 7], [7, 9]] 2 true = [[0, 9], [3, 5], [5, 7], [7, 9]] := rfl
  have hn1_2 : isNormCNF [[0, 9], [3, 5], [5, 7], [7, 9]] = true := rfl
  have hr0_3 : restrictCNF [[0, 2], [0, 9], [2, 3], [3, 5], [5, 7], [7, 9]] 3 false = [[2], [5], [0, 9], [7, 9]] := rfl
  have hn0_3 : isNormCNF [[2], [5], [0, 9], [7, 9]] = true := rfl
  have hr1_3 : restrictCNF [[0, 2], [0, 9], [2, 3], [3, 5], [5, 7], [7, 9]] 3 true = [[0, 2], [0, 9], [5, 7], [7, 9]] := rfl
  have hn1_3 : isNormCNF [[0, 2], [0, 9], [5, 7], [7, 9]] = true := rfl
  have hr0_5 : restrictCNF [[0, 2], [0, 9], [2, 3], [3, 5], [5, 7], [7, 9]] 5 false = [[3], [7], [0, 2], [0, 9]] := rfl
  have hn0_5 : isNormCNF [[3], [7], [0, 2], [0, 9]] = true := rfl
  have hr1_5 : restrictCNF [[0, 2], [0, 9], [2, 3], [3, 5], [5, 7], [7, 9]] 5 true = [[0, 2], [0, 9], [2, 3], [7, 9]] := rfl
  have hr0_7 : restrictCNF [[0, 2], [0, 9], [2, 3], [3, 5], [5, 7], [7, 9]] 7 false = [[5], [9], [0, 2], [2, 3]] := rfl
  have hn0_7 : isNormCNF [[5], [9], [0, 2], [2, 3]] = true := rfl
  have hr1_7 : restrictCNF [[0, 2], [0, 9], [2, 3], [3, 5], [5, 7], [7, 9]] 7 true = [[0, 2], [0, 9], [2, 3], [3, 5]] := rfl
  have hn1_7 : isNormCNF [[0, 2], [0, 9], [2, 3], [3, 5]] = true := rfl
  have hr0_9 : restrictCNF [[0, 2], [0, 9], [2, 3], [3, 5], [5, 7], [7, 9]] 9 false = [[0], [7], [2, 3], [3, 5]] := rfl
  have hn0_9 : isNormCNF [[0], [7], [2, 3], [3, 5]] = true := rfl
  have hr1_9 : restrictCNF [[0, 2], [0, 9], [2, 3], [3, 5], [5, 7], [7, 9]] 9 true = [[0, 2], [2, 3], [3, 5], [5, 7]] := rfl
  have hn1_9 : isNormCNF [[0, 2], [2, 3], [3, 5], [5, 7]] = true := rfl
  cnf_first_gate (vs := [0, 2, 3, 5, 7, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_2 hr0_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_214 rfl (le_of_ble rfl) s_COVER_W5_201) (fg_km2_d2 hn hn0_0 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_202) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_201) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_201)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_214 rfl (le_of_ble rfl) s_COVER_W5_201) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_205) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_201) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_201)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_211 rfl (le_of_ble rfl) s_COVER_W5_200) (fg_km2_d2 hn hn0_0 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_200) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_201) (fg_km2_d2 hn hn1_0 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_200)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_214 rfl (le_of_ble rfl) s_COVER_W5_201) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_204) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_201) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_201)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_214 rfl (le_of_ble rfl) s_COVER_W5_201) (fg_km2_d2 hn hn0_0 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_203) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_201) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_201)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_208 rfl (le_of_ble rfl) s_COVER_W5_202) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_205) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_202) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_202)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_211 rfl (le_of_ble rfl) s_COVER_W5_200) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_200) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_202) (fg_km2_d2 hn hn1_2 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_200)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_208 rfl (le_of_ble rfl) s_COVER_W5_202) (fg_km2_d2 hn hn0_2 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_204) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_202) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_202)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_208 rfl (le_of_ble rfl) s_COVER_W5_202) (fg_km2_d2 hn hn0_2 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_203) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_202) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_202)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_211 rfl (le_of_ble rfl) s_COVER_W5_200) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_200) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_205) (fg_km2_d2 hn hn1_3 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_200)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_217 rfl (le_of_ble rfl) s_COVER_W5_204) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_204) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_205) (fg_km2_d2 hn hn1_3 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_204)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_220 rfl (le_of_ble rfl) s_COVER_W5_203) (fg_km2_d2 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_203) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_205) (fg_km2_d2 hn hn1_3 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_203)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_211 rfl (le_of_ble rfl) s_COVER_W5_200) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_204) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_200) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_200)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_211 rfl (le_of_ble rfl) s_COVER_W5_200) (fg_km2_d2 hn hn0_5 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_203) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_200) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_200)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_7 hr0_7 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_220 rfl (le_of_ble rfl) s_COVER_W5_203) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_203) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_204) (fg_km2_d2 hn hn1_7 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_203)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_COVER_W5_222 : FcLB (evalCNF [[0, 9], [2, 3], [5, 7], [7, 9], [0, 2, 4], [3, 4, 5]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_221

theorem s_COVER_W5_223 : FcLB (evalCNF [[2, 3]]) 1 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_17

theorem s_COVER_W5_224 : FcLB (evalCNF [[3], [4]]) 1 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_185

theorem s_COVER_W5_225 : FcLB (evalCNF [[2], [3]]) 1 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_21

theorem s_COVER_W5_226 : FcLB (evalCNF [[2, 3], [2, 4], [3, 4]]) 4 :=
  have hn : isNormCNF [[2, 3], [2, 4], [3, 4]] = true := rfl
  have hr0_2 : restrictCNF [[2, 3], [2, 4], [3, 4]] 2 false = [[3], [4]] := rfl
  have hr1_2 : restrictCNF [[2, 3], [2, 4], [3, 4]] 2 true = [[3, 4]] := rfl
  have hr0_3 : restrictCNF [[2, 3], [2, 4], [3, 4]] 3 false = [[2], [4]] := rfl
  have hn0_3 : isNormCNF [[2], [4]] = true := rfl
  have hr1_3 : restrictCNF [[2, 3], [2, 4], [3, 4]] 3 true = [[2, 4]] := rfl
  have hn1_3 : isNormCNF [[2, 4]] = true := rfl
  have hr0_4 : restrictCNF [[2, 3], [2, 4], [3, 4]] 4 false = [[2], [3]] := rfl
  have hn0_4 : isNormCNF [[2], [3]] = true := rfl
  have hr1_4 : restrictCNF [[2, 3], [2, 4], [3, 4]] 4 true = [[2, 3]] := rfl
  have hn1_4 : isNormCNF [[2, 3]] = true := rfl
  cnf_first_gate (vs := [2, 3, 4]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_224) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_224) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_224) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_224) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_225) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_223) (fg_km2_d2 hn hn1_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_225) (fg_km2_d2 hn hn1_3 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_223)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩

theorem s_COVER_W5_227 : FcLB (evalCNF [[2, 3], [2, 4], [3, 4, 5]]) 5 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_226

theorem s_COVER_W5_228 : FcLB (evalCNF [[2, 3], [2, 4, 6], [3, 4, 5]]) 6 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_227

theorem s_COVER_W5_229 : FcLB (evalCNF [[2, 3], [3, 4, 5], [0, 2, 4, 6]]) 7 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_228

theorem s_COVER_W5_230 : FcLB (evalCNF [[0, 9], [2, 3], [3, 4, 5], [0, 2, 4, 6]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_229

theorem s_COVER_W5_231 : FcLB (evalCNF [[0, 9], [6, 7], [7, 9], [0, 2, 6]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_232 : FcLB (evalCNF [[0, 9], [6, 7], [7, 9], [0, 2, 4, 6]]) 6 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_231

theorem s_COVER_W5_233 : FcLB (evalCNF [[2, 3], [3, 4], [0, 2, 4, 6]]) 6 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_190

theorem s_COVER_W5_234 : FcLB (evalCNF [[0, 9], [2, 3], [3, 4], [0, 2, 4, 6]]) 7 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_233

theorem s_COVER_W5_235 : FcLB (evalCNF [[0, 9], [6, 7], [7, 9]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_236 : FcLB (evalCNF [[4], [0, 9], [6, 7], [7, 9]]) 5 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_235

theorem s_COVER_W5_237 : FcLB (evalCNF [[0, 9], [3, 4], [6, 7], [7, 9]]) 6 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_236

theorem s_COVER_W5_238 : FcLB (evalCNF [[2, 3], [3, 4], [0, 2, 4]]) 5 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_189

theorem s_COVER_W5_239 : FcLB (evalCNF [[2, 3], [3, 4], [0, 2, 4, 6]]) 6 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_238

theorem s_COVER_W5_240 : FcLB (evalCNF [[2, 3], [3, 4], [6, 7], [0, 2, 4, 6]]) 7 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_239

theorem s_COVER_W5_241 : FcLB (evalCNF [[2], [0, 9], [6, 7], [7, 9]]) 5 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_235

theorem s_COVER_W5_242 : FcLB (evalCNF [[0, 9], [2, 3], [6, 7], [7, 9]]) 6 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_241

theorem s_COVER_W5_243 : FcLB (evalCNF [[2, 4]]) 1 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_17

theorem s_COVER_W5_244 : FcLB (evalCNF [[3, 4]]) 1 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_183

theorem s_COVER_W5_245 : FcLB (evalCNF [[2], [4]]) 1 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_21

theorem s_COVER_W5_246 : FcLB (evalCNF [[3], [4]]) 1 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_187

theorem s_COVER_W5_247 : FcLB (evalCNF [[2, 3], [2, 4], [3, 4]]) 4 :=
  have hn : isNormCNF [[2, 3], [2, 4], [3, 4]] = true := rfl
  have hr0_2 : restrictCNF [[2, 3], [2, 4], [3, 4]] 2 false = [[3], [4]] := rfl
  have hn0_2 : isNormCNF [[3], [4]] = true := rfl
  have hr1_2 : restrictCNF [[2, 3], [2, 4], [3, 4]] 2 true = [[3, 4]] := rfl
  have hn1_2 : isNormCNF [[3, 4]] = true := rfl
  have hr0_3 : restrictCNF [[2, 3], [2, 4], [3, 4]] 3 false = [[2], [4]] := rfl
  have hr1_3 : restrictCNF [[2, 3], [2, 4], [3, 4]] 3 true = [[2, 4]] := rfl
  have hr0_4 : restrictCNF [[2, 3], [2, 4], [3, 4]] 4 false = [[2], [3]] := rfl
  have hn0_4 : isNormCNF [[2], [3]] = true := rfl
  have hr1_4 : restrictCNF [[2, 3], [2, 4], [3, 4]] 4 true = [[2, 3]] := rfl
  have hn1_4 : isNormCNF [[2, 3]] = true := rfl
  cnf_first_gate (vs := [2, 3, 4]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_245) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_243) (fg_km2_d2 hn hn1_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_245) (fg_km2_d2 hn hn1_2 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_243)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_246) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_246) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_244) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_244)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_245) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_245) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_243) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_243)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩

theorem s_COVER_W5_248 : FcLB (evalCNF [[2, 3], [3, 4], [2, 4, 6]]) 5 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_247

theorem s_COVER_W5_249 : FcLB (evalCNF [[2, 3], [3, 4], [6, 7], [2, 4, 6]]) 6 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_248

end FcKernel.Certs
