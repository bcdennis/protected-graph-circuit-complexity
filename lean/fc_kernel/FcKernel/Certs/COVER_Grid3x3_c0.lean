import FcKernel.CertHelpers

namespace FcKernel.Certs

theorem s_COVER_Grid3x3_0 : FcLB (evalCNF [[2, 4], [4, 9], [8, 11], [9, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Grid3x3_1 : FcLB (evalCNF [[2, 3], [2, 4], [3, 8], [8, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Grid3x3_2 : FcLB (evalCNF [[2, 3], [2, 4], [3, 8], [4, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Grid3x3_3 : FcLB (evalCNF [[2, 3], [3, 8], [8, 11], [9, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Grid3x3_4 : FcLB (evalCNF [[3, 8], [4, 9], [8, 11], [9, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Grid3x3_5 : FcLB (evalCNF [[2, 3], [2, 4], [4, 9], [9, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Grid3x3_6 : FcLB (evalCNF [[2, 3], [2, 4]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Grid3x3_7 : FcLB (evalCNF [[9], [2, 3], [2, 4]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_6

theorem s_COVER_Grid3x3_8 : FcLB (evalCNF [[8], [9], [2, 3], [2, 4]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_7

theorem s_COVER_Grid3x3_9 : FcLB (evalCNF [[4, 9], [9, 11]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Grid3x3_10 : FcLB (evalCNF [[2], [4, 9], [9, 11]]) 3 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_9

theorem s_COVER_Grid3x3_11 : FcLB (evalCNF [[2], [8], [4, 9], [9, 11]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_10

theorem s_COVER_Grid3x3_12 : FcLB (evalCNF [[2, 3], [3, 8]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Grid3x3_13 : FcLB (evalCNF [[11], [2, 3], [3, 8]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_12

theorem s_COVER_Grid3x3_14 : FcLB (evalCNF [[4], [11], [2, 3], [3, 8]]) 4 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_13

theorem s_COVER_Grid3x3_15 : FcLB (evalCNF [[8, 11], [9, 11]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Grid3x3_16 : FcLB (evalCNF [[3], [8, 11], [9, 11]]) 3 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_15

theorem s_COVER_Grid3x3_17 : FcLB (evalCNF [[3], [4], [8, 11], [9, 11]]) 4 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_16

theorem s_COVER_Grid3x3_18 : FcLB (evalCNF [[3, 8], [8, 11]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Grid3x3_19 : FcLB (evalCNF [[9], [3, 8], [8, 11]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_18

theorem s_COVER_Grid3x3_20 : FcLB (evalCNF [[2], [9], [3, 8], [8, 11]]) 4 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_19

theorem s_COVER_Grid3x3_21 : FcLB (evalCNF [[2, 3], [2, 4], [3, 8], [4, 9], [8, 11], [9, 11]]) 8 :=
  have hn : isNormCNF [[2, 3], [2, 4], [3, 8], [4, 9], [8, 11], [9, 11]] = true := rfl
  have hr0_2 : restrictCNF [[2, 3], [2, 4], [3, 8], [4, 9], [8, 11], [9, 11]] 2 false = [[3], [4], [8, 11], [9, 11]] := rfl
  have hn0_2 : isNormCNF [[3], [4], [8, 11], [9, 11]] = true := rfl
  have hr1_2 : restrictCNF [[2, 3], [2, 4], [3, 8], [4, 9], [8, 11], [9, 11]] 2 true = [[3, 8], [4, 9], [8, 11], [9, 11]] := rfl
  have hn1_2 : isNormCNF [[3, 8], [4, 9], [8, 11], [9, 11]] = true := rfl
  have hr0_3 : restrictCNF [[2, 3], [2, 4], [3, 8], [4, 9], [8, 11], [9, 11]] 3 false = [[2], [8], [4, 9], [9, 11]] := rfl
  have hn0_3 : isNormCNF [[2], [8], [4, 9], [9, 11]] = true := rfl
  have hr1_3 : restrictCNF [[2, 3], [2, 4], [3, 8], [4, 9], [8, 11], [9, 11]] 3 true = [[2, 4], [4, 9], [8, 11], [9, 11]] := rfl
  have hr0_4 : restrictCNF [[2, 3], [2, 4], [3, 8], [4, 9], [8, 11], [9, 11]] 4 false = [[2], [9], [3, 8], [8, 11]] := rfl
  have hn0_4 : isNormCNF [[2], [9], [3, 8], [8, 11]] = true := rfl
  have hr1_4 : restrictCNF [[2, 3], [2, 4], [3, 8], [4, 9], [8, 11], [9, 11]] 4 true = [[2, 3], [3, 8], [8, 11], [9, 11]] := rfl
  have hn1_4 : isNormCNF [[2, 3], [3, 8], [8, 11], [9, 11]] = true := rfl
  have hr0_8 : restrictCNF [[2, 3], [2, 4], [3, 8], [4, 9], [8, 11], [9, 11]] 8 false = [[3], [11], [2, 4], [4, 9]] := rfl
  have hn0_8 : isNormCNF [[3], [11], [2, 4], [4, 9]] = true := rfl
  have hr1_8 : restrictCNF [[2, 3], [2, 4], [3, 8], [4, 9], [8, 11], [9, 11]] 8 true = [[2, 3], [2, 4], [4, 9], [9, 11]] := rfl
  have hn1_8 : isNormCNF [[2, 3], [2, 4], [4, 9], [9, 11]] = true := rfl
  have hr0_9 : restrictCNF [[2, 3], [2, 4], [3, 8], [4, 9], [8, 11], [9, 11]] 9 false = [[4], [11], [2, 3], [3, 8]] := rfl
  have hn0_9 : isNormCNF [[4], [11], [2, 3], [3, 8]] = true := rfl
  have hr1_9 : restrictCNF [[2, 3], [2, 4], [3, 8], [4, 9], [8, 11], [9, 11]] 9 true = [[2, 3], [2, 4], [3, 8], [8, 11]] := rfl
  have hn1_9 : isNormCNF [[2, 3], [2, 4], [3, 8], [8, 11]] = true := rfl
  have hr0_11 : restrictCNF [[2, 3], [2, 4], [3, 8], [4, 9], [8, 11], [9, 11]] 11 false = [[8], [9], [2, 3], [2, 4]] := rfl
  have hn0_11 : isNormCNF [[8], [9], [2, 3], [2, 4]] = true := rfl
  have hr1_11 : restrictCNF [[2, 3], [2, 4], [3, 8], [4, 9], [8, 11], [9, 11]] 11 true = [[2, 3], [2, 4], [3, 8], [4, 9]] := rfl
  have hn1_11 : isNormCNF [[2, 3], [2, 4], [3, 8], [4, 9]] = true := rfl
  cnf_first_gate (vs := [2, 3, 4, 8, 9, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_3 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_11 rfl (le_of_ble rfl) s_COVER_Grid3x3_0) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_0) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_4) (fg_km2_d2 hn hn1_2 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_0)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_4 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_20 rfl (le_of_ble rfl) s_COVER_Grid3x3_3) (fg_km2_d2 hn hn0_2 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_3) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_4) (fg_km2_d2 hn hn1_2 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_3)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_17 rfl (le_of_ble rfl) s_COVER_Grid3x3_4) (fg_km2_d2 hn hn0_2 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_5) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_4) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_4)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_14 rfl (le_of_ble rfl) s_COVER_Grid3x3_1) (fg_km2_d2 hn hn0_2 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_1) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_4) (fg_km2_d2 hn hn1_2 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_1)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_8 rfl (le_of_ble rfl) s_COVER_Grid3x3_2) (fg_km2_d2 hn hn0_2 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_2) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_4) (fg_km2_d2 hn hn1_2 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_2)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_11 rfl (le_of_ble rfl) s_COVER_Grid3x3_0) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_3) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_0) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_0)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_11 rfl (le_of_ble rfl) s_COVER_Grid3x3_0) (fg_km2_d2 hn hn0_3 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_5) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_0) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_0)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_11 rfl (le_of_ble rfl) s_COVER_Grid3x3_0) (fg_km2_d2 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_1) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_0) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_0)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_3 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_11 rfl (le_of_ble rfl) s_COVER_Grid3x3_0) (fg_km2_d2 hn hn0_3 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_2) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_0) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_0)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_20 rfl (le_of_ble rfl) s_COVER_Grid3x3_3) (fg_km2_d2 hn hn0_4 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_5) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_3) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_3)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_14 rfl (le_of_ble rfl) s_COVER_Grid3x3_1) (fg_km2_d2 hn hn0_4 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_1) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_3) (fg_km2_d2 hn hn1_4 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_1)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_8 rfl (le_of_ble rfl) s_COVER_Grid3x3_2) (fg_km2_d2 hn hn0_4 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_2) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_3) (fg_km2_d2 hn hn1_4 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_2)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_14 rfl (le_of_ble rfl) s_COVER_Grid3x3_1) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_1) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_5) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_1)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_8 rfl (le_of_ble rfl) s_COVER_Grid3x3_2) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_2) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_5) (fg_km2_d2 hn hn1_8 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_2)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_14 rfl (le_of_ble rfl) s_COVER_Grid3x3_1) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_2) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_1) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_1)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_COVER_Grid3x3_22 : FcLB (evalCNF [[2, 3], [2, 4], [3, 8], [4, 9], [9, 11], [8, 10, 11]]) 9 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_21

theorem s_COVER_Grid3x3_23 : FcLB (evalCNF [[2, 3], [2, 4], [3, 8], [4, 9], [6, 10], [9, 11], [8, 10, 11]]) 10 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_22

theorem s_COVER_Grid3x3_24 : FcLB (evalCNF [[3, 8], [9, 11], [8, 10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Grid3x3_25 : FcLB (evalCNF [[3, 8], [6, 10], [8, 10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Grid3x3_26 : FcLB (evalCNF [[11]]) 0 :=
  cnf_triv [[11]]

theorem s_COVER_Grid3x3_27 : FcLB (evalCNF [[9, 11]]) 1 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_26

theorem s_COVER_Grid3x3_28 : FcLB (evalCNF [[8], [9, 11]]) 2 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_27

theorem s_COVER_Grid3x3_29 : FcLB (evalCNF [[3, 8], [9, 11]]) 3 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_28

theorem s_COVER_Grid3x3_30 : FcLB (evalCNF [[10], [3, 8], [9, 11]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_29

theorem s_COVER_Grid3x3_31 : FcLB (evalCNF [[6]]) 0 :=
  cnf_triv [[6]]

theorem s_COVER_Grid3x3_32 : FcLB (evalCNF [[6, 10]]) 1 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_31

theorem s_COVER_Grid3x3_33 : FcLB (evalCNF [[8], [6, 10]]) 2 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_32

theorem s_COVER_Grid3x3_34 : FcLB (evalCNF [[3, 8], [6, 10]]) 3 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_33

theorem s_COVER_Grid3x3_35 : FcLB (evalCNF [[11], [3, 8], [6, 10]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_34

theorem s_COVER_Grid3x3_36 : FcLB (evalCNF [[8]]) 0 :=
  cnf_triv [[8]]

theorem s_COVER_Grid3x3_37 : FcLB (evalCNF [[3, 8]]) 1 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_36

theorem s_COVER_Grid3x3_38 : FcLB (evalCNF [[11], [3, 8]]) 2 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_37

theorem s_COVER_Grid3x3_39 : FcLB (evalCNF [[10], [11], [3, 8]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_38

theorem s_COVER_Grid3x3_40 : FcLB (evalCNF [[3, 8], [6, 10], [9, 11], [8, 10, 11]]) 7 :=
  cnf_f1_pair_cc (v1 := 6) (v2 := 9) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Grid3x3_24 s_COVER_Grid3x3_25 s_COVER_Grid3x3_30 s_COVER_Grid3x3_35 s_COVER_Grid3x3_39

theorem s_COVER_Grid3x3_41 : FcLB (evalCNF [[4], [3, 8], [6, 10], [9, 11], [8, 10, 11]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_40

theorem s_COVER_Grid3x3_42 : FcLB (evalCNF [[3, 8], [4, 9], [6, 10], [9, 11], [8, 10, 11]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_40

theorem s_COVER_Grid3x3_43 : FcLB (evalCNF [[2, 4], [3, 8], [4, 9], [6, 10], [9, 11], [8, 10, 11]]) 10 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Grid3x3_41 s_COVER_Grid3x3_42

theorem s_COVER_Grid3x3_44 : FcLB (evalCNF [[2, 4], [3, 8], [4, 9], [6, 10], [9, 11], [0, 2, 3], [8, 10, 11]]) 12 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Grid3x3_23 s_COVER_Grid3x3_43

theorem s_COVER_Grid3x3_45 : FcLB (evalCNF [[2, 4], [4, 9], [6, 10], [9, 11], [0, 2, 3], [3, 5, 8], [8, 10, 11]]) 13 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_44

theorem s_COVER_Grid3x3_46 : FcLB (evalCNF [[5, 8], [6, 10], [8, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Grid3x3_47 : FcLB (evalCNF [[1], [5, 8], [6, 10], [8, 10]]) 5 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_46

theorem s_COVER_Grid3x3_48 : FcLB (evalCNF [[5, 8], [6, 10], [8, 10], [1, 5, 6]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Grid3x3_49 : FcLB (evalCNF [[0, 1], [5, 8], [6, 10], [8, 10], [1, 5, 6]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Grid3x3_47 s_COVER_Grid3x3_48

theorem s_COVER_Grid3x3_50 : FcLB (evalCNF [[0, 1], [5, 8], [1, 5, 6]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Grid3x3_51 : FcLB (evalCNF [[5, 8], [6, 10], [1, 5, 6]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Grid3x3_52 : FcLB (evalCNF [[1]]) 0 :=
  cnf_triv [[1]]

theorem s_COVER_Grid3x3_53 : FcLB (evalCNF [[0, 1]]) 1 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_52

theorem s_COVER_Grid3x3_54 : FcLB (evalCNF [[5], [0, 1]]) 2 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_53

theorem s_COVER_Grid3x3_55 : FcLB (evalCNF [[0, 1], [5, 8]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_54

theorem s_COVER_Grid3x3_56 : FcLB (evalCNF [[6], [0, 1], [5, 8]]) 4 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_55

theorem s_COVER_Grid3x3_57 : FcLB (evalCNF [[10]]) 0 :=
  cnf_triv [[10]]

theorem s_COVER_Grid3x3_58 : FcLB (evalCNF [[6, 10]]) 1 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_57

theorem s_COVER_Grid3x3_59 : FcLB (evalCNF [[5], [6, 10]]) 2 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_58

theorem s_COVER_Grid3x3_60 : FcLB (evalCNF [[5, 8], [6, 10]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_59

theorem s_COVER_Grid3x3_61 : FcLB (evalCNF [[1], [5, 8], [6, 10]]) 4 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_60

theorem s_COVER_Grid3x3_62 : FcLB (evalCNF [[5]]) 0 :=
  cnf_triv [[5]]

theorem s_COVER_Grid3x3_63 : FcLB (evalCNF [[5, 8]]) 1 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_62

theorem s_COVER_Grid3x3_64 : FcLB (evalCNF [[1], [5, 8]]) 2 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_63

theorem s_COVER_Grid3x3_65 : FcLB (evalCNF [[1], [6], [5, 8]]) 3 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_64

theorem s_COVER_Grid3x3_66 : FcLB (evalCNF [[0, 1], [5, 8], [6, 10], [1, 5, 6]]) 7 :=
  cnf_f1_pair_cc (v1 := 10) (v2 := 0) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Grid3x3_50 s_COVER_Grid3x3_51 s_COVER_Grid3x3_56 s_COVER_Grid3x3_61 s_COVER_Grid3x3_65

theorem s_COVER_Grid3x3_67 : FcLB (evalCNF [[0, 1], [5, 8], [6, 10], [1, 5, 6], [8, 10, 11]]) 9 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Grid3x3_49 s_COVER_Grid3x3_66

theorem s_COVER_Grid3x3_68 : FcLB (evalCNF [[9], [0, 1], [5, 8], [6, 10], [1, 5, 6], [8, 10, 11]]) 10 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_67

theorem s_COVER_Grid3x3_69 : FcLB (evalCNF [[5, 8], [6, 10], [8, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Grid3x3_70 : FcLB (evalCNF [[1], [5, 8], [6, 10], [8, 10]]) 5 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_69

theorem s_COVER_Grid3x3_71 : FcLB (evalCNF [[5, 8], [6, 10], [8, 10], [1, 5, 6]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Grid3x3_72 : FcLB (evalCNF [[0, 1], [5, 8], [6, 10], [8, 10], [1, 5, 6]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Grid3x3_70 s_COVER_Grid3x3_71

theorem s_COVER_Grid3x3_73 : FcLB (evalCNF [[0, 1], [6, 10], [1, 5, 6]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Grid3x3_74 : FcLB (evalCNF [[5, 8], [6, 10], [1, 5, 6]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Grid3x3_75 : FcLB (evalCNF [[6], [0, 1]]) 2 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_53

theorem s_COVER_Grid3x3_76 : FcLB (evalCNF [[0, 1], [6, 10]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_75

theorem s_COVER_Grid3x3_77 : FcLB (evalCNF [[5], [0, 1], [6, 10]]) 4 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_76

theorem s_COVER_Grid3x3_78 : FcLB (evalCNF [[5, 8]]) 1 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_36

theorem s_COVER_Grid3x3_79 : FcLB (evalCNF [[6], [5, 8]]) 2 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_78

theorem s_COVER_Grid3x3_80 : FcLB (evalCNF [[5, 8], [6, 10]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_79

theorem s_COVER_Grid3x3_81 : FcLB (evalCNF [[1], [5, 8], [6, 10]]) 4 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_80

theorem s_COVER_Grid3x3_82 : FcLB (evalCNF [[1], [6, 10]]) 2 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_32

theorem s_COVER_Grid3x3_83 : FcLB (evalCNF [[1], [5], [6, 10]]) 3 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_82

theorem s_COVER_Grid3x3_84 : FcLB (evalCNF [[0, 1], [5, 8], [6, 10], [1, 5, 6]]) 7 :=
  cnf_f1_pair_cc (v1 := 8) (v2 := 0) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Grid3x3_73 s_COVER_Grid3x3_74 s_COVER_Grid3x3_77 s_COVER_Grid3x3_81 s_COVER_Grid3x3_83

theorem s_COVER_Grid3x3_85 : FcLB (evalCNF [[0, 1], [5, 8], [6, 10], [1, 5, 6], [8, 10, 11]]) 9 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Grid3x3_72 s_COVER_Grid3x3_84

theorem s_COVER_Grid3x3_86 : FcLB (evalCNF [[0, 1], [5, 8], [6, 10], [9, 11], [1, 5, 6], [8, 10, 11]]) 10 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_85

theorem s_COVER_Grid3x3_87 : FcLB (evalCNF [[0, 1], [4, 9], [5, 8], [6, 10], [9, 11], [1, 5, 6], [8, 10, 11]]) 12 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Grid3x3_68 s_COVER_Grid3x3_86

theorem s_COVER_Grid3x3_88 : FcLB (evalCNF [[0, 1], [4, 9], [6, 10], [9, 11], [1, 5, 6], [3, 5, 8], [8, 10, 11]]) 13 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_87

theorem s_COVER_Grid3x3_89 : FcLB (evalCNF [[0, 1], [1, 5], [3, 5]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Grid3x3_90 : FcLB (evalCNF [[2], [0, 1], [1, 5], [3, 5]]) 5 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_89

theorem s_COVER_Grid3x3_91 : FcLB (evalCNF [[0, 1], [1, 5], [3, 5], [0, 2, 3]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Grid3x3_92 : FcLB (evalCNF [[0, 1], [1, 5], [2, 4], [3, 5], [0, 2, 3]]) 7 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Grid3x3_90 s_COVER_Grid3x3_91

theorem s_COVER_Grid3x3_93 : FcLB (evalCNF [[2, 4], [3, 5], [0, 2, 3]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Grid3x3_94 : FcLB (evalCNF [[0, 1], [3, 5], [0, 2, 3]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Grid3x3_95 : FcLB (evalCNF [[2]]) 0 :=
  cnf_triv [[2]]

theorem s_COVER_Grid3x3_96 : FcLB (evalCNF [[2, 4]]) 1 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_95

theorem s_COVER_Grid3x3_97 : FcLB (evalCNF [[3], [2, 4]]) 2 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_96

theorem s_COVER_Grid3x3_98 : FcLB (evalCNF [[2, 4], [3, 5]]) 3 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_97

theorem s_COVER_Grid3x3_99 : FcLB (evalCNF [[0], [2, 4], [3, 5]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_98

theorem s_COVER_Grid3x3_100 : FcLB (evalCNF [[3], [0, 1]]) 2 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_53

theorem s_COVER_Grid3x3_101 : FcLB (evalCNF [[0, 1], [3, 5]]) 3 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_100

theorem s_COVER_Grid3x3_102 : FcLB (evalCNF [[2], [0, 1], [3, 5]]) 4 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_101

theorem s_COVER_Grid3x3_103 : FcLB (evalCNF [[3]]) 0 :=
  cnf_triv [[3]]

theorem s_COVER_Grid3x3_104 : FcLB (evalCNF [[3, 5]]) 1 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_103

theorem s_COVER_Grid3x3_105 : FcLB (evalCNF [[2], [3, 5]]) 2 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_104

theorem s_COVER_Grid3x3_106 : FcLB (evalCNF [[0], [2], [3, 5]]) 3 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_105

theorem s_COVER_Grid3x3_107 : FcLB (evalCNF [[0, 1], [2, 4], [3, 5], [0, 2, 3]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 4) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Grid3x3_93 s_COVER_Grid3x3_94 s_COVER_Grid3x3_99 s_COVER_Grid3x3_102 s_COVER_Grid3x3_106

theorem s_COVER_Grid3x3_108 : FcLB (evalCNF [[0, 1], [2, 4], [3, 5], [0, 2, 3], [1, 5, 6]]) 9 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Grid3x3_92 s_COVER_Grid3x3_107

theorem s_COVER_Grid3x3_109 : FcLB (evalCNF [[9], [0, 1], [2, 4], [3, 5], [0, 2, 3], [1, 5, 6]]) 10 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_108

theorem s_COVER_Grid3x3_110 : FcLB (evalCNF [[0, 1], [2, 4], [3, 5], [4, 9], [0, 2, 3], [1, 5, 6]]) 10 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_108

theorem s_COVER_Grid3x3_111 : FcLB (evalCNF [[0, 1], [2, 4], [3, 5], [4, 9], [9, 11], [0, 2, 3], [1, 5, 6]]) 12 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Grid3x3_109 s_COVER_Grid3x3_110

theorem s_COVER_Grid3x3_112 : FcLB (evalCNF [[0, 1], [2, 4], [4, 9], [9, 11], [0, 2, 3], [1, 5, 6], [3, 5, 8]]) 13 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_111

theorem s_COVER_Grid3x3_113 : FcLB (evalCNF [[2, 3], [2, 4], [4, 9], [9, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Grid3x3_114 : FcLB (evalCNF [[2, 3], [3, 8], [8, 11], [9, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Grid3x3_115 : FcLB (evalCNF [[3, 8], [4, 9], [8, 11], [9, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Grid3x3_116 : FcLB (evalCNF [[2, 3], [2, 4], [3, 8], [8, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Grid3x3_117 : FcLB (evalCNF [[2, 3], [2, 4], [3, 8], [4, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Grid3x3_118 : FcLB (evalCNF [[2, 4], [4, 9], [8, 11], [9, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Grid3x3_119 : FcLB (evalCNF [[8, 11], [9, 11]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Grid3x3_120 : FcLB (evalCNF [[4], [8, 11], [9, 11]]) 3 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_119

theorem s_COVER_Grid3x3_121 : FcLB (evalCNF [[3], [4], [8, 11], [9, 11]]) 4 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_120

theorem s_COVER_Grid3x3_122 : FcLB (evalCNF [[2, 4], [4, 9]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Grid3x3_123 : FcLB (evalCNF [[11], [2, 4], [4, 9]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_122

theorem s_COVER_Grid3x3_124 : FcLB (evalCNF [[3], [11], [2, 4], [4, 9]]) 4 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_123

theorem s_COVER_Grid3x3_125 : FcLB (evalCNF [[3, 8], [8, 11]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Grid3x3_126 : FcLB (evalCNF [[2], [3, 8], [8, 11]]) 3 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_125

theorem s_COVER_Grid3x3_127 : FcLB (evalCNF [[2], [9], [3, 8], [8, 11]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_126

theorem s_COVER_Grid3x3_128 : FcLB (evalCNF [[2, 3], [2, 4]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Grid3x3_129 : FcLB (evalCNF [[8], [2, 3], [2, 4]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_128

theorem s_COVER_Grid3x3_130 : FcLB (evalCNF [[8], [9], [2, 3], [2, 4]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_129

theorem s_COVER_Grid3x3_131 : FcLB (evalCNF [[2, 3], [3, 8]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Grid3x3_132 : FcLB (evalCNF [[4], [2, 3], [3, 8]]) 3 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_131

theorem s_COVER_Grid3x3_133 : FcLB (evalCNF [[4], [11], [2, 3], [3, 8]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_132

theorem s_COVER_Grid3x3_134 : FcLB (evalCNF [[2, 3], [2, 4], [3, 8], [4, 9], [8, 11], [9, 11]]) 8 :=
  have hn : isNormCNF [[2, 3], [2, 4], [3, 8], [4, 9], [8, 11], [9, 11]] = true := rfl
  have hr0_2 : restrictCNF [[2, 3], [2, 4], [3, 8], [4, 9], [8, 11], [9, 11]] 2 false = [[3], [4], [8, 11], [9, 11]] := rfl
  have hn0_2 : isNormCNF [[3], [4], [8, 11], [9, 11]] = true := rfl
  have hr1_2 : restrictCNF [[2, 3], [2, 4], [3, 8], [4, 9], [8, 11], [9, 11]] 2 true = [[3, 8], [4, 9], [8, 11], [9, 11]] := rfl
  have hn1_2 : isNormCNF [[3, 8], [4, 9], [8, 11], [9, 11]] = true := rfl
  have hr0_3 : restrictCNF [[2, 3], [2, 4], [3, 8], [4, 9], [8, 11], [9, 11]] 3 false = [[2], [8], [4, 9], [9, 11]] := rfl
  have hn0_3 : isNormCNF [[2], [8], [4, 9], [9, 11]] = true := rfl
  have hr1_3 : restrictCNF [[2, 3], [2, 4], [3, 8], [4, 9], [8, 11], [9, 11]] 3 true = [[2, 4], [4, 9], [8, 11], [9, 11]] := rfl
  have hn1_3 : isNormCNF [[2, 4], [4, 9], [8, 11], [9, 11]] = true := rfl
  have hr0_4 : restrictCNF [[2, 3], [2, 4], [3, 8], [4, 9], [8, 11], [9, 11]] 4 false = [[2], [9], [3, 8], [8, 11]] := rfl
  have hn0_4 : isNormCNF [[2], [9], [3, 8], [8, 11]] = true := rfl
  have hr1_4 : restrictCNF [[2, 3], [2, 4], [3, 8], [4, 9], [8, 11], [9, 11]] 4 true = [[2, 3], [3, 8], [8, 11], [9, 11]] := rfl
  have hn1_4 : isNormCNF [[2, 3], [3, 8], [8, 11], [9, 11]] = true := rfl
  have hr0_8 : restrictCNF [[2, 3], [2, 4], [3, 8], [4, 9], [8, 11], [9, 11]] 8 false = [[3], [11], [2, 4], [4, 9]] := rfl
  have hn0_8 : isNormCNF [[3], [11], [2, 4], [4, 9]] = true := rfl
  have hr1_8 : restrictCNF [[2, 3], [2, 4], [3, 8], [4, 9], [8, 11], [9, 11]] 8 true = [[2, 3], [2, 4], [4, 9], [9, 11]] := rfl
  have hr0_9 : restrictCNF [[2, 3], [2, 4], [3, 8], [4, 9], [8, 11], [9, 11]] 9 false = [[4], [11], [2, 3], [3, 8]] := rfl
  have hn0_9 : isNormCNF [[4], [11], [2, 3], [3, 8]] = true := rfl
  have hr1_9 : restrictCNF [[2, 3], [2, 4], [3, 8], [4, 9], [8, 11], [9, 11]] 9 true = [[2, 3], [2, 4], [3, 8], [8, 11]] := rfl
  have hn1_9 : isNormCNF [[2, 3], [2, 4], [3, 8], [8, 11]] = true := rfl
  have hr0_11 : restrictCNF [[2, 3], [2, 4], [3, 8], [4, 9], [8, 11], [9, 11]] 11 false = [[8], [9], [2, 3], [2, 4]] := rfl
  have hn0_11 : isNormCNF [[8], [9], [2, 3], [2, 4]] = true := rfl
  have hr1_11 : restrictCNF [[2, 3], [2, 4], [3, 8], [4, 9], [8, 11], [9, 11]] 11 true = [[2, 3], [2, 4], [3, 8], [4, 9]] := rfl
  have hn1_11 : isNormCNF [[2, 3], [2, 4], [3, 8], [4, 9]] = true := rfl
  cnf_first_gate (vs := [2, 3, 4, 8, 9, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_121 rfl (le_of_ble rfl) s_COVER_Grid3x3_115) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_118) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_115) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_115)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_4 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_127 rfl (le_of_ble rfl) s_COVER_Grid3x3_114) (fg_km2_d2 hn hn0_2 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_114) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_115) (fg_km2_d2 hn hn1_2 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_114)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_124 rfl (le_of_ble rfl) s_COVER_Grid3x3_113) (fg_km2_d2 hn hn0_2 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_113) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_115) (fg_km2_d2 hn hn1_2 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_113)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_121 rfl (le_of_ble rfl) s_COVER_Grid3x3_115) (fg_km2_d2 hn hn0_2 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_116) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_115) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_115)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_2 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_121 rfl (le_of_ble rfl) s_COVER_Grid3x3_115) (fg_km2_d2 hn hn0_2 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_117) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_115) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_115)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_4 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_127 rfl (le_of_ble rfl) s_COVER_Grid3x3_114) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_114) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_118) (fg_km2_d2 hn hn1_3 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_114)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_124 rfl (le_of_ble rfl) s_COVER_Grid3x3_113) (fg_km2_d2 hn hn0_3 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_113) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_118) (fg_km2_d2 hn hn1_3 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_113)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_133 rfl (le_of_ble rfl) s_COVER_Grid3x3_116) (fg_km2_d2 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_116) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_118) (fg_km2_d2 hn hn1_3 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_116)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_130 rfl (le_of_ble rfl) s_COVER_Grid3x3_117) (fg_km2_d2 hn hn0_3 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_117) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_118) (fg_km2_d2 hn hn1_3 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_117)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_124 rfl (le_of_ble rfl) s_COVER_Grid3x3_113) (fg_km2_d2 hn hn0_4 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_113) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_114) (fg_km2_d2 hn hn1_4 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_113)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_127 rfl (le_of_ble rfl) s_COVER_Grid3x3_114) (fg_km2_d2 hn hn0_4 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_116) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_114) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_114)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_127 rfl (le_of_ble rfl) s_COVER_Grid3x3_114) (fg_km2_d2 hn hn0_4 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_117) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_114) (fg_km1_d2 hn hn1_11 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_114)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_124 rfl (le_of_ble rfl) s_COVER_Grid3x3_113) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_116) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_113) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_113)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_124 rfl (le_of_ble rfl) s_COVER_Grid3x3_113) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_117) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_113) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_113)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_133 rfl (le_of_ble rfl) s_COVER_Grid3x3_116) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_117) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_116) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_116)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_COVER_Grid3x3_135 : FcLB (evalCNF [[2, 4], [3, 8], [4, 9], [8, 11], [9, 11], [0, 2, 3]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_134

theorem s_COVER_Grid3x3_136 : FcLB (evalCNF [[0, 1], [2, 4], [3, 8], [4, 9], [8, 11], [9, 11], [0, 2, 3]]) 10 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_135

theorem s_COVER_Grid3x3_137 : FcLB (evalCNF [[2, 4], [3, 8], [0, 2, 3]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Grid3x3_138 : FcLB (evalCNF [[0, 1], [3, 8], [0, 2, 3]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Grid3x3_139 : FcLB (evalCNF [[2, 4], [3, 8]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_97

theorem s_COVER_Grid3x3_140 : FcLB (evalCNF [[0], [2, 4], [3, 8]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_139

theorem s_COVER_Grid3x3_141 : FcLB (evalCNF [[0, 1], [3, 8]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_100

theorem s_COVER_Grid3x3_142 : FcLB (evalCNF [[2], [0, 1], [3, 8]]) 4 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_141

theorem s_COVER_Grid3x3_143 : FcLB (evalCNF [[3, 8]]) 1 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_103

theorem s_COVER_Grid3x3_144 : FcLB (evalCNF [[2], [3, 8]]) 2 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_143

theorem s_COVER_Grid3x3_145 : FcLB (evalCNF [[0], [2], [3, 8]]) 3 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_144

theorem s_COVER_Grid3x3_146 : FcLB (evalCNF [[0, 1], [2, 4], [3, 8], [0, 2, 3]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 4) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Grid3x3_137 s_COVER_Grid3x3_138 s_COVER_Grid3x3_140 s_COVER_Grid3x3_142 s_COVER_Grid3x3_145

theorem s_COVER_Grid3x3_147 : FcLB (evalCNF [[9], [0, 1], [2, 4], [3, 8], [0, 2, 3]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_146

theorem s_COVER_Grid3x3_148 : FcLB (evalCNF [[0, 1], [2, 4], [3, 8], [4, 9], [0, 2, 3]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_146

theorem s_COVER_Grid3x3_149 : FcLB (evalCNF [[0, 1], [2, 4], [3, 8], [4, 9], [9, 11], [0, 2, 3]]) 10 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Grid3x3_147 s_COVER_Grid3x3_148

theorem s_COVER_Grid3x3_150 : FcLB (evalCNF [[0, 1], [2, 4], [3, 8], [4, 9], [9, 11], [0, 2, 3], [8, 10, 11]]) 12 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Grid3x3_136 s_COVER_Grid3x3_149

theorem s_COVER_Grid3x3_151 : FcLB (evalCNF [[0, 1], [2, 4], [4, 9], [9, 11], [0, 2, 3], [3, 5, 8], [8, 10, 11]]) 13 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_150

theorem s_COVER_Grid3x3_152 : FcLB (evalCNF [[0, 1], [1, 6], [6, 10], [8, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Grid3x3_153 : FcLB (evalCNF [[0, 1], [0, 3], [3, 8], [8, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Grid3x3_154 : FcLB (evalCNF [[0, 1], [0, 3], [1, 6], [3, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Grid3x3_155 : FcLB (evalCNF [[0, 3], [3, 8], [6, 10], [8, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Grid3x3_156 : FcLB (evalCNF [[1, 6], [3, 8], [6, 10], [8, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Grid3x3_157 : FcLB (evalCNF [[0, 1], [0, 3], [1, 6], [6, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Grid3x3_158 : FcLB (evalCNF [[0, 1], [0, 3]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Grid3x3_159 : FcLB (evalCNF [[6], [0, 1], [0, 3]]) 3 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_158

theorem s_COVER_Grid3x3_160 : FcLB (evalCNF [[6], [8], [0, 1], [0, 3]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_159

theorem s_COVER_Grid3x3_161 : FcLB (evalCNF [[1, 6], [6, 10]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Grid3x3_162 : FcLB (evalCNF [[0], [1, 6], [6, 10]]) 3 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_161

theorem s_COVER_Grid3x3_163 : FcLB (evalCNF [[0], [8], [1, 6], [6, 10]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_162

theorem s_COVER_Grid3x3_164 : FcLB (evalCNF [[0, 3], [3, 8]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Grid3x3_165 : FcLB (evalCNF [[10], [0, 3], [3, 8]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_164

theorem s_COVER_Grid3x3_166 : FcLB (evalCNF [[1], [10], [0, 3], [3, 8]]) 4 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_165

theorem s_COVER_Grid3x3_167 : FcLB (evalCNF [[6, 10], [8, 10]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Grid3x3_168 : FcLB (evalCNF [[3], [6, 10], [8, 10]]) 3 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_167

theorem s_COVER_Grid3x3_169 : FcLB (evalCNF [[1], [3], [6, 10], [8, 10]]) 4 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_168

theorem s_COVER_Grid3x3_170 : FcLB (evalCNF [[3, 8], [8, 10]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Grid3x3_171 : FcLB (evalCNF [[6], [3, 8], [8, 10]]) 3 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_170

theorem s_COVER_Grid3x3_172 : FcLB (evalCNF [[0], [6], [3, 8], [8, 10]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_171

theorem s_COVER_Grid3x3_173 : FcLB (evalCNF [[0, 1], [0, 3], [1, 6], [3, 8], [6, 10], [8, 10]]) 8 :=
  have hn : isNormCNF [[0, 1], [0, 3], [1, 6], [3, 8], [6, 10], [8, 10]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [0, 3], [1, 6], [3, 8], [6, 10], [8, 10]] 0 false = [[1], [3], [6, 10], [8, 10]] := rfl
  have hn0_0 : isNormCNF [[1], [3], [6, 10], [8, 10]] = true := rfl
  have hr1_0 : restrictCNF [[0, 1], [0, 3], [1, 6], [3, 8], [6, 10], [8, 10]] 0 true = [[1, 6], [3, 8], [6, 10], [8, 10]] := rfl
  have hn1_0 : isNormCNF [[1, 6], [3, 8], [6, 10], [8, 10]] = true := rfl
  have hr0_1 : restrictCNF [[0, 1], [0, 3], [1, 6], [3, 8], [6, 10], [8, 10]] 1 false = [[0], [6], [3, 8], [8, 10]] := rfl
  have hn0_1 : isNormCNF [[0], [6], [3, 8], [8, 10]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [0, 3], [1, 6], [3, 8], [6, 10], [8, 10]] 1 true = [[0, 3], [3, 8], [6, 10], [8, 10]] := rfl
  have hn1_1 : isNormCNF [[0, 3], [3, 8], [6, 10], [8, 10]] = true := rfl
  have hr0_3 : restrictCNF [[0, 1], [0, 3], [1, 6], [3, 8], [6, 10], [8, 10]] 3 false = [[0], [8], [1, 6], [6, 10]] := rfl
  have hn0_3 : isNormCNF [[0], [8], [1, 6], [6, 10]] = true := rfl
  have hr1_3 : restrictCNF [[0, 1], [0, 3], [1, 6], [3, 8], [6, 10], [8, 10]] 3 true = [[0, 1], [1, 6], [6, 10], [8, 10]] := rfl
  have hr0_6 : restrictCNF [[0, 1], [0, 3], [1, 6], [3, 8], [6, 10], [8, 10]] 6 false = [[1], [10], [0, 3], [3, 8]] := rfl
  have hn0_6 : isNormCNF [[1], [10], [0, 3], [3, 8]] = true := rfl
  have hr1_6 : restrictCNF [[0, 1], [0, 3], [1, 6], [3, 8], [6, 10], [8, 10]] 6 true = [[0, 1], [0, 3], [3, 8], [8, 10]] := rfl
  have hn1_6 : isNormCNF [[0, 1], [0, 3], [3, 8], [8, 10]] = true := rfl
  have hr0_8 : restrictCNF [[0, 1], [0, 3], [1, 6], [3, 8], [6, 10], [8, 10]] 8 false = [[3], [10], [0, 1], [1, 6]] := rfl
  have hn0_8 : isNormCNF [[3], [10], [0, 1], [1, 6]] = true := rfl
  have hr1_8 : restrictCNF [[0, 1], [0, 3], [1, 6], [3, 8], [6, 10], [8, 10]] 8 true = [[0, 1], [0, 3], [1, 6], [6, 10]] := rfl
  have hn1_8 : isNormCNF [[0, 1], [0, 3], [1, 6], [6, 10]] = true := rfl
  have hr0_10 : restrictCNF [[0, 1], [0, 3], [1, 6], [3, 8], [6, 10], [8, 10]] 10 false = [[6], [8], [0, 1], [0, 3]] := rfl
  have hn0_10 : isNormCNF [[6], [8], [0, 1], [0, 3]] = true := rfl
  have hr1_10 : restrictCNF [[0, 1], [0, 3], [1, 6], [3, 8], [6, 10], [8, 10]] 10 true = [[0, 1], [0, 3], [1, 6], [3, 8]] := rfl
  have hn1_10 : isNormCNF [[0, 1], [0, 3], [1, 6], [3, 8]] = true := rfl
  cnf_first_gate (vs := [0, 1, 3, 6, 8, 10]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_1 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_172 rfl (le_of_ble rfl) s_COVER_Grid3x3_155) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_155) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_156) (fg_km2_d2 hn hn1_0 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_155)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_3 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_163 rfl (le_of_ble rfl) s_COVER_Grid3x3_152) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_152) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_156) (fg_km2_d2 hn hn1_0 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_152)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_166 rfl (le_of_ble rfl) s_COVER_Grid3x3_153) (fg_km2_d2 hn hn0_0 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_153) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_156) (fg_km2_d2 hn hn1_0 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_153)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_169 rfl (le_of_ble rfl) s_COVER_Grid3x3_156) (fg_km2_d2 hn hn0_0 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_157) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_156) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_156)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_160 rfl (le_of_ble rfl) s_COVER_Grid3x3_154) (fg_km2_d2 hn hn0_0 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_154) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_156) (fg_km2_d2 hn hn1_0 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_154)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_3 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_163 rfl (le_of_ble rfl) s_COVER_Grid3x3_152) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_152) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_155) (fg_km2_d2 hn hn1_1 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_152)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_166 rfl (le_of_ble rfl) s_COVER_Grid3x3_153) (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_153) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_155) (fg_km2_d2 hn hn1_1 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_153)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_172 rfl (le_of_ble rfl) s_COVER_Grid3x3_155) (fg_km2_d2 hn hn0_1 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_157) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_155) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_155)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_160 rfl (le_of_ble rfl) s_COVER_Grid3x3_154) (fg_km2_d2 hn hn0_1 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_154) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_155) (fg_km2_d2 hn hn1_1 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_154)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_163 rfl (le_of_ble rfl) s_COVER_Grid3x3_152) (fg_km2_d2 hn hn0_3 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_153) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_152) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_152)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_163 rfl (le_of_ble rfl) s_COVER_Grid3x3_152) (fg_km2_d2 hn hn0_3 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_157) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_152) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_152)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_163 rfl (le_of_ble rfl) s_COVER_Grid3x3_152) (fg_km2_d2 hn hn0_3 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_154) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_152) (fg_km1_d2 hn hn1_10 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_152)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_166 rfl (le_of_ble rfl) s_COVER_Grid3x3_153) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_157) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_153) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_153)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_166 rfl (le_of_ble rfl) s_COVER_Grid3x3_153) (fg_km2_d2 hn hn0_6 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_154) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_153) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_153)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_160 rfl (le_of_ble rfl) s_COVER_Grid3x3_154) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_154) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_157) (fg_km2_d2 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_154)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_COVER_Grid3x3_174 : FcLB (evalCNF [[0, 1], [0, 3], [6, 10], [8, 10], [1, 5, 6], [3, 5, 8]]) 9 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_173

theorem s_COVER_Grid3x3_175 : FcLB (evalCNF [[0, 1], [6, 10], [8, 10], [0, 2, 3], [1, 5, 6], [3, 5, 8]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_174

theorem s_COVER_Grid3x3_176 : FcLB (evalCNF [[0, 1], [0, 3], [3, 5]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Grid3x3_177 : FcLB (evalCNF [[6], [0, 1], [0, 3], [3, 5]]) 5 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_176

theorem s_COVER_Grid3x3_178 : FcLB (evalCNF [[0, 1], [0, 3], [3, 5], [1, 5, 6]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Grid3x3_179 : FcLB (evalCNF [[0, 1], [0, 3], [3, 5], [6, 10], [1, 5, 6]]) 7 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Grid3x3_177 s_COVER_Grid3x3_178

theorem s_COVER_Grid3x3_180 : FcLB (evalCNF [[3, 5], [6, 10], [1, 5, 6]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Grid3x3_181 : FcLB (evalCNF [[0, 1], [3, 5], [1, 5, 6]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Grid3x3_182 : FcLB (evalCNF [[5], [6, 10]]) 2 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_32

theorem s_COVER_Grid3x3_183 : FcLB (evalCNF [[3, 5], [6, 10]]) 3 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_182

theorem s_COVER_Grid3x3_184 : FcLB (evalCNF [[1], [3, 5], [6, 10]]) 4 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_183

theorem s_COVER_Grid3x3_185 : FcLB (evalCNF [[0]]) 0 :=
  cnf_triv [[0]]

theorem s_COVER_Grid3x3_186 : FcLB (evalCNF [[0, 1]]) 1 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_185

theorem s_COVER_Grid3x3_187 : FcLB (evalCNF [[5], [0, 1]]) 2 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_186

theorem s_COVER_Grid3x3_188 : FcLB (evalCNF [[0, 1], [3, 5]]) 3 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_187

theorem s_COVER_Grid3x3_189 : FcLB (evalCNF [[6], [0, 1], [3, 5]]) 4 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_188

theorem s_COVER_Grid3x3_190 : FcLB (evalCNF [[3, 5]]) 1 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_62

theorem s_COVER_Grid3x3_191 : FcLB (evalCNF [[6], [3, 5]]) 2 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_190

theorem s_COVER_Grid3x3_192 : FcLB (evalCNF [[1], [6], [3, 5]]) 3 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_191

theorem s_COVER_Grid3x3_193 : FcLB (evalCNF [[0, 1], [3, 5], [6, 10], [1, 5, 6]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 10) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Grid3x3_180 s_COVER_Grid3x3_181 s_COVER_Grid3x3_184 s_COVER_Grid3x3_189 s_COVER_Grid3x3_192

theorem s_COVER_Grid3x3_194 : FcLB (evalCNF [[0, 1], [3, 5], [6, 10], [0, 2, 3], [1, 5, 6]]) 9 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Grid3x3_179 s_COVER_Grid3x3_193

theorem s_COVER_Grid3x3_195 : FcLB (evalCNF [[0, 1], [6, 10], [0, 2, 3], [1, 5, 6], [3, 5, 8]]) 10 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_194

theorem s_COVER_Grid3x3_196 : FcLB (evalCNF [[0, 1], [6, 10], [0, 2, 3], [1, 5, 6], [3, 5, 8], [8, 10, 11]]) 12 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Grid3x3_175 s_COVER_Grid3x3_195

theorem s_COVER_Grid3x3_197 : FcLB (evalCNF [[0, 1], [2, 4], [6, 10], [0, 2, 3], [1, 5, 6], [3, 5, 8], [8, 10, 11]]) 13 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_196

theorem s_COVER_Grid3x3_198 : FcLB (evalCNF [[5, 6], [5, 8], [6, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Grid3x3_199 : FcLB (evalCNF [[11], [5, 6], [5, 8], [6, 10]]) 5 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_198

theorem s_COVER_Grid3x3_200 : FcLB (evalCNF [[5, 6], [5, 8], [6, 10], [8, 10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Grid3x3_201 : FcLB (evalCNF [[5, 6], [5, 8], [6, 10], [9, 11], [8, 10, 11]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Grid3x3_199 s_COVER_Grid3x3_200

theorem s_COVER_Grid3x3_202 : FcLB (evalCNF [[5, 8], [9, 11], [8, 10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Grid3x3_203 : FcLB (evalCNF [[5, 8], [6, 10], [8, 10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Grid3x3_204 : FcLB (evalCNF [[5, 8], [9, 11]]) 3 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_28

theorem s_COVER_Grid3x3_205 : FcLB (evalCNF [[10], [5, 8], [9, 11]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_204

theorem s_COVER_Grid3x3_206 : FcLB (evalCNF [[5, 8], [6, 10]]) 3 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_33

theorem s_COVER_Grid3x3_207 : FcLB (evalCNF [[11], [5, 8], [6, 10]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_206

theorem s_COVER_Grid3x3_208 : FcLB (evalCNF [[11], [5, 8]]) 2 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_78

theorem s_COVER_Grid3x3_209 : FcLB (evalCNF [[10], [11], [5, 8]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_208

theorem s_COVER_Grid3x3_210 : FcLB (evalCNF [[5, 8], [6, 10], [9, 11], [8, 10, 11]]) 7 :=
  cnf_f1_pair_cc (v1 := 6) (v2 := 9) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Grid3x3_202 s_COVER_Grid3x3_203 s_COVER_Grid3x3_205 s_COVER_Grid3x3_207 s_COVER_Grid3x3_209

theorem s_COVER_Grid3x3_211 : FcLB (evalCNF [[5, 8], [6, 10], [9, 11], [1, 5, 6], [8, 10, 11]]) 9 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Grid3x3_201 s_COVER_Grid3x3_210

theorem s_COVER_Grid3x3_212 : FcLB (evalCNF [[4], [5, 8], [6, 10], [9, 11], [1, 5, 6], [8, 10, 11]]) 10 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_211

theorem s_COVER_Grid3x3_213 : FcLB (evalCNF [[4, 9], [5, 8], [6, 10], [9, 11], [1, 5, 6], [8, 10, 11]]) 10 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_211

theorem s_COVER_Grid3x3_214 : FcLB (evalCNF [[2, 4], [4, 9], [5, 8], [6, 10], [9, 11], [1, 5, 6], [8, 10, 11]]) 12 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Grid3x3_212 s_COVER_Grid3x3_213

theorem s_COVER_Grid3x3_215 : FcLB (evalCNF [[2, 4], [4, 9], [6, 10], [9, 11], [1, 5, 6], [3, 5, 8], [8, 10, 11]]) 13 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_214

theorem s_COVER_Grid3x3_216 : FcLB (evalCNF [[4], [0, 1], [3, 5], [6, 10], [0, 2, 3], [1, 5, 6]]) 10 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_194

theorem s_COVER_Grid3x3_217 : FcLB (evalCNF [[0, 1], [0, 3], [3, 5]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Grid3x3_218 : FcLB (evalCNF [[6], [0, 1], [0, 3], [3, 5]]) 5 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_217

theorem s_COVER_Grid3x3_219 : FcLB (evalCNF [[0, 1], [0, 3], [3, 5], [1, 5, 6]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Grid3x3_220 : FcLB (evalCNF [[0, 1], [0, 3], [3, 5], [6, 10], [1, 5, 6]]) 7 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Grid3x3_218 s_COVER_Grid3x3_219

theorem s_COVER_Grid3x3_221 : FcLB (evalCNF [[0, 1], [6, 10], [1, 5, 6]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Grid3x3_222 : FcLB (evalCNF [[0, 1], [3, 5], [1, 5, 6]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Grid3x3_223 : FcLB (evalCNF [[0, 1], [6, 10]]) 3 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_82

theorem s_COVER_Grid3x3_224 : FcLB (evalCNF [[5], [0, 1], [6, 10]]) 4 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_223

theorem s_COVER_Grid3x3_225 : FcLB (evalCNF [[1], [3, 5]]) 2 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_104

theorem s_COVER_Grid3x3_226 : FcLB (evalCNF [[0, 1], [3, 5]]) 3 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_225

theorem s_COVER_Grid3x3_227 : FcLB (evalCNF [[6], [0, 1], [3, 5]]) 4 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_226

theorem s_COVER_Grid3x3_228 : FcLB (evalCNF [[5], [6], [0, 1]]) 3 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_75

theorem s_COVER_Grid3x3_229 : FcLB (evalCNF [[0, 1], [3, 5], [6, 10], [1, 5, 6]]) 7 :=
  cnf_f1_pair_cc (v1 := 3) (v2 := 10) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Grid3x3_221 s_COVER_Grid3x3_222 s_COVER_Grid3x3_224 s_COVER_Grid3x3_227 s_COVER_Grid3x3_228

theorem s_COVER_Grid3x3_230 : FcLB (evalCNF [[0, 1], [3, 5], [6, 10], [0, 2, 3], [1, 5, 6]]) 9 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Grid3x3_220 s_COVER_Grid3x3_229

theorem s_COVER_Grid3x3_231 : FcLB (evalCNF [[0, 1], [2, 4], [3, 5], [6, 10], [0, 2, 3], [1, 5, 6]]) 10 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_230

theorem s_COVER_Grid3x3_232 : FcLB (evalCNF [[0, 1], [2, 4], [3, 5], [4, 9], [6, 10], [0, 2, 3], [1, 5, 6]]) 12 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Grid3x3_216 s_COVER_Grid3x3_231

theorem s_COVER_Grid3x3_233 : FcLB (evalCNF [[0, 1], [2, 4], [4, 9], [6, 10], [0, 2, 3], [1, 5, 6], [3, 5, 8]]) 13 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_232

theorem s_COVER_Grid3x3_234 : FcLB (evalCNF [[0, 1], [0, 3], [1, 6], [6, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Grid3x3_235 : FcLB (evalCNF [[0, 3], [3, 8], [6, 10], [8, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Grid3x3_236 : FcLB (evalCNF [[1, 6], [3, 8], [6, 10], [8, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Grid3x3_237 : FcLB (evalCNF [[0, 1], [0, 3], [3, 8], [8, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Grid3x3_238 : FcLB (evalCNF [[0, 1], [0, 3], [1, 6], [3, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Grid3x3_239 : FcLB (evalCNF [[0, 1], [1, 6], [6, 10], [8, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Grid3x3_240 : FcLB (evalCNF [[6, 10], [8, 10]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Grid3x3_241 : FcLB (evalCNF [[1], [6, 10], [8, 10]]) 3 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_240

theorem s_COVER_Grid3x3_242 : FcLB (evalCNF [[1], [3], [6, 10], [8, 10]]) 4 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_241

theorem s_COVER_Grid3x3_243 : FcLB (evalCNF [[0, 1], [1, 6]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Grid3x3_244 : FcLB (evalCNF [[10], [0, 1], [1, 6]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_243

theorem s_COVER_Grid3x3_245 : FcLB (evalCNF [[3], [10], [0, 1], [1, 6]]) 4 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_244

theorem s_COVER_Grid3x3_246 : FcLB (evalCNF [[3, 8], [8, 10]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Grid3x3_247 : FcLB (evalCNF [[0], [3, 8], [8, 10]]) 3 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_246

theorem s_COVER_Grid3x3_248 : FcLB (evalCNF [[0], [6], [3, 8], [8, 10]]) 4 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_247

theorem s_COVER_Grid3x3_249 : FcLB (evalCNF [[0, 1], [0, 3]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

end FcKernel.Certs
