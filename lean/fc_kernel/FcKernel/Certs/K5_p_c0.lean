import FcKernel.CertHelpers

namespace FcKernel.Certs

theorem s_K5_p_0 : FcLB (evalCNF [[13]]) 0 :=
  cnf_triv [[13]]

theorem s_K5_p_1 : FcLB (evalCNF [[11], [13]]) 1 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_0

theorem s_K5_p_2 : FcLB (evalCNF [[11]]) 0 :=
  cnf_triv [[11]]

theorem s_K5_p_3 : FcLB (evalCNF [[11, 13]]) 1 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2

theorem s_K5_p_4 : FcLB (evalCNF [[13]]) 0 :=
  cnf_triv [[13]]

theorem s_K5_p_5 : FcLB (evalCNF [[9], [13]]) 1 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4

theorem s_K5_p_6 : FcLB (evalCNF [[9]]) 0 :=
  cnf_triv [[9]]

theorem s_K5_p_7 : FcLB (evalCNF [[9, 13]]) 1 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6

theorem s_K5_p_8 : FcLB (evalCNF [[9, 11], [9, 13], [11, 13]]) 4 :=
  have hn : isNormCNF [[9, 11], [9, 13], [11, 13]] = true := rfl
  have hr0_9 : restrictCNF [[9, 11], [9, 13], [11, 13]] 9 false = [[11], [13]] := rfl
  have hr1_9 : restrictCNF [[9, 11], [9, 13], [11, 13]] 9 true = [[11, 13]] := rfl
  have hr0_11 : restrictCNF [[9, 11], [9, 13], [11, 13]] 11 false = [[9], [13]] := rfl
  have hn0_11 : isNormCNF [[9], [13]] = true := rfl
  have hr1_11 : restrictCNF [[9, 11], [9, 13], [11, 13]] 11 true = [[9, 13]] := rfl
  have hn1_11 : isNormCNF [[9, 13]] = true := rfl
  have hr0_13 : restrictCNF [[9, 11], [9, 13], [11, 13]] 13 false = [[9], [11]] := rfl
  have hn0_13 : isNormCNF [[9], [11]] = true := rfl
  have hr1_13 : restrictCNF [[9, 11], [9, 13], [11, 13]] 13 true = [[9, 11]] := rfl
  have hn1_13 : isNormCNF [[9, 11]] = true := rfl
  cnf_first_gate (vs := [9, 11, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1) (fg_km1_d2 hn hn0_13 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3) (fg_km1_d2 hn hn1_13 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_5) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_5) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩

theorem s_K5_p_9 : FcLB (evalCNF [[9, 11], [9, 13], [11, 13, 14]]) 5 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8

theorem s_K5_p_10 : FcLB (evalCNF [[9, 13], [9, 10, 11], [11, 13, 14]]) 6 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9

theorem s_K5_p_11 : FcLB (evalCNF [[7], [9, 13], [9, 10, 11], [11, 13, 14]]) 7 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10

theorem s_K5_p_12 : FcLB (evalCNF [[9, 13], [10, 14], [9, 10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_13 : FcLB (evalCNF [[8], [9, 13], [10, 14], [9, 10, 11]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_12

theorem s_K5_p_14 : FcLB (evalCNF [[9, 13], [11, 13], [9, 10, 11]]) 5 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8

theorem s_K5_p_15 : FcLB (evalCNF [[9, 13], [8, 11, 13], [9, 10, 11]]) 6 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_14

theorem s_K5_p_16 : FcLB (evalCNF [[9, 13], [9, 10, 11], [8, 11, 13, 14]]) 7 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_15

theorem s_K5_p_17 : FcLB (evalCNF [[14]]) 0 :=
  cnf_triv [[14]]

theorem s_K5_p_18 : FcLB (evalCNF [[8], [14]]) 1 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_17

theorem s_K5_p_19 : FcLB (evalCNF [[8]]) 0 :=
  cnf_triv [[8]]

theorem s_K5_p_20 : FcLB (evalCNF [[8, 14]]) 1 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_19

theorem s_K5_p_21 : FcLB (evalCNF [[14]]) 0 :=
  cnf_triv [[14]]

theorem s_K5_p_22 : FcLB (evalCNF [[7], [14]]) 1 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_21

theorem s_K5_p_23 : FcLB (evalCNF [[7]]) 0 :=
  cnf_triv [[7]]

theorem s_K5_p_24 : FcLB (evalCNF [[7, 14]]) 1 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_23

theorem s_K5_p_25 : FcLB (evalCNF [[7, 8], [7, 14], [8, 14]]) 4 :=
  have hn : isNormCNF [[7, 8], [7, 14], [8, 14]] = true := rfl
  have hr0_7 : restrictCNF [[7, 8], [7, 14], [8, 14]] 7 false = [[8], [14]] := rfl
  have hr1_7 : restrictCNF [[7, 8], [7, 14], [8, 14]] 7 true = [[8, 14]] := rfl
  have hr0_8 : restrictCNF [[7, 8], [7, 14], [8, 14]] 8 false = [[7], [14]] := rfl
  have hn0_8 : isNormCNF [[7], [14]] = true := rfl
  have hr1_8 : restrictCNF [[7, 8], [7, 14], [8, 14]] 8 true = [[7, 14]] := rfl
  have hn1_8 : isNormCNF [[7, 14]] = true := rfl
  have hr0_14 : restrictCNF [[7, 8], [7, 14], [8, 14]] 14 false = [[7], [8]] := rfl
  have hn0_14 : isNormCNF [[7], [8]] = true := rfl
  have hr1_14 : restrictCNF [[7, 8], [7, 14], [8, 14]] 14 true = [[7, 8]] := rfl
  have hn1_14 : isNormCNF [[7, 8]] = true := rfl
  cnf_first_gate (vs := [7, 8, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_18) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_18) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_20) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_20)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_18) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_18) (fg_km1_d2 hn hn0_14 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_20) (fg_km1_d2 hn hn1_14 hr1_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_20)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_22) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_22) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_24) (fg_km1_d2 hn hn1_14 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_24)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩

theorem s_K5_p_26 : FcLB (evalCNF [[7, 8], [7, 14], [8, 11, 14]]) 5 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_25

theorem s_K5_p_27 : FcLB (evalCNF [[7, 8], [7, 10, 14], [8, 11, 14]]) 6 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_26

theorem s_K5_p_28 : FcLB (evalCNF [[7, 8], [7, 10, 14], [8, 11, 13, 14]]) 7 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_27

theorem s_K5_p_29 : FcLB (evalCNF [[7], [9, 11], [9, 13], [11, 13, 14]]) 6 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9

theorem s_K5_p_30 : FcLB (evalCNF [[9, 11], [9, 13], [8, 11, 13]]) 5 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8

theorem s_K5_p_31 : FcLB (evalCNF [[9, 11], [9, 13], [8, 11, 13, 14]]) 6 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_30

theorem s_K5_p_32 : FcLB (evalCNF [[7, 8], [7, 14], [8, 11, 13, 14]]) 6 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_26

theorem s_K5_p_33 : FcLB (evalCNF [[7, 8], [7, 14], [8, 13, 14]]) 5 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_25

theorem s_K5_p_34 : FcLB (evalCNF [[9], [7, 8], [7, 14], [8, 13, 14]]) 6 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_33

theorem s_K5_p_35 : FcLB (evalCNF [[9], [7, 8], [7, 14], [8, 11, 14]]) 6 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_26

theorem s_K5_p_36 : FcLB (evalCNF [[7], [9, 11], [9, 13], [8, 11, 13]]) 6 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_30

theorem s_K5_p_37 : FcLB (evalCNF [[7, 8], [7, 14], [9, 11], [9, 13], [8, 11, 13, 14]]) 8 :=
  have hn : isNormCNF [[7, 8], [7, 14], [9, 11], [9, 13], [8, 11, 13, 14]] = true := rfl
  have hr0_7 : restrictCNF [[7, 8], [7, 14], [9, 11], [9, 13], [8, 11, 13, 14]] 7 false = [[8], [14], [9, 11], [9, 13]] := rfl
  have hn0_7 : isNormCNF [[8], [14], [9, 11], [9, 13]] = true := rfl
  have hr1_7 : restrictCNF [[7, 8], [7, 14], [9, 11], [9, 13], [8, 11, 13, 14]] 7 true = [[9, 11], [9, 13], [8, 11, 13, 14]] := rfl
  have hr0_8 : restrictCNF [[7, 8], [7, 14], [9, 11], [9, 13], [8, 11, 13, 14]] 8 false = [[7], [9, 11], [9, 13], [11, 13, 14]] := rfl
  have hn0_8 : isNormCNF [[7], [9, 11], [9, 13], [11, 13, 14]] = true := rfl
  have hr1_8 : restrictCNF [[7, 8], [7, 14], [9, 11], [9, 13], [8, 11, 13, 14]] 8 true = [[7, 14], [9, 11], [9, 13]] := rfl
  have hn1_8 : isNormCNF [[7, 14], [9, 11], [9, 13]] = true := rfl
  have hr0_9 : restrictCNF [[7, 8], [7, 14], [9, 11], [9, 13], [8, 11, 13, 14]] 9 false = [[11], [13], [7, 8], [7, 14]] := rfl
  have hn0_9 : isNormCNF [[11], [13], [7, 8], [7, 14]] = true := rfl
  have hr1_9 : restrictCNF [[7, 8], [7, 14], [9, 11], [9, 13], [8, 11, 13, 14]] 9 true = [[7, 8], [7, 14], [8, 11, 13, 14]] := rfl
  have hn1_9 : isNormCNF [[7, 8], [7, 14], [8, 11, 13, 14]] = true := rfl
  have hr0_11 : restrictCNF [[7, 8], [7, 14], [9, 11], [9, 13], [8, 11, 13, 14]] 11 false = [[9], [7, 8], [7, 14], [8, 13, 14]] := rfl
  have hn0_11 : isNormCNF [[9], [7, 8], [7, 14], [8, 13, 14]] = true := rfl
  have hr1_11 : restrictCNF [[7, 8], [7, 14], [9, 11], [9, 13], [8, 11, 13, 14]] 11 true = [[7, 8], [7, 14], [9, 13]] := rfl
  have hn1_11 : isNormCNF [[7, 8], [7, 14], [9, 13]] = true := rfl
  have hr0_13 : restrictCNF [[7, 8], [7, 14], [9, 11], [9, 13], [8, 11, 13, 14]] 13 false = [[9], [7, 8], [7, 14], [8, 11, 14]] := rfl
  have hn0_13 : isNormCNF [[9], [7, 8], [7, 14], [8, 11, 14]] = true := rfl
  have hr1_13 : restrictCNF [[7, 8], [7, 14], [9, 11], [9, 13], [8, 11, 13, 14]] 13 true = [[7, 8], [7, 14], [9, 11]] := rfl
  have hn1_13 : isNormCNF [[7, 8], [7, 14], [9, 11]] = true := rfl
  have hr0_14 : restrictCNF [[7, 8], [7, 14], [9, 11], [9, 13], [8, 11, 13, 14]] 14 false = [[7], [9, 11], [9, 13], [8, 11, 13]] := rfl
  have hn0_14 : isNormCNF [[7], [9, 11], [9, 13], [8, 11, 13]] = true := rfl
  have hr1_14 : restrictCNF [[7, 8], [7, 14], [9, 11], [9, 13], [8, 11, 13, 14]] 14 true = [[7, 8], [9, 11], [9, 13]] := rfl
  have hn1_14 : isNormCNF [[7, 8], [9, 11], [9, 13]] = true := rfl
  cnf_first_gate (vs := [7, 8, 9, 11, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_29) (fg_km3 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_31) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_31) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_31)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_31) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_32) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_31) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_31)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_34) (fg_km3 hn hn1_11 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_31) (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_31) (fg_km1_d2 hn hn1_11 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_31)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_35) (fg_km3 hn hn1_13 hr1_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_31) (fg_km1_d2 hn hn0_13 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_31) (fg_km1_d2 hn hn1_13 hr1_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_31)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_36) (fg_km3 hn hn1_14 hr1_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_31) (fg_km1_d2 hn hn0_14 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_31) (fg_km1_d2 hn hn1_14 hr1_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_31)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_29) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_29) (fg_km3 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_29) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_32)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_29) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_29) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_34) (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_29)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_29) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_29) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_35) (fg_km3 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_29)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_29) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_29) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_36) (fg_km3 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_29)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_34) (fg_km3 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_32) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_32) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_32)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_35) (fg_km3 hn hn1_13 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_32) (fg_km1_d2 hn hn0_13 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_32) (fg_km1_d2 hn hn1_13 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_32)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_36) (fg_km3 hn hn1_14 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_32) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_32) (fg_km1_d2 hn hn1_14 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_32)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_34) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_34) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_35) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_34)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_34) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_34) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_36) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_34)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_35) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_35) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_36) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_35)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_K5_p_38 : FcLB (evalCNF [[10], [9, 13]]) 2 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7

theorem s_K5_p_39 : FcLB (evalCNF [[8], [10], [9, 13]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_38

theorem s_K5_p_40 : FcLB (evalCNF [[8, 13], [9, 10], [9, 13]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_41 : FcLB (evalCNF [[7, 10], [9, 10], [9, 13]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_42 : FcLB (evalCNF [[7, 8], [7, 10], [8, 13]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_43 : FcLB (evalCNF [[7, 8], [8, 13], [9, 13]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_44 : FcLB (evalCNF [[7, 8], [7, 10], [9, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_45 : FcLB (evalCNF [[9]]) 0 :=
  cnf_triv [[9]]

theorem s_K5_p_46 : FcLB (evalCNF [[9, 10]]) 1 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_45

theorem s_K5_p_47 : FcLB (evalCNF [[13], [9, 10]]) 2 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_46

theorem s_K5_p_48 : FcLB (evalCNF [[7], [13], [9, 10]]) 3 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_47

theorem s_K5_p_49 : FcLB (evalCNF [[7]]) 0 :=
  cnf_triv [[7]]

theorem s_K5_p_50 : FcLB (evalCNF [[7, 8]]) 1 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_49

theorem s_K5_p_51 : FcLB (evalCNF [[13], [7, 8]]) 2 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_50

theorem s_K5_p_52 : FcLB (evalCNF [[10], [13], [7, 8]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_51

theorem s_K5_p_53 : FcLB (evalCNF [[8]]) 0 :=
  cnf_triv [[8]]

theorem s_K5_p_54 : FcLB (evalCNF [[8, 13]]) 1 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_53

theorem s_K5_p_55 : FcLB (evalCNF [[9], [8, 13]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_54

theorem s_K5_p_56 : FcLB (evalCNF [[7], [9], [8, 13]]) 3 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_55

theorem s_K5_p_57 : FcLB (evalCNF [[7, 8], [7, 10], [8, 13], [9, 10], [9, 13]]) 7 :=
  have hn : isNormCNF [[7, 8], [7, 10], [8, 13], [9, 10], [9, 13]] = true := rfl
  have hr0_7 : restrictCNF [[7, 8], [7, 10], [8, 13], [9, 10], [9, 13]] 7 false = [[8], [10], [9, 13]] := rfl
  have hn0_7 : isNormCNF [[8], [10], [9, 13]] = true := rfl
  have hr1_7 : restrictCNF [[7, 8], [7, 10], [8, 13], [9, 10], [9, 13]] 7 true = [[8, 13], [9, 10], [9, 13]] := rfl
  have hr0_8 : restrictCNF [[7, 8], [7, 10], [8, 13], [9, 10], [9, 13]] 8 false = [[7], [13], [9, 10]] := rfl
  have hn0_8 : isNormCNF [[7], [13], [9, 10]] = true := rfl
  have hr1_8 : restrictCNF [[7, 8], [7, 10], [8, 13], [9, 10], [9, 13]] 8 true = [[7, 10], [9, 10], [9, 13]] := rfl
  have hn1_8 : isNormCNF [[7, 10], [9, 10], [9, 13]] = true := rfl
  have hr0_9 : restrictCNF [[7, 8], [7, 10], [8, 13], [9, 10], [9, 13]] 9 false = [[10], [13], [7, 8]] := rfl
  have hn0_9 : isNormCNF [[10], [13], [7, 8]] = true := rfl
  have hr1_9 : restrictCNF [[7, 8], [7, 10], [8, 13], [9, 10], [9, 13]] 9 true = [[7, 8], [7, 10], [8, 13]] := rfl
  have hn1_9 : isNormCNF [[7, 8], [7, 10], [8, 13]] = true := rfl
  have hr0_10 : restrictCNF [[7, 8], [7, 10], [8, 13], [9, 10], [9, 13]] 10 false = [[7], [9], [8, 13]] := rfl
  have hn0_10 : isNormCNF [[7], [9], [8, 13]] = true := rfl
  have hr1_10 : restrictCNF [[7, 8], [7, 10], [8, 13], [9, 10], [9, 13]] 10 true = [[7, 8], [8, 13], [9, 13]] := rfl
  have hn1_10 : isNormCNF [[7, 8], [8, 13], [9, 13]] = true := rfl
  have hr0_13 : restrictCNF [[7, 8], [7, 10], [8, 13], [9, 10], [9, 13]] 13 false = [[8], [9], [7, 10]] := rfl
  have hn0_13 : isNormCNF [[8], [9], [7, 10]] = true := rfl
  have hr1_13 : restrictCNF [[7, 8], [7, 10], [8, 13], [9, 10], [9, 13]] 13 true = [[7, 8], [7, 10], [9, 10]] := rfl
  have hn1_13 : isNormCNF [[7, 8], [7, 10], [9, 10]] = true := rfl
  cnf_first_gate (vs := [7, 8, 9, 10, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_39 rfl (le_of_ble rfl) s_K5_p_40) (fg_km2_d2 hn hn0_7 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_41) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_40) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_40)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_39 rfl (le_of_ble rfl) s_K5_p_40) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_42) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_40) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_40)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_39 rfl (le_of_ble rfl) s_K5_p_40) (fg_km2_d2 hn hn0_7 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_43) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_40) (fg_km1_d2 hn hn1_10 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_40)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_39 rfl (le_of_ble rfl) s_K5_p_40) (fg_km2_d2 hn hn0_7 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_44) (fg_km1_d2 hn hn0_13 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_40) (fg_km1_d2 hn hn1_13 hr1_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_40)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_48 rfl (le_of_ble rfl) s_K5_p_41) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_42) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_41) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_41)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_48 rfl (le_of_ble rfl) s_K5_p_41) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_43) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_41) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_41)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_48 rfl (le_of_ble rfl) s_K5_p_41) (fg_km2_d2 hn hn0_8 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_44) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_41) (fg_km1_d2 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_41)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_52 rfl (le_of_ble rfl) s_K5_p_42) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_43) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_42) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_42)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_52 rfl (le_of_ble rfl) s_K5_p_42) (fg_km2_d2 hn hn0_9 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_44) (fg_km1_d2 hn hn0_13 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_42) (fg_km1_d2 hn hn1_13 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_42)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_56 rfl (le_of_ble rfl) s_K5_p_43) (fg_km2_d2 hn hn0_10 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_44) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_43) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_43)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_K5_p_58 : FcLB (evalCNF [[7, 8], [9, 10], [9, 13], [7, 10, 14], [8, 13, 14]]) 8 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_57

theorem s_K5_p_59 : FcLB (evalCNF [[9], [7, 8], [7, 10, 14], [8, 11, 14]]) 7 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_27

theorem s_K5_p_60 : FcLB (evalCNF [[7, 8], [7, 10], [9, 13], [8, 11, 13], [9, 10, 11]]) 8 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_57

theorem s_K5_p_61 : FcLB (evalCNF [[7, 10], [9, 13], [9, 10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_62 : FcLB (evalCNF [[9, 13], [7, 10, 14], [9, 10, 11]]) 6 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_61

theorem s_K5_p_63 : FcLB (evalCNF [[7, 8], [10, 11], [7, 10, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_64 : FcLB (evalCNF [[13], [7, 8], [10, 11], [7, 10, 14]]) 6 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_63

theorem s_K5_p_65 : FcLB (evalCNF [[7, 8], [9, 13], [7, 10, 14], [9, 10, 11], [8, 11, 13, 14]]) 10 :=
  have hn : isNormCNF [[7, 8], [9, 13], [7, 10, 14], [9, 10, 11], [8, 11, 13, 14]] = true := rfl
  have hr0_7 : restrictCNF [[7, 8], [9, 13], [7, 10, 14], [9, 10, 11], [8, 11, 13, 14]] 7 false = [[8], [9, 13], [10, 14], [9, 10, 11]] := rfl
  have hn0_7 : isNormCNF [[8], [9, 13], [10, 14], [9, 10, 11]] = true := rfl
  have hr1_7 : restrictCNF [[7, 8], [9, 13], [7, 10, 14], [9, 10, 11], [8, 11, 13, 14]] 7 true = [[9, 13], [9, 10, 11], [8, 11, 13, 14]] := rfl
  have hr0_8 : restrictCNF [[7, 8], [9, 13], [7, 10, 14], [9, 10, 11], [8, 11, 13, 14]] 8 false = [[7], [9, 13], [9, 10, 11], [11, 13, 14]] := rfl
  have hn0_8 : isNormCNF [[7], [9, 13], [9, 10, 11], [11, 13, 14]] = true := rfl
  have hr1_8 : restrictCNF [[7, 8], [9, 13], [7, 10, 14], [9, 10, 11], [8, 11, 13, 14]] 8 true = [[9, 13], [7, 10, 14], [9, 10, 11]] := rfl
  have hn1_8 : isNormCNF [[9, 13], [7, 10, 14], [9, 10, 11]] = true := rfl
  have hr0_9 : restrictCNF [[7, 8], [9, 13], [7, 10, 14], [9, 10, 11], [8, 11, 13, 14]] 9 false = [[13], [7, 8], [10, 11], [7, 10, 14]] := rfl
  have hn0_9 : isNormCNF [[13], [7, 8], [10, 11], [7, 10, 14]] = true := rfl
  have hr1_9 : restrictCNF [[7, 8], [9, 13], [7, 10, 14], [9, 10, 11], [8, 11, 13, 14]] 9 true = [[7, 8], [7, 10, 14], [8, 11, 13, 14]] := rfl
  have hn1_9 : isNormCNF [[7, 8], [7, 10, 14], [8, 11, 13, 14]] = true := rfl
  have hr0_10 : restrictCNF [[7, 8], [9, 13], [7, 10, 14], [9, 10, 11], [8, 11, 13, 14]] 10 false = [[7, 8], [7, 14], [9, 11], [9, 13], [8, 11, 13, 14]] := rfl
  have hn0_10 : isNormCNF [[7, 8], [7, 14], [9, 11], [9, 13], [8, 11, 13, 14]] = true := rfl
  have hr1_10 : restrictCNF [[7, 8], [9, 13], [7, 10, 14], [9, 10, 11], [8, 11, 13, 14]] 10 true = [[7, 8], [9, 13], [8, 11, 13, 14]] := rfl
  have hn1_10 : isNormCNF [[7, 8], [9, 13], [8, 11, 13, 14]] = true := rfl
  have hr0_11 : restrictCNF [[7, 8], [9, 13], [7, 10, 14], [9, 10, 11], [8, 11, 13, 14]] 11 false = [[7, 8], [9, 10], [9, 13], [7, 10, 14], [8, 13, 14]] := rfl
  have hn0_11 : isNormCNF [[7, 8], [9, 10], [9, 13], [7, 10, 14], [8, 13, 14]] = true := rfl
  have hr1_11 : restrictCNF [[7, 8], [9, 13], [7, 10, 14], [9, 10, 11], [8, 11, 13, 14]] 11 true = [[7, 8], [9, 13], [7, 10, 14]] := rfl
  have hn1_11 : isNormCNF [[7, 8], [9, 13], [7, 10, 14]] = true := rfl
  have hr0_13 : restrictCNF [[7, 8], [9, 13], [7, 10, 14], [9, 10, 11], [8, 11, 13, 14]] 13 false = [[9], [7, 8], [7, 10, 14], [8, 11, 14]] := rfl
  have hn0_13 : isNormCNF [[9], [7, 8], [7, 10, 14], [8, 11, 14]] = true := rfl
  have hr1_13 : restrictCNF [[7, 8], [9, 13], [7, 10, 14], [9, 10, 11], [8, 11, 13, 14]] 13 true = [[7, 8], [7, 10, 14], [9, 10, 11]] := rfl
  have hn1_13 : isNormCNF [[7, 8], [7, 10, 14], [9, 10, 11]] = true := rfl
  have hr0_14 : restrictCNF [[7, 8], [9, 13], [7, 10, 14], [9, 10, 11], [8, 11, 13, 14]] 14 false = [[7, 8], [7, 10], [9, 13], [8, 11, 13], [9, 10, 11]] := rfl
  have hn0_14 : isNormCNF [[7, 8], [7, 10], [9, 13], [8, 11, 13], [9, 10, 11]] = true := rfl
  have hr1_14 : restrictCNF [[7, 8], [9, 13], [7, 10, 14], [9, 10, 11], [8, 11, 13, 14]] 14 true = [[7, 8], [9, 13], [9, 10, 11]] := rfl
  have hn1_14 : isNormCNF [[7, 8], [9, 13], [9, 10, 11]] = true := rfl
  cnf_first_gate (vs := [7, 8, 9, 10, 11, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_11) (fg_km5 hn hn1_8 hr0_7 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_13 rfl (le_of_ble rfl) s_K5_p_16) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_16) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_16)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_13 rfl (le_of_ble rfl) s_K5_p_16) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_28) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_16) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_16)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_37) (fg_km4 hn hn0_7 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_37) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_16) (fg_km1_d2 hn hn1_10 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_16)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_58) (fg_km4 hn hn0_7 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_58) (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_16) (fg_km1_d2 hn hn1_11 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_16)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_59) (fg_km5 hn hn1_13 hr0_7 hr1_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_13 rfl (le_of_ble rfl) s_K5_p_16) (fg_km1_d2 hn hn0_13 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_16) (fg_km1_d2 hn hn1_13 hr1_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_16)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_60) (fg_km4 hn hn0_7 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_60) (fg_km1_d2 hn hn0_14 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_16) (fg_km1_d2 hn hn1_14 hr1_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_16)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_11) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_11) (fg_km5 hn hn0_9 hr1_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_62 rfl (le_of_ble rfl) s_K5_p_11) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_28)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_11) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_11) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_37) (fg_km4 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_37)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_11) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_11) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_58) (fg_km4 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_58)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_11) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_11) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_59) (fg_km5 hn hn1_13 hr1_8 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_62 rfl (le_of_ble rfl) s_K5_p_11)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_11) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_11) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_60) (fg_km4 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_60)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_37) (fg_km4 hn hn0_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_37) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_28) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_28)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_58) (fg_km4 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_58) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_28) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_28)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_59) (fg_km5 hn hn1_13 hr0_9 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_64 rfl (le_of_ble rfl) s_K5_p_28) (fg_km1_d2 hn hn0_13 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_28) (fg_km1_d2 hn hn1_13 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_28)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_60) (fg_km4 hn hn0_9 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_60) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_28) (fg_km1_d2 hn hn1_14 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_28)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_37) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_37) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_58) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_37)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_37) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_37) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_59) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_37)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_37) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_37) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_60) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_37)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_58) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_58) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_59) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_58)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_58) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_58) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_60) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_58)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_59) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_59) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_60) (fg_km4 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_60)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_66 : FcLB (evalCNF [[14]]) 0 :=
  cnf_triv [[14]]

theorem s_K5_p_67 : FcLB (evalCNF [[11], [14]]) 1 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_66

theorem s_K5_p_68 : FcLB (evalCNF [[11]]) 0 :=
  cnf_triv [[11]]

theorem s_K5_p_69 : FcLB (evalCNF [[11, 14]]) 1 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_68

theorem s_K5_p_70 : FcLB (evalCNF [[14]]) 0 :=
  cnf_triv [[14]]

theorem s_K5_p_71 : FcLB (evalCNF [[10], [14]]) 1 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_70

theorem s_K5_p_72 : FcLB (evalCNF [[10]]) 0 :=
  cnf_triv [[10]]

theorem s_K5_p_73 : FcLB (evalCNF [[10, 14]]) 1 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_72

theorem s_K5_p_74 : FcLB (evalCNF [[10, 11], [10, 14], [11, 14]]) 4 :=
  have hn : isNormCNF [[10, 11], [10, 14], [11, 14]] = true := rfl
  have hr0_10 : restrictCNF [[10, 11], [10, 14], [11, 14]] 10 false = [[11], [14]] := rfl
  have hr1_10 : restrictCNF [[10, 11], [10, 14], [11, 14]] 10 true = [[11, 14]] := rfl
  have hr0_11 : restrictCNF [[10, 11], [10, 14], [11, 14]] 11 false = [[10], [14]] := rfl
  have hn0_11 : isNormCNF [[10], [14]] = true := rfl
  have hr1_11 : restrictCNF [[10, 11], [10, 14], [11, 14]] 11 true = [[10, 14]] := rfl
  have hn1_11 : isNormCNF [[10, 14]] = true := rfl
  have hr0_14 : restrictCNF [[10, 11], [10, 14], [11, 14]] 14 false = [[10], [11]] := rfl
  have hn0_14 : isNormCNF [[10], [11]] = true := rfl
  have hr1_14 : restrictCNF [[10, 11], [10, 14], [11, 14]] 14 true = [[10, 11]] := rfl
  have hn1_14 : isNormCNF [[10, 11]] = true := rfl
  cnf_first_gate (vs := [10, 11, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_67) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_67) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_69) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_69)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_67) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_67) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_69) (fg_km1_d2 hn hn1_14 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_69)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_71) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_71) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_73) (fg_km1_d2 hn hn1_14 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_73)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩

theorem s_K5_p_75 : FcLB (evalCNF [[10, 11], [10, 14], [11, 13, 14]]) 5 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_74

theorem s_K5_p_76 : FcLB (evalCNF [[10, 14], [9, 10, 11], [11, 13, 14]]) 6 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_75

theorem s_K5_p_77 : FcLB (evalCNF [[6], [10, 14], [9, 10, 11], [11, 13, 14]]) 7 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_76

theorem s_K5_p_78 : FcLB (evalCNF [[10, 14], [11, 14], [9, 10, 11]]) 5 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_74

theorem s_K5_p_79 : FcLB (evalCNF [[10, 14], [8, 11, 14], [9, 10, 11]]) 6 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_78

theorem s_K5_p_80 : FcLB (evalCNF [[10, 14], [9, 10, 11], [8, 11, 13, 14]]) 7 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_79

theorem s_K5_p_81 : FcLB (evalCNF [[6], [10, 11], [10, 14], [11, 13, 14]]) 6 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_75

theorem s_K5_p_82 : FcLB (evalCNF [[10, 11], [10, 14], [8, 11, 14]]) 5 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_74

theorem s_K5_p_83 : FcLB (evalCNF [[10, 11], [10, 14], [8, 11, 13, 14]]) 6 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_82

theorem s_K5_p_84 : FcLB (evalCNF [[13]]) 0 :=
  cnf_triv [[13]]

theorem s_K5_p_85 : FcLB (evalCNF [[8], [13]]) 1 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_84

theorem s_K5_p_86 : FcLB (evalCNF [[13]]) 0 :=
  cnf_triv [[13]]

theorem s_K5_p_87 : FcLB (evalCNF [[6], [13]]) 1 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_86

theorem s_K5_p_88 : FcLB (evalCNF [[6]]) 0 :=
  cnf_triv [[6]]

theorem s_K5_p_89 : FcLB (evalCNF [[6, 13]]) 1 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_88

theorem s_K5_p_90 : FcLB (evalCNF [[6, 8], [6, 13], [8, 13]]) 4 :=
  have hn : isNormCNF [[6, 8], [6, 13], [8, 13]] = true := rfl
  have hr0_6 : restrictCNF [[6, 8], [6, 13], [8, 13]] 6 false = [[8], [13]] := rfl
  have hr1_6 : restrictCNF [[6, 8], [6, 13], [8, 13]] 6 true = [[8, 13]] := rfl
  have hr0_8 : restrictCNF [[6, 8], [6, 13], [8, 13]] 8 false = [[6], [13]] := rfl
  have hn0_8 : isNormCNF [[6], [13]] = true := rfl
  have hr1_8 : restrictCNF [[6, 8], [6, 13], [8, 13]] 8 true = [[6, 13]] := rfl
  have hn1_8 : isNormCNF [[6, 13]] = true := rfl
  have hr0_13 : restrictCNF [[6, 8], [6, 13], [8, 13]] 13 false = [[6], [8]] := rfl
  have hn0_13 : isNormCNF [[6], [8]] = true := rfl
  have hr1_13 : restrictCNF [[6, 8], [6, 13], [8, 13]] 13 true = [[6, 8]] := rfl
  have hn1_13 : isNormCNF [[6, 8]] = true := rfl
  cnf_first_gate (vs := [6, 8, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_85) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_85) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_54) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_54)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_85) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_85) (fg_km1_d2 hn hn0_13 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_54) (fg_km1_d2 hn hn1_13 hr1_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_54)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_87) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_87) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_89) (fg_km1_d2 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_89)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩

theorem s_K5_p_91 : FcLB (evalCNF [[6, 8], [6, 13], [8, 11, 13]]) 5 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_90

theorem s_K5_p_92 : FcLB (evalCNF [[6, 8], [6, 13], [8, 11, 13, 14]]) 6 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_91

theorem s_K5_p_93 : FcLB (evalCNF [[6, 8], [6, 13], [8, 13, 14]]) 5 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_90

theorem s_K5_p_94 : FcLB (evalCNF [[10], [6, 8], [6, 13], [8, 13, 14]]) 6 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_93

theorem s_K5_p_95 : FcLB (evalCNF [[6], [10, 11], [10, 14], [8, 11, 14]]) 6 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_82

theorem s_K5_p_96 : FcLB (evalCNF [[10], [6, 8], [6, 13], [8, 11, 13]]) 6 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_91

theorem s_K5_p_97 : FcLB (evalCNF [[6, 8], [6, 13], [10, 11], [10, 14], [8, 11, 13, 14]]) 8 :=
  have hn : isNormCNF [[6, 8], [6, 13], [10, 11], [10, 14], [8, 11, 13, 14]] = true := rfl
  have hr0_6 : restrictCNF [[6, 8], [6, 13], [10, 11], [10, 14], [8, 11, 13, 14]] 6 false = [[8], [13], [10, 11], [10, 14]] := rfl
  have hn0_6 : isNormCNF [[8], [13], [10, 11], [10, 14]] = true := rfl
  have hr1_6 : restrictCNF [[6, 8], [6, 13], [10, 11], [10, 14], [8, 11, 13, 14]] 6 true = [[10, 11], [10, 14], [8, 11, 13, 14]] := rfl
  have hr0_8 : restrictCNF [[6, 8], [6, 13], [10, 11], [10, 14], [8, 11, 13, 14]] 8 false = [[6], [10, 11], [10, 14], [11, 13, 14]] := rfl
  have hn0_8 : isNormCNF [[6], [10, 11], [10, 14], [11, 13, 14]] = true := rfl
  have hr1_8 : restrictCNF [[6, 8], [6, 13], [10, 11], [10, 14], [8, 11, 13, 14]] 8 true = [[6, 13], [10, 11], [10, 14]] := rfl
  have hn1_8 : isNormCNF [[6, 13], [10, 11], [10, 14]] = true := rfl
  have hr0_10 : restrictCNF [[6, 8], [6, 13], [10, 11], [10, 14], [8, 11, 13, 14]] 10 false = [[11], [14], [6, 8], [6, 13]] := rfl
  have hn0_10 : isNormCNF [[11], [14], [6, 8], [6, 13]] = true := rfl
  have hr1_10 : restrictCNF [[6, 8], [6, 13], [10, 11], [10, 14], [8, 11, 13, 14]] 10 true = [[6, 8], [6, 13], [8, 11, 13, 14]] := rfl
  have hn1_10 : isNormCNF [[6, 8], [6, 13], [8, 11, 13, 14]] = true := rfl
  have hr0_11 : restrictCNF [[6, 8], [6, 13], [10, 11], [10, 14], [8, 11, 13, 14]] 11 false = [[10], [6, 8], [6, 13], [8, 13, 14]] := rfl
  have hn0_11 : isNormCNF [[10], [6, 8], [6, 13], [8, 13, 14]] = true := rfl
  have hr1_11 : restrictCNF [[6, 8], [6, 13], [10, 11], [10, 14], [8, 11, 13, 14]] 11 true = [[6, 8], [6, 13], [10, 14]] := rfl
  have hn1_11 : isNormCNF [[6, 8], [6, 13], [10, 14]] = true := rfl
  have hr0_13 : restrictCNF [[6, 8], [6, 13], [10, 11], [10, 14], [8, 11, 13, 14]] 13 false = [[6], [10, 11], [10, 14], [8, 11, 14]] := rfl
  have hn0_13 : isNormCNF [[6], [10, 11], [10, 14], [8, 11, 14]] = true := rfl
  have hr1_13 : restrictCNF [[6, 8], [6, 13], [10, 11], [10, 14], [8, 11, 13, 14]] 13 true = [[6, 8], [10, 11], [10, 14]] := rfl
  have hn1_13 : isNormCNF [[6, 8], [10, 11], [10, 14]] = true := rfl
  have hr0_14 : restrictCNF [[6, 8], [6, 13], [10, 11], [10, 14], [8, 11, 13, 14]] 14 false = [[10], [6, 8], [6, 13], [8, 11, 13]] := rfl
  have hn0_14 : isNormCNF [[10], [6, 8], [6, 13], [8, 11, 13]] = true := rfl
  have hr1_14 : restrictCNF [[6, 8], [6, 13], [10, 11], [10, 14], [8, 11, 13, 14]] 14 true = [[6, 8], [6, 13], [10, 11]] := rfl
  have hn1_14 : isNormCNF [[6, 8], [6, 13], [10, 11]] = true := rfl
  cnf_first_gate (vs := [6, 8, 10, 11, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_81) (fg_km3 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_83) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_83) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_83)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_83) (fg_km2_d2 hn hn0_6 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_92) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_83) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_83)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_94) (fg_km3 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_83) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_83) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_83)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_95) (fg_km3 hn hn1_13 hr1_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_83) (fg_km1_d2 hn hn0_13 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_83) (fg_km1_d2 hn hn1_13 hr1_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_83)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_96) (fg_km3 hn hn1_14 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_83) (fg_km1_d2 hn hn0_14 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_83) (fg_km1_d2 hn hn1_14 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_83)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_81) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_81) (fg_km3 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_81) (fg_km2_d2 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_92)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_81) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_81) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_94) (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_81)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_81) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_81) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_95) (fg_km3 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_81)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_81) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_81) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_96) (fg_km3 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_81)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_94) (fg_km3 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_92) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_92) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_92)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_95) (fg_km3 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_92) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_92) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_92)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_96) (fg_km3 hn hn1_14 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_92) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_92) (fg_km1_d2 hn hn1_14 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_92)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_94) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_94) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_95) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_94)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_94) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_94) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_96) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_94)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_95) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_95) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_96) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_95)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_K5_p_98 : FcLB (evalCNF [[6, 8], [6, 9, 13], [8, 11, 13]]) 6 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_91

theorem s_K5_p_99 : FcLB (evalCNF [[6, 8], [6, 9, 13], [8, 11, 13, 14]]) 7 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_98

theorem s_K5_p_100 : FcLB (evalCNF [[9], [10, 14]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_73

theorem s_K5_p_101 : FcLB (evalCNF [[8], [9], [10, 14]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_100

theorem s_K5_p_102 : FcLB (evalCNF [[8, 14], [9, 10], [10, 14]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_103 : FcLB (evalCNF [[6, 9], [9, 10], [10, 14]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_104 : FcLB (evalCNF [[6, 8], [8, 14], [10, 14]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_105 : FcLB (evalCNF [[6, 8], [6, 9], [8, 14]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_106 : FcLB (evalCNF [[6, 8], [6, 9], [9, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_107 : FcLB (evalCNF [[14], [9, 10]]) 2 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_46

theorem s_K5_p_108 : FcLB (evalCNF [[6], [14], [9, 10]]) 3 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_107

theorem s_K5_p_109 : FcLB (evalCNF [[10], [8, 14]]) 2 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_20

theorem s_K5_p_110 : FcLB (evalCNF [[6], [10], [8, 14]]) 3 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_109

theorem s_K5_p_111 : FcLB (evalCNF [[6]]) 0 :=
  cnf_triv [[6]]

theorem s_K5_p_112 : FcLB (evalCNF [[6, 8]]) 1 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_111

theorem s_K5_p_113 : FcLB (evalCNF [[14], [6, 8]]) 2 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_112

theorem s_K5_p_114 : FcLB (evalCNF [[9], [14], [6, 8]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_113

theorem s_K5_p_115 : FcLB (evalCNF [[6, 8], [6, 9], [8, 14], [9, 10], [10, 14]]) 7 :=
  have hn : isNormCNF [[6, 8], [6, 9], [8, 14], [9, 10], [10, 14]] = true := rfl
  have hr0_6 : restrictCNF [[6, 8], [6, 9], [8, 14], [9, 10], [10, 14]] 6 false = [[8], [9], [10, 14]] := rfl
  have hn0_6 : isNormCNF [[8], [9], [10, 14]] = true := rfl
  have hr1_6 : restrictCNF [[6, 8], [6, 9], [8, 14], [9, 10], [10, 14]] 6 true = [[8, 14], [9, 10], [10, 14]] := rfl
  have hr0_8 : restrictCNF [[6, 8], [6, 9], [8, 14], [9, 10], [10, 14]] 8 false = [[6], [14], [9, 10]] := rfl
  have hn0_8 : isNormCNF [[6], [14], [9, 10]] = true := rfl
  have hr1_8 : restrictCNF [[6, 8], [6, 9], [8, 14], [9, 10], [10, 14]] 8 true = [[6, 9], [9, 10], [10, 14]] := rfl
  have hn1_8 : isNormCNF [[6, 9], [9, 10], [10, 14]] = true := rfl
  have hr0_9 : restrictCNF [[6, 8], [6, 9], [8, 14], [9, 10], [10, 14]] 9 false = [[6], [10], [8, 14]] := rfl
  have hn0_9 : isNormCNF [[6], [10], [8, 14]] = true := rfl
  have hr1_9 : restrictCNF [[6, 8], [6, 9], [8, 14], [9, 10], [10, 14]] 9 true = [[6, 8], [8, 14], [10, 14]] := rfl
  have hn1_9 : isNormCNF [[6, 8], [8, 14], [10, 14]] = true := rfl
  have hr0_10 : restrictCNF [[6, 8], [6, 9], [8, 14], [9, 10], [10, 14]] 10 false = [[9], [14], [6, 8]] := rfl
  have hn0_10 : isNormCNF [[9], [14], [6, 8]] = true := rfl
  have hr1_10 : restrictCNF [[6, 8], [6, 9], [8, 14], [9, 10], [10, 14]] 10 true = [[6, 8], [6, 9], [8, 14]] := rfl
  have hn1_10 : isNormCNF [[6, 8], [6, 9], [8, 14]] = true := rfl
  have hr0_14 : restrictCNF [[6, 8], [6, 9], [8, 14], [9, 10], [10, 14]] 14 false = [[8], [10], [6, 9]] := rfl
  have hn0_14 : isNormCNF [[8], [10], [6, 9]] = true := rfl
  have hr1_14 : restrictCNF [[6, 8], [6, 9], [8, 14], [9, 10], [10, 14]] 14 true = [[6, 8], [6, 9], [9, 10]] := rfl
  have hn1_14 : isNormCNF [[6, 8], [6, 9], [9, 10]] = true := rfl
  cnf_first_gate (vs := [6, 8, 9, 10, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_101 rfl (le_of_ble rfl) s_K5_p_102) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_103) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_102) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_102)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_101 rfl (le_of_ble rfl) s_K5_p_102) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_104) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_102) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_102)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_101 rfl (le_of_ble rfl) s_K5_p_102) (fg_km2_d2 hn hn0_6 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_105) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_102) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_102)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_101 rfl (le_of_ble rfl) s_K5_p_102) (fg_km2_d2 hn hn0_6 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_106) (fg_km1_d2 hn hn0_14 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_102) (fg_km1_d2 hn hn1_14 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_102)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_108 rfl (le_of_ble rfl) s_K5_p_103) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_104) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_103) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_103)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_108 rfl (le_of_ble rfl) s_K5_p_103) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_105) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_103) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_103)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_108 rfl (le_of_ble rfl) s_K5_p_103) (fg_km2_d2 hn hn0_8 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_106) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_103) (fg_km1_d2 hn hn1_14 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_103)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_110 rfl (le_of_ble rfl) s_K5_p_104) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_105) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_104) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_104)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_110 rfl (le_of_ble rfl) s_K5_p_104) (fg_km2_d2 hn hn0_9 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_106) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_104) (fg_km1_d2 hn hn1_14 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_104)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_114 rfl (le_of_ble rfl) s_K5_p_105) (fg_km2_d2 hn hn0_10 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_106) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_105) (fg_km1_d2 hn hn1_14 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_105)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_K5_p_116 : FcLB (evalCNF [[6, 8], [9, 10], [10, 14], [6, 9, 13], [8, 13, 14]]) 8 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_115

theorem s_K5_p_117 : FcLB (evalCNF [[6, 8], [6, 9], [10, 14], [8, 11, 14], [9, 10, 11]]) 8 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_115

theorem s_K5_p_118 : FcLB (evalCNF [[10], [6, 8], [6, 9, 13], [8, 11, 13]]) 7 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_98

theorem s_K5_p_119 : FcLB (evalCNF [[6, 9], [10, 14], [9, 10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_120 : FcLB (evalCNF [[10, 14], [6, 9, 13], [9, 10, 11]]) 6 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_119

theorem s_K5_p_121 : FcLB (evalCNF [[6, 8], [9, 11], [6, 9, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_122 : FcLB (evalCNF [[14], [6, 8], [9, 11], [6, 9, 13]]) 6 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_121

theorem s_K5_p_123 : FcLB (evalCNF [[6, 8], [10, 14], [6, 9, 13], [9, 10, 11], [8, 11, 13, 14]]) 10 :=
  have hn : isNormCNF [[6, 8], [10, 14], [6, 9, 13], [9, 10, 11], [8, 11, 13, 14]] = true := rfl
  have hr0_6 : restrictCNF [[6, 8], [10, 14], [6, 9, 13], [9, 10, 11], [8, 11, 13, 14]] 6 false = [[8], [9, 13], [10, 14], [9, 10, 11]] := rfl
  have hn0_6 : isNormCNF [[8], [9, 13], [10, 14], [9, 10, 11]] = true := rfl
  have hr1_6 : restrictCNF [[6, 8], [10, 14], [6, 9, 13], [9, 10, 11], [8, 11, 13, 14]] 6 true = [[10, 14], [9, 10, 11], [8, 11, 13, 14]] := rfl
  have hr0_8 : restrictCNF [[6, 8], [10, 14], [6, 9, 13], [9, 10, 11], [8, 11, 13, 14]] 8 false = [[6], [10, 14], [9, 10, 11], [11, 13, 14]] := rfl
  have hn0_8 : isNormCNF [[6], [10, 14], [9, 10, 11], [11, 13, 14]] = true := rfl
  have hr1_8 : restrictCNF [[6, 8], [10, 14], [6, 9, 13], [9, 10, 11], [8, 11, 13, 14]] 8 true = [[10, 14], [6, 9, 13], [9, 10, 11]] := rfl
  have hn1_8 : isNormCNF [[10, 14], [6, 9, 13], [9, 10, 11]] = true := rfl
  have hr0_9 : restrictCNF [[6, 8], [10, 14], [6, 9, 13], [9, 10, 11], [8, 11, 13, 14]] 9 false = [[6, 8], [6, 13], [10, 11], [10, 14], [8, 11, 13, 14]] := rfl
  have hn0_9 : isNormCNF [[6, 8], [6, 13], [10, 11], [10, 14], [8, 11, 13, 14]] = true := rfl
  have hr1_9 : restrictCNF [[6, 8], [10, 14], [6, 9, 13], [9, 10, 11], [8, 11, 13, 14]] 9 true = [[6, 8], [10, 14], [8, 11, 13, 14]] := rfl
  have hn1_9 : isNormCNF [[6, 8], [10, 14], [8, 11, 13, 14]] = true := rfl
  have hr0_10 : restrictCNF [[6, 8], [10, 14], [6, 9, 13], [9, 10, 11], [8, 11, 13, 14]] 10 false = [[14], [6, 8], [9, 11], [6, 9, 13]] := rfl
  have hn0_10 : isNormCNF [[14], [6, 8], [9, 11], [6, 9, 13]] = true := rfl
  have hr1_10 : restrictCNF [[6, 8], [10, 14], [6, 9, 13], [9, 10, 11], [8, 11, 13, 14]] 10 true = [[6, 8], [6, 9, 13], [8, 11, 13, 14]] := rfl
  have hn1_10 : isNormCNF [[6, 8], [6, 9, 13], [8, 11, 13, 14]] = true := rfl
  have hr0_11 : restrictCNF [[6, 8], [10, 14], [6, 9, 13], [9, 10, 11], [8, 11, 13, 14]] 11 false = [[6, 8], [9, 10], [10, 14], [6, 9, 13], [8, 13, 14]] := rfl
  have hn0_11 : isNormCNF [[6, 8], [9, 10], [10, 14], [6, 9, 13], [8, 13, 14]] = true := rfl
  have hr1_11 : restrictCNF [[6, 8], [10, 14], [6, 9, 13], [9, 10, 11], [8, 11, 13, 14]] 11 true = [[6, 8], [10, 14], [6, 9, 13]] := rfl
  have hn1_11 : isNormCNF [[6, 8], [10, 14], [6, 9, 13]] = true := rfl
  have hr0_13 : restrictCNF [[6, 8], [10, 14], [6, 9, 13], [9, 10, 11], [8, 11, 13, 14]] 13 false = [[6, 8], [6, 9], [10, 14], [8, 11, 14], [9, 10, 11]] := rfl
  have hn0_13 : isNormCNF [[6, 8], [6, 9], [10, 14], [8, 11, 14], [9, 10, 11]] = true := rfl
  have hr1_13 : restrictCNF [[6, 8], [10, 14], [6, 9, 13], [9, 10, 11], [8, 11, 13, 14]] 13 true = [[6, 8], [10, 14], [9, 10, 11]] := rfl
  have hn1_13 : isNormCNF [[6, 8], [10, 14], [9, 10, 11]] = true := rfl
  have hr0_14 : restrictCNF [[6, 8], [10, 14], [6, 9, 13], [9, 10, 11], [8, 11, 13, 14]] 14 false = [[10], [6, 8], [6, 9, 13], [8, 11, 13]] := rfl
  have hn0_14 : isNormCNF [[10], [6, 8], [6, 9, 13], [8, 11, 13]] = true := rfl
  have hr1_14 : restrictCNF [[6, 8], [10, 14], [6, 9, 13], [9, 10, 11], [8, 11, 13, 14]] 14 true = [[6, 8], [6, 9, 13], [9, 10, 11]] := rfl
  have hn1_14 : isNormCNF [[6, 8], [6, 9, 13], [9, 10, 11]] = true := rfl
  cnf_first_gate (vs := [6, 8, 9, 10, 11, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_77) (fg_km5 hn hn1_8 hr0_6 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_13 rfl (le_of_ble rfl) s_K5_p_80) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_80) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_80)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_97) (fg_km4 hn hn0_6 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_97) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_80) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_80)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_13 rfl (le_of_ble rfl) s_K5_p_80) (fg_km2_d2 hn hn0_6 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_99) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_80) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_80)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_116) (fg_km4 hn hn0_6 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_116) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_80) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_80)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_117) (fg_km4 hn hn0_6 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_117) (fg_km1_d2 hn hn0_13 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_80) (fg_km1_d2 hn hn1_13 hr1_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_80)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_118) (fg_km5 hn hn1_14 hr0_6 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_13 rfl (le_of_ble rfl) s_K5_p_80) (fg_km1_d2 hn hn0_14 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_80) (fg_km1_d2 hn hn1_14 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_80)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_77) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_77) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_97) (fg_km4 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_97)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_77) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_77) (fg_km5 hn hn0_10 hr1_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_120 rfl (le_of_ble rfl) s_K5_p_77) (fg_km2_d2 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_99)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_77) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_77) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_116) (fg_km4 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_116)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_77) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_77) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_117) (fg_km4 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_117)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_77) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_77) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_118) (fg_km5 hn hn1_14 hr1_8 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_120 rfl (le_of_ble rfl) s_K5_p_77)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_97) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_97) (fg_km3 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_97) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_99)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_97) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_97) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_116) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_97)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_97) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_97) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_117) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_97)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_97) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_97) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_118) (fg_km3 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_97)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_116) (fg_km4 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_116) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_99) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_99)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_117) (fg_km4 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_117) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_99) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_99)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_118) (fg_km5 hn hn1_14 hr0_10 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_122 rfl (le_of_ble rfl) s_K5_p_99) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_99) (fg_km1_d2 hn hn1_14 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_99)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_116) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_116) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_117) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_116)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_116) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_116) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_118) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_116)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_117) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_117) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_118) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_117)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_124 : FcLB (evalCNF [[7, 10, 14], [9, 10, 11], [11, 13, 14]]) 7 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_76

theorem s_K5_p_125 : FcLB (evalCNF [[6, 9, 13], [9, 10, 11], [11, 13, 14]]) 7 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10

theorem s_K5_p_126 : FcLB (evalCNF [[10]]) 0 :=
  cnf_triv [[10]]

theorem s_K5_p_127 : FcLB (evalCNF [[10, 11]]) 1 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_126

theorem s_K5_p_128 : FcLB (evalCNF [[13], [10, 11]]) 2 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_127

theorem s_K5_p_129 : FcLB (evalCNF [[7], [13], [10, 11]]) 3 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_128

theorem s_K5_p_130 : FcLB (evalCNF [[7, 10], [10, 11], [11, 13]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_131 : FcLB (evalCNF [[6, 13], [10, 11], [11, 13]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_132 : FcLB (evalCNF [[6, 7], [6, 13], [11, 13]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_133 : FcLB (evalCNF [[6, 7], [6, 13], [7, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_134 : FcLB (evalCNF [[6, 7], [7, 10], [10, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_135 : FcLB (evalCNF [[10], [11, 13]]) 2 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3

theorem s_K5_p_136 : FcLB (evalCNF [[6], [10], [11, 13]]) 3 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_135

theorem s_K5_p_137 : FcLB (evalCNF [[11], [6, 13]]) 2 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_89

theorem s_K5_p_138 : FcLB (evalCNF [[7], [11], [6, 13]]) 3 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_137

theorem s_K5_p_139 : FcLB (evalCNF [[6]]) 0 :=
  cnf_triv [[6]]

theorem s_K5_p_140 : FcLB (evalCNF [[6, 7]]) 1 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_139

theorem s_K5_p_141 : FcLB (evalCNF [[13], [6, 7]]) 2 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_140

theorem s_K5_p_142 : FcLB (evalCNF [[10], [13], [6, 7]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_141

theorem s_K5_p_143 : FcLB (evalCNF [[6, 7], [6, 13], [7, 10], [10, 11], [11, 13]]) 7 :=
  have hn : isNormCNF [[6, 7], [6, 13], [7, 10], [10, 11], [11, 13]] = true := rfl
  have hr0_6 : restrictCNF [[6, 7], [6, 13], [7, 10], [10, 11], [11, 13]] 6 false = [[7], [13], [10, 11]] := rfl
  have hn0_6 : isNormCNF [[7], [13], [10, 11]] = true := rfl
  have hr1_6 : restrictCNF [[6, 7], [6, 13], [7, 10], [10, 11], [11, 13]] 6 true = [[7, 10], [10, 11], [11, 13]] := rfl
  have hr0_7 : restrictCNF [[6, 7], [6, 13], [7, 10], [10, 11], [11, 13]] 7 false = [[6], [10], [11, 13]] := rfl
  have hn0_7 : isNormCNF [[6], [10], [11, 13]] = true := rfl
  have hr1_7 : restrictCNF [[6, 7], [6, 13], [7, 10], [10, 11], [11, 13]] 7 true = [[6, 13], [10, 11], [11, 13]] := rfl
  have hn1_7 : isNormCNF [[6, 13], [10, 11], [11, 13]] = true := rfl
  have hr0_10 : restrictCNF [[6, 7], [6, 13], [7, 10], [10, 11], [11, 13]] 10 false = [[7], [11], [6, 13]] := rfl
  have hn0_10 : isNormCNF [[7], [11], [6, 13]] = true := rfl
  have hr1_10 : restrictCNF [[6, 7], [6, 13], [7, 10], [10, 11], [11, 13]] 10 true = [[6, 7], [6, 13], [11, 13]] := rfl
  have hn1_10 : isNormCNF [[6, 7], [6, 13], [11, 13]] = true := rfl
  have hr0_11 : restrictCNF [[6, 7], [6, 13], [7, 10], [10, 11], [11, 13]] 11 false = [[10], [13], [6, 7]] := rfl
  have hn0_11 : isNormCNF [[10], [13], [6, 7]] = true := rfl
  have hr1_11 : restrictCNF [[6, 7], [6, 13], [7, 10], [10, 11], [11, 13]] 11 true = [[6, 7], [6, 13], [7, 10]] := rfl
  have hn1_11 : isNormCNF [[6, 7], [6, 13], [7, 10]] = true := rfl
  have hr0_13 : restrictCNF [[6, 7], [6, 13], [7, 10], [10, 11], [11, 13]] 13 false = [[6], [11], [7, 10]] := rfl
  have hn0_13 : isNormCNF [[6], [11], [7, 10]] = true := rfl
  have hr1_13 : restrictCNF [[6, 7], [6, 13], [7, 10], [10, 11], [11, 13]] 13 true = [[6, 7], [7, 10], [10, 11]] := rfl
  have hn1_13 : isNormCNF [[6, 7], [7, 10], [10, 11]] = true := rfl
  cnf_first_gate (vs := [6, 7, 10, 11, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_129 rfl (le_of_ble rfl) s_K5_p_130) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_131) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_130) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_130)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_129 rfl (le_of_ble rfl) s_K5_p_130) (fg_km2_d2 hn hn0_6 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_132) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_130) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_130)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_129 rfl (le_of_ble rfl) s_K5_p_130) (fg_km2_d2 hn hn0_6 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_133) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_130) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_130)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_129 rfl (le_of_ble rfl) s_K5_p_130) (fg_km2_d2 hn hn0_6 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_134) (fg_km1_d2 hn hn0_13 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_130) (fg_km1_d2 hn hn1_13 hr1_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_130)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_136 rfl (le_of_ble rfl) s_K5_p_131) (fg_km2_d2 hn hn0_7 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_132) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_131) (fg_km1_d2 hn hn1_10 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_131)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_136 rfl (le_of_ble rfl) s_K5_p_131) (fg_km2_d2 hn hn0_7 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_133) (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_131) (fg_km1_d2 hn hn1_11 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_131)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_136 rfl (le_of_ble rfl) s_K5_p_131) (fg_km2_d2 hn hn0_7 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_134) (fg_km1_d2 hn hn0_13 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_131) (fg_km1_d2 hn hn1_13 hr1_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_131)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_138 rfl (le_of_ble rfl) s_K5_p_132) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_133) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_132) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_132)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_138 rfl (le_of_ble rfl) s_K5_p_132) (fg_km2_d2 hn hn0_10 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_134) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_132) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_132)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_142 rfl (le_of_ble rfl) s_K5_p_133) (fg_km2_d2 hn hn0_11 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_134) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_133) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_133)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_K5_p_144 : FcLB (evalCNF [[6, 7], [6, 13], [10, 11], [7, 10, 14], [11, 13, 14]]) 8 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_143

theorem s_K5_p_145 : FcLB (evalCNF [[9], [11, 14]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_69

theorem s_K5_p_146 : FcLB (evalCNF [[7], [9], [11, 14]]) 3 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_145

theorem s_K5_p_147 : FcLB (evalCNF [[7, 14], [9, 11], [11, 14]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_148 : FcLB (evalCNF [[6, 9], [9, 11], [11, 14]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_149 : FcLB (evalCNF [[6, 7], [7, 14], [11, 14]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_150 : FcLB (evalCNF [[6, 7], [6, 9], [7, 14]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_151 : FcLB (evalCNF [[6, 7], [6, 9], [9, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_152 : FcLB (evalCNF [[9]]) 0 :=
  cnf_triv [[9]]

theorem s_K5_p_153 : FcLB (evalCNF [[9, 11]]) 1 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_152

theorem s_K5_p_154 : FcLB (evalCNF [[14], [9, 11]]) 2 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_153

theorem s_K5_p_155 : FcLB (evalCNF [[6], [14], [9, 11]]) 3 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_154

theorem s_K5_p_156 : FcLB (evalCNF [[11], [7, 14]]) 2 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_24

theorem s_K5_p_157 : FcLB (evalCNF [[6], [11], [7, 14]]) 3 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_156

theorem s_K5_p_158 : FcLB (evalCNF [[14], [6, 7]]) 2 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_140

theorem s_K5_p_159 : FcLB (evalCNF [[9], [14], [6, 7]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_158

theorem s_K5_p_160 : FcLB (evalCNF [[6, 7], [6, 9], [7, 14], [9, 11], [11, 14]]) 7 :=
  have hn : isNormCNF [[6, 7], [6, 9], [7, 14], [9, 11], [11, 14]] = true := rfl
  have hr0_6 : restrictCNF [[6, 7], [6, 9], [7, 14], [9, 11], [11, 14]] 6 false = [[7], [9], [11, 14]] := rfl
  have hn0_6 : isNormCNF [[7], [9], [11, 14]] = true := rfl
  have hr1_6 : restrictCNF [[6, 7], [6, 9], [7, 14], [9, 11], [11, 14]] 6 true = [[7, 14], [9, 11], [11, 14]] := rfl
  have hr0_7 : restrictCNF [[6, 7], [6, 9], [7, 14], [9, 11], [11, 14]] 7 false = [[6], [14], [9, 11]] := rfl
  have hn0_7 : isNormCNF [[6], [14], [9, 11]] = true := rfl
  have hr1_7 : restrictCNF [[6, 7], [6, 9], [7, 14], [9, 11], [11, 14]] 7 true = [[6, 9], [9, 11], [11, 14]] := rfl
  have hn1_7 : isNormCNF [[6, 9], [9, 11], [11, 14]] = true := rfl
  have hr0_9 : restrictCNF [[6, 7], [6, 9], [7, 14], [9, 11], [11, 14]] 9 false = [[6], [11], [7, 14]] := rfl
  have hn0_9 : isNormCNF [[6], [11], [7, 14]] = true := rfl
  have hr1_9 : restrictCNF [[6, 7], [6, 9], [7, 14], [9, 11], [11, 14]] 9 true = [[6, 7], [7, 14], [11, 14]] := rfl
  have hn1_9 : isNormCNF [[6, 7], [7, 14], [11, 14]] = true := rfl
  have hr0_11 : restrictCNF [[6, 7], [6, 9], [7, 14], [9, 11], [11, 14]] 11 false = [[9], [14], [6, 7]] := rfl
  have hn0_11 : isNormCNF [[9], [14], [6, 7]] = true := rfl
  have hr1_11 : restrictCNF [[6, 7], [6, 9], [7, 14], [9, 11], [11, 14]] 11 true = [[6, 7], [6, 9], [7, 14]] := rfl
  have hn1_11 : isNormCNF [[6, 7], [6, 9], [7, 14]] = true := rfl
  have hr0_14 : restrictCNF [[6, 7], [6, 9], [7, 14], [9, 11], [11, 14]] 14 false = [[7], [11], [6, 9]] := rfl
  have hn0_14 : isNormCNF [[7], [11], [6, 9]] = true := rfl
  have hr1_14 : restrictCNF [[6, 7], [6, 9], [7, 14], [9, 11], [11, 14]] 14 true = [[6, 7], [6, 9], [9, 11]] := rfl
  have hn1_14 : isNormCNF [[6, 7], [6, 9], [9, 11]] = true := rfl
  cnf_first_gate (vs := [6, 7, 9, 11, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_146 rfl (le_of_ble rfl) s_K5_p_147) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_148) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_147) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_147)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_146 rfl (le_of_ble rfl) s_K5_p_147) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_149) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_147) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_147)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_146 rfl (le_of_ble rfl) s_K5_p_147) (fg_km2_d2 hn hn0_6 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_150) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_147) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_147)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_146 rfl (le_of_ble rfl) s_K5_p_147) (fg_km2_d2 hn hn0_6 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_151) (fg_km1_d2 hn hn0_14 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_147) (fg_km1_d2 hn hn1_14 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_147)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_155 rfl (le_of_ble rfl) s_K5_p_148) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_149) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_148) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_148)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_155 rfl (le_of_ble rfl) s_K5_p_148) (fg_km2_d2 hn hn0_7 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_150) (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_148) (fg_km1_d2 hn hn1_11 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_148)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_155 rfl (le_of_ble rfl) s_K5_p_148) (fg_km2_d2 hn hn0_7 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_151) (fg_km1_d2 hn hn0_14 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_148) (fg_km1_d2 hn hn1_14 hr1_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_148)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_157 rfl (le_of_ble rfl) s_K5_p_149) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_150) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_149) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_149)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_157 rfl (le_of_ble rfl) s_K5_p_149) (fg_km2_d2 hn hn0_9 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_151) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_149) (fg_km1_d2 hn hn1_14 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_149)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_159 rfl (le_of_ble rfl) s_K5_p_150) (fg_km2_d2 hn hn0_11 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_151) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_150) (fg_km1_d2 hn hn1_14 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_150)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_K5_p_161 : FcLB (evalCNF [[6, 7], [7, 14], [9, 11], [6, 9, 13], [11, 13, 14]]) 8 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_160

theorem s_K5_p_162 : FcLB (evalCNF [[9, 10], [9, 13], [13, 14]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_163 : FcLB (evalCNF [[7], [9, 10], [9, 13], [13, 14]]) 5 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_162

theorem s_K5_p_164 : FcLB (evalCNF [[9, 10], [13, 14], [7, 10, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_165 : FcLB (evalCNF [[9, 10], [10, 14], [13, 14]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_166 : FcLB (evalCNF [[6], [9, 10], [10, 14], [13, 14]]) 5 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_165

theorem s_K5_p_167 : FcLB (evalCNF [[9, 10], [13, 14], [6, 9, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_168 : FcLB (evalCNF [[6, 7], [6, 13], [13, 14]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_169 : FcLB (evalCNF [[10], [6, 7], [6, 13], [13, 14]]) 5 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_168

theorem s_K5_p_170 : FcLB (evalCNF [[6, 7], [13, 14], [7, 10, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_171 : FcLB (evalCNF [[6, 7], [7, 14], [13, 14]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_172 : FcLB (evalCNF [[9], [6, 7], [7, 14], [13, 14]]) 5 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_171

theorem s_K5_p_173 : FcLB (evalCNF [[6, 7], [13, 14], [6, 9, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_174 : FcLB (evalCNF [[6, 7], [6, 9], [9, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_175 : FcLB (evalCNF [[14], [6, 7], [6, 9], [9, 10]]) 5 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_174

theorem s_K5_p_176 : FcLB (evalCNF [[6, 7], [9, 10], [7, 10, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_177 : FcLB (evalCNF [[6, 7], [9, 10], [13, 14], [6, 9, 13], [7, 10, 14]]) 8 :=
  have hn : isNormCNF [[6, 7], [9, 10], [13, 14], [6, 9, 13], [7, 10, 14]] = true := rfl
  have hr0_6 : restrictCNF [[6, 7], [9, 10], [13, 14], [6, 9, 13], [7, 10, 14]] 6 false = [[7], [9, 10], [9, 13], [13, 14]] := rfl
  have hr1_6 : restrictCNF [[6, 7], [9, 10], [13, 14], [6, 9, 13], [7, 10, 14]] 6 true = [[9, 10], [13, 14], [7, 10, 14]] := rfl
  have hr0_7 : restrictCNF [[6, 7], [9, 10], [13, 14], [6, 9, 13], [7, 10, 14]] 7 false = [[6], [9, 10], [10, 14], [13, 14]] := rfl
  have hn0_7 : isNormCNF [[6], [9, 10], [10, 14], [13, 14]] = true := rfl
  have hr1_7 : restrictCNF [[6, 7], [9, 10], [13, 14], [6, 9, 13], [7, 10, 14]] 7 true = [[9, 10], [13, 14], [6, 9, 13]] := rfl
  have hn1_7 : isNormCNF [[9, 10], [13, 14], [6, 9, 13]] = true := rfl
  have hr0_9 : restrictCNF [[6, 7], [9, 10], [13, 14], [6, 9, 13], [7, 10, 14]] 9 false = [[10], [6, 7], [6, 13], [13, 14]] := rfl
  have hn0_9 : isNormCNF [[10], [6, 7], [6, 13], [13, 14]] = true := rfl
  have hr1_9 : restrictCNF [[6, 7], [9, 10], [13, 14], [6, 9, 13], [7, 10, 14]] 9 true = [[6, 7], [13, 14], [7, 10, 14]] := rfl
  have hn1_9 : isNormCNF [[6, 7], [13, 14], [7, 10, 14]] = true := rfl
  have hr0_10 : restrictCNF [[6, 7], [9, 10], [13, 14], [6, 9, 13], [7, 10, 14]] 10 false = [[9], [6, 7], [7, 14], [13, 14]] := rfl
  have hn0_10 : isNormCNF [[9], [6, 7], [7, 14], [13, 14]] = true := rfl
  have hr1_10 : restrictCNF [[6, 7], [9, 10], [13, 14], [6, 9, 13], [7, 10, 14]] 10 true = [[6, 7], [13, 14], [6, 9, 13]] := rfl
  have hn1_10 : isNormCNF [[6, 7], [13, 14], [6, 9, 13]] = true := rfl
  have hr0_13 : restrictCNF [[6, 7], [9, 10], [13, 14], [6, 9, 13], [7, 10, 14]] 13 false = [[14], [6, 7], [6, 9], [9, 10]] := rfl
  have hn0_13 : isNormCNF [[14], [6, 7], [6, 9], [9, 10]] = true := rfl
  have hr1_13 : restrictCNF [[6, 7], [9, 10], [13, 14], [6, 9, 13], [7, 10, 14]] 13 true = [[6, 7], [9, 10], [7, 10, 14]] := rfl
  have hn1_13 : isNormCNF [[6, 7], [9, 10], [7, 10, 14]] = true := rfl
  have hr0_14 : restrictCNF [[6, 7], [9, 10], [13, 14], [6, 9, 13], [7, 10, 14]] 14 false = [[13], [6, 7], [7, 10], [9, 10]] := rfl
  have hn0_14 : isNormCNF [[13], [6, 7], [7, 10], [9, 10]] = true := rfl
  have hr1_14 : restrictCNF [[6, 7], [9, 10], [13, 14], [6, 9, 13], [7, 10, 14]] 14 true = [[6, 7], [9, 10], [6, 9, 13]] := rfl
  have hn1_14 : isNormCNF [[6, 7], [9, 10], [6, 9, 13]] = true := rfl
  cnf_first_gate (vs := [6, 7, 9, 10, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_163) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_163) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_164) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_164)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_163) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_163) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_164) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_164)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_163) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_163) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_164) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_164)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_163) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_163) (fg_km1_d2 hn hn0_13 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_164) (fg_km1_d2 hn hn1_13 hr1_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_164)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_163) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_163) (fg_km1_d2 hn hn0_14 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_164) (fg_km1_d2 hn hn1_14 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_164)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_166) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_166) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_167) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_167)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_166) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_166) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_167) (fg_km1_d2 hn hn1_10 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_167)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_166) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_166) (fg_km1_d2 hn hn0_13 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_167) (fg_km1_d2 hn hn1_13 hr1_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_167)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_166) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_166) (fg_km1_d2 hn hn0_14 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_167) (fg_km1_d2 hn hn1_14 hr1_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_167)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_169) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_169) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_170) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_170)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_169) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_169) (fg_km1_d2 hn hn0_13 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_170) (fg_km1_d2 hn hn1_13 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_170)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_169) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_169) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_170) (fg_km1_d2 hn hn1_14 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_170)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_172) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_172) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_173) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_173)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_172) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_172) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_173) (fg_km1_d2 hn hn1_14 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_173)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_175) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_175) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_176) (fg_km1_d2 hn hn1_14 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_176)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_K5_p_178 : FcLB (evalCNF [[6, 7], [6, 9], [11, 14], [7, 10, 14], [9, 10, 11]]) 8 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_160

theorem s_K5_p_179 : FcLB (evalCNF [[6, 7], [7, 10], [11, 13], [6, 9, 13], [9, 10, 11]]) 8 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_143

theorem s_K5_p_180 : FcLB (evalCNF [[6, 7], [6, 9, 13], [7, 10, 14], [9, 10, 11], [11, 13, 14]]) 10 :=
  have hn : isNormCNF [[6, 7], [6, 9, 13], [7, 10, 14], [9, 10, 11], [11, 13, 14]] = true := rfl
  have hr0_6 : restrictCNF [[6, 7], [6, 9, 13], [7, 10, 14], [9, 10, 11], [11, 13, 14]] 6 false = [[7], [9, 13], [9, 10, 11], [11, 13, 14]] := rfl
  have hr1_6 : restrictCNF [[6, 7], [6, 9, 13], [7, 10, 14], [9, 10, 11], [11, 13, 14]] 6 true = [[7, 10, 14], [9, 10, 11], [11, 13, 14]] := rfl
  have hr0_7 : restrictCNF [[6, 7], [6, 9, 13], [7, 10, 14], [9, 10, 11], [11, 13, 14]] 7 false = [[6], [10, 14], [9, 10, 11], [11, 13, 14]] := rfl
  have hn0_7 : isNormCNF [[6], [10, 14], [9, 10, 11], [11, 13, 14]] = true := rfl
  have hr1_7 : restrictCNF [[6, 7], [6, 9, 13], [7, 10, 14], [9, 10, 11], [11, 13, 14]] 7 true = [[6, 9, 13], [9, 10, 11], [11, 13, 14]] := rfl
  have hn1_7 : isNormCNF [[6, 9, 13], [9, 10, 11], [11, 13, 14]] = true := rfl
  have hr0_9 : restrictCNF [[6, 7], [6, 9, 13], [7, 10, 14], [9, 10, 11], [11, 13, 14]] 9 false = [[6, 7], [6, 13], [10, 11], [7, 10, 14], [11, 13, 14]] := rfl
  have hn0_9 : isNormCNF [[6, 7], [6, 13], [10, 11], [7, 10, 14], [11, 13, 14]] = true := rfl
  have hr1_9 : restrictCNF [[6, 7], [6, 9, 13], [7, 10, 14], [9, 10, 11], [11, 13, 14]] 9 true = [[6, 7], [7, 10, 14], [11, 13, 14]] := rfl
  have hn1_9 : isNormCNF [[6, 7], [7, 10, 14], [11, 13, 14]] = true := rfl
  have hr0_10 : restrictCNF [[6, 7], [6, 9, 13], [7, 10, 14], [9, 10, 11], [11, 13, 14]] 10 false = [[6, 7], [7, 14], [9, 11], [6, 9, 13], [11, 13, 14]] := rfl
  have hn0_10 : isNormCNF [[6, 7], [7, 14], [9, 11], [6, 9, 13], [11, 13, 14]] = true := rfl
  have hr1_10 : restrictCNF [[6, 7], [6, 9, 13], [7, 10, 14], [9, 10, 11], [11, 13, 14]] 10 true = [[6, 7], [6, 9, 13], [11, 13, 14]] := rfl
  have hn1_10 : isNormCNF [[6, 7], [6, 9, 13], [11, 13, 14]] = true := rfl
  have hr0_11 : restrictCNF [[6, 7], [6, 9, 13], [7, 10, 14], [9, 10, 11], [11, 13, 14]] 11 false = [[6, 7], [9, 10], [13, 14], [6, 9, 13], [7, 10, 14]] := rfl
  have hn0_11 : isNormCNF [[6, 7], [9, 10], [13, 14], [6, 9, 13], [7, 10, 14]] = true := rfl
  have hr1_11 : restrictCNF [[6, 7], [6, 9, 13], [7, 10, 14], [9, 10, 11], [11, 13, 14]] 11 true = [[6, 7], [6, 9, 13], [7, 10, 14]] := rfl
  have hn1_11 : isNormCNF [[6, 7], [6, 9, 13], [7, 10, 14]] = true := rfl
  have hr0_13 : restrictCNF [[6, 7], [6, 9, 13], [7, 10, 14], [9, 10, 11], [11, 13, 14]] 13 false = [[6, 7], [6, 9], [11, 14], [7, 10, 14], [9, 10, 11]] := rfl
  have hn0_13 : isNormCNF [[6, 7], [6, 9], [11, 14], [7, 10, 14], [9, 10, 11]] = true := rfl
  have hr1_13 : restrictCNF [[6, 7], [6, 9, 13], [7, 10, 14], [9, 10, 11], [11, 13, 14]] 13 true = [[6, 7], [7, 10, 14], [9, 10, 11]] := rfl
  have hn1_13 : isNormCNF [[6, 7], [7, 10, 14], [9, 10, 11]] = true := rfl
  have hr0_14 : restrictCNF [[6, 7], [6, 9, 13], [7, 10, 14], [9, 10, 11], [11, 13, 14]] 14 false = [[6, 7], [7, 10], [11, 13], [6, 9, 13], [9, 10, 11]] := rfl
  have hn0_14 : isNormCNF [[6, 7], [7, 10], [11, 13], [6, 9, 13], [9, 10, 11]] = true := rfl
  have hr1_14 : restrictCNF [[6, 7], [6, 9, 13], [7, 10, 14], [9, 10, 11], [11, 13, 14]] 14 true = [[6, 7], [6, 9, 13], [9, 10, 11]] := rfl
  have hn1_14 : isNormCNF [[6, 7], [6, 9, 13], [9, 10, 11]] = true := rfl
  cnf_first_gate (vs := [6, 7, 9, 10, 11, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_11) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_11) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_124) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_124)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_11) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_11) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_124) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_124)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_11) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_11) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_124) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_124)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_11) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_11) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_124) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_124)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_11) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_11) (fg_km1_d2 hn hn0_13 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_124) (fg_km1_d2 hn hn1_13 hr1_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_124)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_11) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_11) (fg_km1_d2 hn hn0_14 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_124) (fg_km1_d2 hn hn1_14 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_124)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_77) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_77) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_125) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_125)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_77) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_77) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_125) (fg_km1_d2 hn hn1_10 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_125)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_77) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_77) (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_125) (fg_km1_d2 hn hn1_11 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_125)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_77) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_77) (fg_km1_d2 hn hn0_13 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_125) (fg_km1_d2 hn hn1_13 hr1_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_125)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_77) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_77) (fg_km1_d2 hn hn0_14 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_125) (fg_km1_d2 hn hn1_14 hr1_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_125)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_144) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_144) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_161) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_144)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_144) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_144) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_177) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_144)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_144) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_144) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_178) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_144)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_144) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_144) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_179) (fg_km3 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_144)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_161) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_161) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_177) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_161)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_161) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_161) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_178) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_161)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_161) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_161) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_179) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_161)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_177) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_177) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_178) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_177)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_177) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_177) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_179) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_177)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_178) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_178) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_179) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_178)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_181 : FcLB (evalCNF [[10, 11], [7, 10, 14], [8, 11, 14]]) 6 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_82

theorem s_K5_p_182 : FcLB (evalCNF [[10, 11], [7, 10, 14], [8, 11, 13, 14]]) 7 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_181

theorem s_K5_p_183 : FcLB (evalCNF [[6, 13], [6, 7, 8], [8, 11, 13]]) 6 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_91

theorem s_K5_p_184 : FcLB (evalCNF [[6, 13], [6, 7, 8], [8, 11, 13, 14]]) 7 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_183

theorem s_K5_p_185 : FcLB (evalCNF [[6, 13], [6, 7, 8], [8, 13, 14]]) 6 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_93

theorem s_K5_p_186 : FcLB (evalCNF [[10], [6, 13], [6, 7, 8], [8, 13, 14]]) 7 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_185

theorem s_K5_p_187 : FcLB (evalCNF [[6], [10, 11], [7, 10, 14], [8, 11, 14]]) 7 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_181

theorem s_K5_p_188 : FcLB (evalCNF [[6, 13], [7, 10], [10, 11], [6, 7, 8], [8, 11, 13]]) 8 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_143

theorem s_K5_p_189 : FcLB (evalCNF [[6, 13], [7, 14], [6, 7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_190 : FcLB (evalCNF [[11], [6, 13], [7, 14], [6, 7, 8]]) 6 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_189

theorem s_K5_p_191 : FcLB (evalCNF [[6, 13], [7, 10], [6, 7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_192 : FcLB (evalCNF [[6, 13], [6, 7, 8], [7, 10, 14]]) 6 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_191

theorem s_K5_p_193 : FcLB (evalCNF [[6, 13], [10, 11], [6, 7, 8], [7, 10, 14], [8, 11, 13, 14]]) 10 :=
  have hn : isNormCNF [[6, 13], [10, 11], [6, 7, 8], [7, 10, 14], [8, 11, 13, 14]] = true := rfl
  have hr0_6 : restrictCNF [[6, 13], [10, 11], [6, 7, 8], [7, 10, 14], [8, 11, 13, 14]] 6 false = [[13], [7, 8], [10, 11], [7, 10, 14]] := rfl
  have hn0_6 : isNormCNF [[13], [7, 8], [10, 11], [7, 10, 14]] = true := rfl
  have hr1_6 : restrictCNF [[6, 13], [10, 11], [6, 7, 8], [7, 10, 14], [8, 11, 13, 14]] 6 true = [[10, 11], [7, 10, 14], [8, 11, 13, 14]] := rfl
  have hr0_7 : restrictCNF [[6, 13], [10, 11], [6, 7, 8], [7, 10, 14], [8, 11, 13, 14]] 7 false = [[6, 8], [6, 13], [10, 11], [10, 14], [8, 11, 13, 14]] := rfl
  have hn0_7 : isNormCNF [[6, 8], [6, 13], [10, 11], [10, 14], [8, 11, 13, 14]] = true := rfl
  have hr1_7 : restrictCNF [[6, 13], [10, 11], [6, 7, 8], [7, 10, 14], [8, 11, 13, 14]] 7 true = [[6, 13], [10, 11], [8, 11, 13, 14]] := rfl
  have hn1_7 : isNormCNF [[6, 13], [10, 11], [8, 11, 13, 14]] = true := rfl
  have hr0_8 : restrictCNF [[6, 13], [10, 11], [6, 7, 8], [7, 10, 14], [8, 11, 13, 14]] 8 false = [[6, 7], [6, 13], [10, 11], [7, 10, 14], [11, 13, 14]] := rfl
  have hn0_8 : isNormCNF [[6, 7], [6, 13], [10, 11], [7, 10, 14], [11, 13, 14]] = true := rfl
  have hr1_8 : restrictCNF [[6, 13], [10, 11], [6, 7, 8], [7, 10, 14], [8, 11, 13, 14]] 8 true = [[6, 13], [10, 11], [7, 10, 14]] := rfl
  have hn1_8 : isNormCNF [[6, 13], [10, 11], [7, 10, 14]] = true := rfl
  have hr0_10 : restrictCNF [[6, 13], [10, 11], [6, 7, 8], [7, 10, 14], [8, 11, 13, 14]] 10 false = [[11], [6, 13], [7, 14], [6, 7, 8]] := rfl
  have hn0_10 : isNormCNF [[11], [6, 13], [7, 14], [6, 7, 8]] = true := rfl
  have hr1_10 : restrictCNF [[6, 13], [10, 11], [6, 7, 8], [7, 10, 14], [8, 11, 13, 14]] 10 true = [[6, 13], [6, 7, 8], [8, 11, 13, 14]] := rfl
  have hn1_10 : isNormCNF [[6, 13], [6, 7, 8], [8, 11, 13, 14]] = true := rfl
  have hr0_11 : restrictCNF [[6, 13], [10, 11], [6, 7, 8], [7, 10, 14], [8, 11, 13, 14]] 11 false = [[10], [6, 13], [6, 7, 8], [8, 13, 14]] := rfl
  have hn0_11 : isNormCNF [[10], [6, 13], [6, 7, 8], [8, 13, 14]] = true := rfl
  have hr1_11 : restrictCNF [[6, 13], [10, 11], [6, 7, 8], [7, 10, 14], [8, 11, 13, 14]] 11 true = [[6, 13], [6, 7, 8], [7, 10, 14]] := rfl
  have hn1_11 : isNormCNF [[6, 13], [6, 7, 8], [7, 10, 14]] = true := rfl
  have hr0_13 : restrictCNF [[6, 13], [10, 11], [6, 7, 8], [7, 10, 14], [8, 11, 13, 14]] 13 false = [[6], [10, 11], [7, 10, 14], [8, 11, 14]] := rfl
  have hn0_13 : isNormCNF [[6], [10, 11], [7, 10, 14], [8, 11, 14]] = true := rfl
  have hr1_13 : restrictCNF [[6, 13], [10, 11], [6, 7, 8], [7, 10, 14], [8, 11, 13, 14]] 13 true = [[10, 11], [6, 7, 8], [7, 10, 14]] := rfl
  have hn1_13 : isNormCNF [[10, 11], [6, 7, 8], [7, 10, 14]] = true := rfl
  have hr0_14 : restrictCNF [[6, 13], [10, 11], [6, 7, 8], [7, 10, 14], [8, 11, 13, 14]] 14 false = [[6, 13], [7, 10], [10, 11], [6, 7, 8], [8, 11, 13]] := rfl
  have hn0_14 : isNormCNF [[6, 13], [7, 10], [10, 11], [6, 7, 8], [8, 11, 13]] = true := rfl
  have hr1_14 : restrictCNF [[6, 13], [10, 11], [6, 7, 8], [7, 10, 14], [8, 11, 13, 14]] 14 true = [[6, 13], [10, 11], [6, 7, 8]] := rfl
  have hn1_14 : isNormCNF [[6, 13], [10, 11], [6, 7, 8]] = true := rfl
  cnf_first_gate (vs := [6, 7, 8, 10, 11, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_97) (fg_km4 hn hn0_6 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_97) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_182) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_182)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_144) (fg_km4 hn hn0_6 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_144) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_182) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_182)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_64 rfl (le_of_ble rfl) s_K5_p_182) (fg_km2_d2 hn hn0_6 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_184) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_182) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_182)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_186) (fg_km5 hn hn1_11 hr0_6 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_64 rfl (le_of_ble rfl) s_K5_p_182) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_182) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_182)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_187) (fg_km5 hn hn1_13 hr0_6 hr1_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_64 rfl (le_of_ble rfl) s_K5_p_182) (fg_km1_d2 hn hn0_13 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_182) (fg_km1_d2 hn hn1_13 hr1_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_182)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_188) (fg_km4 hn hn0_6 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_188) (fg_km1_d2 hn hn0_14 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_182) (fg_km1_d2 hn hn1_14 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_182)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_97) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_97) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_144) (fg_km3 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_97)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_97) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_97) (fg_km3 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_97) (fg_km2_d2 hn hn1_7 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_184)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_97) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_97) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_186) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_97)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_97) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_97) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_187) (fg_km3 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_97)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_97) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_97) (fg_km2_d2 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_188) (fg_km3 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_97)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_144) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_144) (fg_km3 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_144) (fg_km2_d2 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_184)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_144) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_144) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_186) (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_144)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_144) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_144) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_187) (fg_km3 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_144)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_144) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_144) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_188) (fg_km3 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_144)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_186) (fg_km5 hn hn1_11 hr0_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_190 rfl (le_of_ble rfl) s_K5_p_184) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_184) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_184)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_187) (fg_km5 hn hn1_13 hr0_10 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_190 rfl (le_of_ble rfl) s_K5_p_184) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_184) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_184)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_188) (fg_km4 hn hn0_10 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_188) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_184) (fg_km1_d2 hn hn1_14 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_184)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_186) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_186) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_187) (fg_km5 hn hn1_13 hr1_11 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_192 rfl (le_of_ble rfl) s_K5_p_186)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_186) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_186) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_188) (fg_km4 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_188)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_187) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_187) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_188) (fg_km4 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_188)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_194 : FcLB (evalCNF [[9, 11], [6, 9, 13], [8, 11, 13]]) 6 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_30

theorem s_K5_p_195 : FcLB (evalCNF [[9, 11], [6, 9, 13], [8, 11, 13, 14]]) 7 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_194

theorem s_K5_p_196 : FcLB (evalCNF [[7, 14], [6, 7, 8], [8, 11, 14]]) 6 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_26

theorem s_K5_p_197 : FcLB (evalCNF [[7, 14], [6, 7, 8], [8, 11, 13, 14]]) 7 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_196

theorem s_K5_p_198 : FcLB (evalCNF [[7, 14], [6, 7, 8], [8, 13, 14]]) 6 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_33

theorem s_K5_p_199 : FcLB (evalCNF [[9], [7, 14], [6, 7, 8], [8, 13, 14]]) 7 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_198

theorem s_K5_p_200 : FcLB (evalCNF [[6, 9], [7, 14], [9, 11], [6, 7, 8], [8, 11, 14]]) 8 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_160

theorem s_K5_p_201 : FcLB (evalCNF [[7], [9, 11], [6, 9, 13], [8, 11, 13]]) 7 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_194

theorem s_K5_p_202 : FcLB (evalCNF [[6, 9], [7, 14], [6, 7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_203 : FcLB (evalCNF [[7, 14], [6, 7, 8], [6, 9, 13]]) 6 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_202

theorem s_K5_p_204 : FcLB (evalCNF [[7, 14], [9, 11], [6, 7, 8], [6, 9, 13], [8, 11, 13, 14]]) 10 :=
  have hn : isNormCNF [[7, 14], [9, 11], [6, 7, 8], [6, 9, 13], [8, 11, 13, 14]] = true := rfl
  have hr0_6 : restrictCNF [[7, 14], [9, 11], [6, 7, 8], [6, 9, 13], [8, 11, 13, 14]] 6 false = [[7, 8], [7, 14], [9, 11], [9, 13], [8, 11, 13, 14]] := rfl
  have hr1_6 : restrictCNF [[7, 14], [9, 11], [6, 7, 8], [6, 9, 13], [8, 11, 13, 14]] 6 true = [[7, 14], [9, 11], [8, 11, 13, 14]] := rfl
  have hn1_6 : isNormCNF [[7, 14], [9, 11], [8, 11, 13, 14]] = true := rfl
  have hr0_7 : restrictCNF [[7, 14], [9, 11], [6, 7, 8], [6, 9, 13], [8, 11, 13, 14]] 7 false = [[14], [6, 8], [9, 11], [6, 9, 13]] := rfl
  have hn0_7 : isNormCNF [[14], [6, 8], [9, 11], [6, 9, 13]] = true := rfl
  have hr1_7 : restrictCNF [[7, 14], [9, 11], [6, 7, 8], [6, 9, 13], [8, 11, 13, 14]] 7 true = [[9, 11], [6, 9, 13], [8, 11, 13, 14]] := rfl
  have hn1_7 : isNormCNF [[9, 11], [6, 9, 13], [8, 11, 13, 14]] = true := rfl
  have hr0_8 : restrictCNF [[7, 14], [9, 11], [6, 7, 8], [6, 9, 13], [8, 11, 13, 14]] 8 false = [[6, 7], [7, 14], [9, 11], [6, 9, 13], [11, 13, 14]] := rfl
  have hn0_8 : isNormCNF [[6, 7], [7, 14], [9, 11], [6, 9, 13], [11, 13, 14]] = true := rfl
  have hr1_8 : restrictCNF [[7, 14], [9, 11], [6, 7, 8], [6, 9, 13], [8, 11, 13, 14]] 8 true = [[7, 14], [9, 11], [6, 9, 13]] := rfl
  have hn1_8 : isNormCNF [[7, 14], [9, 11], [6, 9, 13]] = true := rfl
  have hr0_9 : restrictCNF [[7, 14], [9, 11], [6, 7, 8], [6, 9, 13], [8, 11, 13, 14]] 9 false = [[11], [6, 13], [7, 14], [6, 7, 8]] := rfl
  have hn0_9 : isNormCNF [[11], [6, 13], [7, 14], [6, 7, 8]] = true := rfl
  have hr1_9 : restrictCNF [[7, 14], [9, 11], [6, 7, 8], [6, 9, 13], [8, 11, 13, 14]] 9 true = [[7, 14], [6, 7, 8], [8, 11, 13, 14]] := rfl
  have hn1_9 : isNormCNF [[7, 14], [6, 7, 8], [8, 11, 13, 14]] = true := rfl
  have hr0_11 : restrictCNF [[7, 14], [9, 11], [6, 7, 8], [6, 9, 13], [8, 11, 13, 14]] 11 false = [[9], [7, 14], [6, 7, 8], [8, 13, 14]] := rfl
  have hn0_11 : isNormCNF [[9], [7, 14], [6, 7, 8], [8, 13, 14]] = true := rfl
  have hr1_11 : restrictCNF [[7, 14], [9, 11], [6, 7, 8], [6, 9, 13], [8, 11, 13, 14]] 11 true = [[7, 14], [6, 7, 8], [6, 9, 13]] := rfl
  have hn1_11 : isNormCNF [[7, 14], [6, 7, 8], [6, 9, 13]] = true := rfl
  have hr0_13 : restrictCNF [[7, 14], [9, 11], [6, 7, 8], [6, 9, 13], [8, 11, 13, 14]] 13 false = [[6, 9], [7, 14], [9, 11], [6, 7, 8], [8, 11, 14]] := rfl
  have hn0_13 : isNormCNF [[6, 9], [7, 14], [9, 11], [6, 7, 8], [8, 11, 14]] = true := rfl
  have hr1_13 : restrictCNF [[7, 14], [9, 11], [6, 7, 8], [6, 9, 13], [8, 11, 13, 14]] 13 true = [[7, 14], [9, 11], [6, 7, 8]] := rfl
  have hn1_13 : isNormCNF [[7, 14], [9, 11], [6, 7, 8]] = true := rfl
  have hr0_14 : restrictCNF [[7, 14], [9, 11], [6, 7, 8], [6, 9, 13], [8, 11, 13, 14]] 14 false = [[7], [9, 11], [6, 9, 13], [8, 11, 13]] := rfl
  have hn0_14 : isNormCNF [[7], [9, 11], [6, 9, 13], [8, 11, 13]] = true := rfl
  have hr1_14 : restrictCNF [[7, 14], [9, 11], [6, 7, 8], [6, 9, 13], [8, 11, 13, 14]] 14 true = [[9, 11], [6, 7, 8], [6, 9, 13]] := rfl
  have hn1_14 : isNormCNF [[9, 11], [6, 7, 8], [6, 9, 13]] = true := rfl
  cnf_first_gate (vs := [6, 7, 8, 9, 11, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_37) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_37) (fg_km3 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_37) (fg_km2_d2 hn hn1_6 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_195)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_37) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_37) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_161) (fg_km3 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_37)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_37) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_37) (fg_km3 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_37) (fg_km2_d2 hn hn1_6 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_197)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_37) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_37) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_199) (fg_km3 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_37)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_37) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_37) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_200) (fg_km3 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_37)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_37) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_37) (fg_km2_d2 hn hn1_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_201) (fg_km3 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_37)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_161) (fg_km4 hn hn0_7 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_161) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_195) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_195)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_122 rfl (le_of_ble rfl) s_K5_p_195) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_197) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_195) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_195)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_199) (fg_km5 hn hn1_11 hr0_7 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_122 rfl (le_of_ble rfl) s_K5_p_195) (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_195) (fg_km1_d2 hn hn1_11 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_195)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_200) (fg_km4 hn hn0_7 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_200) (fg_km1_d2 hn hn0_13 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_195) (fg_km1_d2 hn hn1_13 hr1_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_195)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_201) (fg_km5 hn hn1_14 hr0_7 hr1_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_122 rfl (le_of_ble rfl) s_K5_p_195) (fg_km1_d2 hn hn0_14 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_195) (fg_km1_d2 hn hn1_14 hr1_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_195)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_161) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_161) (fg_km3 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_161) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_197)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_161) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_161) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_199) (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_161)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_161) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_161) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_200) (fg_km3 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_161)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_161) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_161) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_201) (fg_km3 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_161)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_199) (fg_km5 hn hn1_11 hr0_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_190 rfl (le_of_ble rfl) s_K5_p_197) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_197) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_197)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_200) (fg_km4 hn hn0_9 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_200) (fg_km1_d2 hn hn0_13 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_197) (fg_km1_d2 hn hn1_13 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_197)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_201) (fg_km5 hn hn1_14 hr0_9 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_190 rfl (le_of_ble rfl) s_K5_p_197) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_197) (fg_km1_d2 hn hn1_14 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_197)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_199) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_199) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_200) (fg_km4 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_200)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_199) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_199) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_201) (fg_km5 hn hn1_14 hr1_11 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_203 rfl (le_of_ble rfl) s_K5_p_199)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_200) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_200) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_201) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_200)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_205 : FcLB (evalCNF [[7, 8], [7, 10, 14], [8, 13, 14]]) 6 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_33

theorem s_K5_p_206 : FcLB (evalCNF [[6, 7, 8], [7, 10, 14], [8, 13, 14]]) 7 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_205

theorem s_K5_p_207 : FcLB (evalCNF [[6, 8], [6, 9, 13], [8, 13, 14]]) 6 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_93

theorem s_K5_p_208 : FcLB (evalCNF [[6, 7, 8], [6, 9, 13], [8, 13, 14]]) 7 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_207

theorem s_K5_p_209 : FcLB (evalCNF [[6, 9], [8, 14], [9, 10], [6, 7, 8], [7, 10, 14]]) 8 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_115

theorem s_K5_p_210 : FcLB (evalCNF [[7, 10], [8, 13], [9, 10], [6, 7, 8], [6, 9, 13]]) 8 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_57

theorem s_K5_p_211 : FcLB (evalCNF [[9, 10], [6, 7, 8], [6, 9, 13], [7, 10, 14], [8, 13, 14]]) 10 :=
  have hn : isNormCNF [[9, 10], [6, 7, 8], [6, 9, 13], [7, 10, 14], [8, 13, 14]] = true := rfl
  have hr0_6 : restrictCNF [[9, 10], [6, 7, 8], [6, 9, 13], [7, 10, 14], [8, 13, 14]] 6 false = [[7, 8], [9, 10], [9, 13], [7, 10, 14], [8, 13, 14]] := rfl
  have hr1_6 : restrictCNF [[9, 10], [6, 7, 8], [6, 9, 13], [7, 10, 14], [8, 13, 14]] 6 true = [[9, 10], [7, 10, 14], [8, 13, 14]] := rfl
  have hn1_6 : isNormCNF [[9, 10], [7, 10, 14], [8, 13, 14]] = true := rfl
  have hr0_7 : restrictCNF [[9, 10], [6, 7, 8], [6, 9, 13], [7, 10, 14], [8, 13, 14]] 7 false = [[6, 8], [9, 10], [10, 14], [6, 9, 13], [8, 13, 14]] := rfl
  have hn0_7 : isNormCNF [[6, 8], [9, 10], [10, 14], [6, 9, 13], [8, 13, 14]] = true := rfl
  have hr1_7 : restrictCNF [[9, 10], [6, 7, 8], [6, 9, 13], [7, 10, 14], [8, 13, 14]] 7 true = [[9, 10], [6, 9, 13], [8, 13, 14]] := rfl
  have hn1_7 : isNormCNF [[9, 10], [6, 9, 13], [8, 13, 14]] = true := rfl
  have hr0_8 : restrictCNF [[9, 10], [6, 7, 8], [6, 9, 13], [7, 10, 14], [8, 13, 14]] 8 false = [[6, 7], [9, 10], [13, 14], [6, 9, 13], [7, 10, 14]] := rfl
  have hn0_8 : isNormCNF [[6, 7], [9, 10], [13, 14], [6, 9, 13], [7, 10, 14]] = true := rfl
  have hr1_8 : restrictCNF [[9, 10], [6, 7, 8], [6, 9, 13], [7, 10, 14], [8, 13, 14]] 8 true = [[9, 10], [6, 9, 13], [7, 10, 14]] := rfl
  have hn1_8 : isNormCNF [[9, 10], [6, 9, 13], [7, 10, 14]] = true := rfl
  have hr0_9 : restrictCNF [[9, 10], [6, 7, 8], [6, 9, 13], [7, 10, 14], [8, 13, 14]] 9 false = [[10], [6, 13], [6, 7, 8], [8, 13, 14]] := rfl
  have hn0_9 : isNormCNF [[10], [6, 13], [6, 7, 8], [8, 13, 14]] = true := rfl
  have hr1_9 : restrictCNF [[9, 10], [6, 7, 8], [6, 9, 13], [7, 10, 14], [8, 13, 14]] 9 true = [[6, 7, 8], [7, 10, 14], [8, 13, 14]] := rfl
  have hn1_9 : isNormCNF [[6, 7, 8], [7, 10, 14], [8, 13, 14]] = true := rfl
  have hr0_10 : restrictCNF [[9, 10], [6, 7, 8], [6, 9, 13], [7, 10, 14], [8, 13, 14]] 10 false = [[9], [7, 14], [6, 7, 8], [8, 13, 14]] := rfl
  have hn0_10 : isNormCNF [[9], [7, 14], [6, 7, 8], [8, 13, 14]] = true := rfl
  have hr1_10 : restrictCNF [[9, 10], [6, 7, 8], [6, 9, 13], [7, 10, 14], [8, 13, 14]] 10 true = [[6, 7, 8], [6, 9, 13], [8, 13, 14]] := rfl
  have hn1_10 : isNormCNF [[6, 7, 8], [6, 9, 13], [8, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[9, 10], [6, 7, 8], [6, 9, 13], [7, 10, 14], [8, 13, 14]] 13 false = [[6, 9], [8, 14], [9, 10], [6, 7, 8], [7, 10, 14]] := rfl
  have hn0_13 : isNormCNF [[6, 9], [8, 14], [9, 10], [6, 7, 8], [7, 10, 14]] = true := rfl
  have hr1_13 : restrictCNF [[9, 10], [6, 7, 8], [6, 9, 13], [7, 10, 14], [8, 13, 14]] 13 true = [[9, 10], [6, 7, 8], [7, 10, 14]] := rfl
  have hn1_13 : isNormCNF [[9, 10], [6, 7, 8], [7, 10, 14]] = true := rfl
  have hr0_14 : restrictCNF [[9, 10], [6, 7, 8], [6, 9, 13], [7, 10, 14], [8, 13, 14]] 14 false = [[7, 10], [8, 13], [9, 10], [6, 7, 8], [6, 9, 13]] := rfl
  have hn0_14 : isNormCNF [[7, 10], [8, 13], [9, 10], [6, 7, 8], [6, 9, 13]] = true := rfl
  have hr1_14 : restrictCNF [[9, 10], [6, 7, 8], [6, 9, 13], [7, 10, 14], [8, 13, 14]] 14 true = [[9, 10], [6, 7, 8], [6, 9, 13]] := rfl
  have hn1_14 : isNormCNF [[9, 10], [6, 7, 8], [6, 9, 13]] = true := rfl
  cnf_first_gate (vs := [6, 7, 8, 9, 10, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_58) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_58) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_116) (fg_km3 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_58)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_58) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_58) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_177) (fg_km3 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_58)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_58) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_58) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_186) (fg_km2_d2 hn hn1_6 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_206)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_58) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_58) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_199) (fg_km2_d2 hn hn1_6 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_208)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_58) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_58) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_209) (fg_km3 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_58)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_58) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_58) (fg_km2_d2 hn hn1_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_210) (fg_km3 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_58)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_116) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_116) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_177) (fg_km3 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_116)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_116) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_116) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_186) (fg_km2_d2 hn hn1_7 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_206)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_116) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_116) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_199) (fg_km2_d2 hn hn1_7 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_208)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_116) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_116) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_209) (fg_km3 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_116)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_116) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_116) (fg_km2_d2 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_210) (fg_km3 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_116)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_177) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_177) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_186) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_206)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_177) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_177) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_199) (fg_km2_d2 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_208)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_177) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_177) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_209) (fg_km3 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_177)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_177) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_177) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_210) (fg_km3 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_177)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_186) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_186) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_206) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_206)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_186) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_186) (fg_km1_d2 hn hn0_13 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_206) (fg_km1_d2 hn hn1_13 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_206)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_186) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_186) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_206) (fg_km1_d2 hn hn1_14 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_206)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_199) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_199) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_208) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_208)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_199) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_199) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_208) (fg_km1_d2 hn hn1_14 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_208)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_209) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_209) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_210) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_209)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_212 : FcLB (evalCNF [[7, 10, 14], [8, 11, 14], [9, 10, 11]]) 7 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_79

theorem s_K5_p_213 : FcLB (evalCNF [[6, 7, 8], [7, 10, 14], [8, 11, 14]]) 7 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_27

theorem s_K5_p_214 : FcLB (evalCNF [[7, 8], [7, 10], [8, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_215 : FcLB (evalCNF [[9], [7, 8], [7, 10], [8, 11]]) 5 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_214

theorem s_K5_p_216 : FcLB (evalCNF [[7, 10], [8, 11], [9, 10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_217 : FcLB (evalCNF [[6, 8], [6, 9], [8, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_218 : FcLB (evalCNF [[10], [6, 8], [6, 9], [8, 11]]) 5 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_217

theorem s_K5_p_219 : FcLB (evalCNF [[6, 9], [8, 11], [9, 10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_220 : FcLB (evalCNF [[6, 7], [6, 9], [7, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_221 : FcLB (evalCNF [[11], [6, 7], [6, 9], [7, 10]]) 5 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_220

theorem s_K5_p_222 : FcLB (evalCNF [[6, 9], [7, 10], [9, 10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_223 : FcLB (evalCNF [[7, 10], [8, 11], [10, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_224 : FcLB (evalCNF [[6], [7, 10], [8, 11], [10, 11]]) 5 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_223

theorem s_K5_p_225 : FcLB (evalCNF [[7, 10], [8, 11], [6, 7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_226 : FcLB (evalCNF [[6, 9], [8, 11], [9, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_227 : FcLB (evalCNF [[7], [6, 9], [8, 11], [9, 11]]) 5 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_226

theorem s_K5_p_228 : FcLB (evalCNF [[6, 9], [8, 11], [6, 7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_229 : FcLB (evalCNF [[6, 9], [7, 10], [8, 11], [6, 7, 8], [9, 10, 11]]) 8 :=
  have hn : isNormCNF [[6, 9], [7, 10], [8, 11], [6, 7, 8], [9, 10, 11]] = true := rfl
  have hr0_6 : restrictCNF [[6, 9], [7, 10], [8, 11], [6, 7, 8], [9, 10, 11]] 6 false = [[9], [7, 8], [7, 10], [8, 11]] := rfl
  have hr1_6 : restrictCNF [[6, 9], [7, 10], [8, 11], [6, 7, 8], [9, 10, 11]] 6 true = [[7, 10], [8, 11], [9, 10, 11]] := rfl
  have hr0_7 : restrictCNF [[6, 9], [7, 10], [8, 11], [6, 7, 8], [9, 10, 11]] 7 false = [[10], [6, 8], [6, 9], [8, 11]] := rfl
  have hn0_7 : isNormCNF [[10], [6, 8], [6, 9], [8, 11]] = true := rfl
  have hr1_7 : restrictCNF [[6, 9], [7, 10], [8, 11], [6, 7, 8], [9, 10, 11]] 7 true = [[6, 9], [8, 11], [9, 10, 11]] := rfl
  have hn1_7 : isNormCNF [[6, 9], [8, 11], [9, 10, 11]] = true := rfl
  have hr0_8 : restrictCNF [[6, 9], [7, 10], [8, 11], [6, 7, 8], [9, 10, 11]] 8 false = [[11], [6, 7], [6, 9], [7, 10]] := rfl
  have hn0_8 : isNormCNF [[11], [6, 7], [6, 9], [7, 10]] = true := rfl
  have hr1_8 : restrictCNF [[6, 9], [7, 10], [8, 11], [6, 7, 8], [9, 10, 11]] 8 true = [[6, 9], [7, 10], [9, 10, 11]] := rfl
  have hn1_8 : isNormCNF [[6, 9], [7, 10], [9, 10, 11]] = true := rfl
  have hr0_9 : restrictCNF [[6, 9], [7, 10], [8, 11], [6, 7, 8], [9, 10, 11]] 9 false = [[6], [7, 10], [8, 11], [10, 11]] := rfl
  have hn0_9 : isNormCNF [[6], [7, 10], [8, 11], [10, 11]] = true := rfl
  have hr1_9 : restrictCNF [[6, 9], [7, 10], [8, 11], [6, 7, 8], [9, 10, 11]] 9 true = [[7, 10], [8, 11], [6, 7, 8]] := rfl
  have hn1_9 : isNormCNF [[7, 10], [8, 11], [6, 7, 8]] = true := rfl
  have hr0_10 : restrictCNF [[6, 9], [7, 10], [8, 11], [6, 7, 8], [9, 10, 11]] 10 false = [[7], [6, 9], [8, 11], [9, 11]] := rfl
  have hn0_10 : isNormCNF [[7], [6, 9], [8, 11], [9, 11]] = true := rfl
  have hr1_10 : restrictCNF [[6, 9], [7, 10], [8, 11], [6, 7, 8], [9, 10, 11]] 10 true = [[6, 9], [8, 11], [6, 7, 8]] := rfl
  have hn1_10 : isNormCNF [[6, 9], [8, 11], [6, 7, 8]] = true := rfl
  have hr0_11 : restrictCNF [[6, 9], [7, 10], [8, 11], [6, 7, 8], [9, 10, 11]] 11 false = [[8], [6, 9], [7, 10], [9, 10]] := rfl
  have hn0_11 : isNormCNF [[8], [6, 9], [7, 10], [9, 10]] = true := rfl
  have hr1_11 : restrictCNF [[6, 9], [7, 10], [8, 11], [6, 7, 8], [9, 10, 11]] 11 true = [[6, 9], [7, 10], [6, 7, 8]] := rfl
  have hn1_11 : isNormCNF [[6, 9], [7, 10], [6, 7, 8]] = true := rfl
  cnf_first_gate (vs := [6, 7, 8, 9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_215) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_215) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_216) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_216)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_215) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_215) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_216) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_216)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_215) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_215) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_216) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_216)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_215) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_215) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_216) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_216)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_215) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_215) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_216) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_216)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_218) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_218) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_219) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_219)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_218) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_218) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_219) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_219)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_218) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_218) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_219) (fg_km1_d2 hn hn1_10 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_219)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_218) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_218) (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_219) (fg_km1_d2 hn hn1_11 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_219)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_221) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_221) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_222) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_222)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_221) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_221) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_222) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_222)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_221) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_221) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_222) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_222)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_224) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_224) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_225) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_225)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_224) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_224) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_225) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_225)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_227) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_227) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_228) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_228)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_K5_p_230 : FcLB (evalCNF [[6, 9], [6, 7, 8], [7, 10, 14], [8, 11, 14], [9, 10, 11]]) 10 :=
  have hn : isNormCNF [[6, 9], [6, 7, 8], [7, 10, 14], [8, 11, 14], [9, 10, 11]] = true := rfl
  have hr0_6 : restrictCNF [[6, 9], [6, 7, 8], [7, 10, 14], [8, 11, 14], [9, 10, 11]] 6 false = [[9], [7, 8], [7, 10, 14], [8, 11, 14]] := rfl
  have hr1_6 : restrictCNF [[6, 9], [6, 7, 8], [7, 10, 14], [8, 11, 14], [9, 10, 11]] 6 true = [[7, 10, 14], [8, 11, 14], [9, 10, 11]] := rfl
  have hr0_7 : restrictCNF [[6, 9], [6, 7, 8], [7, 10, 14], [8, 11, 14], [9, 10, 11]] 7 false = [[6, 8], [6, 9], [10, 14], [8, 11, 14], [9, 10, 11]] := rfl
  have hn0_7 : isNormCNF [[6, 8], [6, 9], [10, 14], [8, 11, 14], [9, 10, 11]] = true := rfl
  have hr1_7 : restrictCNF [[6, 9], [6, 7, 8], [7, 10, 14], [8, 11, 14], [9, 10, 11]] 7 true = [[6, 9], [8, 11, 14], [9, 10, 11]] := rfl
  have hn1_7 : isNormCNF [[6, 9], [8, 11, 14], [9, 10, 11]] = true := rfl
  have hr0_8 : restrictCNF [[6, 9], [6, 7, 8], [7, 10, 14], [8, 11, 14], [9, 10, 11]] 8 false = [[6, 7], [6, 9], [11, 14], [7, 10, 14], [9, 10, 11]] := rfl
  have hn0_8 : isNormCNF [[6, 7], [6, 9], [11, 14], [7, 10, 14], [9, 10, 11]] = true := rfl
  have hr1_8 : restrictCNF [[6, 9], [6, 7, 8], [7, 10, 14], [8, 11, 14], [9, 10, 11]] 8 true = [[6, 9], [7, 10, 14], [9, 10, 11]] := rfl
  have hn1_8 : isNormCNF [[6, 9], [7, 10, 14], [9, 10, 11]] = true := rfl
  have hr0_9 : restrictCNF [[6, 9], [6, 7, 8], [7, 10, 14], [8, 11, 14], [9, 10, 11]] 9 false = [[6], [10, 11], [7, 10, 14], [8, 11, 14]] := rfl
  have hn0_9 : isNormCNF [[6], [10, 11], [7, 10, 14], [8, 11, 14]] = true := rfl
  have hr1_9 : restrictCNF [[6, 9], [6, 7, 8], [7, 10, 14], [8, 11, 14], [9, 10, 11]] 9 true = [[6, 7, 8], [7, 10, 14], [8, 11, 14]] := rfl
  have hn1_9 : isNormCNF [[6, 7, 8], [7, 10, 14], [8, 11, 14]] = true := rfl
  have hr0_10 : restrictCNF [[6, 9], [6, 7, 8], [7, 10, 14], [8, 11, 14], [9, 10, 11]] 10 false = [[6, 9], [7, 14], [9, 11], [6, 7, 8], [8, 11, 14]] := rfl
  have hn0_10 : isNormCNF [[6, 9], [7, 14], [9, 11], [6, 7, 8], [8, 11, 14]] = true := rfl
  have hr1_10 : restrictCNF [[6, 9], [6, 7, 8], [7, 10, 14], [8, 11, 14], [9, 10, 11]] 10 true = [[6, 9], [6, 7, 8], [8, 11, 14]] := rfl
  have hn1_10 : isNormCNF [[6, 9], [6, 7, 8], [8, 11, 14]] = true := rfl
  have hr0_11 : restrictCNF [[6, 9], [6, 7, 8], [7, 10, 14], [8, 11, 14], [9, 10, 11]] 11 false = [[6, 9], [8, 14], [9, 10], [6, 7, 8], [7, 10, 14]] := rfl
  have hn0_11 : isNormCNF [[6, 9], [8, 14], [9, 10], [6, 7, 8], [7, 10, 14]] = true := rfl
  have hr1_11 : restrictCNF [[6, 9], [6, 7, 8], [7, 10, 14], [8, 11, 14], [9, 10, 11]] 11 true = [[6, 9], [6, 7, 8], [7, 10, 14]] := rfl
  have hn1_11 : isNormCNF [[6, 9], [6, 7, 8], [7, 10, 14]] = true := rfl
  have hr0_14 : restrictCNF [[6, 9], [6, 7, 8], [7, 10, 14], [8, 11, 14], [9, 10, 11]] 14 false = [[6, 9], [7, 10], [8, 11], [6, 7, 8], [9, 10, 11]] := rfl
  have hn0_14 : isNormCNF [[6, 9], [7, 10], [8, 11], [6, 7, 8], [9, 10, 11]] = true := rfl
  have hr1_14 : restrictCNF [[6, 9], [6, 7, 8], [7, 10, 14], [8, 11, 14], [9, 10, 11]] 14 true = [[6, 9], [6, 7, 8], [9, 10, 11]] := rfl
  have hn1_14 : isNormCNF [[6, 9], [6, 7, 8], [9, 10, 11]] = true := rfl
  cnf_first_gate (vs := [6, 7, 8, 9, 10, 11, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_59) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_59) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_212) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_212)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_59) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_59) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_212) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_212)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_59) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_59) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_212) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_212)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_59) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_59) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_212) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_212)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_59) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_59) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_212) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_212)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_59) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_59) (fg_km1_d2 hn hn0_14 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_212) (fg_km1_d2 hn hn1_14 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_212)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_117) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_117) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_178) (fg_km3 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_117)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_117) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_117) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_187) (fg_km2_d2 hn hn1_7 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_213)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_117) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_117) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_200) (fg_km3 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_117)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_117) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_117) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_209) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_117)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_117) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_117) (fg_km2_d2 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_229) (fg_km3 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_117)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_178) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_178) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_187) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_213)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_178) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_178) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_200) (fg_km3 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_178)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_178) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_178) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_209) (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_178)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_178) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_178) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_229) (fg_km3 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_178)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_187) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_187) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_213) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_213)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_187) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_187) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_213) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_213)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_187) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_187) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_213) (fg_km1_d2 hn hn1_14 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_213)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_200) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_200) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_209) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_200)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_200) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_200) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_229) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_200)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_209) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_209) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_229) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_209)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_231 : FcLB (evalCNF [[6, 9, 13], [8, 11, 13], [9, 10, 11]]) 7 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_15

theorem s_K5_p_232 : FcLB (evalCNF [[6, 7, 8], [6, 9, 13], [8, 11, 13]]) 7 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_98

theorem s_K5_p_233 : FcLB (evalCNF [[7, 10], [6, 7, 8], [6, 9, 13], [8, 11, 13], [9, 10, 11]]) 10 :=
  have hn : isNormCNF [[7, 10], [6, 7, 8], [6, 9, 13], [8, 11, 13], [9, 10, 11]] = true := rfl
  have hr0_6 : restrictCNF [[7, 10], [6, 7, 8], [6, 9, 13], [8, 11, 13], [9, 10, 11]] 6 false = [[7, 8], [7, 10], [9, 13], [8, 11, 13], [9, 10, 11]] := rfl
  have hr1_6 : restrictCNF [[7, 10], [6, 7, 8], [6, 9, 13], [8, 11, 13], [9, 10, 11]] 6 true = [[7, 10], [8, 11, 13], [9, 10, 11]] := rfl
  have hn1_6 : isNormCNF [[7, 10], [8, 11, 13], [9, 10, 11]] = true := rfl
  have hr0_7 : restrictCNF [[7, 10], [6, 7, 8], [6, 9, 13], [8, 11, 13], [9, 10, 11]] 7 false = [[10], [6, 8], [6, 9, 13], [8, 11, 13]] := rfl
  have hn0_7 : isNormCNF [[10], [6, 8], [6, 9, 13], [8, 11, 13]] = true := rfl
  have hr1_7 : restrictCNF [[7, 10], [6, 7, 8], [6, 9, 13], [8, 11, 13], [9, 10, 11]] 7 true = [[6, 9, 13], [8, 11, 13], [9, 10, 11]] := rfl
  have hn1_7 : isNormCNF [[6, 9, 13], [8, 11, 13], [9, 10, 11]] = true := rfl
  have hr0_8 : restrictCNF [[7, 10], [6, 7, 8], [6, 9, 13], [8, 11, 13], [9, 10, 11]] 8 false = [[6, 7], [7, 10], [11, 13], [6, 9, 13], [9, 10, 11]] := rfl
  have hn0_8 : isNormCNF [[6, 7], [7, 10], [11, 13], [6, 9, 13], [9, 10, 11]] = true := rfl
  have hr1_8 : restrictCNF [[7, 10], [6, 7, 8], [6, 9, 13], [8, 11, 13], [9, 10, 11]] 8 true = [[7, 10], [6, 9, 13], [9, 10, 11]] := rfl
  have hn1_8 : isNormCNF [[7, 10], [6, 9, 13], [9, 10, 11]] = true := rfl
  have hr0_9 : restrictCNF [[7, 10], [6, 7, 8], [6, 9, 13], [8, 11, 13], [9, 10, 11]] 9 false = [[6, 13], [7, 10], [10, 11], [6, 7, 8], [8, 11, 13]] := rfl
  have hn0_9 : isNormCNF [[6, 13], [7, 10], [10, 11], [6, 7, 8], [8, 11, 13]] = true := rfl
  have hr1_9 : restrictCNF [[7, 10], [6, 7, 8], [6, 9, 13], [8, 11, 13], [9, 10, 11]] 9 true = [[7, 10], [6, 7, 8], [8, 11, 13]] := rfl
  have hn1_9 : isNormCNF [[7, 10], [6, 7, 8], [8, 11, 13]] = true := rfl
  have hr0_10 : restrictCNF [[7, 10], [6, 7, 8], [6, 9, 13], [8, 11, 13], [9, 10, 11]] 10 false = [[7], [9, 11], [6, 9, 13], [8, 11, 13]] := rfl
  have hn0_10 : isNormCNF [[7], [9, 11], [6, 9, 13], [8, 11, 13]] = true := rfl
  have hr1_10 : restrictCNF [[7, 10], [6, 7, 8], [6, 9, 13], [8, 11, 13], [9, 10, 11]] 10 true = [[6, 7, 8], [6, 9, 13], [8, 11, 13]] := rfl
  have hn1_10 : isNormCNF [[6, 7, 8], [6, 9, 13], [8, 11, 13]] = true := rfl
  have hr0_11 : restrictCNF [[7, 10], [6, 7, 8], [6, 9, 13], [8, 11, 13], [9, 10, 11]] 11 false = [[7, 10], [8, 13], [9, 10], [6, 7, 8], [6, 9, 13]] := rfl
  have hn0_11 : isNormCNF [[7, 10], [8, 13], [9, 10], [6, 7, 8], [6, 9, 13]] = true := rfl
  have hr1_11 : restrictCNF [[7, 10], [6, 7, 8], [6, 9, 13], [8, 11, 13], [9, 10, 11]] 11 true = [[7, 10], [6, 7, 8], [6, 9, 13]] := rfl
  have hn1_11 : isNormCNF [[7, 10], [6, 7, 8], [6, 9, 13]] = true := rfl
  have hr0_13 : restrictCNF [[7, 10], [6, 7, 8], [6, 9, 13], [8, 11, 13], [9, 10, 11]] 13 false = [[6, 9], [7, 10], [8, 11], [6, 7, 8], [9, 10, 11]] := rfl
  have hn0_13 : isNormCNF [[6, 9], [7, 10], [8, 11], [6, 7, 8], [9, 10, 11]] = true := rfl
  have hr1_13 : restrictCNF [[7, 10], [6, 7, 8], [6, 9, 13], [8, 11, 13], [9, 10, 11]] 13 true = [[7, 10], [6, 7, 8], [9, 10, 11]] := rfl
  have hn1_13 : isNormCNF [[7, 10], [6, 7, 8], [9, 10, 11]] = true := rfl
  cnf_first_gate (vs := [6, 7, 8, 9, 10, 11, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_60) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_60) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_118) (fg_km2_d2 hn hn1_6 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_231)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_60) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_60) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_179) (fg_km3 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_60)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_60) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_60) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_188) (fg_km3 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_60)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_60) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_60) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_201) (fg_km2_d2 hn hn1_6 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_232)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_60) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_60) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_210) (fg_km3 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_60)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_60) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_60) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_229) (fg_km3 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_60)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_118) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_118) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_231) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_231)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_118) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_118) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_231) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_231)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_118) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_118) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_231) (fg_km1_d2 hn hn1_10 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_231)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_118) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_118) (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_231) (fg_km1_d2 hn hn1_11 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_231)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_118) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_118) (fg_km1_d2 hn hn0_13 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_231) (fg_km1_d2 hn hn1_13 hr1_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_231)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_179) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_179) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_188) (fg_km3 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_179)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_179) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_179) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_201) (fg_km2_d2 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_232)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_179) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_179) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_210) (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_179)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_179) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_179) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_229) (fg_km3 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_179)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_188) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_188) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_201) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_232)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_188) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_188) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_210) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_188)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_188) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_188) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_229) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_188)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_201) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_201) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_232) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_232)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_201) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_201) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_232) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_232)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_210) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_210) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_229) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_210)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_234 : FcLB (evalCNF [[6, 7, 8], [6, 9, 13], [7, 10, 14], [9, 10, 11], [8, 11, 13, 14]]) 12 :=
  have hn : isNormCNF [[6, 7, 8], [6, 9, 13], [7, 10, 14], [9, 10, 11], [8, 11, 13, 14]] = true := rfl
  have hr0_6 : restrictCNF [[6, 7, 8], [6, 9, 13], [7, 10, 14], [9, 10, 11], [8, 11, 13, 14]] 6 false = [[7, 8], [9, 13], [7, 10, 14], [9, 10, 11], [8, 11, 13, 14]] := rfl
  have hr1_6 : restrictCNF [[6, 7, 8], [6, 9, 13], [7, 10, 14], [9, 10, 11], [8, 11, 13, 14]] 6 true = [[7, 10, 14], [9, 10, 11], [8, 11, 13, 14]] := rfl
  have hn1_6 : isNormCNF [[7, 10, 14], [9, 10, 11], [8, 11, 13, 14]] = true := rfl
  have hr0_7 : restrictCNF [[6, 7, 8], [6, 9, 13], [7, 10, 14], [9, 10, 11], [8, 11, 13, 14]] 7 false = [[6, 8], [10, 14], [6, 9, 13], [9, 10, 11], [8, 11, 13, 14]] := rfl
  have hn0_7 : isNormCNF [[6, 8], [10, 14], [6, 9, 13], [9, 10, 11], [8, 11, 13, 14]] = true := rfl
  have hr1_7 : restrictCNF [[6, 7, 8], [6, 9, 13], [7, 10, 14], [9, 10, 11], [8, 11, 13, 14]] 7 true = [[6, 9, 13], [9, 10, 11], [8, 11, 13, 14]] := rfl
  have hn1_7 : isNormCNF [[6, 9, 13], [9, 10, 11], [8, 11, 13, 14]] = true := rfl
  have hr0_8 : restrictCNF [[6, 7, 8], [6, 9, 13], [7, 10, 14], [9, 10, 11], [8, 11, 13, 14]] 8 false = [[6, 7], [6, 9, 13], [7, 10, 14], [9, 10, 11], [11, 13, 14]] := rfl
  have hn0_8 : isNormCNF [[6, 7], [6, 9, 13], [7, 10, 14], [9, 10, 11], [11, 13, 14]] = true := rfl
  have hr1_8 : restrictCNF [[6, 7, 8], [6, 9, 13], [7, 10, 14], [9, 10, 11], [8, 11, 13, 14]] 8 true = [[6, 9, 13], [7, 10, 14], [9, 10, 11]] := rfl
  have hn1_8 : isNormCNF [[6, 9, 13], [7, 10, 14], [9, 10, 11]] = true := rfl
  have hr0_9 : restrictCNF [[6, 7, 8], [6, 9, 13], [7, 10, 14], [9, 10, 11], [8, 11, 13, 14]] 9 false = [[6, 13], [10, 11], [6, 7, 8], [7, 10, 14], [8, 11, 13, 14]] := rfl
  have hn0_9 : isNormCNF [[6, 13], [10, 11], [6, 7, 8], [7, 10, 14], [8, 11, 13, 14]] = true := rfl
  have hr1_9 : restrictCNF [[6, 7, 8], [6, 9, 13], [7, 10, 14], [9, 10, 11], [8, 11, 13, 14]] 9 true = [[6, 7, 8], [7, 10, 14], [8, 11, 13, 14]] := rfl
  have hn1_9 : isNormCNF [[6, 7, 8], [7, 10, 14], [8, 11, 13, 14]] = true := rfl
  have hr0_10 : restrictCNF [[6, 7, 8], [6, 9, 13], [7, 10, 14], [9, 10, 11], [8, 11, 13, 14]] 10 false = [[7, 14], [9, 11], [6, 7, 8], [6, 9, 13], [8, 11, 13, 14]] := rfl
  have hn0_10 : isNormCNF [[7, 14], [9, 11], [6, 7, 8], [6, 9, 13], [8, 11, 13, 14]] = true := rfl
  have hr1_10 : restrictCNF [[6, 7, 8], [6, 9, 13], [7, 10, 14], [9, 10, 11], [8, 11, 13, 14]] 10 true = [[6, 7, 8], [6, 9, 13], [8, 11, 13, 14]] := rfl
  have hn1_10 : isNormCNF [[6, 7, 8], [6, 9, 13], [8, 11, 13, 14]] = true := rfl
  have hr0_11 : restrictCNF [[6, 7, 8], [6, 9, 13], [7, 10, 14], [9, 10, 11], [8, 11, 13, 14]] 11 false = [[9, 10], [6, 7, 8], [6, 9, 13], [7, 10, 14], [8, 13, 14]] := rfl
  have hn0_11 : isNormCNF [[9, 10], [6, 7, 8], [6, 9, 13], [7, 10, 14], [8, 13, 14]] = true := rfl
  have hr1_11 : restrictCNF [[6, 7, 8], [6, 9, 13], [7, 10, 14], [9, 10, 11], [8, 11, 13, 14]] 11 true = [[6, 7, 8], [6, 9, 13], [7, 10, 14]] := rfl
  have hn1_11 : isNormCNF [[6, 7, 8], [6, 9, 13], [7, 10, 14]] = true := rfl
  have hr0_13 : restrictCNF [[6, 7, 8], [6, 9, 13], [7, 10, 14], [9, 10, 11], [8, 11, 13, 14]] 13 false = [[6, 9], [6, 7, 8], [7, 10, 14], [8, 11, 14], [9, 10, 11]] := rfl
  have hn0_13 : isNormCNF [[6, 9], [6, 7, 8], [7, 10, 14], [8, 11, 14], [9, 10, 11]] = true := rfl
  have hr1_13 : restrictCNF [[6, 7, 8], [6, 9, 13], [7, 10, 14], [9, 10, 11], [8, 11, 13, 14]] 13 true = [[6, 7, 8], [7, 10, 14], [9, 10, 11]] := rfl
  have hn1_13 : isNormCNF [[6, 7, 8], [7, 10, 14], [9, 10, 11]] = true := rfl
  have hr0_14 : restrictCNF [[6, 7, 8], [6, 9, 13], [7, 10, 14], [9, 10, 11], [8, 11, 13, 14]] 14 false = [[7, 10], [6, 7, 8], [6, 9, 13], [8, 11, 13], [9, 10, 11]] := rfl
  have hn0_14 : isNormCNF [[7, 10], [6, 7, 8], [6, 9, 13], [8, 11, 13], [9, 10, 11]] = true := rfl
  have hr1_14 : restrictCNF [[6, 7, 8], [6, 9, 13], [7, 10, 14], [9, 10, 11], [8, 11, 13, 14]] 14 true = [[6, 7, 8], [6, 9, 13], [9, 10, 11]] := rfl
  have hn1_14 : isNormCNF [[6, 7, 8], [6, 9, 13], [9, 10, 11]] = true := rfl
  cnf_first_gate (vs := [6, 7, 8, 9, 10, 11, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_65) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_65) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_123) (fg_km3 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_65)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_65) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_65) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_180) (fg_km3 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_65)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_65) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_65) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_193) (fg_km3 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_65)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_65) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_65) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_204) (fg_km3 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_65)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_65) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_65) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_211) (fg_km3 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_65)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_65) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_65) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_230) (fg_km3 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_65)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_65) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_65) (fg_km2_d2 hn hn1_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_233) (fg_km3 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_65)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_123) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_123) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_180) (fg_km3 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_123)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_123) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_123) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_193) (fg_km3 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_123)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_123) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_123) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_204) (fg_km3 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_123)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_123) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_123) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_211) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_123)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_123) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_123) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_230) (fg_km3 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_123)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_123) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_123) (fg_km2_d2 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_233) (fg_km3 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_123)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_180) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_180) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_193) (fg_km3 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_180)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_180) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_180) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_204) (fg_km3 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_180)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_180) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_180) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_211) (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_180)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_180) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_180) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_230) (fg_km3 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_180)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_180) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_180) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_233) (fg_km3 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_180)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_193) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_193) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_204) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_193)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_193) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_193) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_211) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_193)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_193) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_193) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_230) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_193)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_193) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_193) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_233) (fg_km3 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_193)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_204) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_204) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_211) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_204)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_204) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_204) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_230) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_204)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_204) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_204) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_233) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_204)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_211) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_211) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_230) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_211)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_211) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_211) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_233) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_211)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_230) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_230) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_233) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_230)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_235 : FcLB (evalCNF [[6, 7, 8], [9, 10, 11], [6, 9, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]]) 13 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_234

theorem s_K5_p_236 : FcLB (evalCNF [[9, 11], [9, 12, 13], [11, 13, 14]]) 6 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9

theorem s_K5_p_237 : FcLB (evalCNF [[7], [9, 11], [9, 12, 13], [11, 13, 14]]) 7 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_236

theorem s_K5_p_238 : FcLB (evalCNF [[9, 11], [12, 14], [9, 12, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_239 : FcLB (evalCNF [[8], [9, 11], [12, 14], [9, 12, 13]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_238

theorem s_K5_p_240 : FcLB (evalCNF [[9, 11], [11, 13], [9, 12, 13]]) 5 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8

theorem s_K5_p_241 : FcLB (evalCNF [[9, 11], [8, 11, 13], [9, 12, 13]]) 6 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_240

theorem s_K5_p_242 : FcLB (evalCNF [[9, 11], [9, 12, 13], [8, 11, 13, 14]]) 7 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_241

theorem s_K5_p_243 : FcLB (evalCNF [[7, 8], [8, 14], [7, 12, 14]]) 5 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_25

theorem s_K5_p_244 : FcLB (evalCNF [[7, 8], [7, 12, 14], [8, 11, 14]]) 6 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_243

theorem s_K5_p_245 : FcLB (evalCNF [[7, 8], [7, 12, 14], [8, 11, 13, 14]]) 7 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_244

theorem s_K5_p_246 : FcLB (evalCNF [[7, 8], [7, 12, 14], [8, 13, 14]]) 6 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_33

theorem s_K5_p_247 : FcLB (evalCNF [[9], [7, 8], [7, 12, 14], [8, 13, 14]]) 7 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_246

theorem s_K5_p_248 : FcLB (evalCNF [[12], [9, 11]]) 2 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_153

theorem s_K5_p_249 : FcLB (evalCNF [[8], [12], [9, 11]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_248

end FcKernel.Certs
