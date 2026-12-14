import FcKernel.CertHelpers

namespace FcKernel.Certs

theorem s_Prism_rung_p_0 : FcLB (evalCNF [[11]]) 0 :=
  cnf_triv [[11]]

theorem s_Prism_rung_p_1 : FcLB (evalCNF [[10], [11]]) 1 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_0

theorem s_Prism_rung_p_2 : FcLB (evalCNF [[10]]) 0 :=
  cnf_triv [[10]]

theorem s_Prism_rung_p_3 : FcLB (evalCNF [[10, 11]]) 1 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_2

theorem s_Prism_rung_p_4 : FcLB (evalCNF [[11]]) 0 :=
  cnf_triv [[11]]

theorem s_Prism_rung_p_5 : FcLB (evalCNF [[9], [11]]) 1 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_4

theorem s_Prism_rung_p_6 : FcLB (evalCNF [[9]]) 0 :=
  cnf_triv [[9]]

theorem s_Prism_rung_p_7 : FcLB (evalCNF [[9, 11]]) 1 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_6

theorem s_Prism_rung_p_8 : FcLB (evalCNF [[9, 10], [9, 11], [10, 11]]) 4 :=
  have hn : isNormCNF [[9, 10], [9, 11], [10, 11]] = true := rfl
  have hr0_9 : restrictCNF [[9, 10], [9, 11], [10, 11]] 9 false = [[10], [11]] := rfl
  have hr1_9 : restrictCNF [[9, 10], [9, 11], [10, 11]] 9 true = [[10, 11]] := rfl
  have hr0_10 : restrictCNF [[9, 10], [9, 11], [10, 11]] 10 false = [[9], [11]] := rfl
  have hn0_10 : isNormCNF [[9], [11]] = true := rfl
  have hr1_10 : restrictCNF [[9, 10], [9, 11], [10, 11]] 10 true = [[9, 11]] := rfl
  have hn1_10 : isNormCNF [[9, 11]] = true := rfl
  have hr0_11 : restrictCNF [[9, 10], [9, 11], [10, 11]] 11 false = [[9], [10]] := rfl
  have hn0_11 : isNormCNF [[9], [10]] = true := rfl
  have hr1_11 : restrictCNF [[9, 10], [9, 11], [10, 11]] 11 true = [[9, 10]] := rfl
  have hn1_11 : isNormCNF [[9, 10]] = true := rfl
  cnf_first_gate (vs := [9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_Prism_rung_p_1) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_Prism_rung_p_1) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_Prism_rung_p_3) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_Prism_rung_p_3)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_Prism_rung_p_1) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_Prism_rung_p_1) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_Prism_rung_p_3) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_Prism_rung_p_3)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_Prism_rung_p_5) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_Prism_rung_p_5) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_Prism_rung_p_7) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_Prism_rung_p_7)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩

theorem s_Prism_rung_p_9 : FcLB (evalCNF [[8], [9, 10], [9, 11], [10, 11]]) 5 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_8

theorem s_Prism_rung_p_10 : FcLB (evalCNF [[7], [8], [9, 10], [9, 11], [10, 11]]) 6 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_9

theorem s_Prism_rung_p_11 : FcLB (evalCNF [[7], [9, 10], [9, 11], [10, 11]]) 5 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_8

theorem s_Prism_rung_p_12 : FcLB (evalCNF [[7, 8], [9, 10], [9, 11], [10, 11]]) 6 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_11

theorem s_Prism_rung_p_13 : FcLB (evalCNF [[6], [8], [9, 10], [9, 11], [10, 11]]) 6 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_9

theorem s_Prism_rung_p_14 : FcLB (evalCNF [[6], [9, 10], [9, 11], [10, 11]]) 5 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_8

theorem s_Prism_rung_p_15 : FcLB (evalCNF [[6, 8], [9, 10], [9, 11], [10, 11]]) 6 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_14

theorem s_Prism_rung_p_16 : FcLB (evalCNF [[6], [7], [9, 10], [9, 11], [10, 11]]) 6 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_11

theorem s_Prism_rung_p_17 : FcLB (evalCNF [[6, 7], [9, 10], [9, 11], [10, 11]]) 6 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_14

theorem s_Prism_rung_p_18 : FcLB (evalCNF [[8]]) 0 :=
  cnf_triv [[8]]

theorem s_Prism_rung_p_19 : FcLB (evalCNF [[7], [8]]) 1 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_18

theorem s_Prism_rung_p_20 : FcLB (evalCNF [[7]]) 0 :=
  cnf_triv [[7]]

theorem s_Prism_rung_p_21 : FcLB (evalCNF [[7, 8]]) 1 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_20

theorem s_Prism_rung_p_22 : FcLB (evalCNF [[8]]) 0 :=
  cnf_triv [[8]]

theorem s_Prism_rung_p_23 : FcLB (evalCNF [[6], [8]]) 1 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_22

theorem s_Prism_rung_p_24 : FcLB (evalCNF [[6]]) 0 :=
  cnf_triv [[6]]

theorem s_Prism_rung_p_25 : FcLB (evalCNF [[6, 8]]) 1 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_24

theorem s_Prism_rung_p_26 : FcLB (evalCNF [[6, 7], [6, 8], [7, 8]]) 4 :=
  have hn : isNormCNF [[6, 7], [6, 8], [7, 8]] = true := rfl
  have hr0_6 : restrictCNF [[6, 7], [6, 8], [7, 8]] 6 false = [[7], [8]] := rfl
  have hr1_6 : restrictCNF [[6, 7], [6, 8], [7, 8]] 6 true = [[7, 8]] := rfl
  have hr0_7 : restrictCNF [[6, 7], [6, 8], [7, 8]] 7 false = [[6], [8]] := rfl
  have hn0_7 : isNormCNF [[6], [8]] = true := rfl
  have hr1_7 : restrictCNF [[6, 7], [6, 8], [7, 8]] 7 true = [[6, 8]] := rfl
  have hn1_7 : isNormCNF [[6, 8]] = true := rfl
  have hr0_8 : restrictCNF [[6, 7], [6, 8], [7, 8]] 8 false = [[6], [7]] := rfl
  have hn0_8 : isNormCNF [[6], [7]] = true := rfl
  have hr1_8 : restrictCNF [[6, 7], [6, 8], [7, 8]] 8 true = [[6, 7]] := rfl
  have hn1_8 : isNormCNF [[6, 7]] = true := rfl
  cnf_first_gate (vs := [6, 7, 8]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_Prism_rung_p_19) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_Prism_rung_p_19) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_Prism_rung_p_21) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_Prism_rung_p_21)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_Prism_rung_p_19) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_Prism_rung_p_19) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_Prism_rung_p_21) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_Prism_rung_p_21)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_Prism_rung_p_23) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_Prism_rung_p_23) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_Prism_rung_p_25) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_Prism_rung_p_25)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩

theorem s_Prism_rung_p_27 : FcLB (evalCNF [[11], [6, 7], [6, 8], [7, 8]]) 5 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_26

theorem s_Prism_rung_p_28 : FcLB (evalCNF [[10], [11], [6, 7], [6, 8], [7, 8]]) 6 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_27

theorem s_Prism_rung_p_29 : FcLB (evalCNF [[10], [6, 7], [6, 8], [7, 8]]) 5 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_26

theorem s_Prism_rung_p_30 : FcLB (evalCNF [[6, 7], [6, 8], [7, 8], [10, 11]]) 6 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_29

theorem s_Prism_rung_p_31 : FcLB (evalCNF [[9], [11], [6, 7], [6, 8], [7, 8]]) 6 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_27

theorem s_Prism_rung_p_32 : FcLB (evalCNF [[9], [6, 7], [6, 8], [7, 8]]) 5 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_26

theorem s_Prism_rung_p_33 : FcLB (evalCNF [[6, 7], [6, 8], [7, 8], [9, 11]]) 6 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_32

theorem s_Prism_rung_p_34 : FcLB (evalCNF [[6, 7], [6, 8], [7, 8], [9, 10], [9, 11], [10, 11]]) 9 :=
  have hn : isNormCNF [[6, 7], [6, 8], [7, 8], [9, 10], [9, 11], [10, 11]] = true := rfl
  have hr0_6 : restrictCNF [[6, 7], [6, 8], [7, 8], [9, 10], [9, 11], [10, 11]] 6 false = [[7], [8], [9, 10], [9, 11], [10, 11]] := rfl
  have hr1_6 : restrictCNF [[6, 7], [6, 8], [7, 8], [9, 10], [9, 11], [10, 11]] 6 true = [[7, 8], [9, 10], [9, 11], [10, 11]] := rfl
  have hr0_7 : restrictCNF [[6, 7], [6, 8], [7, 8], [9, 10], [9, 11], [10, 11]] 7 false = [[6], [8], [9, 10], [9, 11], [10, 11]] := rfl
  have hn0_7 : isNormCNF [[6], [8], [9, 10], [9, 11], [10, 11]] = true := rfl
  have hr1_7 : restrictCNF [[6, 7], [6, 8], [7, 8], [9, 10], [9, 11], [10, 11]] 7 true = [[6, 8], [9, 10], [9, 11], [10, 11]] := rfl
  have hn1_7 : isNormCNF [[6, 8], [9, 10], [9, 11], [10, 11]] = true := rfl
  have hr0_8 : restrictCNF [[6, 7], [6, 8], [7, 8], [9, 10], [9, 11], [10, 11]] 8 false = [[6], [7], [9, 10], [9, 11], [10, 11]] := rfl
  have hn0_8 : isNormCNF [[6], [7], [9, 10], [9, 11], [10, 11]] = true := rfl
  have hr1_8 : restrictCNF [[6, 7], [6, 8], [7, 8], [9, 10], [9, 11], [10, 11]] 8 true = [[6, 7], [9, 10], [9, 11], [10, 11]] := rfl
  have hn1_8 : isNormCNF [[6, 7], [9, 10], [9, 11], [10, 11]] = true := rfl
  have hr0_9 : restrictCNF [[6, 7], [6, 8], [7, 8], [9, 10], [9, 11], [10, 11]] 9 false = [[10], [11], [6, 7], [6, 8], [7, 8]] := rfl
  have hn0_9 : isNormCNF [[10], [11], [6, 7], [6, 8], [7, 8]] = true := rfl
  have hr1_9 : restrictCNF [[6, 7], [6, 8], [7, 8], [9, 10], [9, 11], [10, 11]] 9 true = [[6, 7], [6, 8], [7, 8], [10, 11]] := rfl
  have hn1_9 : isNormCNF [[6, 7], [6, 8], [7, 8], [10, 11]] = true := rfl
  have hr0_10 : restrictCNF [[6, 7], [6, 8], [7, 8], [9, 10], [9, 11], [10, 11]] 10 false = [[9], [11], [6, 7], [6, 8], [7, 8]] := rfl
  have hn0_10 : isNormCNF [[9], [11], [6, 7], [6, 8], [7, 8]] = true := rfl
  have hr1_10 : restrictCNF [[6, 7], [6, 8], [7, 8], [9, 10], [9, 11], [10, 11]] 10 true = [[6, 7], [6, 8], [7, 8], [9, 11]] := rfl
  have hn1_10 : isNormCNF [[6, 7], [6, 8], [7, 8], [9, 11]] = true := rfl
  have hr0_11 : restrictCNF [[6, 7], [6, 8], [7, 8], [9, 10], [9, 11], [10, 11]] 11 false = [[9], [10], [6, 7], [6, 8], [7, 8]] := rfl
  have hn0_11 : isNormCNF [[9], [10], [6, 7], [6, 8], [7, 8]] = true := rfl
  have hr1_11 : restrictCNF [[6, 7], [6, 8], [7, 8], [9, 10], [9, 11], [10, 11]] 11 true = [[6, 7], [6, 8], [7, 8], [9, 10]] := rfl
  have hn1_11 : isNormCNF [[6, 7], [6, 8], [7, 8], [9, 10]] = true := rfl
  cnf_first_gate (vs := [6, 7, 8, 9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_Prism_rung_p_10) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_Prism_rung_p_10) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_Prism_rung_p_12) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_Prism_rung_p_12)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_Prism_rung_p_10) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_Prism_rung_p_10) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_Prism_rung_p_12) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_Prism_rung_p_12)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_Prism_rung_p_10) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_Prism_rung_p_10) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_Prism_rung_p_12) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_Prism_rung_p_12)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_Prism_rung_p_10) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_Prism_rung_p_10) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_Prism_rung_p_12) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_Prism_rung_p_12)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_Prism_rung_p_10) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_Prism_rung_p_10) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_Prism_rung_p_12) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_Prism_rung_p_12)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_Prism_rung_p_13) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_Prism_rung_p_13) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_Prism_rung_p_15) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_Prism_rung_p_15)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_Prism_rung_p_13) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_Prism_rung_p_13) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_Prism_rung_p_15) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_Prism_rung_p_15)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_Prism_rung_p_13) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_Prism_rung_p_13) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_Prism_rung_p_15) (fg_km1_d2 hn hn1_10 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_Prism_rung_p_15)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_Prism_rung_p_13) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_Prism_rung_p_13) (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_Prism_rung_p_15) (fg_km1_d2 hn hn1_11 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_Prism_rung_p_15)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_Prism_rung_p_16) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_Prism_rung_p_16) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_Prism_rung_p_17) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_Prism_rung_p_17)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_Prism_rung_p_16) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_Prism_rung_p_16) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_Prism_rung_p_17) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_Prism_rung_p_17)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_Prism_rung_p_16) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_Prism_rung_p_16) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_Prism_rung_p_17) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_Prism_rung_p_17)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_Prism_rung_p_28) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_Prism_rung_p_28) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_Prism_rung_p_30) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_Prism_rung_p_30)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_Prism_rung_p_28) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_Prism_rung_p_28) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_Prism_rung_p_30) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_Prism_rung_p_30)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_Prism_rung_p_31) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_Prism_rung_p_31) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_Prism_rung_p_33) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_Prism_rung_p_33)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_Prism_rung_p_35 : FcLB (evalCNF [[6, 8], [7, 8], [9, 11], [10, 11], [6, 7, 13], [9, 10, 13]]) 10 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_34

theorem s_Prism_rung_p_36 : FcLB (evalCNF [[7, 8], [10, 11], [6, 7, 13], [6, 8, 12], [9, 10, 13], [9, 11, 12]]) 11 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_35

theorem s_Prism_rung_p_37 : FcLB (evalCNF [[7, 8], [5, 10, 11], [6, 7, 13], [6, 8, 12], [9, 10, 13], [9, 11, 12]]) 12 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_36

theorem s_Prism_rung_p_38 : FcLB (evalCNF [[13], [10, 11]]) 2 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_3

theorem s_Prism_rung_p_39 : FcLB (evalCNF [[12], [13], [10, 11]]) 3 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_38

theorem s_Prism_rung_p_40 : FcLB (evalCNF [[10, 11], [10, 13], [11, 12]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Prism_rung_p_41 : FcLB (evalCNF [[6, 12], [6, 13], [11, 12]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Prism_rung_p_42 : FcLB (evalCNF [[6, 12], [6, 13], [10, 13]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Prism_rung_p_43 : FcLB (evalCNF [[6, 13], [10, 11], [10, 13]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Prism_rung_p_44 : FcLB (evalCNF [[6, 12], [10, 11], [11, 12]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Prism_rung_p_45 : FcLB (evalCNF [[6]]) 0 :=
  cnf_triv [[6]]

theorem s_Prism_rung_p_46 : FcLB (evalCNF [[6, 12]]) 1 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_45

theorem s_Prism_rung_p_47 : FcLB (evalCNF [[13], [6, 12]]) 2 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_46

theorem s_Prism_rung_p_48 : FcLB (evalCNF [[11], [13], [6, 12]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_47

theorem s_Prism_rung_p_49 : FcLB (evalCNF [[6]]) 0 :=
  cnf_triv [[6]]

theorem s_Prism_rung_p_50 : FcLB (evalCNF [[6, 13]]) 1 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_49

theorem s_Prism_rung_p_51 : FcLB (evalCNF [[12], [6, 13]]) 2 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_50

theorem s_Prism_rung_p_52 : FcLB (evalCNF [[10], [12], [6, 13]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_51

theorem s_Prism_rung_p_53 : FcLB (evalCNF [[10]]) 0 :=
  cnf_triv [[10]]

theorem s_Prism_rung_p_54 : FcLB (evalCNF [[10, 13]]) 1 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_53

theorem s_Prism_rung_p_55 : FcLB (evalCNF [[11], [10, 13]]) 2 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_54

theorem s_Prism_rung_p_56 : FcLB (evalCNF [[6], [11], [10, 13]]) 3 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_55

theorem s_Prism_rung_p_57 : FcLB (evalCNF [[6, 12], [6, 13], [10, 11], [10, 13], [11, 12]]) 7 :=
  have hn : isNormCNF [[6, 12], [6, 13], [10, 11], [10, 13], [11, 12]] = true := rfl
  have hr0_6 : restrictCNF [[6, 12], [6, 13], [10, 11], [10, 13], [11, 12]] 6 false = [[12], [13], [10, 11]] := rfl
  have hn0_6 : isNormCNF [[12], [13], [10, 11]] = true := rfl
  have hr1_6 : restrictCNF [[6, 12], [6, 13], [10, 11], [10, 13], [11, 12]] 6 true = [[10, 11], [10, 13], [11, 12]] := rfl
  have hr0_10 : restrictCNF [[6, 12], [6, 13], [10, 11], [10, 13], [11, 12]] 10 false = [[11], [13], [6, 12]] := rfl
  have hn0_10 : isNormCNF [[11], [13], [6, 12]] = true := rfl
  have hr1_10 : restrictCNF [[6, 12], [6, 13], [10, 11], [10, 13], [11, 12]] 10 true = [[6, 12], [6, 13], [11, 12]] := rfl
  have hn1_10 : isNormCNF [[6, 12], [6, 13], [11, 12]] = true := rfl
  have hr0_11 : restrictCNF [[6, 12], [6, 13], [10, 11], [10, 13], [11, 12]] 11 false = [[10], [12], [6, 13]] := rfl
  have hn0_11 : isNormCNF [[10], [12], [6, 13]] = true := rfl
  have hr1_11 : restrictCNF [[6, 12], [6, 13], [10, 11], [10, 13], [11, 12]] 11 true = [[6, 12], [6, 13], [10, 13]] := rfl
  have hn1_11 : isNormCNF [[6, 12], [6, 13], [10, 13]] = true := rfl
  have hr0_12 : restrictCNF [[6, 12], [6, 13], [10, 11], [10, 13], [11, 12]] 12 false = [[6], [11], [10, 13]] := rfl
  have hn0_12 : isNormCNF [[6], [11], [10, 13]] = true := rfl
  have hr1_12 : restrictCNF [[6, 12], [6, 13], [10, 11], [10, 13], [11, 12]] 12 true = [[6, 13], [10, 11], [10, 13]] := rfl
  have hn1_12 : isNormCNF [[6, 13], [10, 11], [10, 13]] = true := rfl
  have hr0_13 : restrictCNF [[6, 12], [6, 13], [10, 11], [10, 13], [11, 12]] 13 false = [[6], [10], [11, 12]] := rfl
  have hn0_13 : isNormCNF [[6], [10], [11, 12]] = true := rfl
  have hr1_13 : restrictCNF [[6, 12], [6, 13], [10, 11], [10, 13], [11, 12]] 13 true = [[6, 12], [10, 11], [11, 12]] := rfl
  have hn1_13 : isNormCNF [[6, 12], [10, 11], [11, 12]] = true := rfl
  cnf_first_gate (vs := [6, 10, 11, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_Prism_rung_p_39 rfl (le_of_ble rfl) s_Prism_rung_p_40) (fg_km2_d2 hn hn0_6 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_Prism_rung_p_41) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_Prism_rung_p_40) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_Prism_rung_p_40)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_Prism_rung_p_39 rfl (le_of_ble rfl) s_Prism_rung_p_40) (fg_km2_d2 hn hn0_6 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_Prism_rung_p_42) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_Prism_rung_p_40) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_Prism_rung_p_40)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_Prism_rung_p_39 rfl (le_of_ble rfl) s_Prism_rung_p_40) (fg_km2_d2 hn hn0_6 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_Prism_rung_p_43) (fg_km1_d2 hn hn0_12 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_Prism_rung_p_40) (fg_km1_d2 hn hn1_12 hr1_6 hr1_12 rfl rfl (le_of_ble rfl) s_Prism_rung_p_40)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_rung_p_39 rfl (le_of_ble rfl) s_Prism_rung_p_40) (fg_km2_d2 hn hn0_6 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_Prism_rung_p_44) (fg_km1_d2 hn hn0_13 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_rung_p_40) (fg_km1_d2 hn hn1_13 hr1_6 hr1_13 rfl rfl (le_of_ble rfl) s_Prism_rung_p_40)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_Prism_rung_p_48 rfl (le_of_ble rfl) s_Prism_rung_p_41) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_Prism_rung_p_42) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_Prism_rung_p_41) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_Prism_rung_p_41)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_Prism_rung_p_48 rfl (le_of_ble rfl) s_Prism_rung_p_41) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_Prism_rung_p_43) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_Prism_rung_p_41) (fg_km1_d2 hn hn1_12 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_Prism_rung_p_41)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_rung_p_48 rfl (le_of_ble rfl) s_Prism_rung_p_41) (fg_km2_d2 hn hn0_10 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_Prism_rung_p_44) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_rung_p_41) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_Prism_rung_p_41)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_Prism_rung_p_52 rfl (le_of_ble rfl) s_Prism_rung_p_42) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_Prism_rung_p_43) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_Prism_rung_p_42) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_Prism_rung_p_42)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_rung_p_52 rfl (le_of_ble rfl) s_Prism_rung_p_42) (fg_km2_d2 hn hn0_11 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_Prism_rung_p_44) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_rung_p_42) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_Prism_rung_p_42)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_rung_p_56 rfl (le_of_ble rfl) s_Prism_rung_p_43) (fg_km2_d2 hn hn0_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_Prism_rung_p_44) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_rung_p_43) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_Prism_rung_p_43)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_Prism_rung_p_58 : FcLB (evalCNF [[6, 12], [6, 13], [10, 11], [9, 10, 13], [9, 11, 12]]) 8 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_57

theorem s_Prism_rung_p_59 : FcLB (evalCNF [[6, 13], [10, 11], [6, 8, 12], [9, 10, 13], [9, 11, 12]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_58

theorem s_Prism_rung_p_60 : FcLB (evalCNF [[10, 11], [6, 7, 13], [6, 8, 12], [9, 10, 13], [9, 11, 12]]) 10 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_59

theorem s_Prism_rung_p_61 : FcLB (evalCNF [[6, 12], [6, 13], [9, 13], [9, 11, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Prism_rung_p_62 : FcLB (evalCNF [[6, 12], [6, 13], [9, 12]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Prism_rung_p_63 : FcLB (evalCNF [[6, 12], [6, 13], [9, 11, 12]]) 5 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_62

theorem s_Prism_rung_p_64 : FcLB (evalCNF [[6, 12], [6, 13], [9, 10, 13], [9, 11, 12]]) 7 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Prism_rung_p_61 s_Prism_rung_p_63

theorem s_Prism_rung_p_65 : FcLB (evalCNF [[6, 13], [6, 8, 12], [9, 10, 13], [9, 11, 12]]) 8 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_64

theorem s_Prism_rung_p_66 : FcLB (evalCNF [[6, 7, 13], [6, 8, 12], [9, 10, 13], [9, 11, 12]]) 9 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_65

theorem s_Prism_rung_p_67 : FcLB (evalCNF [[6, 12], [6, 13], [9, 13]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Prism_rung_p_68 : FcLB (evalCNF [[11], [6, 12], [6, 13], [9, 13]]) 5 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_67

theorem s_Prism_rung_p_69 : FcLB (evalCNF [[5, 11], [6, 12], [6, 13], [9, 13], [9, 11, 12]]) 7 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Prism_rung_p_68 s_Prism_rung_p_61

theorem s_Prism_rung_p_70 : FcLB (evalCNF [[6, 12], [9, 13], [9, 11, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Prism_rung_p_71 : FcLB (evalCNF [[5, 11], [9, 13], [9, 11, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Prism_rung_p_72 : FcLB (evalCNF [[9]]) 0 :=
  cnf_triv [[9]]

theorem s_Prism_rung_p_73 : FcLB (evalCNF [[9, 13]]) 1 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_72

theorem s_Prism_rung_p_74 : FcLB (evalCNF [[6], [9, 13]]) 2 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_73

theorem s_Prism_rung_p_75 : FcLB (evalCNF [[6, 12], [9, 13]]) 3 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_74

theorem s_Prism_rung_p_76 : FcLB (evalCNF [[11], [6, 12], [9, 13]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_75

theorem s_Prism_rung_p_77 : FcLB (evalCNF [[5], [9, 13]]) 2 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_73

theorem s_Prism_rung_p_78 : FcLB (evalCNF [[5, 11], [9, 13]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_77

theorem s_Prism_rung_p_79 : FcLB (evalCNF [[12], [5, 11], [9, 13]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_78

theorem s_Prism_rung_p_80 : FcLB (evalCNF [[12], [9, 13]]) 2 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_73

theorem s_Prism_rung_p_81 : FcLB (evalCNF [[11], [12], [9, 13]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_80

theorem s_Prism_rung_p_82 : FcLB (evalCNF [[5, 11], [6, 12], [9, 13], [9, 11, 12]]) 7 :=
  cnf_f1_pair_cc (v1 := 5) (v2 := 6) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Prism_rung_p_70 s_Prism_rung_p_71 s_Prism_rung_p_76 s_Prism_rung_p_79 s_Prism_rung_p_81

theorem s_Prism_rung_p_83 : FcLB (evalCNF [[5, 11], [6, 12], [9, 13], [6, 7, 13], [9, 11, 12]]) 9 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Prism_rung_p_69 s_Prism_rung_p_82

theorem s_Prism_rung_p_84 : FcLB (evalCNF [[5, 11], [9, 13], [6, 7, 13], [6, 8, 12], [9, 11, 12]]) 10 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_83

theorem s_Prism_rung_p_85 : FcLB (evalCNF [[10], [6, 12], [6, 13], [9, 12]]) 5 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_62

theorem s_Prism_rung_p_86 : FcLB (evalCNF [[6, 12], [6, 13], [9, 12], [9, 10, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Prism_rung_p_87 : FcLB (evalCNF [[5, 10], [6, 12], [6, 13], [9, 12], [9, 10, 13]]) 7 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Prism_rung_p_85 s_Prism_rung_p_86

theorem s_Prism_rung_p_88 : FcLB (evalCNF [[6, 13], [9, 12], [9, 10, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Prism_rung_p_89 : FcLB (evalCNF [[5, 10], [9, 12], [9, 10, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Prism_rung_p_90 : FcLB (evalCNF [[9], [6, 13]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_50

theorem s_Prism_rung_p_91 : FcLB (evalCNF [[6, 13], [9, 12]]) 3 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_90

theorem s_Prism_rung_p_92 : FcLB (evalCNF [[10], [6, 13], [9, 12]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_91

theorem s_Prism_rung_p_93 : FcLB (evalCNF [[9]]) 0 :=
  cnf_triv [[9]]

theorem s_Prism_rung_p_94 : FcLB (evalCNF [[9, 12]]) 1 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_93

theorem s_Prism_rung_p_95 : FcLB (evalCNF [[5], [9, 12]]) 2 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_94

theorem s_Prism_rung_p_96 : FcLB (evalCNF [[5, 10], [9, 12]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_95

theorem s_Prism_rung_p_97 : FcLB (evalCNF [[13], [5, 10], [9, 12]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_96

theorem s_Prism_rung_p_98 : FcLB (evalCNF [[13], [9, 12]]) 2 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_94

theorem s_Prism_rung_p_99 : FcLB (evalCNF [[10], [13], [9, 12]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_98

theorem s_Prism_rung_p_100 : FcLB (evalCNF [[5, 10], [6, 13], [9, 12], [9, 10, 13]]) 7 :=
  cnf_f1_pair_cc (v1 := 5) (v2 := 6) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Prism_rung_p_88 s_Prism_rung_p_89 s_Prism_rung_p_92 s_Prism_rung_p_97 s_Prism_rung_p_99

theorem s_Prism_rung_p_101 : FcLB (evalCNF [[5, 10], [6, 13], [9, 12], [6, 8, 12], [9, 10, 13]]) 9 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Prism_rung_p_87 s_Prism_rung_p_100

theorem s_Prism_rung_p_102 : FcLB (evalCNF [[5, 10], [9, 12], [6, 7, 13], [6, 8, 12], [9, 10, 13]]) 10 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_101

theorem s_Prism_rung_p_103 : FcLB (evalCNF [[9, 11], [10, 11], [9, 10, 13]]) 5 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_8

theorem s_Prism_rung_p_104 : FcLB (evalCNF [[10, 11], [9, 10, 13], [9, 11, 12]]) 6 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_103

theorem s_Prism_rung_p_105 : FcLB (evalCNF [[8, 12], [10, 11], [9, 10, 13], [9, 11, 12]]) 7 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_104

theorem s_Prism_rung_p_106 : FcLB (evalCNF [[7, 13], [8, 12], [10, 11], [9, 10, 13], [9, 11, 12]]) 8 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_105

theorem s_Prism_rung_p_107 : FcLB (evalCNF [[7, 13], [8, 12], [9, 10, 13], [9, 11, 12]]) 7 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Prism_rung_p_108 : FcLB (evalCNF [[8, 12], [9, 13], [9, 11, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Prism_rung_p_109 : FcLB (evalCNF [[8], [9, 13]]) 2 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_73

theorem s_Prism_rung_p_110 : FcLB (evalCNF [[8, 12], [9, 13]]) 3 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_109

theorem s_Prism_rung_p_111 : FcLB (evalCNF [[11], [8, 12], [9, 13]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_110

theorem s_Prism_rung_p_112 : FcLB (evalCNF [[5, 11], [8, 12], [9, 13], [9, 11, 12]]) 7 :=
  cnf_f1_pair_cc (v1 := 5) (v2 := 8) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Prism_rung_p_108 s_Prism_rung_p_71 s_Prism_rung_p_111 s_Prism_rung_p_79 s_Prism_rung_p_81

theorem s_Prism_rung_p_113 : FcLB (evalCNF [[5, 11], [7, 13], [8, 12], [9, 13], [9, 11, 12]]) 8 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_112

theorem s_Prism_rung_p_114 : FcLB (evalCNF [[7, 13], [9, 12], [9, 10, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Prism_rung_p_115 : FcLB (evalCNF [[7]]) 0 :=
  cnf_triv [[7]]

theorem s_Prism_rung_p_116 : FcLB (evalCNF [[7, 13]]) 1 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_115

theorem s_Prism_rung_p_117 : FcLB (evalCNF [[9], [7, 13]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_116

theorem s_Prism_rung_p_118 : FcLB (evalCNF [[7, 13], [9, 12]]) 3 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_117

theorem s_Prism_rung_p_119 : FcLB (evalCNF [[10], [7, 13], [9, 12]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_118

theorem s_Prism_rung_p_120 : FcLB (evalCNF [[5, 10], [7, 13], [9, 12], [9, 10, 13]]) 7 :=
  cnf_f1_pair_cc (v1 := 5) (v2 := 7) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Prism_rung_p_114 s_Prism_rung_p_89 s_Prism_rung_p_119 s_Prism_rung_p_97 s_Prism_rung_p_99

theorem s_Prism_rung_p_121 : FcLB (evalCNF [[5, 10], [7, 13], [8, 12], [9, 12], [9, 10, 13]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_120

theorem s_Prism_rung_p_122 : FcLB (evalCNF [[5, 11], [8, 12], [9, 11, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Prism_rung_p_123 : FcLB (evalCNF [[8, 12], [5, 10, 11], [9, 11, 12]]) 6 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_122

theorem s_Prism_rung_p_124 : FcLB (evalCNF [[13], [8, 12], [5, 10, 11], [9, 11, 12]]) 7 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_123

theorem s_Prism_rung_p_125 : FcLB (evalCNF [[8, 12], [5, 10, 11], [9, 10, 13], [9, 11, 12]]) 8 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_105

theorem s_Prism_rung_p_126 : FcLB (evalCNF [[9, 10], [10, 11], [9, 11, 12]]) 5 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_8

theorem s_Prism_rung_p_127 : FcLB (evalCNF [[8, 12], [9, 10], [10, 11], [9, 11, 12]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_126

theorem s_Prism_rung_p_128 : FcLB (evalCNF [[8, 12], [9, 10], [5, 10, 11], [9, 11, 12]]) 7 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_127

theorem s_Prism_rung_p_129 : FcLB (evalCNF [[7], [8, 12], [9, 10], [5, 10, 11], [9, 11, 12]]) 8 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_128

theorem s_Prism_rung_p_130 : FcLB (evalCNF [[5, 10], [7, 13], [9, 10, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Prism_rung_p_131 : FcLB (evalCNF [[7, 13], [5, 10, 11], [9, 10, 13]]) 6 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_130

theorem s_Prism_rung_p_132 : FcLB (evalCNF [[12], [7, 13], [5, 10, 11], [9, 10, 13]]) 7 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_131

theorem s_Prism_rung_p_133 : FcLB (evalCNF [[7, 13], [10, 11], [9, 10, 13], [9, 11, 12]]) 7 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_104

theorem s_Prism_rung_p_134 : FcLB (evalCNF [[7, 13], [5, 10, 11], [9, 10, 13], [9, 11, 12]]) 8 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_133

theorem s_Prism_rung_p_135 : FcLB (evalCNF [[7, 13], [9, 11], [10, 11], [9, 10, 13]]) 6 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_103

theorem s_Prism_rung_p_136 : FcLB (evalCNF [[7, 13], [9, 11], [5, 10, 11], [9, 10, 13]]) 7 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_135

theorem s_Prism_rung_p_137 : FcLB (evalCNF [[8], [7, 13], [9, 11], [5, 10, 11], [9, 10, 13]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_136

theorem s_Prism_rung_p_138 : FcLB (evalCNF [[8, 12], [10, 11], [11, 12]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Prism_rung_p_139 : FcLB (evalCNF [[13], [8, 12], [10, 11], [11, 12]]) 5 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_138

theorem s_Prism_rung_p_140 : FcLB (evalCNF [[8, 12], [10, 11], [10, 13], [11, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Prism_rung_p_141 : FcLB (evalCNF [[7, 13], [8, 12], [10, 11], [10, 13], [11, 12]]) 7 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Prism_rung_p_139 s_Prism_rung_p_140

theorem s_Prism_rung_p_142 : FcLB (evalCNF [[7, 13], [8, 12], [10, 13], [11, 12], [5, 10, 11]]) 8 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_141

theorem s_Prism_rung_p_143 : FcLB (evalCNF [[7, 13], [8, 12], [5, 10, 11], [9, 10, 13], [9, 11, 12]]) 10 :=
  have hn : isNormCNF [[7, 13], [8, 12], [5, 10, 11], [9, 10, 13], [9, 11, 12]] = true := rfl
  have hr0_5 : restrictCNF [[7, 13], [8, 12], [5, 10, 11], [9, 10, 13], [9, 11, 12]] 5 false = [[7, 13], [8, 12], [10, 11], [9, 10, 13], [9, 11, 12]] := rfl
  have hr1_5 : restrictCNF [[7, 13], [8, 12], [5, 10, 11], [9, 10, 13], [9, 11, 12]] 5 true = [[7, 13], [8, 12], [9, 10, 13], [9, 11, 12]] := rfl
  have hn1_5 : isNormCNF [[7, 13], [8, 12], [9, 10, 13], [9, 11, 12]] = true := rfl
  have hr0_7 : restrictCNF [[7, 13], [8, 12], [5, 10, 11], [9, 10, 13], [9, 11, 12]] 7 false = [[13], [8, 12], [5, 10, 11], [9, 11, 12]] := rfl
  have hn0_7 : isNormCNF [[13], [8, 12], [5, 10, 11], [9, 11, 12]] = true := rfl
  have hr1_7 : restrictCNF [[7, 13], [8, 12], [5, 10, 11], [9, 10, 13], [9, 11, 12]] 7 true = [[8, 12], [5, 10, 11], [9, 10, 13], [9, 11, 12]] := rfl
  have hn1_7 : isNormCNF [[8, 12], [5, 10, 11], [9, 10, 13], [9, 11, 12]] = true := rfl
  have hr0_8 : restrictCNF [[7, 13], [8, 12], [5, 10, 11], [9, 10, 13], [9, 11, 12]] 8 false = [[12], [7, 13], [5, 10, 11], [9, 10, 13]] := rfl
  have hn0_8 : isNormCNF [[12], [7, 13], [5, 10, 11], [9, 10, 13]] = true := rfl
  have hr1_8 : restrictCNF [[7, 13], [8, 12], [5, 10, 11], [9, 10, 13], [9, 11, 12]] 8 true = [[7, 13], [5, 10, 11], [9, 10, 13], [9, 11, 12]] := rfl
  have hn1_8 : isNormCNF [[7, 13], [5, 10, 11], [9, 10, 13], [9, 11, 12]] = true := rfl
  have hr0_9 : restrictCNF [[7, 13], [8, 12], [5, 10, 11], [9, 10, 13], [9, 11, 12]] 9 false = [[7, 13], [8, 12], [10, 13], [11, 12], [5, 10, 11]] := rfl
  have hn0_9 : isNormCNF [[7, 13], [8, 12], [10, 13], [11, 12], [5, 10, 11]] = true := rfl
  have hr1_9 : restrictCNF [[7, 13], [8, 12], [5, 10, 11], [9, 10, 13], [9, 11, 12]] 9 true = [[7, 13], [8, 12], [5, 10, 11]] := rfl
  have hn1_9 : isNormCNF [[7, 13], [8, 12], [5, 10, 11]] = true := rfl
  have hr0_10 : restrictCNF [[7, 13], [8, 12], [5, 10, 11], [9, 10, 13], [9, 11, 12]] 10 false = [[5, 11], [7, 13], [8, 12], [9, 13], [9, 11, 12]] := rfl
  have hn0_10 : isNormCNF [[5, 11], [7, 13], [8, 12], [9, 13], [9, 11, 12]] = true := rfl
  have hr1_10 : restrictCNF [[7, 13], [8, 12], [5, 10, 11], [9, 10, 13], [9, 11, 12]] 10 true = [[7, 13], [8, 12], [9, 11, 12]] := rfl
  have hn1_10 : isNormCNF [[7, 13], [8, 12], [9, 11, 12]] = true := rfl
  have hr0_11 : restrictCNF [[7, 13], [8, 12], [5, 10, 11], [9, 10, 13], [9, 11, 12]] 11 false = [[5, 10], [7, 13], [8, 12], [9, 12], [9, 10, 13]] := rfl
  have hn0_11 : isNormCNF [[5, 10], [7, 13], [8, 12], [9, 12], [9, 10, 13]] = true := rfl
  have hr1_11 : restrictCNF [[7, 13], [8, 12], [5, 10, 11], [9, 10, 13], [9, 11, 12]] 11 true = [[7, 13], [8, 12], [9, 10, 13]] := rfl
  have hn1_11 : isNormCNF [[7, 13], [8, 12], [9, 10, 13]] = true := rfl
  have hr0_12 : restrictCNF [[7, 13], [8, 12], [5, 10, 11], [9, 10, 13], [9, 11, 12]] 12 false = [[8], [7, 13], [9, 11], [5, 10, 11], [9, 10, 13]] := rfl
  have hn0_12 : isNormCNF [[8], [7, 13], [9, 11], [5, 10, 11], [9, 10, 13]] = true := rfl
  have hr1_12 : restrictCNF [[7, 13], [8, 12], [5, 10, 11], [9, 10, 13], [9, 11, 12]] 12 true = [[7, 13], [5, 10, 11], [9, 10, 13]] := rfl
  have hn1_12 : isNormCNF [[7, 13], [5, 10, 11], [9, 10, 13]] = true := rfl
  have hr0_13 : restrictCNF [[7, 13], [8, 12], [5, 10, 11], [9, 10, 13], [9, 11, 12]] 13 false = [[7], [8, 12], [9, 10], [5, 10, 11], [9, 11, 12]] := rfl
  have hn0_13 : isNormCNF [[7], [8, 12], [9, 10], [5, 10, 11], [9, 11, 12]] = true := rfl
  have hr1_13 : restrictCNF [[7, 13], [8, 12], [5, 10, 11], [9, 10, 13], [9, 11, 12]] 13 true = [[8, 12], [5, 10, 11], [9, 11, 12]] := rfl
  have hn1_13 : isNormCNF [[8, 12], [5, 10, 11], [9, 11, 12]] = true := rfl
  cnf_first_gate (vs := [5, 7, 8, 9, 10, 11, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_Prism_rung_p_106) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_Prism_rung_p_106) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_Prism_rung_p_107) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_Prism_rung_p_107)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_Prism_rung_p_106) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_Prism_rung_p_106) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_Prism_rung_p_107) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_Prism_rung_p_107)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_Prism_rung_p_106) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_Prism_rung_p_106) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_Prism_rung_p_107) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_Prism_rung_p_107)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_Prism_rung_p_106) (fg_km1_d1 hn hr0_5 rfl (le_of_ble rfl) s_Prism_rung_p_106) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_Prism_rung_p_107) (fg_km4 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_Prism_rung_p_113)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_Prism_rung_p_106) (fg_km1_d1 hn hr0_5 rfl (le_of_ble rfl) s_Prism_rung_p_106) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_Prism_rung_p_107) (fg_km4 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_Prism_rung_p_121)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_Prism_rung_p_106) (fg_km1_d2 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_Prism_rung_p_106) (fg_km1_d2 hn hn0_12 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_Prism_rung_p_107) (fg_km1_d2 hn hn1_12 hr1_5 hr1_12 rfl rfl (le_of_ble rfl) s_Prism_rung_p_107)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_rung_p_106) (fg_km1_d2 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_Prism_rung_p_106) (fg_km1_d2 hn hn0_13 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_rung_p_107) (fg_km1_d2 hn hn1_13 hr1_5 hr1_13 rfl rfl (le_of_ble rfl) s_Prism_rung_p_107)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_Prism_rung_p_124) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_Prism_rung_p_124) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_Prism_rung_p_125) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_Prism_rung_p_125)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_Prism_rung_p_124) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_Prism_rung_p_124) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_Prism_rung_p_125) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_Prism_rung_p_125)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_Prism_rung_p_124) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_Prism_rung_p_124) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_Prism_rung_p_125) (fg_km1_d2 hn hn1_10 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_Prism_rung_p_125)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_Prism_rung_p_124) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_Prism_rung_p_124) (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_Prism_rung_p_125) (fg_km1_d2 hn hn1_11 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_Prism_rung_p_125)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_Prism_rung_p_124) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_Prism_rung_p_124) (fg_km1_d2 hn hn0_12 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_Prism_rung_p_125) (fg_km1_d2 hn hn1_12 hr1_7 hr1_12 rfl rfl (le_of_ble rfl) s_Prism_rung_p_125)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_rung_p_124) (fg_km4 hn hn0_7 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_rung_p_129) (fg_km1_d2 hn hn0_13 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_rung_p_125) (fg_km1_d1 hn hr1_7 rfl (le_of_ble rfl) s_Prism_rung_p_125)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_Prism_rung_p_132) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_Prism_rung_p_132) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_Prism_rung_p_134) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_Prism_rung_p_134)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_Prism_rung_p_132) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_Prism_rung_p_132) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_Prism_rung_p_134) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_Prism_rung_p_134)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_Prism_rung_p_132) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_Prism_rung_p_132) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_Prism_rung_p_134) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_Prism_rung_p_134)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_Prism_rung_p_132) (fg_km4 hn hn0_8 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_Prism_rung_p_137) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_Prism_rung_p_134) (fg_km1_d1 hn hr1_8 rfl (le_of_ble rfl) s_Prism_rung_p_134)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_rung_p_132) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_Prism_rung_p_132) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_rung_p_134) (fg_km1_d2 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_Prism_rung_p_134)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_Prism_rung_p_142) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_Prism_rung_p_142) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_Prism_rung_p_113) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_Prism_rung_p_142)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_Prism_rung_p_142) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_Prism_rung_p_142) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_Prism_rung_p_121) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_Prism_rung_p_142)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_Prism_rung_p_142) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_Prism_rung_p_142) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_Prism_rung_p_137) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_Prism_rung_p_142)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_rung_p_142) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_Prism_rung_p_142) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_rung_p_129) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_Prism_rung_p_142)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_Prism_rung_p_113) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_Prism_rung_p_113) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_Prism_rung_p_121) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_Prism_rung_p_113)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_Prism_rung_p_113) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_Prism_rung_p_113) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_Prism_rung_p_137) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_Prism_rung_p_113)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_rung_p_113) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_Prism_rung_p_113) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_rung_p_129) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_Prism_rung_p_113)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_Prism_rung_p_121) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_Prism_rung_p_121) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_Prism_rung_p_137) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_Prism_rung_p_121)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_rung_p_121) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_Prism_rung_p_121) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_rung_p_129) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_Prism_rung_p_121)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_rung_p_137) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_Prism_rung_p_137) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_rung_p_129) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_Prism_rung_p_137)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_Prism_rung_p_144 : FcLB (evalCNF [[6, 13], [5, 10, 11], [6, 8, 12], [9, 10, 13], [9, 11, 12]]) 10 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_59

theorem s_Prism_rung_p_145 : FcLB (evalCNF [[6, 12], [10, 11], [6, 7, 13], [9, 10, 13], [9, 11, 12]]) 9 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_58

theorem s_Prism_rung_p_146 : FcLB (evalCNF [[6, 12], [5, 10, 11], [6, 7, 13], [9, 10, 13], [9, 11, 12]]) 10 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_145

theorem s_Prism_rung_p_147 : FcLB (evalCNF [[6, 13], [10, 11], [10, 13], [11, 12], [6, 8, 12]]) 8 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_57

theorem s_Prism_rung_p_148 : FcLB (evalCNF [[10, 11], [10, 13], [11, 12], [6, 7, 13], [6, 8, 12]]) 9 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_147

theorem s_Prism_rung_p_149 : FcLB (evalCNF [[10, 13], [11, 12], [5, 10, 11], [6, 7, 13], [6, 8, 12]]) 10 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_148

theorem s_Prism_rung_p_150 : FcLB (evalCNF [[6], [9, 11], [10, 11], [9, 10, 13]]) 6 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_103

theorem s_Prism_rung_p_151 : FcLB (evalCNF [[6, 13], [9, 11], [10, 11], [9, 10, 13]]) 6 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_103

theorem s_Prism_rung_p_152 : FcLB (evalCNF [[6, 8], [6, 13], [9, 11], [10, 11], [9, 10, 13]]) 8 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Prism_rung_p_150 s_Prism_rung_p_151

theorem s_Prism_rung_p_153 : FcLB (evalCNF [[6, 8], [9, 11], [10, 11], [6, 7, 13], [9, 10, 13]]) 9 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_152

theorem s_Prism_rung_p_154 : FcLB (evalCNF [[6, 8], [9, 11], [5, 10, 11], [6, 7, 13], [9, 10, 13]]) 10 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_153

theorem s_Prism_rung_p_155 : FcLB (evalCNF [[6], [9, 10], [10, 11], [9, 11, 12]]) 6 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_126

theorem s_Prism_rung_p_156 : FcLB (evalCNF [[6, 12], [9, 10], [10, 11], [9, 11, 12]]) 6 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_126

theorem s_Prism_rung_p_157 : FcLB (evalCNF [[6, 7], [6, 12], [9, 10], [10, 11], [9, 11, 12]]) 8 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Prism_rung_p_155 s_Prism_rung_p_156

theorem s_Prism_rung_p_158 : FcLB (evalCNF [[6, 7], [9, 10], [10, 11], [6, 8, 12], [9, 11, 12]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_157

theorem s_Prism_rung_p_159 : FcLB (evalCNF [[6, 7], [9, 10], [5, 10, 11], [6, 8, 12], [9, 11, 12]]) 10 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_158

theorem s_Prism_rung_p_160 : FcLB (evalCNF [[6, 12], [10, 11], [9, 10, 13], [9, 11, 12]]) 7 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_104

theorem s_Prism_rung_p_161 : FcLB (evalCNF [[6, 12], [5, 10, 11], [9, 10, 13], [9, 11, 12]]) 8 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_160

theorem s_Prism_rung_p_162 : FcLB (evalCNF [[5, 10, 11], [6, 8, 12], [9, 10, 13], [9, 11, 12]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_161

theorem s_Prism_rung_p_163 : FcLB (evalCNF [[6, 13], [10, 11], [9, 10, 13], [9, 11, 12]]) 7 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_104

theorem s_Prism_rung_p_164 : FcLB (evalCNF [[6, 13], [5, 10, 11], [9, 10, 13], [9, 11, 12]]) 8 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_163

theorem s_Prism_rung_p_165 : FcLB (evalCNF [[5, 10, 11], [6, 7, 13], [9, 10, 13], [9, 11, 12]]) 9 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_164

theorem s_Prism_rung_p_166 : FcLB (evalCNF [[5, 10, 11], [6, 7, 13], [6, 8, 12], [9, 10, 13], [9, 11, 12]]) 12 :=
  have hn : isNormCNF [[5, 10, 11], [6, 7, 13], [6, 8, 12], [9, 10, 13], [9, 11, 12]] = true := rfl
  have hr0_5 : restrictCNF [[5, 10, 11], [6, 7, 13], [6, 8, 12], [9, 10, 13], [9, 11, 12]] 5 false = [[10, 11], [6, 7, 13], [6, 8, 12], [9, 10, 13], [9, 11, 12]] := rfl
  have hr1_5 : restrictCNF [[5, 10, 11], [6, 7, 13], [6, 8, 12], [9, 10, 13], [9, 11, 12]] 5 true = [[6, 7, 13], [6, 8, 12], [9, 10, 13], [9, 11, 12]] := rfl
  have hn1_5 : isNormCNF [[6, 7, 13], [6, 8, 12], [9, 10, 13], [9, 11, 12]] = true := rfl
  have hr0_6 : restrictCNF [[5, 10, 11], [6, 7, 13], [6, 8, 12], [9, 10, 13], [9, 11, 12]] 6 false = [[7, 13], [8, 12], [5, 10, 11], [9, 10, 13], [9, 11, 12]] := rfl
  have hn0_6 : isNormCNF [[7, 13], [8, 12], [5, 10, 11], [9, 10, 13], [9, 11, 12]] = true := rfl
  have hr1_6 : restrictCNF [[5, 10, 11], [6, 7, 13], [6, 8, 12], [9, 10, 13], [9, 11, 12]] 6 true = [[5, 10, 11], [9, 10, 13], [9, 11, 12]] := rfl
  have hn1_6 : isNormCNF [[5, 10, 11], [9, 10, 13], [9, 11, 12]] = true := rfl
  have hr0_7 : restrictCNF [[5, 10, 11], [6, 7, 13], [6, 8, 12], [9, 10, 13], [9, 11, 12]] 7 false = [[6, 13], [5, 10, 11], [6, 8, 12], [9, 10, 13], [9, 11, 12]] := rfl
  have hn0_7 : isNormCNF [[6, 13], [5, 10, 11], [6, 8, 12], [9, 10, 13], [9, 11, 12]] = true := rfl
  have hr1_7 : restrictCNF [[5, 10, 11], [6, 7, 13], [6, 8, 12], [9, 10, 13], [9, 11, 12]] 7 true = [[5, 10, 11], [6, 8, 12], [9, 10, 13], [9, 11, 12]] := rfl
  have hn1_7 : isNormCNF [[5, 10, 11], [6, 8, 12], [9, 10, 13], [9, 11, 12]] = true := rfl
  have hr0_8 : restrictCNF [[5, 10, 11], [6, 7, 13], [6, 8, 12], [9, 10, 13], [9, 11, 12]] 8 false = [[6, 12], [5, 10, 11], [6, 7, 13], [9, 10, 13], [9, 11, 12]] := rfl
  have hn0_8 : isNormCNF [[6, 12], [5, 10, 11], [6, 7, 13], [9, 10, 13], [9, 11, 12]] = true := rfl
  have hr1_8 : restrictCNF [[5, 10, 11], [6, 7, 13], [6, 8, 12], [9, 10, 13], [9, 11, 12]] 8 true = [[5, 10, 11], [6, 7, 13], [9, 10, 13], [9, 11, 12]] := rfl
  have hn1_8 : isNormCNF [[5, 10, 11], [6, 7, 13], [9, 10, 13], [9, 11, 12]] = true := rfl
  have hr0_9 : restrictCNF [[5, 10, 11], [6, 7, 13], [6, 8, 12], [9, 10, 13], [9, 11, 12]] 9 false = [[10, 13], [11, 12], [5, 10, 11], [6, 7, 13], [6, 8, 12]] := rfl
  have hn0_9 : isNormCNF [[10, 13], [11, 12], [5, 10, 11], [6, 7, 13], [6, 8, 12]] = true := rfl
  have hr1_9 : restrictCNF [[5, 10, 11], [6, 7, 13], [6, 8, 12], [9, 10, 13], [9, 11, 12]] 9 true = [[5, 10, 11], [6, 7, 13], [6, 8, 12]] := rfl
  have hn1_9 : isNormCNF [[5, 10, 11], [6, 7, 13], [6, 8, 12]] = true := rfl
  have hr0_10 : restrictCNF [[5, 10, 11], [6, 7, 13], [6, 8, 12], [9, 10, 13], [9, 11, 12]] 10 false = [[5, 11], [9, 13], [6, 7, 13], [6, 8, 12], [9, 11, 12]] := rfl
  have hn0_10 : isNormCNF [[5, 11], [9, 13], [6, 7, 13], [6, 8, 12], [9, 11, 12]] = true := rfl
  have hr1_10 : restrictCNF [[5, 10, 11], [6, 7, 13], [6, 8, 12], [9, 10, 13], [9, 11, 12]] 10 true = [[6, 7, 13], [6, 8, 12], [9, 11, 12]] := rfl
  have hn1_10 : isNormCNF [[6, 7, 13], [6, 8, 12], [9, 11, 12]] = true := rfl
  have hr0_11 : restrictCNF [[5, 10, 11], [6, 7, 13], [6, 8, 12], [9, 10, 13], [9, 11, 12]] 11 false = [[5, 10], [9, 12], [6, 7, 13], [6, 8, 12], [9, 10, 13]] := rfl
  have hn0_11 : isNormCNF [[5, 10], [9, 12], [6, 7, 13], [6, 8, 12], [9, 10, 13]] = true := rfl
  have hr1_11 : restrictCNF [[5, 10, 11], [6, 7, 13], [6, 8, 12], [9, 10, 13], [9, 11, 12]] 11 true = [[6, 7, 13], [6, 8, 12], [9, 10, 13]] := rfl
  have hn1_11 : isNormCNF [[6, 7, 13], [6, 8, 12], [9, 10, 13]] = true := rfl
  have hr0_12 : restrictCNF [[5, 10, 11], [6, 7, 13], [6, 8, 12], [9, 10, 13], [9, 11, 12]] 12 false = [[6, 8], [9, 11], [5, 10, 11], [6, 7, 13], [9, 10, 13]] := rfl
  have hn0_12 : isNormCNF [[6, 8], [9, 11], [5, 10, 11], [6, 7, 13], [9, 10, 13]] = true := rfl
  have hr1_12 : restrictCNF [[5, 10, 11], [6, 7, 13], [6, 8, 12], [9, 10, 13], [9, 11, 12]] 12 true = [[5, 10, 11], [6, 7, 13], [9, 10, 13]] := rfl
  have hn1_12 : isNormCNF [[5, 10, 11], [6, 7, 13], [9, 10, 13]] = true := rfl
  have hr0_13 : restrictCNF [[5, 10, 11], [6, 7, 13], [6, 8, 12], [9, 10, 13], [9, 11, 12]] 13 false = [[6, 7], [9, 10], [5, 10, 11], [6, 8, 12], [9, 11, 12]] := rfl
  have hn0_13 : isNormCNF [[6, 7], [9, 10], [5, 10, 11], [6, 8, 12], [9, 11, 12]] = true := rfl
  have hr1_13 : restrictCNF [[5, 10, 11], [6, 7, 13], [6, 8, 12], [9, 10, 13], [9, 11, 12]] 13 true = [[5, 10, 11], [6, 8, 12], [9, 11, 12]] := rfl
  have hn1_13 : isNormCNF [[5, 10, 11], [6, 8, 12], [9, 11, 12]] = true := rfl
  cnf_first_gate (vs := [5, 6, 7, 8, 9, 10, 11, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_Prism_rung_p_60) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_Prism_rung_p_60) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_Prism_rung_p_66) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_Prism_rung_p_66)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_Prism_rung_p_60) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_Prism_rung_p_60) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_Prism_rung_p_66) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_Prism_rung_p_66)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_Prism_rung_p_60) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_Prism_rung_p_60) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_Prism_rung_p_66) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_Prism_rung_p_66)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_Prism_rung_p_60) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_Prism_rung_p_60) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_Prism_rung_p_66) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_Prism_rung_p_66)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_Prism_rung_p_60) (fg_km1_d1 hn hr0_5 rfl (le_of_ble rfl) s_Prism_rung_p_60) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_Prism_rung_p_66) (fg_km4 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_Prism_rung_p_84)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_Prism_rung_p_60) (fg_km1_d1 hn hr0_5 rfl (le_of_ble rfl) s_Prism_rung_p_60) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_Prism_rung_p_66) (fg_km4 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_Prism_rung_p_102)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_Prism_rung_p_60) (fg_km1_d2 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_Prism_rung_p_60) (fg_km1_d2 hn hn0_12 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_Prism_rung_p_66) (fg_km1_d2 hn hn1_12 hr1_5 hr1_12 rfl rfl (le_of_ble rfl) s_Prism_rung_p_66)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_rung_p_60) (fg_km1_d2 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_Prism_rung_p_60) (fg_km1_d2 hn hn0_13 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_rung_p_66) (fg_km1_d2 hn hn1_13 hr1_5 hr1_13 rfl rfl (le_of_ble rfl) s_Prism_rung_p_66)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_Prism_rung_p_143) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_Prism_rung_p_143) (fg_km2_d1 hn hr0_7 rfl (le_of_ble rfl) s_Prism_rung_p_144) (fg_km3 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_Prism_rung_p_143)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_Prism_rung_p_143) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_Prism_rung_p_143) (fg_km2_d1 hn hr0_8 rfl (le_of_ble rfl) s_Prism_rung_p_146) (fg_km3 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_Prism_rung_p_143)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_Prism_rung_p_143) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_Prism_rung_p_143) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_Prism_rung_p_149) (fg_km3 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_Prism_rung_p_143)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_Prism_rung_p_143) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_Prism_rung_p_143) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_Prism_rung_p_84) (fg_km3 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_Prism_rung_p_143)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_Prism_rung_p_143) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_Prism_rung_p_143) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_Prism_rung_p_102) (fg_km3 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_Prism_rung_p_143)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_Prism_rung_p_143) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_Prism_rung_p_143) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_Prism_rung_p_154) (fg_km3 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_Prism_rung_p_143)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_rung_p_143) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_Prism_rung_p_143) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_rung_p_159) (fg_km3 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_Prism_rung_p_143)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_Prism_rung_p_144) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_Prism_rung_p_144) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_Prism_rung_p_162) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_Prism_rung_p_162)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_Prism_rung_p_144) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_Prism_rung_p_144) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_Prism_rung_p_162) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_Prism_rung_p_162)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_Prism_rung_p_144) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_Prism_rung_p_144) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_Prism_rung_p_162) (fg_km1_d2 hn hn1_10 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_Prism_rung_p_162)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_Prism_rung_p_144) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_Prism_rung_p_144) (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_Prism_rung_p_162) (fg_km1_d2 hn hn1_11 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_Prism_rung_p_162)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_Prism_rung_p_144) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_Prism_rung_p_144) (fg_km1_d2 hn hn0_12 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_Prism_rung_p_162) (fg_km1_d2 hn hn1_12 hr1_7 hr1_12 rfl rfl (le_of_ble rfl) s_Prism_rung_p_162)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_rung_p_144) (fg_km1_d1 hn hr0_7 rfl (le_of_ble rfl) s_Prism_rung_p_144) (fg_km1_d2 hn hn0_13 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_rung_p_162) (fg_km4 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_rung_p_159)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_Prism_rung_p_146) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_Prism_rung_p_146) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_Prism_rung_p_165) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_Prism_rung_p_165)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_Prism_rung_p_146) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_Prism_rung_p_146) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_Prism_rung_p_165) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_Prism_rung_p_165)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_Prism_rung_p_146) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_Prism_rung_p_146) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_Prism_rung_p_165) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_Prism_rung_p_165)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_Prism_rung_p_146) (fg_km1_d1 hn hr0_8 rfl (le_of_ble rfl) s_Prism_rung_p_146) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_Prism_rung_p_165) (fg_km4 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_Prism_rung_p_154)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_rung_p_146) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_Prism_rung_p_146) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_rung_p_165) (fg_km1_d2 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_Prism_rung_p_165)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_Prism_rung_p_149) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_Prism_rung_p_149) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_Prism_rung_p_84) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_Prism_rung_p_149)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_Prism_rung_p_149) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_Prism_rung_p_149) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_Prism_rung_p_102) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_Prism_rung_p_149)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_Prism_rung_p_149) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_Prism_rung_p_149) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_Prism_rung_p_154) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_Prism_rung_p_149)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_rung_p_149) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_Prism_rung_p_149) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_rung_p_159) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_Prism_rung_p_149)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_Prism_rung_p_84) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_Prism_rung_p_84) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_Prism_rung_p_102) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_Prism_rung_p_84)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_Prism_rung_p_84) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_Prism_rung_p_84) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_Prism_rung_p_154) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_Prism_rung_p_84)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_rung_p_84) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_Prism_rung_p_84) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_rung_p_159) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_Prism_rung_p_84)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_Prism_rung_p_102) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_Prism_rung_p_102) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_Prism_rung_p_154) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_Prism_rung_p_102)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_rung_p_102) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_Prism_rung_p_102) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_rung_p_159) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_Prism_rung_p_102)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_rung_p_154) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_Prism_rung_p_154) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_rung_p_159) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_Prism_rung_p_154)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_Prism_rung_p_167 : FcLB (evalCNF [[2, 7, 8], [5, 10, 11], [6, 7, 13], [6, 8, 12], [9, 10, 13], [9, 11, 12]]) 14 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Prism_rung_p_37 s_Prism_rung_p_166

theorem s_Prism_rung_p_168 : FcLB (evalCNF [[2, 7, 8], [5, 10, 11], [6, 7, 13], [6, 8, 12], [9, 11, 12], [4, 9, 10, 13]]) 15 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_167

theorem s_Prism_rung_p_169 : FcLB (evalCNF [[2, 7, 8], [5, 10, 11], [6, 7, 13], [6, 8, 12], [3, 9, 11, 12], [4, 9, 10, 13]]) 16 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_168

theorem s_Prism_rung_p_170 : FcLB (evalCNF [[2, 7, 8], [5, 10, 11], [6, 8, 12], [1, 6, 7, 13], [3, 9, 11, 12], [4, 9, 10, 13]]) 17 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_169

theorem s_Prism_rung_p_171 : FcLB (evalCNF [[2, 7, 8], [5, 10, 11], [0, 6, 8, 12], [1, 6, 7, 13], [3, 9, 11, 12], [4, 9, 10, 13]]) 18 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_rung_p_170

theorem cert_Prism_rung_p : FcLB (evalCNF [[2, 7, 8], [5, 10, 11], [0, 6, 8, 12], [1, 6, 7, 13], [3, 9, 11, 12], [4, 9, 10, 13]]) 18 :=
  s_Prism_rung_p_171

end FcKernel.Certs
