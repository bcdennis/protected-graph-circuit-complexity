import FcKernel.CertHelpers

namespace FcKernel.Certs

theorem s_W4_rim_p_0 : FcLB (evalCNF [[11]]) 0 :=
  cnf_triv [[11]]

theorem s_W4_rim_p_1 : FcLB (evalCNF [[8], [11]]) 1 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_0

theorem s_W4_rim_p_2 : FcLB (evalCNF [[8]]) 0 :=
  cnf_triv [[8]]

theorem s_W4_rim_p_3 : FcLB (evalCNF [[8, 11]]) 1 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_2

theorem s_W4_rim_p_4 : FcLB (evalCNF [[11]]) 0 :=
  cnf_triv [[11]]

theorem s_W4_rim_p_5 : FcLB (evalCNF [[7], [11]]) 1 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_4

theorem s_W4_rim_p_6 : FcLB (evalCNF [[7]]) 0 :=
  cnf_triv [[7]]

theorem s_W4_rim_p_7 : FcLB (evalCNF [[7, 11]]) 1 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_6

theorem s_W4_rim_p_8 : FcLB (evalCNF [[7, 8], [7, 11], [8, 11]]) 4 :=
  have hn : isNormCNF [[7, 8], [7, 11], [8, 11]] = true := rfl
  have hr0_7 : restrictCNF [[7, 8], [7, 11], [8, 11]] 7 false = [[8], [11]] := rfl
  have hr1_7 : restrictCNF [[7, 8], [7, 11], [8, 11]] 7 true = [[8, 11]] := rfl
  have hr0_8 : restrictCNF [[7, 8], [7, 11], [8, 11]] 8 false = [[7], [11]] := rfl
  have hn0_8 : isNormCNF [[7], [11]] = true := rfl
  have hr1_8 : restrictCNF [[7, 8], [7, 11], [8, 11]] 8 true = [[7, 11]] := rfl
  have hn1_8 : isNormCNF [[7, 11]] = true := rfl
  have hr0_11 : restrictCNF [[7, 8], [7, 11], [8, 11]] 11 false = [[7], [8]] := rfl
  have hn0_11 : isNormCNF [[7], [8]] = true := rfl
  have hr1_11 : restrictCNF [[7, 8], [7, 11], [8, 11]] 11 true = [[7, 8]] := rfl
  have hn1_11 : isNormCNF [[7, 8]] = true := rfl
  cnf_first_gate (vs := [7, 8, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_1) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_1) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_3) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_3)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_1) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_1) (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_3) (fg_km1_d2 hn hn1_11 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_3)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_5) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_5) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_7) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_7)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩

theorem s_W4_rim_p_9 : FcLB (evalCNF [[7, 8], [8, 11], [7, 10, 11]]) 5 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_8

theorem s_W4_rim_p_10 : FcLB (evalCNF [[8, 11], [6, 7, 8], [7, 10, 11]]) 6 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_9

theorem s_W4_rim_p_11 : FcLB (evalCNF [[9], [8, 11], [6, 7, 8], [7, 10, 11]]) 7 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_10

theorem s_W4_rim_p_12 : FcLB (evalCNF [[10]]) 0 :=
  cnf_triv [[10]]

theorem s_W4_rim_p_13 : FcLB (evalCNF [[10, 11]]) 1 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_12

theorem s_W4_rim_p_14 : FcLB (evalCNF [[9], [10, 11]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_13

theorem s_W4_rim_p_15 : FcLB (evalCNF [[8], [9], [10, 11]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_14

theorem s_W4_rim_p_16 : FcLB (evalCNF [[8, 11], [9, 10], [10, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_rim_p_17 : FcLB (evalCNF [[5, 9], [9, 10], [10, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_rim_p_18 : FcLB (evalCNF [[5, 8], [8, 11], [10, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_rim_p_19 : FcLB (evalCNF [[5, 8], [5, 9], [8, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_rim_p_20 : FcLB (evalCNF [[5, 8], [5, 9], [9, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_rim_p_21 : FcLB (evalCNF [[9]]) 0 :=
  cnf_triv [[9]]

theorem s_W4_rim_p_22 : FcLB (evalCNF [[9, 10]]) 1 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_21

theorem s_W4_rim_p_23 : FcLB (evalCNF [[11], [9, 10]]) 2 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_22

theorem s_W4_rim_p_24 : FcLB (evalCNF [[5], [11], [9, 10]]) 3 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_23

theorem s_W4_rim_p_25 : FcLB (evalCNF [[10], [8, 11]]) 2 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_3

theorem s_W4_rim_p_26 : FcLB (evalCNF [[5], [10], [8, 11]]) 3 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_25

theorem s_W4_rim_p_27 : FcLB (evalCNF [[5]]) 0 :=
  cnf_triv [[5]]

theorem s_W4_rim_p_28 : FcLB (evalCNF [[5, 8]]) 1 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_27

theorem s_W4_rim_p_29 : FcLB (evalCNF [[11], [5, 8]]) 2 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_28

theorem s_W4_rim_p_30 : FcLB (evalCNF [[9], [11], [5, 8]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_29

theorem s_W4_rim_p_31 : FcLB (evalCNF [[5, 8], [5, 9], [8, 11], [9, 10], [10, 11]]) 7 :=
  have hn : isNormCNF [[5, 8], [5, 9], [8, 11], [9, 10], [10, 11]] = true := rfl
  have hr0_5 : restrictCNF [[5, 8], [5, 9], [8, 11], [9, 10], [10, 11]] 5 false = [[8], [9], [10, 11]] := rfl
  have hn0_5 : isNormCNF [[8], [9], [10, 11]] = true := rfl
  have hr1_5 : restrictCNF [[5, 8], [5, 9], [8, 11], [9, 10], [10, 11]] 5 true = [[8, 11], [9, 10], [10, 11]] := rfl
  have hr0_8 : restrictCNF [[5, 8], [5, 9], [8, 11], [9, 10], [10, 11]] 8 false = [[5], [11], [9, 10]] := rfl
  have hn0_8 : isNormCNF [[5], [11], [9, 10]] = true := rfl
  have hr1_8 : restrictCNF [[5, 8], [5, 9], [8, 11], [9, 10], [10, 11]] 8 true = [[5, 9], [9, 10], [10, 11]] := rfl
  have hn1_8 : isNormCNF [[5, 9], [9, 10], [10, 11]] = true := rfl
  have hr0_9 : restrictCNF [[5, 8], [5, 9], [8, 11], [9, 10], [10, 11]] 9 false = [[5], [10], [8, 11]] := rfl
  have hn0_9 : isNormCNF [[5], [10], [8, 11]] = true := rfl
  have hr1_9 : restrictCNF [[5, 8], [5, 9], [8, 11], [9, 10], [10, 11]] 9 true = [[5, 8], [8, 11], [10, 11]] := rfl
  have hn1_9 : isNormCNF [[5, 8], [8, 11], [10, 11]] = true := rfl
  have hr0_10 : restrictCNF [[5, 8], [5, 9], [8, 11], [9, 10], [10, 11]] 10 false = [[9], [11], [5, 8]] := rfl
  have hn0_10 : isNormCNF [[9], [11], [5, 8]] = true := rfl
  have hr1_10 : restrictCNF [[5, 8], [5, 9], [8, 11], [9, 10], [10, 11]] 10 true = [[5, 8], [5, 9], [8, 11]] := rfl
  have hn1_10 : isNormCNF [[5, 8], [5, 9], [8, 11]] = true := rfl
  have hr0_11 : restrictCNF [[5, 8], [5, 9], [8, 11], [9, 10], [10, 11]] 11 false = [[8], [10], [5, 9]] := rfl
  have hn0_11 : isNormCNF [[8], [10], [5, 9]] = true := rfl
  have hr1_11 : restrictCNF [[5, 8], [5, 9], [8, 11], [9, 10], [10, 11]] 11 true = [[5, 8], [5, 9], [9, 10]] := rfl
  have hn1_11 : isNormCNF [[5, 8], [5, 9], [9, 10]] = true := rfl
  cnf_first_gate (vs := [5, 8, 9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_15 rfl (le_of_ble rfl) s_W4_rim_p_16) (fg_km2_d2 hn hn0_5 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_17) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_16) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_16)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_15 rfl (le_of_ble rfl) s_W4_rim_p_16) (fg_km2_d2 hn hn0_5 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_18) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_16) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_16)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_15 rfl (le_of_ble rfl) s_W4_rim_p_16) (fg_km2_d2 hn hn0_5 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_19) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_16) (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_16)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_15 rfl (le_of_ble rfl) s_W4_rim_p_16) (fg_km2_d2 hn hn0_5 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_20) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_16) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_16)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_24 rfl (le_of_ble rfl) s_W4_rim_p_17) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_18) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_17) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_17)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_24 rfl (le_of_ble rfl) s_W4_rim_p_17) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_19) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_17) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_17)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_24 rfl (le_of_ble rfl) s_W4_rim_p_17) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_20) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_17) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_17)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_26 rfl (le_of_ble rfl) s_W4_rim_p_18) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_19) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_18) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_18)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_26 rfl (le_of_ble rfl) s_W4_rim_p_18) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_20) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_18) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_18)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_30 rfl (le_of_ble rfl) s_W4_rim_p_19) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_20) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_19) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_19)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_W4_rim_p_32 : FcLB (evalCNF [[5, 9], [8, 11], [9, 10], [5, 7, 8], [7, 10, 11]]) 8 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_31

theorem s_W4_rim_p_33 : FcLB (evalCNF [[5, 9], [8, 11], [10, 11], [5, 6, 8], [6, 9, 10]]) 8 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_31

theorem s_W4_rim_p_34 : FcLB (evalCNF [[9]]) 0 :=
  cnf_triv [[9]]

theorem s_W4_rim_p_35 : FcLB (evalCNF [[6], [9]]) 1 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_34

theorem s_W4_rim_p_36 : FcLB (evalCNF [[6]]) 0 :=
  cnf_triv [[6]]

theorem s_W4_rim_p_37 : FcLB (evalCNF [[6, 9]]) 1 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_36

theorem s_W4_rim_p_38 : FcLB (evalCNF [[9]]) 0 :=
  cnf_triv [[9]]

theorem s_W4_rim_p_39 : FcLB (evalCNF [[5], [9]]) 1 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_38

theorem s_W4_rim_p_40 : FcLB (evalCNF [[5]]) 0 :=
  cnf_triv [[5]]

theorem s_W4_rim_p_41 : FcLB (evalCNF [[5, 9]]) 1 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_40

theorem s_W4_rim_p_42 : FcLB (evalCNF [[5, 6], [5, 9], [6, 9]]) 4 :=
  have hn : isNormCNF [[5, 6], [5, 9], [6, 9]] = true := rfl
  have hr0_5 : restrictCNF [[5, 6], [5, 9], [6, 9]] 5 false = [[6], [9]] := rfl
  have hr1_5 : restrictCNF [[5, 6], [5, 9], [6, 9]] 5 true = [[6, 9]] := rfl
  have hr0_6 : restrictCNF [[5, 6], [5, 9], [6, 9]] 6 false = [[5], [9]] := rfl
  have hn0_6 : isNormCNF [[5], [9]] = true := rfl
  have hr1_6 : restrictCNF [[5, 6], [5, 9], [6, 9]] 6 true = [[5, 9]] := rfl
  have hn1_6 : isNormCNF [[5, 9]] = true := rfl
  have hr0_9 : restrictCNF [[5, 6], [5, 9], [6, 9]] 9 false = [[5], [6]] := rfl
  have hn0_9 : isNormCNF [[5], [6]] = true := rfl
  have hr1_9 : restrictCNF [[5, 6], [5, 9], [6, 9]] 9 true = [[5, 6]] := rfl
  have hn1_9 : isNormCNF [[5, 6]] = true := rfl
  cnf_first_gate (vs := [5, 6, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_W4_rim_p_35) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_W4_rim_p_35) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_W4_rim_p_37) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_W4_rim_p_37)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_35) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_35) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_37) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_37)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_39) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_39) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_41) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_41)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩

theorem s_W4_rim_p_43 : FcLB (evalCNF [[5, 6], [5, 9], [6, 9, 10]]) 5 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_42

theorem s_W4_rim_p_44 : FcLB (evalCNF [[5, 9], [5, 6, 7], [6, 9, 10]]) 6 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_43

theorem s_W4_rim_p_45 : FcLB (evalCNF [[11], [5, 9], [5, 6, 7], [6, 9, 10]]) 7 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_44

theorem s_W4_rim_p_46 : FcLB (evalCNF [[6, 10], [8, 11], [7, 10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_rim_p_47 : FcLB (evalCNF [[8, 11], [6, 9, 10], [7, 10, 11]]) 6 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_46

theorem s_W4_rim_p_48 : FcLB (evalCNF [[8, 11], [5, 7, 8], [7, 10, 11]]) 6 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_9

theorem s_W4_rim_p_49 : FcLB (evalCNF [[8, 11], [7, 10, 11], [5, 6, 7, 8]]) 7 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_48

theorem s_W4_rim_p_50 : FcLB (evalCNF [[7, 11], [8, 11], [6, 7, 8]]) 5 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_8

theorem s_W4_rim_p_51 : FcLB (evalCNF [[9], [7, 11], [8, 11], [6, 7, 8]]) 6 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_50

theorem s_W4_rim_p_52 : FcLB (evalCNF [[7, 11], [8, 11], [5, 7, 8]]) 5 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_8

theorem s_W4_rim_p_53 : FcLB (evalCNF [[9], [7, 11], [8, 11], [5, 7, 8]]) 6 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_52

theorem s_W4_rim_p_54 : FcLB (evalCNF [[5, 9], [6, 9], [5, 6, 8]]) 5 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_42

theorem s_W4_rim_p_55 : FcLB (evalCNF [[11], [5, 9], [6, 9], [5, 6, 8]]) 6 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_54

theorem s_W4_rim_p_56 : FcLB (evalCNF [[5, 9], [6, 9], [5, 6, 7]]) 5 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_42

theorem s_W4_rim_p_57 : FcLB (evalCNF [[11], [5, 9], [6, 9], [5, 6, 7]]) 6 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_56

theorem s_W4_rim_p_58 : FcLB (evalCNF [[7, 11], [8, 11], [5, 6, 7, 8]]) 6 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_52

theorem s_W4_rim_p_59 : FcLB (evalCNF [[5, 9], [6, 9], [5, 6, 7, 8]]) 6 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_56

theorem s_W4_rim_p_60 : FcLB (evalCNF [[5, 9], [6, 9], [7, 11], [8, 11], [5, 6, 7, 8]]) 8 :=
  have hn : isNormCNF [[5, 9], [6, 9], [7, 11], [8, 11], [5, 6, 7, 8]] = true := rfl
  have hr0_5 : restrictCNF [[5, 9], [6, 9], [7, 11], [8, 11], [5, 6, 7, 8]] 5 false = [[9], [7, 11], [8, 11], [6, 7, 8]] := rfl
  have hr1_5 : restrictCNF [[5, 9], [6, 9], [7, 11], [8, 11], [5, 6, 7, 8]] 5 true = [[6, 9], [7, 11], [8, 11]] := rfl
  have hn1_5 : isNormCNF [[6, 9], [7, 11], [8, 11]] = true := rfl
  have hr0_6 : restrictCNF [[5, 9], [6, 9], [7, 11], [8, 11], [5, 6, 7, 8]] 6 false = [[9], [7, 11], [8, 11], [5, 7, 8]] := rfl
  have hn0_6 : isNormCNF [[9], [7, 11], [8, 11], [5, 7, 8]] = true := rfl
  have hr1_6 : restrictCNF [[5, 9], [6, 9], [7, 11], [8, 11], [5, 6, 7, 8]] 6 true = [[5, 9], [7, 11], [8, 11]] := rfl
  have hn1_6 : isNormCNF [[5, 9], [7, 11], [8, 11]] = true := rfl
  have hr0_7 : restrictCNF [[5, 9], [6, 9], [7, 11], [8, 11], [5, 6, 7, 8]] 7 false = [[11], [5, 9], [6, 9], [5, 6, 8]] := rfl
  have hn0_7 : isNormCNF [[11], [5, 9], [6, 9], [5, 6, 8]] = true := rfl
  have hr1_7 : restrictCNF [[5, 9], [6, 9], [7, 11], [8, 11], [5, 6, 7, 8]] 7 true = [[5, 9], [6, 9], [8, 11]] := rfl
  have hn1_7 : isNormCNF [[5, 9], [6, 9], [8, 11]] = true := rfl
  have hr0_8 : restrictCNF [[5, 9], [6, 9], [7, 11], [8, 11], [5, 6, 7, 8]] 8 false = [[11], [5, 9], [6, 9], [5, 6, 7]] := rfl
  have hn0_8 : isNormCNF [[11], [5, 9], [6, 9], [5, 6, 7]] = true := rfl
  have hr1_8 : restrictCNF [[5, 9], [6, 9], [7, 11], [8, 11], [5, 6, 7, 8]] 8 true = [[5, 9], [6, 9], [7, 11]] := rfl
  have hn1_8 : isNormCNF [[5, 9], [6, 9], [7, 11]] = true := rfl
  have hr0_9 : restrictCNF [[5, 9], [6, 9], [7, 11], [8, 11], [5, 6, 7, 8]] 9 false = [[5], [6], [7, 11], [8, 11]] := rfl
  have hn0_9 : isNormCNF [[5], [6], [7, 11], [8, 11]] = true := rfl
  have hr1_9 : restrictCNF [[5, 9], [6, 9], [7, 11], [8, 11], [5, 6, 7, 8]] 9 true = [[7, 11], [8, 11], [5, 6, 7, 8]] := rfl
  have hn1_9 : isNormCNF [[7, 11], [8, 11], [5, 6, 7, 8]] = true := rfl
  have hr0_11 : restrictCNF [[5, 9], [6, 9], [7, 11], [8, 11], [5, 6, 7, 8]] 11 false = [[7], [8], [5, 9], [6, 9]] := rfl
  have hn0_11 : isNormCNF [[7], [8], [5, 9], [6, 9]] = true := rfl
  have hr1_11 : restrictCNF [[5, 9], [6, 9], [7, 11], [8, 11], [5, 6, 7, 8]] 11 true = [[5, 9], [6, 9], [5, 6, 7, 8]] := rfl
  have hn1_11 : isNormCNF [[5, 9], [6, 9], [5, 6, 7, 8]] = true := rfl
  cnf_first_gate (vs := [5, 6, 7, 8, 9, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_W4_rim_p_51) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_W4_rim_p_51) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_W4_rim_p_53) (fg_km3 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_W4_rim_p_51)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_W4_rim_p_51) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_W4_rim_p_51) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_W4_rim_p_55) (fg_km3 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_W4_rim_p_51)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_51) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_51) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_57) (fg_km3 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_51)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_51) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_51) (fg_km3 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_51) (fg_km2_d2 hn hn1_5 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_58)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_51) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_51) (fg_km3 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_51) (fg_km2_d2 hn hn1_5 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_59)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_W4_rim_p_53) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_W4_rim_p_53) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_W4_rim_p_55) (fg_km3 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_W4_rim_p_53)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_53) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_53) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_57) (fg_km3 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_53)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_53) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_53) (fg_km3 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_53) (fg_km2_d2 hn hn1_6 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_58)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_53) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_53) (fg_km3 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_53) (fg_km2_d2 hn hn1_6 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_59)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_55) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_55) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_57) (fg_km3 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_55)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_55) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_55) (fg_km3 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_55) (fg_km2_d2 hn hn1_7 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_58)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_55) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_55) (fg_km3 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_55) (fg_km2_d2 hn hn1_7 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_59)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_57) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_57) (fg_km3 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_57) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_58)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_57) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_57) (fg_km3 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_57) (fg_km2_d2 hn hn1_8 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_59)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km3 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_58) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_59) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_58) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_58)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_W4_rim_p_61 : FcLB (evalCNF [[5, 9], [6, 9, 10], [5, 6, 7, 8]]) 7 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_44

theorem s_W4_rim_p_62 : FcLB (evalCNF [[5, 9], [7, 10], [6, 9, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_rim_p_63 : FcLB (evalCNF [[5, 9], [6, 9, 10], [7, 10, 11]]) 6 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_62

theorem s_W4_rim_p_64 : FcLB (evalCNF [[5], [6, 10], [8, 11], [7, 10, 11]]) 6 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_46

theorem s_W4_rim_p_65 : FcLB (evalCNF [[5, 9], [8, 11], [6, 9, 10], [7, 10, 11], [5, 6, 7, 8]]) 10 :=
  have hn : isNormCNF [[5, 9], [8, 11], [6, 9, 10], [7, 10, 11], [5, 6, 7, 8]] = true := rfl
  have hr0_5 : restrictCNF [[5, 9], [8, 11], [6, 9, 10], [7, 10, 11], [5, 6, 7, 8]] 5 false = [[9], [8, 11], [6, 7, 8], [7, 10, 11]] := rfl
  have hr1_5 : restrictCNF [[5, 9], [8, 11], [6, 9, 10], [7, 10, 11], [5, 6, 7, 8]] 5 true = [[8, 11], [6, 9, 10], [7, 10, 11]] := rfl
  have hn1_5 : isNormCNF [[8, 11], [6, 9, 10], [7, 10, 11]] = true := rfl
  have hr0_6 : restrictCNF [[5, 9], [8, 11], [6, 9, 10], [7, 10, 11], [5, 6, 7, 8]] 6 false = [[5, 9], [8, 11], [9, 10], [5, 7, 8], [7, 10, 11]] := rfl
  have hn0_6 : isNormCNF [[5, 9], [8, 11], [9, 10], [5, 7, 8], [7, 10, 11]] = true := rfl
  have hr1_6 : restrictCNF [[5, 9], [8, 11], [6, 9, 10], [7, 10, 11], [5, 6, 7, 8]] 6 true = [[5, 9], [8, 11], [7, 10, 11]] := rfl
  have hn1_6 : isNormCNF [[5, 9], [8, 11], [7, 10, 11]] = true := rfl
  have hr0_7 : restrictCNF [[5, 9], [8, 11], [6, 9, 10], [7, 10, 11], [5, 6, 7, 8]] 7 false = [[5, 9], [8, 11], [10, 11], [5, 6, 8], [6, 9, 10]] := rfl
  have hn0_7 : isNormCNF [[5, 9], [8, 11], [10, 11], [5, 6, 8], [6, 9, 10]] = true := rfl
  have hr1_7 : restrictCNF [[5, 9], [8, 11], [6, 9, 10], [7, 10, 11], [5, 6, 7, 8]] 7 true = [[5, 9], [8, 11], [6, 9, 10]] := rfl
  have hn1_7 : isNormCNF [[5, 9], [8, 11], [6, 9, 10]] = true := rfl
  have hr0_8 : restrictCNF [[5, 9], [8, 11], [6, 9, 10], [7, 10, 11], [5, 6, 7, 8]] 8 false = [[11], [5, 9], [5, 6, 7], [6, 9, 10]] := rfl
  have hn0_8 : isNormCNF [[11], [5, 9], [5, 6, 7], [6, 9, 10]] = true := rfl
  have hr1_8 : restrictCNF [[5, 9], [8, 11], [6, 9, 10], [7, 10, 11], [5, 6, 7, 8]] 8 true = [[5, 9], [6, 9, 10], [7, 10, 11]] := rfl
  have hn1_8 : isNormCNF [[5, 9], [6, 9, 10], [7, 10, 11]] = true := rfl
  have hr0_9 : restrictCNF [[5, 9], [8, 11], [6, 9, 10], [7, 10, 11], [5, 6, 7, 8]] 9 false = [[5], [6, 10], [8, 11], [7, 10, 11]] := rfl
  have hn0_9 : isNormCNF [[5], [6, 10], [8, 11], [7, 10, 11]] = true := rfl
  have hr1_9 : restrictCNF [[5, 9], [8, 11], [6, 9, 10], [7, 10, 11], [5, 6, 7, 8]] 9 true = [[8, 11], [7, 10, 11], [5, 6, 7, 8]] := rfl
  have hn1_9 : isNormCNF [[8, 11], [7, 10, 11], [5, 6, 7, 8]] = true := rfl
  have hr0_10 : restrictCNF [[5, 9], [8, 11], [6, 9, 10], [7, 10, 11], [5, 6, 7, 8]] 10 false = [[5, 9], [6, 9], [7, 11], [8, 11], [5, 6, 7, 8]] := rfl
  have hn0_10 : isNormCNF [[5, 9], [6, 9], [7, 11], [8, 11], [5, 6, 7, 8]] = true := rfl
  have hr1_10 : restrictCNF [[5, 9], [8, 11], [6, 9, 10], [7, 10, 11], [5, 6, 7, 8]] 10 true = [[5, 9], [8, 11], [5, 6, 7, 8]] := rfl
  have hn1_10 : isNormCNF [[5, 9], [8, 11], [5, 6, 7, 8]] = true := rfl
  have hr0_11 : restrictCNF [[5, 9], [8, 11], [6, 9, 10], [7, 10, 11], [5, 6, 7, 8]] 11 false = [[8], [5, 9], [7, 10], [6, 9, 10]] := rfl
  have hn0_11 : isNormCNF [[8], [5, 9], [7, 10], [6, 9, 10]] = true := rfl
  have hr1_11 : restrictCNF [[5, 9], [8, 11], [6, 9, 10], [7, 10, 11], [5, 6, 7, 8]] 11 true = [[5, 9], [6, 9, 10], [5, 6, 7, 8]] := rfl
  have hn1_11 : isNormCNF [[5, 9], [6, 9, 10], [5, 6, 7, 8]] = true := rfl
  cnf_first_gate (vs := [5, 6, 7, 8, 9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_W4_rim_p_11) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_W4_rim_p_11) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_W4_rim_p_32) (fg_km4 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_W4_rim_p_32)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_W4_rim_p_11) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_W4_rim_p_11) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_W4_rim_p_33) (fg_km4 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_W4_rim_p_33)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_11) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_11) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_45) (fg_km5 hn hn1_8 hr1_5 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_47 rfl (le_of_ble rfl) s_W4_rim_p_11)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_11) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_11) (fg_km5 hn hn0_9 hr1_5 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_47 rfl (le_of_ble rfl) s_W4_rim_p_11) (fg_km2_d2 hn hn1_5 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_49)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_11) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_11) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_60) (fg_km4 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_60)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_11) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_11) (fg_km5 hn hn0_11 hr1_5 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_47 rfl (le_of_ble rfl) s_W4_rim_p_11) (fg_km2_d2 hn hn1_5 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_61)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_W4_rim_p_32) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_W4_rim_p_32) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_W4_rim_p_33) (fg_km3 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_W4_rim_p_32)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_32) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_32) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_45) (fg_km3 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_32)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_32) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_32) (fg_km3 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_32) (fg_km2_d2 hn hn1_6 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_49)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_32) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_32) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_60) (fg_km3 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_32)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_32) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_32) (fg_km3 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_32) (fg_km2_d2 hn hn1_6 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_61)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_33) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_33) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_45) (fg_km3 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_33)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_33) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_33) (fg_km3 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_33) (fg_km2_d2 hn hn1_7 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_49)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_33) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_33) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_60) (fg_km3 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_33)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_33) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_33) (fg_km3 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_33) (fg_km2_d2 hn hn1_7 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_61)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_45) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_45) (fg_km5 hn hn0_9 hr1_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_63 rfl (le_of_ble rfl) s_W4_rim_p_45) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_49)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_45) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_45) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_60) (fg_km4 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_60)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_45) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_45) (fg_km5 hn hn0_11 hr1_8 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_63 rfl (le_of_ble rfl) s_W4_rim_p_45) (fg_km2_d2 hn hn1_8 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_61)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_60) (fg_km4 hn hn0_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_60) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_49) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_49)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_64 rfl (le_of_ble rfl) s_W4_rim_p_49) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_61) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_49) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_49)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_60) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_60) (fg_km3 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_60) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_61)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_W4_rim_p_66 : FcLB (evalCNF [[5, 9], [4, 8, 11], [6, 9, 10], [7, 10, 11], [5, 6, 7, 8]]) 11 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_65

theorem s_W4_rim_p_67 : FcLB (evalCNF [[5, 9], [4, 8, 11], [6, 9, 10], [3, 7, 10, 11], [5, 6, 7, 8]]) 12 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_66

theorem s_W4_rim_p_68 : FcLB (evalCNF [[5, 9], [4, 8, 11], [2, 6, 9, 10], [3, 7, 10, 11], [5, 6, 7, 8]]) 13 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_67

theorem s_W4_rim_p_69 : FcLB (evalCNF [[1, 5, 9], [4, 8, 11], [2, 6, 9, 10], [3, 7, 10, 11], [5, 6, 7, 8]]) 14 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_68

theorem s_W4_rim_p_70 : FcLB (evalCNF [[5, 9], [4, 8, 11], [2, 6, 9, 10], [3, 7, 10, 11], [0, 5, 6, 7, 8]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_68

theorem s_W4_rim_p_71 : FcLB (evalCNF [[7, 8], [8, 11]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_W4_rim_p_72 : FcLB (evalCNF [[10], [7, 8], [8, 11]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_71

theorem s_W4_rim_p_73 : FcLB (evalCNF [[7, 11], [8, 11]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_W4_rim_p_74 : FcLB (evalCNF [[8, 11], [7, 10, 11]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_73

theorem s_W4_rim_p_75 : FcLB (evalCNF [[6, 8], [6, 10], [8, 11], [10, 11]]) 3 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_W4_rim_p_76 : FcLB (evalCNF [[6], [8, 11]]) 2 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_3

theorem s_W4_rim_p_77 : FcLB (evalCNF [[6, 10], [8, 11]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_76

theorem s_W4_rim_p_78 : FcLB (evalCNF [[6, 7], [6, 10]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_W4_rim_p_79 : FcLB (evalCNF [[11], [6, 7], [6, 10]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_78

theorem s_W4_rim_p_80 : FcLB (evalCNF [[6, 10], [7, 10]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_W4_rim_p_81 : FcLB (evalCNF [[6, 10], [7, 10, 11]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_80

theorem s_W4_rim_p_82 : FcLB (evalCNF [[6], [7, 11], [8, 11]]) 3 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_73

theorem s_W4_rim_p_83 : FcLB (evalCNF [[6, 8], [8, 11]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_W4_rim_p_84 : FcLB (evalCNF [[8, 11], [6, 7, 8]]) 3 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_83

theorem s_W4_rim_p_85 : FcLB (evalCNF [[6, 10], [8, 11], [6, 7, 8], [7, 10, 11]]) 6 :=
  have hn : isNormCNF [[6, 10], [8, 11], [6, 7, 8], [7, 10, 11]] = true := rfl
  have hr0_6 : restrictCNF [[6, 10], [8, 11], [6, 7, 8], [7, 10, 11]] 6 false = [[10], [7, 8], [8, 11]] := rfl
  have hr1_6 : restrictCNF [[6, 10], [8, 11], [6, 7, 8], [7, 10, 11]] 6 true = [[8, 11], [7, 10, 11]] := rfl
  have hr0_7 : restrictCNF [[6, 10], [8, 11], [6, 7, 8], [7, 10, 11]] 7 false = [[6, 8], [6, 10], [8, 11], [10, 11]] := rfl
  have hn0_7 : isNormCNF [[6, 8], [6, 10], [8, 11], [10, 11]] = true := rfl
  have hr1_7 : restrictCNF [[6, 10], [8, 11], [6, 7, 8], [7, 10, 11]] 7 true = [[6, 10], [8, 11]] := rfl
  have hn1_7 : isNormCNF [[6, 10], [8, 11]] = true := rfl
  have hr0_8 : restrictCNF [[6, 10], [8, 11], [6, 7, 8], [7, 10, 11]] 8 false = [[11], [6, 7], [6, 10]] := rfl
  have hn0_8 : isNormCNF [[11], [6, 7], [6, 10]] = true := rfl
  have hr1_8 : restrictCNF [[6, 10], [8, 11], [6, 7, 8], [7, 10, 11]] 8 true = [[6, 10], [7, 10, 11]] := rfl
  have hn1_8 : isNormCNF [[6, 10], [7, 10, 11]] = true := rfl
  have hr0_10 : restrictCNF [[6, 10], [8, 11], [6, 7, 8], [7, 10, 11]] 10 false = [[6], [7, 11], [8, 11]] := rfl
  have hn0_10 : isNormCNF [[6], [7, 11], [8, 11]] = true := rfl
  have hr1_10 : restrictCNF [[6, 10], [8, 11], [6, 7, 8], [7, 10, 11]] 10 true = [[8, 11], [6, 7, 8]] := rfl
  have hn1_10 : isNormCNF [[8, 11], [6, 7, 8]] = true := rfl
  have hr0_11 : restrictCNF [[6, 10], [8, 11], [6, 7, 8], [7, 10, 11]] 11 false = [[8], [6, 10], [7, 10]] := rfl
  have hn0_11 : isNormCNF [[8], [6, 10], [7, 10]] = true := rfl
  have hr1_11 : restrictCNF [[6, 10], [8, 11], [6, 7, 8], [7, 10, 11]] 11 true = [[6, 10], [6, 7, 8]] := rfl
  have hn1_11 : isNormCNF [[6, 10], [6, 7, 8]] = true := rfl
  cnf_first_gate (vs := [6, 7, 8, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_W4_rim_p_72) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_W4_rim_p_72) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_W4_rim_p_74) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_W4_rim_p_74)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_72) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_72) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_74) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_74)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_72) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_72) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_74) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_74)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_72) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_72) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_74) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_74)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_75) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_75) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_77) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_77)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_75) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_75) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_77) (fg_km1_d2 hn hn1_10 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_77)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_75) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_75) (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_77) (fg_km1_d2 hn hn1_11 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_77)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_79) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_79) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_81) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_81)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_79) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_79) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_81) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_81)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_82) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_82) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_84) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_84)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_W4_rim_p_86 : FcLB (evalCNF [[10]]) 0 :=
  cnf_triv [[10]]

theorem s_W4_rim_p_87 : FcLB (evalCNF [[7], [10]]) 1 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_86

theorem s_W4_rim_p_88 : FcLB (evalCNF [[7]]) 0 :=
  cnf_triv [[7]]

theorem s_W4_rim_p_89 : FcLB (evalCNF [[7, 10]]) 1 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_88

theorem s_W4_rim_p_90 : FcLB (evalCNF [[10]]) 0 :=
  cnf_triv [[10]]

theorem s_W4_rim_p_91 : FcLB (evalCNF [[6], [10]]) 1 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_90

theorem s_W4_rim_p_92 : FcLB (evalCNF [[6]]) 0 :=
  cnf_triv [[6]]

theorem s_W4_rim_p_93 : FcLB (evalCNF [[6, 10]]) 1 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_92

theorem s_W4_rim_p_94 : FcLB (evalCNF [[6, 7], [6, 10], [7, 10]]) 4 :=
  have hn : isNormCNF [[6, 7], [6, 10], [7, 10]] = true := rfl
  have hr0_6 : restrictCNF [[6, 7], [6, 10], [7, 10]] 6 false = [[7], [10]] := rfl
  have hr1_6 : restrictCNF [[6, 7], [6, 10], [7, 10]] 6 true = [[7, 10]] := rfl
  have hr0_7 : restrictCNF [[6, 7], [6, 10], [7, 10]] 7 false = [[6], [10]] := rfl
  have hn0_7 : isNormCNF [[6], [10]] = true := rfl
  have hr1_7 : restrictCNF [[6, 7], [6, 10], [7, 10]] 7 true = [[6, 10]] := rfl
  have hn1_7 : isNormCNF [[6, 10]] = true := rfl
  have hr0_10 : restrictCNF [[6, 7], [6, 10], [7, 10]] 10 false = [[6], [7]] := rfl
  have hn0_10 : isNormCNF [[6], [7]] = true := rfl
  have hr1_10 : restrictCNF [[6, 7], [6, 10], [7, 10]] 10 true = [[6, 7]] := rfl
  have hn1_10 : isNormCNF [[6, 7]] = true := rfl
  cnf_first_gate (vs := [6, 7, 10]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_W4_rim_p_87) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_W4_rim_p_87) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_W4_rim_p_89) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_W4_rim_p_89)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_87) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_87) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_89) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_89)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_91) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_91) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_93) (fg_km1_d2 hn hn1_10 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_93)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩

theorem s_W4_rim_p_95 : FcLB (evalCNF [[6, 7], [6, 10], [7, 10, 11]]) 5 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_94

theorem s_W4_rim_p_96 : FcLB (evalCNF [[6, 10], [6, 7, 8], [7, 10, 11]]) 6 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_95

theorem s_W4_rim_p_97 : FcLB (evalCNF [[6, 10], [4, 8, 11], [6, 7, 8], [7, 10, 11]]) 8 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W4_rim_p_85 s_W4_rim_p_96

theorem s_W4_rim_p_98 : FcLB (evalCNF [[6, 10], [4, 8, 11], [6, 7, 8], [3, 7, 10, 11]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_97

theorem s_W4_rim_p_99 : FcLB (evalCNF [[2, 6, 10], [4, 8, 11], [6, 7, 8], [3, 7, 10, 11]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_98

theorem s_W4_rim_p_100 : FcLB (evalCNF [[2, 6, 10], [4, 8, 11], [0, 6, 7, 8], [3, 7, 10, 11]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_99

theorem s_W4_rim_p_101 : FcLB (evalCNF [[4, 8, 11], [0, 6, 7, 8], [2, 6, 9, 10], [3, 7, 10, 11]]) 12 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_100

theorem s_W4_rim_p_102 : FcLB (evalCNF [[4, 8, 11], [2, 6, 9, 10], [3, 7, 10, 11], [0, 5, 6, 7, 8]]) 13 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_101

theorem s_W4_rim_p_103 : FcLB (evalCNF [[1, 5, 9], [4, 8, 11], [6, 9, 10], [3, 7, 10, 11], [5, 6, 7, 8]]) 13 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_67

theorem s_W4_rim_p_104 : FcLB (evalCNF [[1, 5, 9], [4, 8, 11], [6, 9, 10], [3, 7, 10, 11], [0, 5, 6, 7, 8]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_103

theorem s_W4_rim_p_105 : FcLB (evalCNF [[5, 9], [4, 8, 11], [7, 10, 11], [2, 6, 9, 10], [5, 6, 7, 8]]) 12 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_66

theorem s_W4_rim_p_106 : FcLB (evalCNF [[1, 5, 9], [4, 8, 11], [7, 10, 11], [2, 6, 9, 10], [5, 6, 7, 8]]) 13 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_105

theorem s_W4_rim_p_107 : FcLB (evalCNF [[1, 5, 9], [4, 8, 11], [7, 10, 11], [2, 6, 9, 10], [0, 5, 6, 7, 8]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_106

theorem s_W4_rim_p_108 : FcLB (evalCNF [[5, 9], [8, 11], [6, 9, 10], [3, 7, 10, 11], [5, 6, 7, 8]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_65

theorem s_W4_rim_p_109 : FcLB (evalCNF [[5, 9], [8, 11], [2, 6, 9, 10], [3, 7, 10, 11], [5, 6, 7, 8]]) 12 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_108

theorem s_W4_rim_p_110 : FcLB (evalCNF [[8, 11], [1, 5, 9], [2, 6, 9, 10], [3, 7, 10, 11], [5, 6, 7, 8]]) 13 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_109

theorem s_W4_rim_p_111 : FcLB (evalCNF [[8, 11], [1, 5, 9], [2, 6, 9, 10], [3, 7, 10, 11], [0, 5, 6, 7, 8]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_110

theorem s_W4_rim_p_112 : FcLB (evalCNF [[6, 7], [7, 10]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_W4_rim_p_113 : FcLB (evalCNF [[9], [6, 7], [7, 10]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_112

theorem s_W4_rim_p_114 : FcLB (evalCNF [[7, 10], [6, 9, 10]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_80

theorem s_W4_rim_p_115 : FcLB (evalCNF [[5, 7], [5, 9], [7, 10], [9, 10]]) 3 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_W4_rim_p_116 : FcLB (evalCNF [[5], [7, 10]]) 2 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_89

theorem s_W4_rim_p_117 : FcLB (evalCNF [[5, 9], [7, 10]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_116

theorem s_W4_rim_p_118 : FcLB (evalCNF [[5, 6], [5, 9]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_W4_rim_p_119 : FcLB (evalCNF [[10], [5, 6], [5, 9]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_118

theorem s_W4_rim_p_120 : FcLB (evalCNF [[5, 9], [6, 9]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_W4_rim_p_121 : FcLB (evalCNF [[5, 9], [6, 9, 10]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_120

theorem s_W4_rim_p_122 : FcLB (evalCNF [[5], [6, 10], [7, 10]]) 3 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_80

theorem s_W4_rim_p_123 : FcLB (evalCNF [[5, 7], [7, 10]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_W4_rim_p_124 : FcLB (evalCNF [[7, 10], [5, 6, 7]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_123

theorem s_W4_rim_p_125 : FcLB (evalCNF [[5, 9], [7, 10], [5, 6, 7], [6, 9, 10]]) 6 :=
  have hn : isNormCNF [[5, 9], [7, 10], [5, 6, 7], [6, 9, 10]] = true := rfl
  have hr0_5 : restrictCNF [[5, 9], [7, 10], [5, 6, 7], [6, 9, 10]] 5 false = [[9], [6, 7], [7, 10]] := rfl
  have hr1_5 : restrictCNF [[5, 9], [7, 10], [5, 6, 7], [6, 9, 10]] 5 true = [[7, 10], [6, 9, 10]] := rfl
  have hr0_6 : restrictCNF [[5, 9], [7, 10], [5, 6, 7], [6, 9, 10]] 6 false = [[5, 7], [5, 9], [7, 10], [9, 10]] := rfl
  have hn0_6 : isNormCNF [[5, 7], [5, 9], [7, 10], [9, 10]] = true := rfl
  have hr1_6 : restrictCNF [[5, 9], [7, 10], [5, 6, 7], [6, 9, 10]] 6 true = [[5, 9], [7, 10]] := rfl
  have hn1_6 : isNormCNF [[5, 9], [7, 10]] = true := rfl
  have hr0_7 : restrictCNF [[5, 9], [7, 10], [5, 6, 7], [6, 9, 10]] 7 false = [[10], [5, 6], [5, 9]] := rfl
  have hn0_7 : isNormCNF [[10], [5, 6], [5, 9]] = true := rfl
  have hr1_7 : restrictCNF [[5, 9], [7, 10], [5, 6, 7], [6, 9, 10]] 7 true = [[5, 9], [6, 9, 10]] := rfl
  have hn1_7 : isNormCNF [[5, 9], [6, 9, 10]] = true := rfl
  have hr0_9 : restrictCNF [[5, 9], [7, 10], [5, 6, 7], [6, 9, 10]] 9 false = [[5], [6, 10], [7, 10]] := rfl
  have hn0_9 : isNormCNF [[5], [6, 10], [7, 10]] = true := rfl
  have hr1_9 : restrictCNF [[5, 9], [7, 10], [5, 6, 7], [6, 9, 10]] 9 true = [[7, 10], [5, 6, 7]] := rfl
  have hn1_9 : isNormCNF [[7, 10], [5, 6, 7]] = true := rfl
  have hr0_10 : restrictCNF [[5, 9], [7, 10], [5, 6, 7], [6, 9, 10]] 10 false = [[7], [5, 9], [6, 9]] := rfl
  have hn0_10 : isNormCNF [[7], [5, 9], [6, 9]] = true := rfl
  have hr1_10 : restrictCNF [[5, 9], [7, 10], [5, 6, 7], [6, 9, 10]] 10 true = [[5, 9], [5, 6, 7]] := rfl
  have hn1_10 : isNormCNF [[5, 9], [5, 6, 7]] = true := rfl
  cnf_first_gate (vs := [5, 6, 7, 9, 10]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_W4_rim_p_113) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_W4_rim_p_113) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_W4_rim_p_114) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_W4_rim_p_114)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_W4_rim_p_113) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_W4_rim_p_113) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_W4_rim_p_114) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_W4_rim_p_114)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_113) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_113) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_114) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_114)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_113) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_113) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_114) (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_114)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_W4_rim_p_115) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_W4_rim_p_115) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_W4_rim_p_117) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_W4_rim_p_117)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_115) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_115) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_117) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_117)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_115) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_115) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_117) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_117)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_119) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_119) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_121) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_121)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_119) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_119) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_121) (fg_km1_d2 hn hn1_10 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_121)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_122) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_122) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_124) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_124)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_W4_rim_p_126 : FcLB (evalCNF [[5, 9], [3, 7, 10], [5, 6, 7], [6, 9, 10]]) 8 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W4_rim_p_125 s_W4_rim_p_44

theorem s_W4_rim_p_127 : FcLB (evalCNF [[5, 9], [3, 7, 10], [5, 6, 7], [2, 6, 9, 10]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_126

theorem s_W4_rim_p_128 : FcLB (evalCNF [[1, 5, 9], [3, 7, 10], [5, 6, 7], [2, 6, 9, 10]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_127

theorem s_W4_rim_p_129 : FcLB (evalCNF [[1, 5, 9], [3, 7, 10], [0, 5, 6, 7], [2, 6, 9, 10]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_128

theorem s_W4_rim_p_130 : FcLB (evalCNF [[1, 5, 9], [0, 5, 6, 7], [2, 6, 9, 10], [3, 7, 10, 11]]) 12 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_129

theorem s_W4_rim_p_131 : FcLB (evalCNF [[1, 5, 9], [2, 6, 9, 10], [3, 7, 10, 11], [0, 5, 6, 7, 8]]) 13 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_130

theorem s_W4_rim_p_132 : FcLB (evalCNF [[8, 11], [6, 7, 8], [6, 9, 10], [7, 10, 11]]) 8 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W4_rim_p_85 s_W4_rim_p_10

theorem s_W4_rim_p_133 : FcLB (evalCNF [[4, 8, 11], [6, 7, 8], [6, 9, 10], [7, 10, 11]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_132

theorem s_W4_rim_p_134 : FcLB (evalCNF [[4, 8, 11], [6, 7, 8], [6, 9, 10], [3, 7, 10, 11]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_133

theorem s_W4_rim_p_135 : FcLB (evalCNF [[1, 9], [4, 8, 11], [6, 7, 8], [6, 9, 10], [3, 7, 10, 11]]) 11 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_134

theorem s_W4_rim_p_136 : FcLB (evalCNF [[7, 8], [7, 11], [4, 8, 11]]) 5 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_8

theorem s_W4_rim_p_137 : FcLB (evalCNF [[7, 8], [3, 7, 11], [4, 8, 11]]) 6 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_136

theorem s_W4_rim_p_138 : FcLB (evalCNF [[0, 7, 8], [3, 7, 11], [4, 8, 11]]) 7 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_137

theorem s_W4_rim_p_139 : FcLB (evalCNF [[0, 7, 8], [4, 8, 11], [3, 7, 10, 11]]) 8 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_138

theorem s_W4_rim_p_140 : FcLB (evalCNF [[4, 8, 11], [0, 6, 7, 8], [3, 7, 10, 11]]) 9 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_139

theorem s_W4_rim_p_141 : FcLB (evalCNF [[9], [4, 8, 11], [0, 6, 7, 8], [3, 7, 10, 11]]) 10 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_140

theorem s_W4_rim_p_142 : FcLB (evalCNF [[4, 8, 11], [6, 9, 10], [0, 6, 7, 8], [3, 7, 10, 11]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_134

theorem s_W4_rim_p_143 : FcLB (evalCNF [[1, 9], [4, 8, 11], [6, 7, 8], [6, 9, 10], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_133

theorem s_W4_rim_p_144 : FcLB (evalCNF [[1, 9], [4, 8, 11], [6, 9, 10], [7, 10, 11], [0, 6, 7, 8]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_143

theorem s_W4_rim_p_145 : FcLB (evalCNF [[8, 11], [6, 7, 8], [6, 9, 10], [3, 7, 10, 11]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_132

theorem s_W4_rim_p_146 : FcLB (evalCNF [[1, 9], [8, 11], [6, 7, 8], [6, 9, 10], [3, 7, 10, 11]]) 10 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_145

theorem s_W4_rim_p_147 : FcLB (evalCNF [[1, 9], [8, 11], [6, 9, 10], [0, 6, 7, 8], [3, 7, 10, 11]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_146

theorem s_W4_rim_p_148 : FcLB (evalCNF [[6, 7], [7, 10], [6, 9, 10]]) 5 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_94

theorem s_W4_rim_p_149 : FcLB (evalCNF [[6, 7], [3, 7, 10], [6, 9, 10]]) 6 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_148

theorem s_W4_rim_p_150 : FcLB (evalCNF [[1, 9], [6, 7], [3, 7, 10], [6, 9, 10]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_149

theorem s_W4_rim_p_151 : FcLB (evalCNF [[1, 9], [0, 6, 7], [3, 7, 10], [6, 9, 10]]) 8 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_150

theorem s_W4_rim_p_152 : FcLB (evalCNF [[1, 9], [0, 6, 7], [6, 9, 10], [3, 7, 10, 11]]) 9 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_151

theorem s_W4_rim_p_153 : FcLB (evalCNF [[1, 9], [6, 9, 10], [0, 6, 7, 8], [3, 7, 10, 11]]) 10 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_152

theorem s_W4_rim_p_154 : FcLB (evalCNF [[9], [7, 8], [8, 11], [7, 10, 11]]) 6 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_9

theorem s_W4_rim_p_155 : FcLB (evalCNF [[7, 8], [8, 11], [9, 10], [7, 10, 11]]) 6 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_9

theorem s_W4_rim_p_156 : FcLB (evalCNF [[1, 9], [7, 8], [8, 11], [9, 10], [7, 10, 11]]) 8 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W4_rim_p_154 s_W4_rim_p_155

theorem s_W4_rim_p_157 : FcLB (evalCNF [[1, 9], [7, 8], [9, 10], [4, 8, 11], [7, 10, 11]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_156

theorem s_W4_rim_p_158 : FcLB (evalCNF [[1, 9], [7, 8], [9, 10], [4, 8, 11], [3, 7, 10, 11]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_157

theorem s_W4_rim_p_159 : FcLB (evalCNF [[1, 9], [9, 10], [0, 7, 8], [4, 8, 11], [3, 7, 10, 11]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_158

theorem s_W4_rim_p_160 : FcLB (evalCNF [[6, 8], [8, 11], [10, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_rim_p_161 : FcLB (evalCNF [[9], [6, 8], [8, 11], [10, 11]]) 5 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_160

theorem s_W4_rim_p_162 : FcLB (evalCNF [[6, 8], [8, 11], [10, 11], [6, 9, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_rim_p_163 : FcLB (evalCNF [[1, 9], [6, 8], [8, 11], [10, 11], [6, 9, 10]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W4_rim_p_161 s_W4_rim_p_162

theorem s_W4_rim_p_164 : FcLB (evalCNF [[6, 8], [10, 11], [6, 9, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_rim_p_165 : FcLB (evalCNF [[1, 9], [10, 11], [6, 9, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_rim_p_166 : FcLB (evalCNF [[6], [10, 11]]) 2 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_13

theorem s_W4_rim_p_167 : FcLB (evalCNF [[6, 8], [10, 11]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_166

theorem s_W4_rim_p_168 : FcLB (evalCNF [[9], [6, 8], [10, 11]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_167

theorem s_W4_rim_p_169 : FcLB (evalCNF [[1], [10, 11]]) 2 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_13

theorem s_W4_rim_p_170 : FcLB (evalCNF [[1, 9], [10, 11]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_169

theorem s_W4_rim_p_171 : FcLB (evalCNF [[6], [1, 9], [10, 11]]) 4 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_170

theorem s_W4_rim_p_172 : FcLB (evalCNF [[6], [9], [10, 11]]) 3 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_14

theorem s_W4_rim_p_173 : FcLB (evalCNF [[1, 9], [6, 8], [10, 11], [6, 9, 10]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 8) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_W4_rim_p_164 s_W4_rim_p_165 s_W4_rim_p_168 s_W4_rim_p_171 s_W4_rim_p_172

theorem s_W4_rim_p_174 : FcLB (evalCNF [[1, 9], [6, 8], [10, 11], [4, 8, 11], [6, 9, 10]]) 9 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W4_rim_p_163 s_W4_rim_p_173

theorem s_W4_rim_p_175 : FcLB (evalCNF [[1, 9], [6, 8], [3, 10, 11], [4, 8, 11], [6, 9, 10]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_174

theorem s_W4_rim_p_176 : FcLB (evalCNF [[1, 9], [0, 6, 8], [3, 10, 11], [4, 8, 11], [6, 9, 10]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_175

theorem s_W4_rim_p_177 : FcLB (evalCNF [[6, 7], [6, 9, 10], [7, 10, 11]]) 6 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_95

theorem s_W4_rim_p_178 : FcLB (evalCNF [[4, 11], [6, 7], [6, 9, 10], [7, 10, 11]]) 7 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_177

theorem s_W4_rim_p_179 : FcLB (evalCNF [[1, 9], [4, 11], [6, 7], [6, 9, 10], [7, 10, 11]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_178

theorem s_W4_rim_p_180 : FcLB (evalCNF [[1, 9], [4, 11], [6, 9, 10], [7, 10, 11]]) 7 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_rim_p_181 : FcLB (evalCNF [[4, 11], [9, 10], [7, 10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_rim_p_182 : FcLB (evalCNF [[0, 7], [9, 10], [7, 10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_rim_p_183 : FcLB (evalCNF [[4]]) 0 :=
  cnf_triv [[4]]

theorem s_W4_rim_p_184 : FcLB (evalCNF [[4, 11]]) 1 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_183

theorem s_W4_rim_p_185 : FcLB (evalCNF [[9], [4, 11]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_184

theorem s_W4_rim_p_186 : FcLB (evalCNF [[4, 11], [9, 10]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_185

theorem s_W4_rim_p_187 : FcLB (evalCNF [[7], [4, 11], [9, 10]]) 4 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_186

theorem s_W4_rim_p_188 : FcLB (evalCNF [[0], [9, 10]]) 2 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_22

theorem s_W4_rim_p_189 : FcLB (evalCNF [[0, 7], [9, 10]]) 3 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_188

theorem s_W4_rim_p_190 : FcLB (evalCNF [[11], [0, 7], [9, 10]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_189

theorem s_W4_rim_p_191 : FcLB (evalCNF [[7], [11], [9, 10]]) 3 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_23

theorem s_W4_rim_p_192 : FcLB (evalCNF [[0, 7], [4, 11], [9, 10], [7, 10, 11]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 4) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_W4_rim_p_181 s_W4_rim_p_182 s_W4_rim_p_187 s_W4_rim_p_190 s_W4_rim_p_191

theorem s_W4_rim_p_193 : FcLB (evalCNF [[0, 7], [1, 9], [4, 11], [9, 10], [7, 10, 11]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_192

theorem s_W4_rim_p_194 : FcLB (evalCNF [[0, 6], [10, 11], [6, 9, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_rim_p_195 : FcLB (evalCNF [[0], [10, 11]]) 2 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_13

theorem s_W4_rim_p_196 : FcLB (evalCNF [[0, 6], [10, 11]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_195

theorem s_W4_rim_p_197 : FcLB (evalCNF [[9], [0, 6], [10, 11]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_196

theorem s_W4_rim_p_198 : FcLB (evalCNF [[0, 6], [1, 9], [10, 11], [6, 9, 10]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 1) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_W4_rim_p_165 s_W4_rim_p_194 s_W4_rim_p_171 s_W4_rim_p_197 s_W4_rim_p_172

theorem s_W4_rim_p_199 : FcLB (evalCNF [[0, 6], [1, 9], [4, 11], [10, 11], [6, 9, 10]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_198

theorem s_W4_rim_p_200 : FcLB (evalCNF [[0, 7], [4, 11], [7, 10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_rim_p_201 : FcLB (evalCNF [[4, 11], [0, 6, 7], [7, 10, 11]]) 6 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_200

theorem s_W4_rim_p_202 : FcLB (evalCNF [[9], [4, 11], [0, 6, 7], [7, 10, 11]]) 7 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_201

theorem s_W4_rim_p_203 : FcLB (evalCNF [[4, 11], [0, 6, 7], [6, 9, 10], [7, 10, 11]]) 8 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_178

theorem s_W4_rim_p_204 : FcLB (evalCNF [[4, 11], [6, 7], [6, 10], [7, 10, 11]]) 6 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_95

theorem s_W4_rim_p_205 : FcLB (evalCNF [[4, 11], [6, 10], [0, 6, 7], [7, 10, 11]]) 7 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_204

theorem s_W4_rim_p_206 : FcLB (evalCNF [[1], [4, 11], [6, 10], [0, 6, 7], [7, 10, 11]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_205

theorem s_W4_rim_p_207 : FcLB (evalCNF [[0, 6], [1, 9], [6, 9, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_rim_p_208 : FcLB (evalCNF [[1, 9], [0, 6, 7], [6, 9, 10]]) 6 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_207

theorem s_W4_rim_p_209 : FcLB (evalCNF [[11], [1, 9], [0, 6, 7], [6, 9, 10]]) 7 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_208

theorem s_W4_rim_p_210 : FcLB (evalCNF [[1, 9], [6, 7], [6, 9, 10], [7, 10, 11]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_177

theorem s_W4_rim_p_211 : FcLB (evalCNF [[1, 9], [0, 6, 7], [6, 9, 10], [7, 10, 11]]) 8 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_210

theorem s_W4_rim_p_212 : FcLB (evalCNF [[1, 9], [6, 7], [7, 10], [6, 9, 10]]) 6 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_148

theorem s_W4_rim_p_213 : FcLB (evalCNF [[1, 9], [7, 10], [0, 6, 7], [6, 9, 10]]) 7 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_212

theorem s_W4_rim_p_214 : FcLB (evalCNF [[4], [1, 9], [7, 10], [0, 6, 7], [6, 9, 10]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_213

theorem s_W4_rim_p_215 : FcLB (evalCNF [[4, 11], [6, 7], [7, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_rim_p_216 : FcLB (evalCNF [[9], [4, 11], [6, 7], [7, 11]]) 5 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_215

theorem s_W4_rim_p_217 : FcLB (evalCNF [[4, 11], [6, 7], [6, 9], [7, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_rim_p_218 : FcLB (evalCNF [[1, 9], [4, 11], [6, 7], [6, 9], [7, 11]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W4_rim_p_216 s_W4_rim_p_217

theorem s_W4_rim_p_219 : FcLB (evalCNF [[1, 9], [4, 11], [6, 9], [7, 11], [0, 6, 7]]) 8 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_218

theorem s_W4_rim_p_220 : FcLB (evalCNF [[1, 9], [4, 11], [0, 6, 7], [6, 9, 10], [7, 10, 11]]) 10 :=
  have hn : isNormCNF [[1, 9], [4, 11], [0, 6, 7], [6, 9, 10], [7, 10, 11]] = true := rfl
  have hr0_0 : restrictCNF [[1, 9], [4, 11], [0, 6, 7], [6, 9, 10], [7, 10, 11]] 0 false = [[1, 9], [4, 11], [6, 7], [6, 9, 10], [7, 10, 11]] := rfl
  have hr1_0 : restrictCNF [[1, 9], [4, 11], [0, 6, 7], [6, 9, 10], [7, 10, 11]] 0 true = [[1, 9], [4, 11], [6, 9, 10], [7, 10, 11]] := rfl
  have hn1_0 : isNormCNF [[1, 9], [4, 11], [6, 9, 10], [7, 10, 11]] = true := rfl
  have hr0_1 : restrictCNF [[1, 9], [4, 11], [0, 6, 7], [6, 9, 10], [7, 10, 11]] 1 false = [[9], [4, 11], [0, 6, 7], [7, 10, 11]] := rfl
  have hn0_1 : isNormCNF [[9], [4, 11], [0, 6, 7], [7, 10, 11]] = true := rfl
  have hr1_1 : restrictCNF [[1, 9], [4, 11], [0, 6, 7], [6, 9, 10], [7, 10, 11]] 1 true = [[4, 11], [0, 6, 7], [6, 9, 10], [7, 10, 11]] := rfl
  have hn1_1 : isNormCNF [[4, 11], [0, 6, 7], [6, 9, 10], [7, 10, 11]] = true := rfl
  have hr0_4 : restrictCNF [[1, 9], [4, 11], [0, 6, 7], [6, 9, 10], [7, 10, 11]] 4 false = [[11], [1, 9], [0, 6, 7], [6, 9, 10]] := rfl
  have hn0_4 : isNormCNF [[11], [1, 9], [0, 6, 7], [6, 9, 10]] = true := rfl
  have hr1_4 : restrictCNF [[1, 9], [4, 11], [0, 6, 7], [6, 9, 10], [7, 10, 11]] 4 true = [[1, 9], [0, 6, 7], [6, 9, 10], [7, 10, 11]] := rfl
  have hn1_4 : isNormCNF [[1, 9], [0, 6, 7], [6, 9, 10], [7, 10, 11]] = true := rfl
  have hr0_6 : restrictCNF [[1, 9], [4, 11], [0, 6, 7], [6, 9, 10], [7, 10, 11]] 6 false = [[0, 7], [1, 9], [4, 11], [9, 10], [7, 10, 11]] := rfl
  have hn0_6 : isNormCNF [[0, 7], [1, 9], [4, 11], [9, 10], [7, 10, 11]] = true := rfl
  have hr1_6 : restrictCNF [[1, 9], [4, 11], [0, 6, 7], [6, 9, 10], [7, 10, 11]] 6 true = [[1, 9], [4, 11], [7, 10, 11]] := rfl
  have hn1_6 : isNormCNF [[1, 9], [4, 11], [7, 10, 11]] = true := rfl
  have hr0_7 : restrictCNF [[1, 9], [4, 11], [0, 6, 7], [6, 9, 10], [7, 10, 11]] 7 false = [[0, 6], [1, 9], [4, 11], [10, 11], [6, 9, 10]] := rfl
  have hn0_7 : isNormCNF [[0, 6], [1, 9], [4, 11], [10, 11], [6, 9, 10]] = true := rfl
  have hr1_7 : restrictCNF [[1, 9], [4, 11], [0, 6, 7], [6, 9, 10], [7, 10, 11]] 7 true = [[1, 9], [4, 11], [6, 9, 10]] := rfl
  have hn1_7 : isNormCNF [[1, 9], [4, 11], [6, 9, 10]] = true := rfl
  have hr0_9 : restrictCNF [[1, 9], [4, 11], [0, 6, 7], [6, 9, 10], [7, 10, 11]] 9 false = [[1], [4, 11], [6, 10], [0, 6, 7], [7, 10, 11]] := rfl
  have hn0_9 : isNormCNF [[1], [4, 11], [6, 10], [0, 6, 7], [7, 10, 11]] = true := rfl
  have hr1_9 : restrictCNF [[1, 9], [4, 11], [0, 6, 7], [6, 9, 10], [7, 10, 11]] 9 true = [[4, 11], [0, 6, 7], [7, 10, 11]] := rfl
  have hn1_9 : isNormCNF [[4, 11], [0, 6, 7], [7, 10, 11]] = true := rfl
  have hr0_10 : restrictCNF [[1, 9], [4, 11], [0, 6, 7], [6, 9, 10], [7, 10, 11]] 10 false = [[1, 9], [4, 11], [6, 9], [7, 11], [0, 6, 7]] := rfl
  have hn0_10 : isNormCNF [[1, 9], [4, 11], [6, 9], [7, 11], [0, 6, 7]] = true := rfl
  have hr1_10 : restrictCNF [[1, 9], [4, 11], [0, 6, 7], [6, 9, 10], [7, 10, 11]] 10 true = [[1, 9], [4, 11], [0, 6, 7]] := rfl
  have hn1_10 : isNormCNF [[1, 9], [4, 11], [0, 6, 7]] = true := rfl
  have hr0_11 : restrictCNF [[1, 9], [4, 11], [0, 6, 7], [6, 9, 10], [7, 10, 11]] 11 false = [[4], [1, 9], [7, 10], [0, 6, 7], [6, 9, 10]] := rfl
  have hn0_11 : isNormCNF [[4], [1, 9], [7, 10], [0, 6, 7], [6, 9, 10]] = true := rfl
  have hr1_11 : restrictCNF [[1, 9], [4, 11], [0, 6, 7], [6, 9, 10], [7, 10, 11]] 11 true = [[1, 9], [0, 6, 7], [6, 9, 10]] := rfl
  have hn1_11 : isNormCNF [[1, 9], [0, 6, 7], [6, 9, 10]] = true := rfl
  cnf_first_gate (vs := [0, 1, 4, 6, 7, 9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_W4_rim_p_179) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_W4_rim_p_179) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_W4_rim_p_180) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_W4_rim_p_180)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_W4_rim_p_179) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_W4_rim_p_179) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_W4_rim_p_180) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_W4_rim_p_180)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_W4_rim_p_179) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_W4_rim_p_179) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_W4_rim_p_180) (fg_km4 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_W4_rim_p_193)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_W4_rim_p_179) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_W4_rim_p_179) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_W4_rim_p_180) (fg_km4 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_W4_rim_p_199)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_179) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_179) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_180) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_180)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_179) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_179) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_180) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_180)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_179) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_179) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_180) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_180)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_W4_rim_p_202) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_W4_rim_p_202) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_W4_rim_p_203) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_W4_rim_p_203)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_W4_rim_p_202) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_W4_rim_p_202) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_W4_rim_p_203) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_W4_rim_p_203)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_W4_rim_p_202) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_W4_rim_p_202) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_W4_rim_p_203) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_W4_rim_p_203)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_202) (fg_km4 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_206) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_203) (fg_km1_d1 hn hr1_1 rfl (le_of_ble rfl) s_W4_rim_p_203)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_202) (fg_km1_d2 hn hn1_10 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_202) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_203) (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_203)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_202) (fg_km1_d2 hn hn1_11 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_202) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_203) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_203)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_W4_rim_p_209) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_W4_rim_p_209) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_W4_rim_p_211) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_W4_rim_p_211)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_W4_rim_p_209) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_W4_rim_p_209) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_W4_rim_p_211) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_W4_rim_p_211)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_209) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_209) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_211) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_211)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_209) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_209) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_211) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_211)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_209) (fg_km4 hn hn0_4 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_214) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_211) (fg_km1_d1 hn hr1_4 rfl (le_of_ble rfl) s_W4_rim_p_211)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_W4_rim_p_193) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_W4_rim_p_193) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_W4_rim_p_199) (fg_km3 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_W4_rim_p_193)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_193) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_193) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_206) (fg_km3 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_193)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_193) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_193) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_219) (fg_km3 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_193)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_193) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_193) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_214) (fg_km3 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_193)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_199) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_199) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_206) (fg_km3 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_199)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_199) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_199) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_219) (fg_km3 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_199)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_199) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_199) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_214) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_199)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_206) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_206) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_219) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_206)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_206) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_206) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_214) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_206)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_219) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_219) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_214) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_219)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_W4_rim_p_221 : FcLB (evalCNF [[1, 9], [4, 11], [0, 6, 7], [6, 9, 10], [3, 7, 10, 11]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_220

theorem s_W4_rim_p_222 : FcLB (evalCNF [[6, 10], [4, 8, 11], [0, 6, 7, 8], [3, 7, 10, 11]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_98

theorem s_W4_rim_p_223 : FcLB (evalCNF [[1], [6, 10], [4, 8, 11], [0, 6, 7, 8], [3, 7, 10, 11]]) 11 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_222

theorem s_W4_rim_p_224 : FcLB (evalCNF [[9], [7, 8], [7, 11], [8, 11]]) 5 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_8

theorem s_W4_rim_p_225 : FcLB (evalCNF [[6, 9], [7, 11], [8, 11], [6, 7, 8]]) 6 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_224

theorem s_W4_rim_p_226 : FcLB (evalCNF [[1, 9], [6, 9], [7, 11], [8, 11], [6, 7, 8]]) 8 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W4_rim_p_51 s_W4_rim_p_225

theorem s_W4_rim_p_227 : FcLB (evalCNF [[1, 9], [6, 9], [7, 11], [4, 8, 11], [6, 7, 8]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_226

theorem s_W4_rim_p_228 : FcLB (evalCNF [[1, 9], [6, 9], [3, 7, 11], [4, 8, 11], [6, 7, 8]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_227

theorem s_W4_rim_p_229 : FcLB (evalCNF [[1, 9], [6, 9], [3, 7, 11], [4, 8, 11], [0, 6, 7, 8]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_228

theorem s_W4_rim_p_230 : FcLB (evalCNF [[3, 7], [4, 8], [6, 7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_rim_p_231 : FcLB (evalCNF [[4, 8], [3, 7, 10], [6, 7, 8]]) 6 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_230

theorem s_W4_rim_p_232 : FcLB (evalCNF [[9], [4, 8], [3, 7, 10], [6, 7, 8]]) 7 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_231

theorem s_W4_rim_p_233 : FcLB (evalCNF [[7, 10], [6, 7, 8], [6, 9, 10]]) 6 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_148

theorem s_W4_rim_p_234 : FcLB (evalCNF [[4, 8], [7, 10], [6, 7, 8], [6, 9, 10]]) 7 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_233

theorem s_W4_rim_p_235 : FcLB (evalCNF [[4, 8], [3, 7, 10], [6, 7, 8], [6, 9, 10]]) 8 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_234

theorem s_W4_rim_p_236 : FcLB (evalCNF [[6, 10], [7, 10], [6, 7, 8]]) 5 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_94

theorem s_W4_rim_p_237 : FcLB (evalCNF [[4, 8], [6, 10], [7, 10], [6, 7, 8]]) 6 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_236

theorem s_W4_rim_p_238 : FcLB (evalCNF [[4, 8], [6, 10], [3, 7, 10], [6, 7, 8]]) 7 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_237

theorem s_W4_rim_p_239 : FcLB (evalCNF [[1], [4, 8], [6, 10], [3, 7, 10], [6, 7, 8]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_238

theorem s_W4_rim_p_240 : FcLB (evalCNF [[1, 9], [4, 8], [7, 10], [6, 7, 8], [6, 9, 10]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_234

theorem s_W4_rim_p_241 : FcLB (evalCNF [[1, 9], [4, 8], [6, 7, 8], [6, 9, 10]]) 7 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_rim_p_242 : FcLB (evalCNF [[3, 10], [6, 8], [6, 9, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_rim_p_243 : FcLB (evalCNF [[1, 9], [6, 8], [6, 9, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_rim_p_244 : FcLB (evalCNF [[3]]) 0 :=
  cnf_triv [[3]]

theorem s_W4_rim_p_245 : FcLB (evalCNF [[3, 10]]) 1 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_244

theorem s_W4_rim_p_246 : FcLB (evalCNF [[6], [3, 10]]) 2 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_245

theorem s_W4_rim_p_247 : FcLB (evalCNF [[3, 10], [6, 8]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_246

theorem s_W4_rim_p_248 : FcLB (evalCNF [[9], [3, 10], [6, 8]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_247

theorem s_W4_rim_p_249 : FcLB (evalCNF [[1]]) 0 :=
  cnf_triv [[1]]

end FcKernel.Certs
