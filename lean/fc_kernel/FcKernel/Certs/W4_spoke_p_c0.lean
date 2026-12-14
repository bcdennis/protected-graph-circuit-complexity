import FcKernel.CertHelpers

namespace FcKernel.Certs

theorem s_W4_spoke_p_0 : FcLB (evalCNF [[10]]) 0 :=
  cnf_triv [[10]]

theorem s_W4_spoke_p_1 : FcLB (evalCNF [[10, 11]]) 1 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_0

theorem s_W4_spoke_p_2 : FcLB (evalCNF [[8], [10, 11]]) 2 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_1

theorem s_W4_spoke_p_3 : FcLB (evalCNF [[7], [8], [10, 11]]) 3 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_2

theorem s_W4_spoke_p_4 : FcLB (evalCNF [[7, 10], [8, 11], [10, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_spoke_p_5 : FcLB (evalCNF [[6, 8], [8, 11], [10, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_spoke_p_6 : FcLB (evalCNF [[6, 7], [7, 10], [10, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_spoke_p_7 : FcLB (evalCNF [[6, 7], [6, 8], [8, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_spoke_p_8 : FcLB (evalCNF [[6, 7], [6, 8], [7, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_spoke_p_9 : FcLB (evalCNF [[8]]) 0 :=
  cnf_triv [[8]]

theorem s_W4_spoke_p_10 : FcLB (evalCNF [[8, 11]]) 1 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_9

theorem s_W4_spoke_p_11 : FcLB (evalCNF [[10], [8, 11]]) 2 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_10

theorem s_W4_spoke_p_12 : FcLB (evalCNF [[6], [10], [8, 11]]) 3 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_11

theorem s_W4_spoke_p_13 : FcLB (evalCNF [[7]]) 0 :=
  cnf_triv [[7]]

theorem s_W4_spoke_p_14 : FcLB (evalCNF [[7, 10]]) 1 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_13

theorem s_W4_spoke_p_15 : FcLB (evalCNF [[11], [7, 10]]) 2 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_14

theorem s_W4_spoke_p_16 : FcLB (evalCNF [[6], [11], [7, 10]]) 3 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_15

theorem s_W4_spoke_p_17 : FcLB (evalCNF [[6]]) 0 :=
  cnf_triv [[6]]

theorem s_W4_spoke_p_18 : FcLB (evalCNF [[6, 8]]) 1 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_17

theorem s_W4_spoke_p_19 : FcLB (evalCNF [[11], [6, 8]]) 2 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_18

theorem s_W4_spoke_p_20 : FcLB (evalCNF [[7], [11], [6, 8]]) 3 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_19

theorem s_W4_spoke_p_21 : FcLB (evalCNF [[6, 7], [6, 8], [7, 10], [8, 11], [10, 11]]) 7 :=
  have hn : isNormCNF [[6, 7], [6, 8], [7, 10], [8, 11], [10, 11]] = true := rfl
  have hr0_6 : restrictCNF [[6, 7], [6, 8], [7, 10], [8, 11], [10, 11]] 6 false = [[7], [8], [10, 11]] := rfl
  have hn0_6 : isNormCNF [[7], [8], [10, 11]] = true := rfl
  have hr1_6 : restrictCNF [[6, 7], [6, 8], [7, 10], [8, 11], [10, 11]] 6 true = [[7, 10], [8, 11], [10, 11]] := rfl
  have hr0_7 : restrictCNF [[6, 7], [6, 8], [7, 10], [8, 11], [10, 11]] 7 false = [[6], [10], [8, 11]] := rfl
  have hn0_7 : isNormCNF [[6], [10], [8, 11]] = true := rfl
  have hr1_7 : restrictCNF [[6, 7], [6, 8], [7, 10], [8, 11], [10, 11]] 7 true = [[6, 8], [8, 11], [10, 11]] := rfl
  have hn1_7 : isNormCNF [[6, 8], [8, 11], [10, 11]] = true := rfl
  have hr0_8 : restrictCNF [[6, 7], [6, 8], [7, 10], [8, 11], [10, 11]] 8 false = [[6], [11], [7, 10]] := rfl
  have hn0_8 : isNormCNF [[6], [11], [7, 10]] = true := rfl
  have hr1_8 : restrictCNF [[6, 7], [6, 8], [7, 10], [8, 11], [10, 11]] 8 true = [[6, 7], [7, 10], [10, 11]] := rfl
  have hn1_8 : isNormCNF [[6, 7], [7, 10], [10, 11]] = true := rfl
  have hr0_10 : restrictCNF [[6, 7], [6, 8], [7, 10], [8, 11], [10, 11]] 10 false = [[7], [11], [6, 8]] := rfl
  have hn0_10 : isNormCNF [[7], [11], [6, 8]] = true := rfl
  have hr1_10 : restrictCNF [[6, 7], [6, 8], [7, 10], [8, 11], [10, 11]] 10 true = [[6, 7], [6, 8], [8, 11]] := rfl
  have hn1_10 : isNormCNF [[6, 7], [6, 8], [8, 11]] = true := rfl
  have hr0_11 : restrictCNF [[6, 7], [6, 8], [7, 10], [8, 11], [10, 11]] 11 false = [[8], [10], [6, 7]] := rfl
  have hn0_11 : isNormCNF [[8], [10], [6, 7]] = true := rfl
  have hr1_11 : restrictCNF [[6, 7], [6, 8], [7, 10], [8, 11], [10, 11]] 11 true = [[6, 7], [6, 8], [7, 10]] := rfl
  have hn1_11 : isNormCNF [[6, 7], [6, 8], [7, 10]] = true := rfl
  cnf_first_gate (vs := [6, 7, 8, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_3 rfl (le_of_ble rfl) s_W4_spoke_p_4) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_5) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_4) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_4)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_3 rfl (le_of_ble rfl) s_W4_spoke_p_4) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_6) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_4) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_4)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_3 rfl (le_of_ble rfl) s_W4_spoke_p_4) (fg_km2_d2 hn hn0_6 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_7) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_4) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_4)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_3 rfl (le_of_ble rfl) s_W4_spoke_p_4) (fg_km2_d2 hn hn0_6 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_8) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_4) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_4)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_12 rfl (le_of_ble rfl) s_W4_spoke_p_5) (fg_km2_d2 hn hn0_7 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_6) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_5) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_5)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_12 rfl (le_of_ble rfl) s_W4_spoke_p_5) (fg_km2_d2 hn hn0_7 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_7) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_5) (fg_km1_d2 hn hn1_10 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_5)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_12 rfl (le_of_ble rfl) s_W4_spoke_p_5) (fg_km2_d2 hn hn0_7 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_8) (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_5) (fg_km1_d2 hn hn1_11 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_5)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_16 rfl (le_of_ble rfl) s_W4_spoke_p_6) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_7) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_6) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_6)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_16 rfl (le_of_ble rfl) s_W4_spoke_p_6) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_8) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_6) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_6)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_20 rfl (le_of_ble rfl) s_W4_spoke_p_7) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_8) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_7) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_7)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_W4_spoke_p_22 : FcLB (evalCNF [[6, 7], [8, 11], [10, 11], [6, 8, 9], [7, 9, 10]]) 8 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_21

theorem s_W4_spoke_p_23 : FcLB (evalCNF [[8, 9], [8, 11], [10, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_spoke_p_24 : FcLB (evalCNF [[7], [8, 9], [8, 11], [10, 11]]) 5 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_23

theorem s_W4_spoke_p_25 : FcLB (evalCNF [[8, 9], [10, 11], [7, 9, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_spoke_p_26 : FcLB (evalCNF [[8, 9], [9, 10], [10, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_spoke_p_27 : FcLB (evalCNF [[5], [8, 9], [9, 10], [10, 11]]) 5 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_26

theorem s_W4_spoke_p_28 : FcLB (evalCNF [[8, 9], [10, 11], [5, 8, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_spoke_p_29 : FcLB (evalCNF [[5, 7], [5, 11], [10, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_spoke_p_30 : FcLB (evalCNF [[9], [5, 7], [5, 11], [10, 11]]) 5 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_29

theorem s_W4_spoke_p_31 : FcLB (evalCNF [[5, 7], [10, 11], [7, 9, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_spoke_p_32 : FcLB (evalCNF [[5, 7], [7, 10], [10, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_spoke_p_33 : FcLB (evalCNF [[8], [5, 7], [7, 10], [10, 11]]) 5 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_32

theorem s_W4_spoke_p_34 : FcLB (evalCNF [[5, 7], [10, 11], [5, 8, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_spoke_p_35 : FcLB (evalCNF [[5, 7], [7, 9], [8, 9]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_spoke_p_36 : FcLB (evalCNF [[11], [5, 7], [7, 9], [8, 9]]) 5 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_35

theorem s_W4_spoke_p_37 : FcLB (evalCNF [[5, 7], [8, 9], [5, 8, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_spoke_p_38 : FcLB (evalCNF [[5, 7], [8, 9], [10, 11], [5, 8, 11], [7, 9, 10]]) 8 :=
  have hn : isNormCNF [[5, 7], [8, 9], [10, 11], [5, 8, 11], [7, 9, 10]] = true := rfl
  have hr0_5 : restrictCNF [[5, 7], [8, 9], [10, 11], [5, 8, 11], [7, 9, 10]] 5 false = [[7], [8, 9], [8, 11], [10, 11]] := rfl
  have hr1_5 : restrictCNF [[5, 7], [8, 9], [10, 11], [5, 8, 11], [7, 9, 10]] 5 true = [[8, 9], [10, 11], [7, 9, 10]] := rfl
  have hr0_7 : restrictCNF [[5, 7], [8, 9], [10, 11], [5, 8, 11], [7, 9, 10]] 7 false = [[5], [8, 9], [9, 10], [10, 11]] := rfl
  have hn0_7 : isNormCNF [[5], [8, 9], [9, 10], [10, 11]] = true := rfl
  have hr1_7 : restrictCNF [[5, 7], [8, 9], [10, 11], [5, 8, 11], [7, 9, 10]] 7 true = [[8, 9], [10, 11], [5, 8, 11]] := rfl
  have hn1_7 : isNormCNF [[8, 9], [10, 11], [5, 8, 11]] = true := rfl
  have hr0_8 : restrictCNF [[5, 7], [8, 9], [10, 11], [5, 8, 11], [7, 9, 10]] 8 false = [[9], [5, 7], [5, 11], [10, 11]] := rfl
  have hn0_8 : isNormCNF [[9], [5, 7], [5, 11], [10, 11]] = true := rfl
  have hr1_8 : restrictCNF [[5, 7], [8, 9], [10, 11], [5, 8, 11], [7, 9, 10]] 8 true = [[5, 7], [10, 11], [7, 9, 10]] := rfl
  have hn1_8 : isNormCNF [[5, 7], [10, 11], [7, 9, 10]] = true := rfl
  have hr0_9 : restrictCNF [[5, 7], [8, 9], [10, 11], [5, 8, 11], [7, 9, 10]] 9 false = [[8], [5, 7], [7, 10], [10, 11]] := rfl
  have hn0_9 : isNormCNF [[8], [5, 7], [7, 10], [10, 11]] = true := rfl
  have hr1_9 : restrictCNF [[5, 7], [8, 9], [10, 11], [5, 8, 11], [7, 9, 10]] 9 true = [[5, 7], [10, 11], [5, 8, 11]] := rfl
  have hn1_9 : isNormCNF [[5, 7], [10, 11], [5, 8, 11]] = true := rfl
  have hr0_10 : restrictCNF [[5, 7], [8, 9], [10, 11], [5, 8, 11], [7, 9, 10]] 10 false = [[11], [5, 7], [7, 9], [8, 9]] := rfl
  have hn0_10 : isNormCNF [[11], [5, 7], [7, 9], [8, 9]] = true := rfl
  have hr1_10 : restrictCNF [[5, 7], [8, 9], [10, 11], [5, 8, 11], [7, 9, 10]] 10 true = [[5, 7], [8, 9], [5, 8, 11]] := rfl
  have hn1_10 : isNormCNF [[5, 7], [8, 9], [5, 8, 11]] = true := rfl
  have hr0_11 : restrictCNF [[5, 7], [8, 9], [10, 11], [5, 8, 11], [7, 9, 10]] 11 false = [[10], [5, 7], [5, 8], [8, 9]] := rfl
  have hn0_11 : isNormCNF [[10], [5, 7], [5, 8], [8, 9]] = true := rfl
  have hr1_11 : restrictCNF [[5, 7], [8, 9], [10, 11], [5, 8, 11], [7, 9, 10]] 11 true = [[5, 7], [8, 9], [7, 9, 10]] := rfl
  have hn1_11 : isNormCNF [[5, 7], [8, 9], [7, 9, 10]] = true := rfl
  cnf_first_gate (vs := [5, 7, 8, 9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_24) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_24) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_25) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_25)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_24) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_24) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_25) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_25)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_24) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_24) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_25) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_25)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_24) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_24) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_25) (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_25)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_24) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_24) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_25) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_25)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_27) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_27) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_28) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_28)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_27) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_27) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_28) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_28)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_27) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_27) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_28) (fg_km1_d2 hn hn1_10 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_28)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_27) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_27) (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_28) (fg_km1_d2 hn hn1_11 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_28)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_30) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_30) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_31) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_31)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_30) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_30) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_31) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_31)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_30) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_30) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_31) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_31)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_33) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_33) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_34) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_34)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_33) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_33) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_34) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_34)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_36) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_36) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_37) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_37)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_W4_spoke_p_39 : FcLB (evalCNF [[9]]) 0 :=
  cnf_triv [[9]]

theorem s_W4_spoke_p_40 : FcLB (evalCNF [[9, 10]]) 1 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_39

theorem s_W4_spoke_p_41 : FcLB (evalCNF [[11], [9, 10]]) 2 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_40

theorem s_W4_spoke_p_42 : FcLB (evalCNF [[6], [11], [9, 10]]) 3 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_41

theorem s_W4_spoke_p_43 : FcLB (evalCNF [[6, 9], [9, 10], [10, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_spoke_p_44 : FcLB (evalCNF [[5, 11], [9, 10], [10, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_spoke_p_45 : FcLB (evalCNF [[5, 6], [5, 11], [10, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_spoke_p_46 : FcLB (evalCNF [[5, 6], [5, 11], [6, 9]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_spoke_p_47 : FcLB (evalCNF [[5, 6], [6, 9], [9, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_spoke_p_48 : FcLB (evalCNF [[9], [10, 11]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_1

theorem s_W4_spoke_p_49 : FcLB (evalCNF [[5], [9], [10, 11]]) 3 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_48

theorem s_W4_spoke_p_50 : FcLB (evalCNF [[5]]) 0 :=
  cnf_triv [[5]]

theorem s_W4_spoke_p_51 : FcLB (evalCNF [[5, 11]]) 1 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_50

theorem s_W4_spoke_p_52 : FcLB (evalCNF [[10], [5, 11]]) 2 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_51

theorem s_W4_spoke_p_53 : FcLB (evalCNF [[6], [10], [5, 11]]) 3 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_52

theorem s_W4_spoke_p_54 : FcLB (evalCNF [[5]]) 0 :=
  cnf_triv [[5]]

theorem s_W4_spoke_p_55 : FcLB (evalCNF [[5, 6]]) 1 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_54

theorem s_W4_spoke_p_56 : FcLB (evalCNF [[11], [5, 6]]) 2 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_55

theorem s_W4_spoke_p_57 : FcLB (evalCNF [[9], [11], [5, 6]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_56

theorem s_W4_spoke_p_58 : FcLB (evalCNF [[5, 6], [5, 11], [6, 9], [9, 10], [10, 11]]) 7 :=
  have hn : isNormCNF [[5, 6], [5, 11], [6, 9], [9, 10], [10, 11]] = true := rfl
  have hr0_5 : restrictCNF [[5, 6], [5, 11], [6, 9], [9, 10], [10, 11]] 5 false = [[6], [11], [9, 10]] := rfl
  have hn0_5 : isNormCNF [[6], [11], [9, 10]] = true := rfl
  have hr1_5 : restrictCNF [[5, 6], [5, 11], [6, 9], [9, 10], [10, 11]] 5 true = [[6, 9], [9, 10], [10, 11]] := rfl
  have hr0_6 : restrictCNF [[5, 6], [5, 11], [6, 9], [9, 10], [10, 11]] 6 false = [[5], [9], [10, 11]] := rfl
  have hn0_6 : isNormCNF [[5], [9], [10, 11]] = true := rfl
  have hr1_6 : restrictCNF [[5, 6], [5, 11], [6, 9], [9, 10], [10, 11]] 6 true = [[5, 11], [9, 10], [10, 11]] := rfl
  have hn1_6 : isNormCNF [[5, 11], [9, 10], [10, 11]] = true := rfl
  have hr0_9 : restrictCNF [[5, 6], [5, 11], [6, 9], [9, 10], [10, 11]] 9 false = [[6], [10], [5, 11]] := rfl
  have hn0_9 : isNormCNF [[6], [10], [5, 11]] = true := rfl
  have hr1_9 : restrictCNF [[5, 6], [5, 11], [6, 9], [9, 10], [10, 11]] 9 true = [[5, 6], [5, 11], [10, 11]] := rfl
  have hn1_9 : isNormCNF [[5, 6], [5, 11], [10, 11]] = true := rfl
  have hr0_10 : restrictCNF [[5, 6], [5, 11], [6, 9], [9, 10], [10, 11]] 10 false = [[9], [11], [5, 6]] := rfl
  have hn0_10 : isNormCNF [[9], [11], [5, 6]] = true := rfl
  have hr1_10 : restrictCNF [[5, 6], [5, 11], [6, 9], [9, 10], [10, 11]] 10 true = [[5, 6], [5, 11], [6, 9]] := rfl
  have hn1_10 : isNormCNF [[5, 6], [5, 11], [6, 9]] = true := rfl
  have hr0_11 : restrictCNF [[5, 6], [5, 11], [6, 9], [9, 10], [10, 11]] 11 false = [[5], [10], [6, 9]] := rfl
  have hn0_11 : isNormCNF [[5], [10], [6, 9]] = true := rfl
  have hr1_11 : restrictCNF [[5, 6], [5, 11], [6, 9], [9, 10], [10, 11]] 11 true = [[5, 6], [6, 9], [9, 10]] := rfl
  have hn1_11 : isNormCNF [[5, 6], [6, 9], [9, 10]] = true := rfl
  cnf_first_gate (vs := [5, 6, 9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_42 rfl (le_of_ble rfl) s_W4_spoke_p_43) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_44) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_43) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_43)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_42 rfl (le_of_ble rfl) s_W4_spoke_p_43) (fg_km2_d2 hn hn0_5 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_45) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_43) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_43)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_42 rfl (le_of_ble rfl) s_W4_spoke_p_43) (fg_km2_d2 hn hn0_5 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_46) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_43) (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_43)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_42 rfl (le_of_ble rfl) s_W4_spoke_p_43) (fg_km2_d2 hn hn0_5 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_47) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_43) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_43)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_49 rfl (le_of_ble rfl) s_W4_spoke_p_44) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_45) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_44) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_44)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_49 rfl (le_of_ble rfl) s_W4_spoke_p_44) (fg_km2_d2 hn hn0_6 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_46) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_44) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_44)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_49 rfl (le_of_ble rfl) s_W4_spoke_p_44) (fg_km2_d2 hn hn0_6 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_47) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_44) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_44)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_53 rfl (le_of_ble rfl) s_W4_spoke_p_45) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_46) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_45) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_45)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_53 rfl (le_of_ble rfl) s_W4_spoke_p_45) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_47) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_45) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_45)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_57 rfl (le_of_ble rfl) s_W4_spoke_p_46) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_47) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_46) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_46)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_W4_spoke_p_59 : FcLB (evalCNF [[5, 6], [9, 10], [10, 11], [5, 8, 11], [6, 8, 9]]) 8 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_58

theorem s_W4_spoke_p_60 : FcLB (evalCNF [[5, 11], [6, 9], [10, 11], [5, 6, 7], [7, 9, 10]]) 8 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_58

theorem s_W4_spoke_p_61 : FcLB (evalCNF [[6, 8], [7, 10], [10, 11], [5, 6, 7], [5, 8, 11]]) 8 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_21

theorem s_W4_spoke_p_62 : FcLB (evalCNF [[9]]) 0 :=
  cnf_triv [[9]]

theorem s_W4_spoke_p_63 : FcLB (evalCNF [[7], [9]]) 1 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_62

theorem s_W4_spoke_p_64 : FcLB (evalCNF [[7]]) 0 :=
  cnf_triv [[7]]

theorem s_W4_spoke_p_65 : FcLB (evalCNF [[7, 9]]) 1 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_64

theorem s_W4_spoke_p_66 : FcLB (evalCNF [[9]]) 0 :=
  cnf_triv [[9]]

theorem s_W4_spoke_p_67 : FcLB (evalCNF [[6], [9]]) 1 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_66

theorem s_W4_spoke_p_68 : FcLB (evalCNF [[6]]) 0 :=
  cnf_triv [[6]]

theorem s_W4_spoke_p_69 : FcLB (evalCNF [[6, 9]]) 1 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_68

theorem s_W4_spoke_p_70 : FcLB (evalCNF [[6, 7], [6, 9], [7, 9]]) 4 :=
  have hn : isNormCNF [[6, 7], [6, 9], [7, 9]] = true := rfl
  have hr0_6 : restrictCNF [[6, 7], [6, 9], [7, 9]] 6 false = [[7], [9]] := rfl
  have hr1_6 : restrictCNF [[6, 7], [6, 9], [7, 9]] 6 true = [[7, 9]] := rfl
  have hr0_7 : restrictCNF [[6, 7], [6, 9], [7, 9]] 7 false = [[6], [9]] := rfl
  have hn0_7 : isNormCNF [[6], [9]] = true := rfl
  have hr1_7 : restrictCNF [[6, 7], [6, 9], [7, 9]] 7 true = [[6, 9]] := rfl
  have hn1_7 : isNormCNF [[6, 9]] = true := rfl
  have hr0_9 : restrictCNF [[6, 7], [6, 9], [7, 9]] 9 false = [[6], [7]] := rfl
  have hn0_9 : isNormCNF [[6], [7]] = true := rfl
  have hr1_9 : restrictCNF [[6, 7], [6, 9], [7, 9]] 9 true = [[6, 7]] := rfl
  have hn1_9 : isNormCNF [[6, 7]] = true := rfl
  cnf_first_gate (vs := [6, 7, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_63) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_63) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_65) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_65)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_63) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_63) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_65) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_65)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_67) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_67) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_69) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_69)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩

theorem s_W4_spoke_p_71 : FcLB (evalCNF [[6, 7], [7, 9], [6, 8, 9]]) 5 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_70

theorem s_W4_spoke_p_72 : FcLB (evalCNF [[7, 9], [5, 6, 7], [6, 8, 9]]) 6 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_71

theorem s_W4_spoke_p_73 : FcLB (evalCNF [[11], [7, 9], [5, 6, 7], [6, 8, 9]]) 7 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_72

theorem s_W4_spoke_p_74 : FcLB (evalCNF [[8]]) 0 :=
  cnf_triv [[8]]

theorem s_W4_spoke_p_75 : FcLB (evalCNF [[6], [8]]) 1 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_74

theorem s_W4_spoke_p_76 : FcLB (evalCNF [[8]]) 0 :=
  cnf_triv [[8]]

theorem s_W4_spoke_p_77 : FcLB (evalCNF [[5], [8]]) 1 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_76

theorem s_W4_spoke_p_78 : FcLB (evalCNF [[5]]) 0 :=
  cnf_triv [[5]]

theorem s_W4_spoke_p_79 : FcLB (evalCNF [[5, 8]]) 1 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_78

theorem s_W4_spoke_p_80 : FcLB (evalCNF [[5, 6], [5, 8], [6, 8]]) 4 :=
  have hn : isNormCNF [[5, 6], [5, 8], [6, 8]] = true := rfl
  have hr0_5 : restrictCNF [[5, 6], [5, 8], [6, 8]] 5 false = [[6], [8]] := rfl
  have hr1_5 : restrictCNF [[5, 6], [5, 8], [6, 8]] 5 true = [[6, 8]] := rfl
  have hr0_6 : restrictCNF [[5, 6], [5, 8], [6, 8]] 6 false = [[5], [8]] := rfl
  have hn0_6 : isNormCNF [[5], [8]] = true := rfl
  have hr1_6 : restrictCNF [[5, 6], [5, 8], [6, 8]] 6 true = [[5, 8]] := rfl
  have hn1_6 : isNormCNF [[5, 8]] = true := rfl
  have hr0_8 : restrictCNF [[5, 6], [5, 8], [6, 8]] 8 false = [[5], [6]] := rfl
  have hn0_8 : isNormCNF [[5], [6]] = true := rfl
  have hr1_8 : restrictCNF [[5, 6], [5, 8], [6, 8]] 8 true = [[5, 6]] := rfl
  have hn1_8 : isNormCNF [[5, 6]] = true := rfl
  cnf_first_gate (vs := [5, 6, 8]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_75) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_75) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_18) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_18)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_75) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_75) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_18) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_18)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_77) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_77) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_79) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_79)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩

theorem s_W4_spoke_p_81 : FcLB (evalCNF [[5, 6], [6, 8], [5, 8, 11]]) 5 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_80

theorem s_W4_spoke_p_82 : FcLB (evalCNF [[5, 6], [5, 8, 11], [6, 8, 9]]) 6 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_81

theorem s_W4_spoke_p_83 : FcLB (evalCNF [[5, 6, 7], [5, 8, 11], [6, 8, 9]]) 7 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_82

theorem s_W4_spoke_p_84 : FcLB (evalCNF [[5, 6], [5, 8], [6, 8, 9]]) 5 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_80

theorem s_W4_spoke_p_85 : FcLB (evalCNF [[5, 8], [5, 6, 7], [6, 8, 9]]) 6 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_84

theorem s_W4_spoke_p_86 : FcLB (evalCNF [[10], [5, 8], [5, 6, 7], [6, 8, 9]]) 7 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_85

theorem s_W4_spoke_p_87 : FcLB (evalCNF [[6, 7], [6, 9], [7, 9, 10]]) 5 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_70

theorem s_W4_spoke_p_88 : FcLB (evalCNF [[6, 7], [6, 8, 9], [7, 9, 10]]) 6 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_87

theorem s_W4_spoke_p_89 : FcLB (evalCNF [[5, 6, 7], [6, 8, 9], [7, 9, 10]]) 7 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_88

theorem s_W4_spoke_p_90 : FcLB (evalCNF [[10, 11], [5, 6, 7], [5, 8, 11], [6, 8, 9], [7, 9, 10]]) 10 :=
  have hn : isNormCNF [[10, 11], [5, 6, 7], [5, 8, 11], [6, 8, 9], [7, 9, 10]] = true := rfl
  have hr0_5 : restrictCNF [[10, 11], [5, 6, 7], [5, 8, 11], [6, 8, 9], [7, 9, 10]] 5 false = [[6, 7], [8, 11], [10, 11], [6, 8, 9], [7, 9, 10]] := rfl
  have hr1_5 : restrictCNF [[10, 11], [5, 6, 7], [5, 8, 11], [6, 8, 9], [7, 9, 10]] 5 true = [[10, 11], [6, 8, 9], [7, 9, 10]] := rfl
  have hn1_5 : isNormCNF [[10, 11], [6, 8, 9], [7, 9, 10]] = true := rfl
  have hr0_6 : restrictCNF [[10, 11], [5, 6, 7], [5, 8, 11], [6, 8, 9], [7, 9, 10]] 6 false = [[5, 7], [8, 9], [10, 11], [5, 8, 11], [7, 9, 10]] := rfl
  have hn0_6 : isNormCNF [[5, 7], [8, 9], [10, 11], [5, 8, 11], [7, 9, 10]] = true := rfl
  have hr1_6 : restrictCNF [[10, 11], [5, 6, 7], [5, 8, 11], [6, 8, 9], [7, 9, 10]] 6 true = [[10, 11], [5, 8, 11], [7, 9, 10]] := rfl
  have hn1_6 : isNormCNF [[10, 11], [5, 8, 11], [7, 9, 10]] = true := rfl
  have hr0_7 : restrictCNF [[10, 11], [5, 6, 7], [5, 8, 11], [6, 8, 9], [7, 9, 10]] 7 false = [[5, 6], [9, 10], [10, 11], [5, 8, 11], [6, 8, 9]] := rfl
  have hn0_7 : isNormCNF [[5, 6], [9, 10], [10, 11], [5, 8, 11], [6, 8, 9]] = true := rfl
  have hr1_7 : restrictCNF [[10, 11], [5, 6, 7], [5, 8, 11], [6, 8, 9], [7, 9, 10]] 7 true = [[10, 11], [5, 8, 11], [6, 8, 9]] := rfl
  have hn1_7 : isNormCNF [[10, 11], [5, 8, 11], [6, 8, 9]] = true := rfl
  have hr0_8 : restrictCNF [[10, 11], [5, 6, 7], [5, 8, 11], [6, 8, 9], [7, 9, 10]] 8 false = [[5, 11], [6, 9], [10, 11], [5, 6, 7], [7, 9, 10]] := rfl
  have hn0_8 : isNormCNF [[5, 11], [6, 9], [10, 11], [5, 6, 7], [7, 9, 10]] = true := rfl
  have hr1_8 : restrictCNF [[10, 11], [5, 6, 7], [5, 8, 11], [6, 8, 9], [7, 9, 10]] 8 true = [[10, 11], [5, 6, 7], [7, 9, 10]] := rfl
  have hn1_8 : isNormCNF [[10, 11], [5, 6, 7], [7, 9, 10]] = true := rfl
  have hr0_9 : restrictCNF [[10, 11], [5, 6, 7], [5, 8, 11], [6, 8, 9], [7, 9, 10]] 9 false = [[6, 8], [7, 10], [10, 11], [5, 6, 7], [5, 8, 11]] := rfl
  have hn0_9 : isNormCNF [[6, 8], [7, 10], [10, 11], [5, 6, 7], [5, 8, 11]] = true := rfl
  have hr1_9 : restrictCNF [[10, 11], [5, 6, 7], [5, 8, 11], [6, 8, 9], [7, 9, 10]] 9 true = [[10, 11], [5, 6, 7], [5, 8, 11]] := rfl
  have hn1_9 : isNormCNF [[10, 11], [5, 6, 7], [5, 8, 11]] = true := rfl
  have hr0_10 : restrictCNF [[10, 11], [5, 6, 7], [5, 8, 11], [6, 8, 9], [7, 9, 10]] 10 false = [[11], [7, 9], [5, 6, 7], [6, 8, 9]] := rfl
  have hn0_10 : isNormCNF [[11], [7, 9], [5, 6, 7], [6, 8, 9]] = true := rfl
  have hr1_10 : restrictCNF [[10, 11], [5, 6, 7], [5, 8, 11], [6, 8, 9], [7, 9, 10]] 10 true = [[5, 6, 7], [5, 8, 11], [6, 8, 9]] := rfl
  have hn1_10 : isNormCNF [[5, 6, 7], [5, 8, 11], [6, 8, 9]] = true := rfl
  have hr0_11 : restrictCNF [[10, 11], [5, 6, 7], [5, 8, 11], [6, 8, 9], [7, 9, 10]] 11 false = [[10], [5, 8], [5, 6, 7], [6, 8, 9]] := rfl
  have hn0_11 : isNormCNF [[10], [5, 8], [5, 6, 7], [6, 8, 9]] = true := rfl
  have hr1_11 : restrictCNF [[10, 11], [5, 6, 7], [5, 8, 11], [6, 8, 9], [7, 9, 10]] 11 true = [[5, 6, 7], [6, 8, 9], [7, 9, 10]] := rfl
  have hn1_11 : isNormCNF [[5, 6, 7], [6, 8, 9], [7, 9, 10]] = true := rfl
  cnf_first_gate (vs := [5, 6, 7, 8, 9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_22) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_22) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_38) (fg_km3 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_22)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_22) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_22) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_59) (fg_km3 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_22)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_22) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_22) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_60) (fg_km3 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_22)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_22) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_22) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_61) (fg_km3 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_22)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_22) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_22) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_73) (fg_km2_d2 hn hn1_5 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_83)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_22) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_22) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_86) (fg_km2_d2 hn hn1_5 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_89)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_38) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_38) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_59) (fg_km3 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_38)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_38) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_38) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_60) (fg_km3 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_38)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_38) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_38) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_61) (fg_km3 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_38)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_38) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_38) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_73) (fg_km2_d2 hn hn1_6 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_83)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_38) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_38) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_86) (fg_km2_d2 hn hn1_6 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_89)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_59) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_59) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_60) (fg_km3 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_59)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_59) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_59) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_61) (fg_km3 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_59)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_59) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_59) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_73) (fg_km2_d2 hn hn1_7 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_83)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_59) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_59) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_86) (fg_km2_d2 hn hn1_7 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_89)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_60) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_60) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_61) (fg_km3 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_60)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_60) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_60) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_73) (fg_km2_d2 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_83)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_60) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_60) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_86) (fg_km2_d2 hn hn1_8 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_89)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_61) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_61) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_73) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_83)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_61) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_61) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_86) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_89)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_73) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_73) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_83) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_83)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_W4_spoke_p_91 : FcLB (evalCNF [[4, 10, 11], [5, 6, 7], [5, 8, 11], [6, 8, 9], [7, 9, 10]]) 11 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_90

theorem s_W4_spoke_p_92 : FcLB (evalCNF [[4, 10, 11], [5, 6, 7], [5, 8, 11], [6, 8, 9], [3, 7, 9, 10]]) 12 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_91

theorem s_W4_spoke_p_93 : FcLB (evalCNF [[4, 10, 11], [5, 6, 7], [5, 8, 11], [2, 6, 8, 9], [3, 7, 9, 10]]) 13 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_92

theorem s_W4_spoke_p_94 : FcLB (evalCNF [[4, 10, 11], [5, 6, 7], [1, 5, 8, 11], [2, 6, 8, 9], [3, 7, 9, 10]]) 14 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_93

theorem s_W4_spoke_p_95 : FcLB (evalCNF [[4, 10, 11], [5, 8, 11], [0, 5, 6, 7], [2, 6, 8, 9], [3, 7, 9, 10]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_93

theorem s_W4_spoke_p_96 : FcLB (evalCNF [[4, 10, 11], [5, 6, 7], [6, 8, 9], [1, 5, 8, 11], [3, 7, 9, 10]]) 13 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_92

theorem s_W4_spoke_p_97 : FcLB (evalCNF [[4, 10, 11], [6, 8, 9], [0, 5, 6, 7], [1, 5, 8, 11], [3, 7, 9, 10]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_96

theorem s_W4_spoke_p_98 : FcLB (evalCNF [[4, 10, 11], [5, 6, 7], [5, 8, 11], [7, 9, 10], [2, 6, 8, 9]]) 12 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_91

theorem s_W4_spoke_p_99 : FcLB (evalCNF [[4, 10, 11], [5, 6, 7], [7, 9, 10], [1, 5, 8, 11], [2, 6, 8, 9]]) 13 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_98

theorem s_W4_spoke_p_100 : FcLB (evalCNF [[4, 10, 11], [7, 9, 10], [0, 5, 6, 7], [1, 5, 8, 11], [2, 6, 8, 9]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_99

theorem s_W4_spoke_p_101 : FcLB (evalCNF [[10, 11], [5, 6, 7], [5, 8, 11], [6, 8, 9], [3, 7, 9, 10]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_90

theorem s_W4_spoke_p_102 : FcLB (evalCNF [[10, 11], [5, 6, 7], [5, 8, 11], [2, 6, 8, 9], [3, 7, 9, 10]]) 12 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_101

theorem s_W4_spoke_p_103 : FcLB (evalCNF [[10, 11], [5, 6, 7], [1, 5, 8, 11], [2, 6, 8, 9], [3, 7, 9, 10]]) 13 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_102

theorem s_W4_spoke_p_104 : FcLB (evalCNF [[10, 11], [0, 5, 6, 7], [1, 5, 8, 11], [2, 6, 8, 9], [3, 7, 9, 10]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_103

theorem s_W4_spoke_p_105 : FcLB (evalCNF [[6, 7], [7, 9]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_W4_spoke_p_106 : FcLB (evalCNF [[8], [6, 7], [7, 9]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_105

theorem s_W4_spoke_p_107 : FcLB (evalCNF [[6, 9], [7, 9]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_W4_spoke_p_108 : FcLB (evalCNF [[7, 9], [6, 8, 9]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_107

theorem s_W4_spoke_p_109 : FcLB (evalCNF [[5, 7], [5, 8], [7, 9], [8, 9]]) 3 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_W4_spoke_p_110 : FcLB (evalCNF [[5], [7, 9]]) 2 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_65

theorem s_W4_spoke_p_111 : FcLB (evalCNF [[5, 8], [7, 9]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_110

theorem s_W4_spoke_p_112 : FcLB (evalCNF [[5, 6], [5, 8]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_W4_spoke_p_113 : FcLB (evalCNF [[9], [5, 6], [5, 8]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_112

theorem s_W4_spoke_p_114 : FcLB (evalCNF [[5, 8], [6, 8]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_W4_spoke_p_115 : FcLB (evalCNF [[5, 8], [6, 8, 9]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_114

theorem s_W4_spoke_p_116 : FcLB (evalCNF [[5], [6, 9], [7, 9]]) 3 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_107

theorem s_W4_spoke_p_117 : FcLB (evalCNF [[5, 7], [7, 9]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_W4_spoke_p_118 : FcLB (evalCNF [[7, 9], [5, 6, 7]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_117

theorem s_W4_spoke_p_119 : FcLB (evalCNF [[5, 8], [7, 9], [5, 6, 7], [6, 8, 9]]) 6 :=
  have hn : isNormCNF [[5, 8], [7, 9], [5, 6, 7], [6, 8, 9]] = true := rfl
  have hr0_5 : restrictCNF [[5, 8], [7, 9], [5, 6, 7], [6, 8, 9]] 5 false = [[8], [6, 7], [7, 9]] := rfl
  have hr1_5 : restrictCNF [[5, 8], [7, 9], [5, 6, 7], [6, 8, 9]] 5 true = [[7, 9], [6, 8, 9]] := rfl
  have hr0_6 : restrictCNF [[5, 8], [7, 9], [5, 6, 7], [6, 8, 9]] 6 false = [[5, 7], [5, 8], [7, 9], [8, 9]] := rfl
  have hn0_6 : isNormCNF [[5, 7], [5, 8], [7, 9], [8, 9]] = true := rfl
  have hr1_6 : restrictCNF [[5, 8], [7, 9], [5, 6, 7], [6, 8, 9]] 6 true = [[5, 8], [7, 9]] := rfl
  have hn1_6 : isNormCNF [[5, 8], [7, 9]] = true := rfl
  have hr0_7 : restrictCNF [[5, 8], [7, 9], [5, 6, 7], [6, 8, 9]] 7 false = [[9], [5, 6], [5, 8]] := rfl
  have hn0_7 : isNormCNF [[9], [5, 6], [5, 8]] = true := rfl
  have hr1_7 : restrictCNF [[5, 8], [7, 9], [5, 6, 7], [6, 8, 9]] 7 true = [[5, 8], [6, 8, 9]] := rfl
  have hn1_7 : isNormCNF [[5, 8], [6, 8, 9]] = true := rfl
  have hr0_8 : restrictCNF [[5, 8], [7, 9], [5, 6, 7], [6, 8, 9]] 8 false = [[5], [6, 9], [7, 9]] := rfl
  have hn0_8 : isNormCNF [[5], [6, 9], [7, 9]] = true := rfl
  have hr1_8 : restrictCNF [[5, 8], [7, 9], [5, 6, 7], [6, 8, 9]] 8 true = [[7, 9], [5, 6, 7]] := rfl
  have hn1_8 : isNormCNF [[7, 9], [5, 6, 7]] = true := rfl
  have hr0_9 : restrictCNF [[5, 8], [7, 9], [5, 6, 7], [6, 8, 9]] 9 false = [[7], [5, 8], [6, 8]] := rfl
  have hn0_9 : isNormCNF [[7], [5, 8], [6, 8]] = true := rfl
  have hr1_9 : restrictCNF [[5, 8], [7, 9], [5, 6, 7], [6, 8, 9]] 9 true = [[5, 8], [5, 6, 7]] := rfl
  have hn1_9 : isNormCNF [[5, 8], [5, 6, 7]] = true := rfl
  cnf_first_gate (vs := [5, 6, 7, 8, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_106) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_106) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_108) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_108)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_106) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_106) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_108) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_108)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_106) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_106) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_108) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_108)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_106) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_106) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_108) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_108)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_109) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_109) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_111) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_111)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_109) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_109) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_111) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_111)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_109) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_109) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_111) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_111)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_113) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_113) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_115) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_115)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_113) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_113) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_115) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_115)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_116) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_116) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_118) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_118)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_W4_spoke_p_120 : FcLB (evalCNF [[5, 8], [3, 7, 9], [5, 6, 7], [6, 8, 9]]) 8 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W4_spoke_p_119 s_W4_spoke_p_85

theorem s_W4_spoke_p_121 : FcLB (evalCNF [[5, 8], [3, 7, 9], [5, 6, 7], [2, 6, 8, 9]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_120

theorem s_W4_spoke_p_122 : FcLB (evalCNF [[1, 5, 8], [3, 7, 9], [5, 6, 7], [2, 6, 8, 9]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_121

theorem s_W4_spoke_p_123 : FcLB (evalCNF [[1, 5, 8], [3, 7, 9], [0, 5, 6, 7], [2, 6, 8, 9]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_122

theorem s_W4_spoke_p_124 : FcLB (evalCNF [[3, 7, 9], [0, 5, 6, 7], [1, 5, 8, 11], [2, 6, 8, 9]]) 12 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_123

theorem s_W4_spoke_p_125 : FcLB (evalCNF [[0, 5, 6, 7], [1, 5, 8, 11], [2, 6, 8, 9], [3, 7, 9, 10]]) 13 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_124

theorem s_W4_spoke_p_126 : FcLB (evalCNF [[6, 7], [8, 11], [4, 10, 11], [6, 8, 9], [7, 9, 10]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_22

theorem s_W4_spoke_p_127 : FcLB (evalCNF [[6, 7], [1, 8, 11], [4, 10, 11], [6, 8, 9], [7, 9, 10]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_126

theorem s_W4_spoke_p_128 : FcLB (evalCNF [[8, 9], [8, 11], [10, 11], [7, 9, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_spoke_p_129 : FcLB (evalCNF [[8, 11], [10, 11], [7, 9, 10]]) 5 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_4

theorem s_W4_spoke_p_130 : FcLB (evalCNF [[8, 11], [10, 11], [6, 8, 9], [7, 9, 10]]) 7 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W4_spoke_p_128 s_W4_spoke_p_129

theorem s_W4_spoke_p_131 : FcLB (evalCNF [[8, 11], [4, 10, 11], [6, 8, 9], [7, 9, 10]]) 8 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_130

theorem s_W4_spoke_p_132 : FcLB (evalCNF [[1, 8, 11], [4, 10, 11], [6, 8, 9], [7, 9, 10]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_131

theorem s_W4_spoke_p_133 : FcLB (evalCNF [[0, 7], [8, 9], [8, 11], [10, 11], [7, 9, 10]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W4_spoke_p_24 s_W4_spoke_p_128

theorem s_W4_spoke_p_134 : FcLB (evalCNF [[0, 7], [10, 11], [7, 9, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_spoke_p_135 : FcLB (evalCNF [[8, 9], [10, 11]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_2

theorem s_W4_spoke_p_136 : FcLB (evalCNF [[7], [8, 9], [10, 11]]) 4 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_135

theorem s_W4_spoke_p_137 : FcLB (evalCNF [[0], [10, 11]]) 2 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_1

theorem s_W4_spoke_p_138 : FcLB (evalCNF [[0, 7], [10, 11]]) 3 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_137

theorem s_W4_spoke_p_139 : FcLB (evalCNF [[9], [0, 7], [10, 11]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_138

theorem s_W4_spoke_p_140 : FcLB (evalCNF [[7], [9], [10, 11]]) 3 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_48

theorem s_W4_spoke_p_141 : FcLB (evalCNF [[0, 7], [8, 9], [10, 11], [7, 9, 10]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 8) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_W4_spoke_p_25 s_W4_spoke_p_134 s_W4_spoke_p_136 s_W4_spoke_p_139 s_W4_spoke_p_140

theorem s_W4_spoke_p_142 : FcLB (evalCNF [[0, 7], [8, 9], [10, 11], [1, 8, 11], [7, 9, 10]]) 9 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W4_spoke_p_133 s_W4_spoke_p_141

theorem s_W4_spoke_p_143 : FcLB (evalCNF [[0, 7], [8, 9], [1, 8, 11], [4, 10, 11], [7, 9, 10]]) 10 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_142

theorem s_W4_spoke_p_144 : FcLB (evalCNF [[8, 11], [9, 10], [10, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_spoke_p_145 : FcLB (evalCNF [[6], [8, 11], [9, 10], [10, 11]]) 5 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_144

theorem s_W4_spoke_p_146 : FcLB (evalCNF [[8, 11], [9, 10], [10, 11], [6, 8, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_spoke_p_147 : FcLB (evalCNF [[0, 6], [8, 11], [9, 10], [10, 11], [6, 8, 9]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W4_spoke_p_145 s_W4_spoke_p_146

theorem s_W4_spoke_p_148 : FcLB (evalCNF [[8, 11], [9, 10], [6, 8, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_spoke_p_149 : FcLB (evalCNF [[0, 6], [8, 11], [6, 8, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_spoke_p_150 : FcLB (evalCNF [[9], [8, 11]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_10

theorem s_W4_spoke_p_151 : FcLB (evalCNF [[8, 11], [9, 10]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_150

theorem s_W4_spoke_p_152 : FcLB (evalCNF [[6], [8, 11], [9, 10]]) 4 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_151

theorem s_W4_spoke_p_153 : FcLB (evalCNF [[0], [8, 11]]) 2 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_10

theorem s_W4_spoke_p_154 : FcLB (evalCNF [[0, 6], [8, 11]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_153

theorem s_W4_spoke_p_155 : FcLB (evalCNF [[9], [0, 6], [8, 11]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_154

theorem s_W4_spoke_p_156 : FcLB (evalCNF [[6], [9], [8, 11]]) 3 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_150

theorem s_W4_spoke_p_157 : FcLB (evalCNF [[0, 6], [8, 11], [9, 10], [6, 8, 9]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 10) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_W4_spoke_p_148 s_W4_spoke_p_149 s_W4_spoke_p_152 s_W4_spoke_p_155 s_W4_spoke_p_156

theorem s_W4_spoke_p_158 : FcLB (evalCNF [[0, 6], [8, 11], [9, 10], [4, 10, 11], [6, 8, 9]]) 9 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W4_spoke_p_147 s_W4_spoke_p_157

theorem s_W4_spoke_p_159 : FcLB (evalCNF [[0, 6], [9, 10], [1, 8, 11], [4, 10, 11], [6, 8, 9]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_158

theorem s_W4_spoke_p_160 : FcLB (evalCNF [[8, 11], [0, 6, 7], [4, 10, 11], [6, 8, 9], [7, 9, 10]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_126

theorem s_W4_spoke_p_161 : FcLB (evalCNF [[4, 10], [6, 7], [6, 8, 9], [7, 9, 10]]) 7 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_88

theorem s_W4_spoke_p_162 : FcLB (evalCNF [[4, 10], [0, 6, 7], [6, 8, 9], [7, 9, 10]]) 8 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_161

theorem s_W4_spoke_p_163 : FcLB (evalCNF [[0, 6, 7], [4, 10, 11], [6, 8, 9], [7, 9, 10]]) 9 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_162

theorem s_W4_spoke_p_164 : FcLB (evalCNF [[11], [6, 7], [6, 9], [7, 9, 10]]) 6 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_87

theorem s_W4_spoke_p_165 : FcLB (evalCNF [[11], [6, 7], [6, 9], [7, 9]]) 5 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_70

theorem s_W4_spoke_p_166 : FcLB (evalCNF [[6, 7], [6, 9], [10, 11], [7, 9, 10]]) 6 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_165

theorem s_W4_spoke_p_167 : FcLB (evalCNF [[1, 11], [6, 7], [6, 9], [10, 11], [7, 9, 10]]) 8 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W4_spoke_p_164 s_W4_spoke_p_166

theorem s_W4_spoke_p_168 : FcLB (evalCNF [[1, 11], [6, 7], [6, 9], [4, 10, 11], [7, 9, 10]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_167

theorem s_W4_spoke_p_169 : FcLB (evalCNF [[1, 11], [6, 9], [0, 6, 7], [4, 10, 11], [7, 9, 10]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_168

theorem s_W4_spoke_p_170 : FcLB (evalCNF [[1, 8], [4, 10], [6, 7], [6, 8, 9], [7, 9, 10]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_161

theorem s_W4_spoke_p_171 : FcLB (evalCNF [[1, 8], [4, 10], [6, 8, 9], [7, 9, 10]]) 7 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_spoke_p_172 : FcLB (evalCNF [[4, 10], [8, 9], [7, 9, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_spoke_p_173 : FcLB (evalCNF [[0, 7], [8, 9], [7, 9, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_spoke_p_174 : FcLB (evalCNF [[4]]) 0 :=
  cnf_triv [[4]]

theorem s_W4_spoke_p_175 : FcLB (evalCNF [[4, 10]]) 1 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_174

theorem s_W4_spoke_p_176 : FcLB (evalCNF [[8], [4, 10]]) 2 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_175

theorem s_W4_spoke_p_177 : FcLB (evalCNF [[4, 10], [8, 9]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_176

theorem s_W4_spoke_p_178 : FcLB (evalCNF [[7], [4, 10], [8, 9]]) 4 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_177

theorem s_W4_spoke_p_179 : FcLB (evalCNF [[8]]) 0 :=
  cnf_triv [[8]]

theorem s_W4_spoke_p_180 : FcLB (evalCNF [[8, 9]]) 1 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_179

theorem s_W4_spoke_p_181 : FcLB (evalCNF [[0], [8, 9]]) 2 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_180

theorem s_W4_spoke_p_182 : FcLB (evalCNF [[0, 7], [8, 9]]) 3 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_181

theorem s_W4_spoke_p_183 : FcLB (evalCNF [[10], [0, 7], [8, 9]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_182

theorem s_W4_spoke_p_184 : FcLB (evalCNF [[10], [8, 9]]) 2 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_180

theorem s_W4_spoke_p_185 : FcLB (evalCNF [[7], [10], [8, 9]]) 3 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_184

theorem s_W4_spoke_p_186 : FcLB (evalCNF [[0, 7], [4, 10], [8, 9], [7, 9, 10]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 4) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_W4_spoke_p_172 s_W4_spoke_p_173 s_W4_spoke_p_178 s_W4_spoke_p_183 s_W4_spoke_p_185

theorem s_W4_spoke_p_187 : FcLB (evalCNF [[0, 7], [1, 8], [4, 10], [8, 9], [7, 9, 10]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_186

theorem s_W4_spoke_p_188 : FcLB (evalCNF [[1, 8], [9, 10], [6, 8, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_spoke_p_189 : FcLB (evalCNF [[0, 6], [9, 10], [6, 8, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_spoke_p_190 : FcLB (evalCNF [[1], [9, 10]]) 2 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_40

theorem s_W4_spoke_p_191 : FcLB (evalCNF [[1, 8], [9, 10]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_190

theorem s_W4_spoke_p_192 : FcLB (evalCNF [[6], [1, 8], [9, 10]]) 4 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_191

theorem s_W4_spoke_p_193 : FcLB (evalCNF [[0], [9, 10]]) 2 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_40

theorem s_W4_spoke_p_194 : FcLB (evalCNF [[0, 6], [9, 10]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_193

theorem s_W4_spoke_p_195 : FcLB (evalCNF [[8], [0, 6], [9, 10]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_194

theorem s_W4_spoke_p_196 : FcLB (evalCNF [[8], [9, 10]]) 2 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_40

theorem s_W4_spoke_p_197 : FcLB (evalCNF [[6], [8], [9, 10]]) 3 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_196

theorem s_W4_spoke_p_198 : FcLB (evalCNF [[0, 6], [1, 8], [9, 10], [6, 8, 9]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 1) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_W4_spoke_p_188 s_W4_spoke_p_189 s_W4_spoke_p_192 s_W4_spoke_p_195 s_W4_spoke_p_197

theorem s_W4_spoke_p_199 : FcLB (evalCNF [[0, 6], [1, 8], [4, 10], [9, 10], [6, 8, 9]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_198

theorem s_W4_spoke_p_200 : FcLB (evalCNF [[0, 7], [4, 10], [7, 9, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_spoke_p_201 : FcLB (evalCNF [[4, 10], [0, 6, 7], [7, 9, 10]]) 6 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_200

theorem s_W4_spoke_p_202 : FcLB (evalCNF [[8], [4, 10], [0, 6, 7], [7, 9, 10]]) 7 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_201

theorem s_W4_spoke_p_203 : FcLB (evalCNF [[4, 10], [6, 7], [6, 9], [7, 9, 10]]) 6 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_87

theorem s_W4_spoke_p_204 : FcLB (evalCNF [[4, 10], [6, 9], [0, 6, 7], [7, 9, 10]]) 7 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_203

theorem s_W4_spoke_p_205 : FcLB (evalCNF [[1], [4, 10], [6, 9], [0, 6, 7], [7, 9, 10]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_204

theorem s_W4_spoke_p_206 : FcLB (evalCNF [[0, 6], [1, 8], [6, 8, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_spoke_p_207 : FcLB (evalCNF [[1, 8], [0, 6, 7], [6, 8, 9]]) 6 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_206

theorem s_W4_spoke_p_208 : FcLB (evalCNF [[10], [1, 8], [0, 6, 7], [6, 8, 9]]) 7 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_207

theorem s_W4_spoke_p_209 : FcLB (evalCNF [[1, 8], [6, 7], [6, 8, 9], [7, 9, 10]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_88

theorem s_W4_spoke_p_210 : FcLB (evalCNF [[1, 8], [0, 6, 7], [6, 8, 9], [7, 9, 10]]) 8 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_209

theorem s_W4_spoke_p_211 : FcLB (evalCNF [[1, 8], [6, 7], [7, 9], [6, 8, 9]]) 6 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_71

theorem s_W4_spoke_p_212 : FcLB (evalCNF [[1, 8], [7, 9], [0, 6, 7], [6, 8, 9]]) 7 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_211

theorem s_W4_spoke_p_213 : FcLB (evalCNF [[4], [1, 8], [7, 9], [0, 6, 7], [6, 8, 9]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_212

theorem s_W4_spoke_p_214 : FcLB (evalCNF [[4, 10], [6, 7], [7, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_spoke_p_215 : FcLB (evalCNF [[8], [4, 10], [6, 7], [7, 10]]) 5 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_214

theorem s_W4_spoke_p_216 : FcLB (evalCNF [[4, 10], [6, 7], [6, 8], [7, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_spoke_p_217 : FcLB (evalCNF [[1, 8], [4, 10], [6, 7], [6, 8], [7, 10]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W4_spoke_p_215 s_W4_spoke_p_216

theorem s_W4_spoke_p_218 : FcLB (evalCNF [[1, 8], [4, 10], [6, 8], [7, 10], [0, 6, 7]]) 8 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_217

theorem s_W4_spoke_p_219 : FcLB (evalCNF [[1, 8], [4, 10], [0, 6, 7], [6, 8, 9], [7, 9, 10]]) 10 :=
  have hn : isNormCNF [[1, 8], [4, 10], [0, 6, 7], [6, 8, 9], [7, 9, 10]] = true := rfl
  have hr0_0 : restrictCNF [[1, 8], [4, 10], [0, 6, 7], [6, 8, 9], [7, 9, 10]] 0 false = [[1, 8], [4, 10], [6, 7], [6, 8, 9], [7, 9, 10]] := rfl
  have hr1_0 : restrictCNF [[1, 8], [4, 10], [0, 6, 7], [6, 8, 9], [7, 9, 10]] 0 true = [[1, 8], [4, 10], [6, 8, 9], [7, 9, 10]] := rfl
  have hn1_0 : isNormCNF [[1, 8], [4, 10], [6, 8, 9], [7, 9, 10]] = true := rfl
  have hr0_1 : restrictCNF [[1, 8], [4, 10], [0, 6, 7], [6, 8, 9], [7, 9, 10]] 1 false = [[8], [4, 10], [0, 6, 7], [7, 9, 10]] := rfl
  have hn0_1 : isNormCNF [[8], [4, 10], [0, 6, 7], [7, 9, 10]] = true := rfl
  have hr1_1 : restrictCNF [[1, 8], [4, 10], [0, 6, 7], [6, 8, 9], [7, 9, 10]] 1 true = [[4, 10], [0, 6, 7], [6, 8, 9], [7, 9, 10]] := rfl
  have hn1_1 : isNormCNF [[4, 10], [0, 6, 7], [6, 8, 9], [7, 9, 10]] = true := rfl
  have hr0_4 : restrictCNF [[1, 8], [4, 10], [0, 6, 7], [6, 8, 9], [7, 9, 10]] 4 false = [[10], [1, 8], [0, 6, 7], [6, 8, 9]] := rfl
  have hn0_4 : isNormCNF [[10], [1, 8], [0, 6, 7], [6, 8, 9]] = true := rfl
  have hr1_4 : restrictCNF [[1, 8], [4, 10], [0, 6, 7], [6, 8, 9], [7, 9, 10]] 4 true = [[1, 8], [0, 6, 7], [6, 8, 9], [7, 9, 10]] := rfl
  have hn1_4 : isNormCNF [[1, 8], [0, 6, 7], [6, 8, 9], [7, 9, 10]] = true := rfl
  have hr0_6 : restrictCNF [[1, 8], [4, 10], [0, 6, 7], [6, 8, 9], [7, 9, 10]] 6 false = [[0, 7], [1, 8], [4, 10], [8, 9], [7, 9, 10]] := rfl
  have hn0_6 : isNormCNF [[0, 7], [1, 8], [4, 10], [8, 9], [7, 9, 10]] = true := rfl
  have hr1_6 : restrictCNF [[1, 8], [4, 10], [0, 6, 7], [6, 8, 9], [7, 9, 10]] 6 true = [[1, 8], [4, 10], [7, 9, 10]] := rfl
  have hn1_6 : isNormCNF [[1, 8], [4, 10], [7, 9, 10]] = true := rfl
  have hr0_7 : restrictCNF [[1, 8], [4, 10], [0, 6, 7], [6, 8, 9], [7, 9, 10]] 7 false = [[0, 6], [1, 8], [4, 10], [9, 10], [6, 8, 9]] := rfl
  have hn0_7 : isNormCNF [[0, 6], [1, 8], [4, 10], [9, 10], [6, 8, 9]] = true := rfl
  have hr1_7 : restrictCNF [[1, 8], [4, 10], [0, 6, 7], [6, 8, 9], [7, 9, 10]] 7 true = [[1, 8], [4, 10], [6, 8, 9]] := rfl
  have hn1_7 : isNormCNF [[1, 8], [4, 10], [6, 8, 9]] = true := rfl
  have hr0_8 : restrictCNF [[1, 8], [4, 10], [0, 6, 7], [6, 8, 9], [7, 9, 10]] 8 false = [[1], [4, 10], [6, 9], [0, 6, 7], [7, 9, 10]] := rfl
  have hn0_8 : isNormCNF [[1], [4, 10], [6, 9], [0, 6, 7], [7, 9, 10]] = true := rfl
  have hr1_8 : restrictCNF [[1, 8], [4, 10], [0, 6, 7], [6, 8, 9], [7, 9, 10]] 8 true = [[4, 10], [0, 6, 7], [7, 9, 10]] := rfl
  have hn1_8 : isNormCNF [[4, 10], [0, 6, 7], [7, 9, 10]] = true := rfl
  have hr0_9 : restrictCNF [[1, 8], [4, 10], [0, 6, 7], [6, 8, 9], [7, 9, 10]] 9 false = [[1, 8], [4, 10], [6, 8], [7, 10], [0, 6, 7]] := rfl
  have hn0_9 : isNormCNF [[1, 8], [4, 10], [6, 8], [7, 10], [0, 6, 7]] = true := rfl
  have hr1_9 : restrictCNF [[1, 8], [4, 10], [0, 6, 7], [6, 8, 9], [7, 9, 10]] 9 true = [[1, 8], [4, 10], [0, 6, 7]] := rfl
  have hn1_9 : isNormCNF [[1, 8], [4, 10], [0, 6, 7]] = true := rfl
  have hr0_10 : restrictCNF [[1, 8], [4, 10], [0, 6, 7], [6, 8, 9], [7, 9, 10]] 10 false = [[4], [1, 8], [7, 9], [0, 6, 7], [6, 8, 9]] := rfl
  have hn0_10 : isNormCNF [[4], [1, 8], [7, 9], [0, 6, 7], [6, 8, 9]] = true := rfl
  have hr1_10 : restrictCNF [[1, 8], [4, 10], [0, 6, 7], [6, 8, 9], [7, 9, 10]] 10 true = [[1, 8], [0, 6, 7], [6, 8, 9]] := rfl
  have hn1_10 : isNormCNF [[1, 8], [0, 6, 7], [6, 8, 9]] = true := rfl
  cnf_first_gate (vs := [0, 1, 4, 6, 7, 8, 9, 10]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_W4_spoke_p_170) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_W4_spoke_p_170) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_W4_spoke_p_171) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_W4_spoke_p_171)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_170) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_170) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_171) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_171)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_170) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_W4_spoke_p_170) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_171) (fg_km4 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_187)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_170) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_W4_spoke_p_170) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_171) (fg_km4 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_199)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_170) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_170) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_171) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_171)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_170) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_170) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_171) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_171)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_170) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_170) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_171) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_171)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_202) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_202) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_162) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_162)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_202) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_202) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_162) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_162)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_202) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_202) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_162) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_162)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_202) (fg_km4 hn hn0_1 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_205) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_162) (fg_km1_d1 hn hr1_1 rfl (le_of_ble rfl) s_W4_spoke_p_162)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_202) (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_202) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_162) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_162)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_202) (fg_km1_d2 hn hn1_10 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_202) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_162) (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_162)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_208) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_208) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_210) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_210)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_208) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_208) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_210) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_210)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_208) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_208) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_210) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_210)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_208) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_208) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_210) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_210)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_208) (fg_km4 hn hn0_4 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_213) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_210) (fg_km1_d1 hn hr1_4 rfl (le_of_ble rfl) s_W4_spoke_p_210)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_187) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_187) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_199) (fg_km3 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_187)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_187) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_187) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_205) (fg_km3 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_187)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_187) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_187) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_218) (fg_km3 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_187)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_187) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_187) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_213) (fg_km3 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_187)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_199) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_199) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_205) (fg_km3 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_199)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_199) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_199) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_218) (fg_km3 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_199)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_199) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_199) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_213) (fg_km3 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_199)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_205) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_205) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_218) (fg_km3 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_205)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_205) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_205) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_213) (fg_km3 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_205)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_218) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_218) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_213) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_218)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_W4_spoke_p_220 : FcLB (evalCNF [[6, 7], [10, 11], [1, 8, 11], [6, 8, 9], [7, 9, 10]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_22

theorem s_W4_spoke_p_221 : FcLB (evalCNF [[10, 11], [0, 6, 7], [1, 8, 11], [6, 8, 9], [7, 9, 10]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_220

theorem s_W4_spoke_p_222 : FcLB (evalCNF [[0, 6, 7], [1, 8, 11], [6, 8, 9], [7, 9, 10]]) 9 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_210

theorem s_W4_spoke_p_223 : FcLB (evalCNF [[11], [6, 7], [7, 9], [6, 8, 9]]) 6 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_71

theorem s_W4_spoke_p_224 : FcLB (evalCNF [[6, 7], [7, 9], [8, 11], [6, 8, 9]]) 6 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_165

theorem s_W4_spoke_p_225 : FcLB (evalCNF [[4, 11], [6, 7], [7, 9], [8, 11], [6, 8, 9]]) 8 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W4_spoke_p_223 s_W4_spoke_p_224

theorem s_W4_spoke_p_226 : FcLB (evalCNF [[4, 11], [6, 7], [7, 9], [1, 8, 11], [6, 8, 9]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_225

theorem s_W4_spoke_p_227 : FcLB (evalCNF [[4, 11], [7, 9], [0, 6, 7], [1, 8, 11], [6, 8, 9]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_226

theorem s_W4_spoke_p_228 : FcLB (evalCNF [[6, 7], [6, 8], [7, 10], [8, 11], [4, 10, 11]]) 8 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_21

theorem s_W4_spoke_p_229 : FcLB (evalCNF [[6, 7], [6, 8], [7, 10], [1, 8, 11], [4, 10, 11]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_228

theorem s_W4_spoke_p_230 : FcLB (evalCNF [[6, 8], [7, 10], [0, 6, 7], [1, 8, 11], [4, 10, 11]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_229

theorem s_W4_spoke_p_231 : FcLB (evalCNF [[0, 6, 7], [1, 8, 11], [4, 10, 11], [6, 8, 9], [7, 9, 10]]) 12 :=
  have hn : isNormCNF [[0, 6, 7], [1, 8, 11], [4, 10, 11], [6, 8, 9], [7, 9, 10]] = true := rfl
  have hr0_0 : restrictCNF [[0, 6, 7], [1, 8, 11], [4, 10, 11], [6, 8, 9], [7, 9, 10]] 0 false = [[6, 7], [1, 8, 11], [4, 10, 11], [6, 8, 9], [7, 9, 10]] := rfl
  have hr1_0 : restrictCNF [[0, 6, 7], [1, 8, 11], [4, 10, 11], [6, 8, 9], [7, 9, 10]] 0 true = [[1, 8, 11], [4, 10, 11], [6, 8, 9], [7, 9, 10]] := rfl
  have hn1_0 : isNormCNF [[1, 8, 11], [4, 10, 11], [6, 8, 9], [7, 9, 10]] = true := rfl
  have hr0_1 : restrictCNF [[0, 6, 7], [1, 8, 11], [4, 10, 11], [6, 8, 9], [7, 9, 10]] 1 false = [[8, 11], [0, 6, 7], [4, 10, 11], [6, 8, 9], [7, 9, 10]] := rfl
  have hn0_1 : isNormCNF [[8, 11], [0, 6, 7], [4, 10, 11], [6, 8, 9], [7, 9, 10]] = true := rfl
  have hr1_1 : restrictCNF [[0, 6, 7], [1, 8, 11], [4, 10, 11], [6, 8, 9], [7, 9, 10]] 1 true = [[0, 6, 7], [4, 10, 11], [6, 8, 9], [7, 9, 10]] := rfl
  have hn1_1 : isNormCNF [[0, 6, 7], [4, 10, 11], [6, 8, 9], [7, 9, 10]] = true := rfl
  have hr0_4 : restrictCNF [[0, 6, 7], [1, 8, 11], [4, 10, 11], [6, 8, 9], [7, 9, 10]] 4 false = [[10, 11], [0, 6, 7], [1, 8, 11], [6, 8, 9], [7, 9, 10]] := rfl
  have hn0_4 : isNormCNF [[10, 11], [0, 6, 7], [1, 8, 11], [6, 8, 9], [7, 9, 10]] = true := rfl
  have hr1_4 : restrictCNF [[0, 6, 7], [1, 8, 11], [4, 10, 11], [6, 8, 9], [7, 9, 10]] 4 true = [[0, 6, 7], [1, 8, 11], [6, 8, 9], [7, 9, 10]] := rfl
  have hn1_4 : isNormCNF [[0, 6, 7], [1, 8, 11], [6, 8, 9], [7, 9, 10]] = true := rfl
  have hr0_6 : restrictCNF [[0, 6, 7], [1, 8, 11], [4, 10, 11], [6, 8, 9], [7, 9, 10]] 6 false = [[0, 7], [8, 9], [1, 8, 11], [4, 10, 11], [7, 9, 10]] := rfl
  have hn0_6 : isNormCNF [[0, 7], [8, 9], [1, 8, 11], [4, 10, 11], [7, 9, 10]] = true := rfl
  have hr1_6 : restrictCNF [[0, 6, 7], [1, 8, 11], [4, 10, 11], [6, 8, 9], [7, 9, 10]] 6 true = [[1, 8, 11], [4, 10, 11], [7, 9, 10]] := rfl
  have hn1_6 : isNormCNF [[1, 8, 11], [4, 10, 11], [7, 9, 10]] = true := rfl
  have hr0_7 : restrictCNF [[0, 6, 7], [1, 8, 11], [4, 10, 11], [6, 8, 9], [7, 9, 10]] 7 false = [[0, 6], [9, 10], [1, 8, 11], [4, 10, 11], [6, 8, 9]] := rfl
  have hn0_7 : isNormCNF [[0, 6], [9, 10], [1, 8, 11], [4, 10, 11], [6, 8, 9]] = true := rfl
  have hr1_7 : restrictCNF [[0, 6, 7], [1, 8, 11], [4, 10, 11], [6, 8, 9], [7, 9, 10]] 7 true = [[1, 8, 11], [4, 10, 11], [6, 8, 9]] := rfl
  have hn1_7 : isNormCNF [[1, 8, 11], [4, 10, 11], [6, 8, 9]] = true := rfl
  have hr0_8 : restrictCNF [[0, 6, 7], [1, 8, 11], [4, 10, 11], [6, 8, 9], [7, 9, 10]] 8 false = [[1, 11], [6, 9], [0, 6, 7], [4, 10, 11], [7, 9, 10]] := rfl
  have hn0_8 : isNormCNF [[1, 11], [6, 9], [0, 6, 7], [4, 10, 11], [7, 9, 10]] = true := rfl
  have hr1_8 : restrictCNF [[0, 6, 7], [1, 8, 11], [4, 10, 11], [6, 8, 9], [7, 9, 10]] 8 true = [[0, 6, 7], [4, 10, 11], [7, 9, 10]] := rfl
  have hn1_8 : isNormCNF [[0, 6, 7], [4, 10, 11], [7, 9, 10]] = true := rfl
  have hr0_9 : restrictCNF [[0, 6, 7], [1, 8, 11], [4, 10, 11], [6, 8, 9], [7, 9, 10]] 9 false = [[6, 8], [7, 10], [0, 6, 7], [1, 8, 11], [4, 10, 11]] := rfl
  have hn0_9 : isNormCNF [[6, 8], [7, 10], [0, 6, 7], [1, 8, 11], [4, 10, 11]] = true := rfl
  have hr1_9 : restrictCNF [[0, 6, 7], [1, 8, 11], [4, 10, 11], [6, 8, 9], [7, 9, 10]] 9 true = [[0, 6, 7], [1, 8, 11], [4, 10, 11]] := rfl
  have hn1_9 : isNormCNF [[0, 6, 7], [1, 8, 11], [4, 10, 11]] = true := rfl
  have hr0_10 : restrictCNF [[0, 6, 7], [1, 8, 11], [4, 10, 11], [6, 8, 9], [7, 9, 10]] 10 false = [[4, 11], [7, 9], [0, 6, 7], [1, 8, 11], [6, 8, 9]] := rfl
  have hn0_10 : isNormCNF [[4, 11], [7, 9], [0, 6, 7], [1, 8, 11], [6, 8, 9]] = true := rfl
  have hr1_10 : restrictCNF [[0, 6, 7], [1, 8, 11], [4, 10, 11], [6, 8, 9], [7, 9, 10]] 10 true = [[0, 6, 7], [1, 8, 11], [6, 8, 9]] := rfl
  have hn1_10 : isNormCNF [[0, 6, 7], [1, 8, 11], [6, 8, 9]] = true := rfl
  have hr0_11 : restrictCNF [[0, 6, 7], [1, 8, 11], [4, 10, 11], [6, 8, 9], [7, 9, 10]] 11 false = [[1, 8], [4, 10], [0, 6, 7], [6, 8, 9], [7, 9, 10]] := rfl
  have hn0_11 : isNormCNF [[1, 8], [4, 10], [0, 6, 7], [6, 8, 9], [7, 9, 10]] = true := rfl
  have hr1_11 : restrictCNF [[0, 6, 7], [1, 8, 11], [4, 10, 11], [6, 8, 9], [7, 9, 10]] 11 true = [[0, 6, 7], [6, 8, 9], [7, 9, 10]] := rfl
  have hn1_11 : isNormCNF [[0, 6, 7], [6, 8, 9], [7, 9, 10]] = true := rfl
  cnf_first_gate (vs := [0, 1, 4, 6, 7, 8, 9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_W4_spoke_p_127) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_W4_spoke_p_127) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_W4_spoke_p_132) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_W4_spoke_p_132)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_127) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_127) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_132) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_132)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_127) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_W4_spoke_p_127) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_132) (fg_km4 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_143)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_127) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_W4_spoke_p_127) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_132) (fg_km4 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_159)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_127) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_127) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_132) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_132)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_127) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_127) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_132) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_132)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_127) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_127) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_132) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_132)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_127) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_127) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_132) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_132)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_160) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_160) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_163) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_163)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_160) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_160) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_163) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_163)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_160) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_160) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_163) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_163)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_160) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_W4_spoke_p_160) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_163) (fg_km4 hn hn1_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_169)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_160) (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_160) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_163) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_163)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_160) (fg_km1_d2 hn hn1_10 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_160) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_163) (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_163)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_160) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_W4_spoke_p_160) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_163) (fg_km4 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_219)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_221) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_221) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_222) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_222)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_221) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_221) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_222) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_222)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_221) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_221) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_222) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_222)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_221) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_221) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_222) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_222)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_221) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_W4_spoke_p_221) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_222) (fg_km4 hn hn1_4 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_227)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_221) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_W4_spoke_p_221) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_222) (fg_km4 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_219)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_143) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_143) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_159) (fg_km3 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_143)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_143) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_143) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_169) (fg_km3 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_143)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_143) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_143) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_230) (fg_km3 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_143)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_143) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_143) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_227) (fg_km3 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_143)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_143) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_143) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_219) (fg_km3 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_143)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_159) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_159) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_169) (fg_km3 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_159)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_159) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_159) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_230) (fg_km3 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_159)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_159) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_159) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_227) (fg_km3 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_159)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_159) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_159) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_219) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_159)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_169) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_169) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_230) (fg_km3 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_169)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_169) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_169) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_227) (fg_km3 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_169)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_169) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_169) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_219) (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_169)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_230) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_230) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_227) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_230)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_230) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_230) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_219) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_230)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_227) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_227) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_219) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_227)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_W4_spoke_p_232 : FcLB (evalCNF [[0, 6, 7], [1, 8, 11], [4, 10, 11], [6, 8, 9], [3, 7, 9, 10]]) 13 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_231

theorem s_W4_spoke_p_233 : FcLB (evalCNF [[0, 6, 7], [1, 8, 11], [4, 10, 11], [2, 6, 8, 9], [3, 7, 9, 10]]) 14 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_232

theorem s_W4_spoke_p_234 : FcLB (evalCNF [[5, 7], [8, 9], [4, 10, 11], [5, 8, 11], [7, 9, 10]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_38

theorem s_W4_spoke_p_235 : FcLB (evalCNF [[5, 7], [8, 9], [4, 10, 11], [5, 8, 11], [3, 7, 9, 10]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_234

theorem s_W4_spoke_p_236 : FcLB (evalCNF [[5, 7], [2, 8, 9], [4, 10, 11], [5, 8, 11], [3, 7, 9, 10]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_235

theorem s_W4_spoke_p_237 : FcLB (evalCNF [[5, 7], [2, 8, 9], [4, 10, 11], [1, 5, 8, 11], [3, 7, 9, 10]]) 12 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_236

theorem s_W4_spoke_p_238 : FcLB (evalCNF [[8, 9], [8, 11], [9, 10], [4, 10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_spoke_p_239 : FcLB (evalCNF [[4, 11], [8, 9], [8, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_spoke_p_240 : FcLB (evalCNF [[8, 9], [8, 11], [4, 10, 11]]) 5 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_239

theorem s_W4_spoke_p_241 : FcLB (evalCNF [[8, 9], [8, 11], [3, 9, 10], [4, 10, 11]]) 7 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W4_spoke_p_238 s_W4_spoke_p_240

theorem s_W4_spoke_p_242 : FcLB (evalCNF [[8, 11], [2, 8, 9], [3, 9, 10], [4, 10, 11]]) 8 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_241

theorem s_W4_spoke_p_243 : FcLB (evalCNF [[1, 8, 11], [2, 8, 9], [3, 9, 10], [4, 10, 11]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_242

theorem s_W4_spoke_p_244 : FcLB (evalCNF [[1, 8, 11], [2, 8, 9], [4, 10, 11], [3, 7, 9, 10]]) 10 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_243

theorem s_W4_spoke_p_245 : FcLB (evalCNF [[2, 8, 9], [4, 10, 11], [1, 5, 8, 11], [3, 7, 9, 10]]) 11 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_244

theorem s_W4_spoke_p_246 : FcLB (evalCNF [[0, 7], [8, 9], [1, 8, 11], [4, 10, 11], [3, 7, 9, 10]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_143

theorem s_W4_spoke_p_247 : FcLB (evalCNF [[0, 7], [1, 8, 11], [2, 8, 9], [4, 10, 11], [3, 7, 9, 10]]) 12 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_246

theorem s_W4_spoke_p_248 : FcLB (evalCNF [[8, 9], [9, 10], [10, 11], [5, 8, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_spoke_p_249 : FcLB (evalCNF [[0, 5], [8, 9], [9, 10], [10, 11], [5, 8, 11]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W4_spoke_p_27 s_W4_spoke_p_248

end FcKernel.Certs
