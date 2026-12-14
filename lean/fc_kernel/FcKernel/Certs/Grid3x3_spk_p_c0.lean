import FcKernel.CertHelpers

namespace FcKernel.Certs

theorem s_Grid3x3_spk_p_0 : FcLB (evalCNF [[9, 10], [9, 11], [10, 13], [11, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_1 : FcLB (evalCNF [[10, 13], [11, 12], [12, 15], [13, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_2 : FcLB (evalCNF [[9, 11], [11, 12], [12, 15], [13, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_3 : FcLB (evalCNF [[9, 10], [10, 13], [12, 15], [13, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_4 : FcLB (evalCNF [[9, 10], [9, 11], [10, 13], [13, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_5 : FcLB (evalCNF [[9, 10], [9, 11], [11, 12], [12, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_6 : FcLB (evalCNF [[11, 12], [12, 15]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Grid3x3_spk_p_7 : FcLB (evalCNF [[9], [11, 12], [12, 15]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_6

theorem s_Grid3x3_spk_p_8 : FcLB (evalCNF [[9], [13], [11, 12], [12, 15]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_7

theorem s_Grid3x3_spk_p_9 : FcLB (evalCNF [[9, 10], [9, 11]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Grid3x3_spk_p_10 : FcLB (evalCNF [[12], [9, 10], [9, 11]]) 3 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_9

theorem s_Grid3x3_spk_p_11 : FcLB (evalCNF [[12], [13], [9, 10], [9, 11]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_10

theorem s_Grid3x3_spk_p_12 : FcLB (evalCNF [[12, 15], [13, 15]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Grid3x3_spk_p_13 : FcLB (evalCNF [[10], [12, 15], [13, 15]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_12

theorem s_Grid3x3_spk_p_14 : FcLB (evalCNF [[10], [11], [12, 15], [13, 15]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_13

theorem s_Grid3x3_spk_p_15 : FcLB (evalCNF [[9, 10], [10, 13]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Grid3x3_spk_p_16 : FcLB (evalCNF [[15], [9, 10], [10, 13]]) 3 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_15

theorem s_Grid3x3_spk_p_17 : FcLB (evalCNF [[11], [15], [9, 10], [10, 13]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_16

theorem s_Grid3x3_spk_p_18 : FcLB (evalCNF [[10, 13], [13, 15]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Grid3x3_spk_p_19 : FcLB (evalCNF [[9], [10, 13], [13, 15]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_18

theorem s_Grid3x3_spk_p_20 : FcLB (evalCNF [[9], [12], [10, 13], [13, 15]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_19

theorem s_Grid3x3_spk_p_21 : FcLB (evalCNF [[9, 10], [9, 11], [10, 13], [11, 12], [12, 15], [13, 15]]) 8 :=
  have hn : isNormCNF [[9, 10], [9, 11], [10, 13], [11, 12], [12, 15], [13, 15]] = true := rfl
  have hr0_9 : restrictCNF [[9, 10], [9, 11], [10, 13], [11, 12], [12, 15], [13, 15]] 9 false = [[10], [11], [12, 15], [13, 15]] := rfl
  have hn0_9 : isNormCNF [[10], [11], [12, 15], [13, 15]] = true := rfl
  have hr1_9 : restrictCNF [[9, 10], [9, 11], [10, 13], [11, 12], [12, 15], [13, 15]] 9 true = [[10, 13], [11, 12], [12, 15], [13, 15]] := rfl
  have hn1_9 : isNormCNF [[10, 13], [11, 12], [12, 15], [13, 15]] = true := rfl
  have hr0_10 : restrictCNF [[9, 10], [9, 11], [10, 13], [11, 12], [12, 15], [13, 15]] 10 false = [[9], [13], [11, 12], [12, 15]] := rfl
  have hn0_10 : isNormCNF [[9], [13], [11, 12], [12, 15]] = true := rfl
  have hr1_10 : restrictCNF [[9, 10], [9, 11], [10, 13], [11, 12], [12, 15], [13, 15]] 10 true = [[9, 11], [11, 12], [12, 15], [13, 15]] := rfl
  have hn1_10 : isNormCNF [[9, 11], [11, 12], [12, 15], [13, 15]] = true := rfl
  have hr0_11 : restrictCNF [[9, 10], [9, 11], [10, 13], [11, 12], [12, 15], [13, 15]] 11 false = [[9], [12], [10, 13], [13, 15]] := rfl
  have hn0_11 : isNormCNF [[9], [12], [10, 13], [13, 15]] = true := rfl
  have hr1_11 : restrictCNF [[9, 10], [9, 11], [10, 13], [11, 12], [12, 15], [13, 15]] 11 true = [[9, 10], [10, 13], [12, 15], [13, 15]] := rfl
  have hn1_11 : isNormCNF [[9, 10], [10, 13], [12, 15], [13, 15]] = true := rfl
  have hr0_12 : restrictCNF [[9, 10], [9, 11], [10, 13], [11, 12], [12, 15], [13, 15]] 12 false = [[11], [15], [9, 10], [10, 13]] := rfl
  have hn0_12 : isNormCNF [[11], [15], [9, 10], [10, 13]] = true := rfl
  have hr1_12 : restrictCNF [[9, 10], [9, 11], [10, 13], [11, 12], [12, 15], [13, 15]] 12 true = [[9, 10], [9, 11], [10, 13], [13, 15]] := rfl
  have hn1_12 : isNormCNF [[9, 10], [9, 11], [10, 13], [13, 15]] = true := rfl
  have hr0_13 : restrictCNF [[9, 10], [9, 11], [10, 13], [11, 12], [12, 15], [13, 15]] 13 false = [[10], [15], [9, 11], [11, 12]] := rfl
  have hn0_13 : isNormCNF [[10], [15], [9, 11], [11, 12]] = true := rfl
  have hr1_13 : restrictCNF [[9, 10], [9, 11], [10, 13], [11, 12], [12, 15], [13, 15]] 13 true = [[9, 10], [9, 11], [11, 12], [12, 15]] := rfl
  have hn1_13 : isNormCNF [[9, 10], [9, 11], [11, 12], [12, 15]] = true := rfl
  have hr0_15 : restrictCNF [[9, 10], [9, 11], [10, 13], [11, 12], [12, 15], [13, 15]] 15 false = [[12], [13], [9, 10], [9, 11]] := rfl
  have hn0_15 : isNormCNF [[12], [13], [9, 10], [9, 11]] = true := rfl
  have hr1_15 : restrictCNF [[9, 10], [9, 11], [10, 13], [11, 12], [12, 15], [13, 15]] 15 true = [[9, 10], [9, 11], [10, 13], [11, 12]] := rfl
  cnf_first_gate (vs := [9, 10, 11, 12, 13, 15]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_14 rfl (le_of_ble rfl) s_Grid3x3_spk_p_1) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_2) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_14 rfl (le_of_ble rfl) s_Grid3x3_spk_p_1) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_3) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_14 rfl (le_of_ble rfl) s_Grid3x3_spk_p_1) (fg_km2_d2 hn hn0_9 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_4) (fg_km1_d2 hn hn0_12 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1) (fg_km1_d2 hn hn1_12 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_14 rfl (le_of_ble rfl) s_Grid3x3_spk_p_1) (fg_km2_d2 hn hn0_9 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_5) (fg_km1_d2 hn hn0_13 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1) (fg_km1_d2 hn hn1_13 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_11 rfl (le_of_ble rfl) s_Grid3x3_spk_p_0) (fg_km2_d2 hn hn0_9 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_0) (fg_km1_d2 hn hn0_15 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1) (fg_km2_d2 hn hn1_9 hr1_9 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_0)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_8 rfl (le_of_ble rfl) s_Grid3x3_spk_p_2) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_3) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_2) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_2)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_8 rfl (le_of_ble rfl) s_Grid3x3_spk_p_2) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_4) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_2) (fg_km1_d2 hn hn1_12 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_2)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_8 rfl (le_of_ble rfl) s_Grid3x3_spk_p_2) (fg_km2_d2 hn hn0_10 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_5) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_2) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_2)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_11 rfl (le_of_ble rfl) s_Grid3x3_spk_p_0) (fg_km2_d2 hn hn0_10 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_0) (fg_km1_d2 hn hn0_15 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_2) (fg_km2_d2 hn hn1_10 hr1_10 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_0)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_20 rfl (le_of_ble rfl) s_Grid3x3_spk_p_3) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_4) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_3) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_3)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_20 rfl (le_of_ble rfl) s_Grid3x3_spk_p_3) (fg_km2_d2 hn hn0_11 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_5) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_3) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_3)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_11 rfl (le_of_ble rfl) s_Grid3x3_spk_p_0) (fg_km2_d2 hn hn0_11 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_0) (fg_km1_d2 hn hn0_15 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_3) (fg_km2_d2 hn hn1_11 hr1_11 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_0)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_17 rfl (le_of_ble rfl) s_Grid3x3_spk_p_4) (fg_km2_d2 hn hn0_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_5) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_4) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_4)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_11 rfl (le_of_ble rfl) s_Grid3x3_spk_p_0) (fg_km2_d2 hn hn0_12 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_0) (fg_km1_d2 hn hn0_15 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_4) (fg_km2_d2 hn hn1_12 hr1_12 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_0)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_11 rfl (le_of_ble rfl) s_Grid3x3_spk_p_0) (fg_km2_d2 hn hn0_13 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_0) (fg_km1_d2 hn hn0_15 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_5) (fg_km2_d2 hn hn1_13 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_0)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_Grid3x3_spk_p_22 : FcLB (evalCNF [[9, 10], [9, 11], [11, 12], [12, 15], [13, 15], [10, 13, 14]]) 9 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_21

theorem s_Grid3x3_spk_p_23 : FcLB (evalCNF [[9, 10], [9, 11], [11, 12], [12, 15], [13, 15], [14, 18], [10, 13, 14]]) 10 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_22

theorem s_Grid3x3_spk_p_24 : FcLB (evalCNF [[9, 10], [13, 15], [10, 13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_25 : FcLB (evalCNF [[13, 15], [14, 18], [10, 13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_26 : FcLB (evalCNF [[10]]) 0 :=
  cnf_triv [[10]]

theorem s_Grid3x3_spk_p_27 : FcLB (evalCNF [[9, 10]]) 1 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_26

theorem s_Grid3x3_spk_p_28 : FcLB (evalCNF [[13], [9, 10]]) 2 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_27

theorem s_Grid3x3_spk_p_29 : FcLB (evalCNF [[9, 10], [13, 15]]) 3 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_28

theorem s_Grid3x3_spk_p_30 : FcLB (evalCNF [[14], [9, 10], [13, 15]]) 4 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_29

theorem s_Grid3x3_spk_p_31 : FcLB (evalCNF [[18]]) 0 :=
  cnf_triv [[18]]

theorem s_Grid3x3_spk_p_32 : FcLB (evalCNF [[14, 18]]) 1 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_31

theorem s_Grid3x3_spk_p_33 : FcLB (evalCNF [[13], [14, 18]]) 2 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_32

theorem s_Grid3x3_spk_p_34 : FcLB (evalCNF [[13, 15], [14, 18]]) 3 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_33

theorem s_Grid3x3_spk_p_35 : FcLB (evalCNF [[10], [13, 15], [14, 18]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_34

theorem s_Grid3x3_spk_p_36 : FcLB (evalCNF [[13]]) 0 :=
  cnf_triv [[13]]

theorem s_Grid3x3_spk_p_37 : FcLB (evalCNF [[13, 15]]) 1 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_36

theorem s_Grid3x3_spk_p_38 : FcLB (evalCNF [[10], [13, 15]]) 2 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_37

theorem s_Grid3x3_spk_p_39 : FcLB (evalCNF [[10], [14], [13, 15]]) 3 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_38

theorem s_Grid3x3_spk_p_40 : FcLB (evalCNF [[9, 10], [13, 15], [14, 18], [10, 13, 14]]) 7 :=
  cnf_f1_pair_cc (v1 := 18) (v2 := 9) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_spk_p_24 s_Grid3x3_spk_p_25 s_Grid3x3_spk_p_30 s_Grid3x3_spk_p_35 s_Grid3x3_spk_p_39

theorem s_Grid3x3_spk_p_41 : FcLB (evalCNF [[11], [9, 10], [13, 15], [14, 18], [10, 13, 14]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_40

theorem s_Grid3x3_spk_p_42 : FcLB (evalCNF [[9, 10], [9, 11], [13, 15], [14, 18], [10, 13, 14]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_40

theorem s_Grid3x3_spk_p_43 : FcLB (evalCNF [[9, 10], [9, 11], [11, 12], [13, 15], [14, 18], [10, 13, 14]]) 10 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_41 s_Grid3x3_spk_p_42

theorem s_Grid3x3_spk_p_44 : FcLB (evalCNF [[9, 10], [9, 11], [11, 12], [13, 15], [14, 18], [10, 13, 14], [12, 15, 17]]) 12 :=
  cnf_split2 (v := 17) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_23 s_Grid3x3_spk_p_43

theorem s_Grid3x3_spk_p_45 : FcLB (evalCNF [[9, 10], [9, 11], [11, 12], [14, 18], [10, 13, 14], [12, 15, 17], [13, 15, 16]]) 13 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_44

theorem s_Grid3x3_spk_p_46 : FcLB (evalCNF [[13, 14], [13, 16], [14, 18]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_47 : FcLB (evalCNF [[19], [13, 14], [13, 16], [14, 18]]) 5 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_46

theorem s_Grid3x3_spk_p_48 : FcLB (evalCNF [[13, 14], [13, 16], [14, 18], [16, 18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_49 : FcLB (evalCNF [[13, 14], [13, 16], [14, 18], [17, 19], [16, 18, 19]]) 7 :=
  cnf_split2 (v := 17) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_47 s_Grid3x3_spk_p_48

theorem s_Grid3x3_spk_p_50 : FcLB (evalCNF [[13, 16], [17, 19], [16, 18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_51 : FcLB (evalCNF [[13, 16], [14, 18], [16, 18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_52 : FcLB (evalCNF [[19]]) 0 :=
  cnf_triv [[19]]

theorem s_Grid3x3_spk_p_53 : FcLB (evalCNF [[17, 19]]) 1 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_52

theorem s_Grid3x3_spk_p_54 : FcLB (evalCNF [[16], [17, 19]]) 2 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_53

theorem s_Grid3x3_spk_p_55 : FcLB (evalCNF [[13, 16], [17, 19]]) 3 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_54

theorem s_Grid3x3_spk_p_56 : FcLB (evalCNF [[18], [13, 16], [17, 19]]) 4 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_55

theorem s_Grid3x3_spk_p_57 : FcLB (evalCNF [[14]]) 0 :=
  cnf_triv [[14]]

theorem s_Grid3x3_spk_p_58 : FcLB (evalCNF [[14, 18]]) 1 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_57

theorem s_Grid3x3_spk_p_59 : FcLB (evalCNF [[16], [14, 18]]) 2 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_58

theorem s_Grid3x3_spk_p_60 : FcLB (evalCNF [[13, 16], [14, 18]]) 3 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_59

theorem s_Grid3x3_spk_p_61 : FcLB (evalCNF [[19], [13, 16], [14, 18]]) 4 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_60

theorem s_Grid3x3_spk_p_62 : FcLB (evalCNF [[16]]) 0 :=
  cnf_triv [[16]]

theorem s_Grid3x3_spk_p_63 : FcLB (evalCNF [[13, 16]]) 1 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_62

theorem s_Grid3x3_spk_p_64 : FcLB (evalCNF [[19], [13, 16]]) 2 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_63

theorem s_Grid3x3_spk_p_65 : FcLB (evalCNF [[18], [19], [13, 16]]) 3 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_64

theorem s_Grid3x3_spk_p_66 : FcLB (evalCNF [[13, 16], [14, 18], [17, 19], [16, 18, 19]]) 7 :=
  cnf_f1_pair_cc (v1 := 14) (v2 := 17) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_spk_p_50 s_Grid3x3_spk_p_51 s_Grid3x3_spk_p_56 s_Grid3x3_spk_p_61 s_Grid3x3_spk_p_65

theorem s_Grid3x3_spk_p_67 : FcLB (evalCNF [[13, 16], [14, 18], [17, 19], [10, 13, 14], [16, 18, 19]]) 9 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_49 s_Grid3x3_spk_p_66

theorem s_Grid3x3_spk_p_68 : FcLB (evalCNF [[9], [13, 16], [14, 18], [17, 19], [10, 13, 14], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_67

theorem s_Grid3x3_spk_p_69 : FcLB (evalCNF [[13, 14], [13, 16], [14, 18]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_70 : FcLB (evalCNF [[19], [13, 14], [13, 16], [14, 18]]) 5 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_69

theorem s_Grid3x3_spk_p_71 : FcLB (evalCNF [[13, 14], [13, 16], [14, 18], [16, 18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_72 : FcLB (evalCNF [[13, 14], [13, 16], [14, 18], [17, 19], [16, 18, 19]]) 7 :=
  cnf_split2 (v := 17) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_70 s_Grid3x3_spk_p_71

theorem s_Grid3x3_spk_p_73 : FcLB (evalCNF [[14, 18], [17, 19], [16, 18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_74 : FcLB (evalCNF [[13, 16], [14, 18], [16, 18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_75 : FcLB (evalCNF [[18], [17, 19]]) 2 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_53

theorem s_Grid3x3_spk_p_76 : FcLB (evalCNF [[14, 18], [17, 19]]) 3 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_75

theorem s_Grid3x3_spk_p_77 : FcLB (evalCNF [[16], [14, 18], [17, 19]]) 4 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_76

theorem s_Grid3x3_spk_p_78 : FcLB (evalCNF [[13, 16]]) 1 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_36

theorem s_Grid3x3_spk_p_79 : FcLB (evalCNF [[18], [13, 16]]) 2 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_78

theorem s_Grid3x3_spk_p_80 : FcLB (evalCNF [[13, 16], [14, 18]]) 3 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_79

theorem s_Grid3x3_spk_p_81 : FcLB (evalCNF [[19], [13, 16], [14, 18]]) 4 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_80

theorem s_Grid3x3_spk_p_82 : FcLB (evalCNF [[19], [14, 18]]) 2 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_32

theorem s_Grid3x3_spk_p_83 : FcLB (evalCNF [[16], [19], [14, 18]]) 3 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_82

theorem s_Grid3x3_spk_p_84 : FcLB (evalCNF [[13, 16], [14, 18], [17, 19], [16, 18, 19]]) 7 :=
  cnf_f1_pair_cc (v1 := 13) (v2 := 17) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_spk_p_73 s_Grid3x3_spk_p_74 s_Grid3x3_spk_p_77 s_Grid3x3_spk_p_81 s_Grid3x3_spk_p_83

theorem s_Grid3x3_spk_p_85 : FcLB (evalCNF [[13, 16], [14, 18], [17, 19], [10, 13, 14], [16, 18, 19]]) 9 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_72 s_Grid3x3_spk_p_84

theorem s_Grid3x3_spk_p_86 : FcLB (evalCNF [[9, 10], [13, 16], [14, 18], [17, 19], [10, 13, 14], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_85

theorem s_Grid3x3_spk_p_87 : FcLB (evalCNF [[9, 10], [9, 11], [13, 16], [14, 18], [17, 19], [10, 13, 14], [16, 18, 19]]) 12 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_68 s_Grid3x3_spk_p_86

theorem s_Grid3x3_spk_p_88 : FcLB (evalCNF [[9, 10], [9, 11], [14, 18], [17, 19], [10, 13, 14], [13, 15, 16], [16, 18, 19]]) 13 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_87

theorem s_Grid3x3_spk_p_89 : FcLB (evalCNF [[15, 16], [16, 19], [17, 19]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_90 : FcLB (evalCNF [[12], [15, 16], [16, 19], [17, 19]]) 5 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_89

theorem s_Grid3x3_spk_p_91 : FcLB (evalCNF [[15, 16], [16, 19], [17, 19], [12, 15, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_92 : FcLB (evalCNF [[11, 12], [15, 16], [16, 19], [17, 19], [12, 15, 17]]) 7 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_90 s_Grid3x3_spk_p_91

theorem s_Grid3x3_spk_p_93 : FcLB (evalCNF [[11, 12], [15, 16], [12, 15, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_94 : FcLB (evalCNF [[15, 16], [17, 19], [12, 15, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_95 : FcLB (evalCNF [[12]]) 0 :=
  cnf_triv [[12]]

theorem s_Grid3x3_spk_p_96 : FcLB (evalCNF [[11, 12]]) 1 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_95

theorem s_Grid3x3_spk_p_97 : FcLB (evalCNF [[15], [11, 12]]) 2 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_96

theorem s_Grid3x3_spk_p_98 : FcLB (evalCNF [[11, 12], [15, 16]]) 3 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_97

theorem s_Grid3x3_spk_p_99 : FcLB (evalCNF [[17], [11, 12], [15, 16]]) 4 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_98

theorem s_Grid3x3_spk_p_100 : FcLB (evalCNF [[15], [17, 19]]) 2 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_53

theorem s_Grid3x3_spk_p_101 : FcLB (evalCNF [[15, 16], [17, 19]]) 3 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_100

theorem s_Grid3x3_spk_p_102 : FcLB (evalCNF [[12], [15, 16], [17, 19]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_101

theorem s_Grid3x3_spk_p_103 : FcLB (evalCNF [[15]]) 0 :=
  cnf_triv [[15]]

theorem s_Grid3x3_spk_p_104 : FcLB (evalCNF [[15, 16]]) 1 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_103

theorem s_Grid3x3_spk_p_105 : FcLB (evalCNF [[12], [15, 16]]) 2 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_104

theorem s_Grid3x3_spk_p_106 : FcLB (evalCNF [[12], [17], [15, 16]]) 3 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_105

theorem s_Grid3x3_spk_p_107 : FcLB (evalCNF [[11, 12], [15, 16], [17, 19], [12, 15, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 19) (v2 := 11) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_spk_p_93 s_Grid3x3_spk_p_94 s_Grid3x3_spk_p_99 s_Grid3x3_spk_p_102 s_Grid3x3_spk_p_106

theorem s_Grid3x3_spk_p_108 : FcLB (evalCNF [[11, 12], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]]) 9 :=
  cnf_split2 (v := 18) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_92 s_Grid3x3_spk_p_107

theorem s_Grid3x3_spk_p_109 : FcLB (evalCNF [[9], [11, 12], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_108

theorem s_Grid3x3_spk_p_110 : FcLB (evalCNF [[9, 11], [11, 12], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_108

theorem s_Grid3x3_spk_p_111 : FcLB (evalCNF [[9, 10], [9, 11], [11, 12], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]]) 12 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_109 s_Grid3x3_spk_p_110

theorem s_Grid3x3_spk_p_112 : FcLB (evalCNF [[9, 10], [9, 11], [11, 12], [17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]]) 13 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_111

theorem s_Grid3x3_spk_p_113 : FcLB (evalCNF [[9, 10], [9, 11], [11, 12], [12, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_114 : FcLB (evalCNF [[9, 10], [10, 13], [12, 15], [13, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_115 : FcLB (evalCNF [[9, 10], [9, 11], [10, 13], [13, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_116 : FcLB (evalCNF [[10, 13], [11, 12], [12, 15], [13, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_117 : FcLB (evalCNF [[9, 11], [11, 12], [12, 15], [13, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_118 : FcLB (evalCNF [[9, 10], [9, 11], [10, 13], [11, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_119 : FcLB (evalCNF [[9, 10], [10, 13]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Grid3x3_spk_p_120 : FcLB (evalCNF [[11], [9, 10], [10, 13]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_119

theorem s_Grid3x3_spk_p_121 : FcLB (evalCNF [[11], [15], [9, 10], [10, 13]]) 4 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_120

theorem s_Grid3x3_spk_p_122 : FcLB (evalCNF [[9, 11], [11, 12]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Grid3x3_spk_p_123 : FcLB (evalCNF [[10], [9, 11], [11, 12]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_122

theorem s_Grid3x3_spk_p_124 : FcLB (evalCNF [[10], [15], [9, 11], [11, 12]]) 4 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_123

theorem s_Grid3x3_spk_p_125 : FcLB (evalCNF [[10, 13], [13, 15]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Grid3x3_spk_p_126 : FcLB (evalCNF [[12], [10, 13], [13, 15]]) 3 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_125

theorem s_Grid3x3_spk_p_127 : FcLB (evalCNF [[9], [12], [10, 13], [13, 15]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_126

theorem s_Grid3x3_spk_p_128 : FcLB (evalCNF [[11, 12], [12, 15]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Grid3x3_spk_p_129 : FcLB (evalCNF [[13], [11, 12], [12, 15]]) 3 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_128

theorem s_Grid3x3_spk_p_130 : FcLB (evalCNF [[9], [13], [11, 12], [12, 15]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_129

theorem s_Grid3x3_spk_p_131 : FcLB (evalCNF [[12, 15], [13, 15]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Grid3x3_spk_p_132 : FcLB (evalCNF [[11], [12, 15], [13, 15]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_131

theorem s_Grid3x3_spk_p_133 : FcLB (evalCNF [[10], [11], [12, 15], [13, 15]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_132

theorem s_Grid3x3_spk_p_134 : FcLB (evalCNF [[9, 10], [9, 11], [10, 13], [11, 12], [12, 15], [13, 15]]) 8 :=
  have hn : isNormCNF [[9, 10], [9, 11], [10, 13], [11, 12], [12, 15], [13, 15]] = true := rfl
  have hr0_9 : restrictCNF [[9, 10], [9, 11], [10, 13], [11, 12], [12, 15], [13, 15]] 9 false = [[10], [11], [12, 15], [13, 15]] := rfl
  have hn0_9 : isNormCNF [[10], [11], [12, 15], [13, 15]] = true := rfl
  have hr1_9 : restrictCNF [[9, 10], [9, 11], [10, 13], [11, 12], [12, 15], [13, 15]] 9 true = [[10, 13], [11, 12], [12, 15], [13, 15]] := rfl
  have hn1_9 : isNormCNF [[10, 13], [11, 12], [12, 15], [13, 15]] = true := rfl
  have hr0_10 : restrictCNF [[9, 10], [9, 11], [10, 13], [11, 12], [12, 15], [13, 15]] 10 false = [[9], [13], [11, 12], [12, 15]] := rfl
  have hn0_10 : isNormCNF [[9], [13], [11, 12], [12, 15]] = true := rfl
  have hr1_10 : restrictCNF [[9, 10], [9, 11], [10, 13], [11, 12], [12, 15], [13, 15]] 10 true = [[9, 11], [11, 12], [12, 15], [13, 15]] := rfl
  have hn1_10 : isNormCNF [[9, 11], [11, 12], [12, 15], [13, 15]] = true := rfl
  have hr0_11 : restrictCNF [[9, 10], [9, 11], [10, 13], [11, 12], [12, 15], [13, 15]] 11 false = [[9], [12], [10, 13], [13, 15]] := rfl
  have hn0_11 : isNormCNF [[9], [12], [10, 13], [13, 15]] = true := rfl
  have hr1_11 : restrictCNF [[9, 10], [9, 11], [10, 13], [11, 12], [12, 15], [13, 15]] 11 true = [[9, 10], [10, 13], [12, 15], [13, 15]] := rfl
  have hn1_11 : isNormCNF [[9, 10], [10, 13], [12, 15], [13, 15]] = true := rfl
  have hr0_12 : restrictCNF [[9, 10], [9, 11], [10, 13], [11, 12], [12, 15], [13, 15]] 12 false = [[11], [15], [9, 10], [10, 13]] := rfl
  have hn0_12 : isNormCNF [[11], [15], [9, 10], [10, 13]] = true := rfl
  have hr1_12 : restrictCNF [[9, 10], [9, 11], [10, 13], [11, 12], [12, 15], [13, 15]] 12 true = [[9, 10], [9, 11], [10, 13], [13, 15]] := rfl
  have hn1_12 : isNormCNF [[9, 10], [9, 11], [10, 13], [13, 15]] = true := rfl
  have hr0_13 : restrictCNF [[9, 10], [9, 11], [10, 13], [11, 12], [12, 15], [13, 15]] 13 false = [[10], [15], [9, 11], [11, 12]] := rfl
  have hn0_13 : isNormCNF [[10], [15], [9, 11], [11, 12]] = true := rfl
  have hr1_13 : restrictCNF [[9, 10], [9, 11], [10, 13], [11, 12], [12, 15], [13, 15]] 13 true = [[9, 10], [9, 11], [11, 12], [12, 15]] := rfl
  have hr0_15 : restrictCNF [[9, 10], [9, 11], [10, 13], [11, 12], [12, 15], [13, 15]] 15 false = [[12], [13], [9, 10], [9, 11]] := rfl
  have hn0_15 : isNormCNF [[12], [13], [9, 10], [9, 11]] = true := rfl
  have hr1_15 : restrictCNF [[9, 10], [9, 11], [10, 13], [11, 12], [12, 15], [13, 15]] 15 true = [[9, 10], [9, 11], [10, 13], [11, 12]] := rfl
  have hn1_15 : isNormCNF [[9, 10], [9, 11], [10, 13], [11, 12]] = true := rfl
  cnf_first_gate (vs := [9, 10, 11, 12, 13, 15]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_133 rfl (le_of_ble rfl) s_Grid3x3_spk_p_116) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_117) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_116) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_116)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_127 rfl (le_of_ble rfl) s_Grid3x3_spk_p_114) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_114) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_116) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_114)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_121 rfl (le_of_ble rfl) s_Grid3x3_spk_p_115) (fg_km2_d2 hn hn0_9 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_115) (fg_km1_d2 hn hn0_12 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_116) (fg_km2_d2 hn hn1_9 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_115)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_124 rfl (le_of_ble rfl) s_Grid3x3_spk_p_113) (fg_km2_d2 hn hn0_9 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_113) (fg_km1_d2 hn hn0_13 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_116) (fg_km2_d2 hn hn1_9 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_113)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_9 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_133 rfl (le_of_ble rfl) s_Grid3x3_spk_p_116) (fg_km2_d2 hn hn0_9 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_118) (fg_km1_d2 hn hn0_15 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_116) (fg_km1_d2 hn hn1_15 hr1_9 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_116)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_127 rfl (le_of_ble rfl) s_Grid3x3_spk_p_114) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_114) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_117) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_114)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_121 rfl (le_of_ble rfl) s_Grid3x3_spk_p_115) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_115) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_117) (fg_km2_d2 hn hn1_10 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_115)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_124 rfl (le_of_ble rfl) s_Grid3x3_spk_p_113) (fg_km2_d2 hn hn0_10 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_113) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_117) (fg_km2_d2 hn hn1_10 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_113)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_10 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_130 rfl (le_of_ble rfl) s_Grid3x3_spk_p_117) (fg_km2_d2 hn hn0_10 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_118) (fg_km1_d2 hn hn0_15 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_117) (fg_km1_d2 hn hn1_15 hr1_10 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_117)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_127 rfl (le_of_ble rfl) s_Grid3x3_spk_p_114) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_115) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_114) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_114)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_124 rfl (le_of_ble rfl) s_Grid3x3_spk_p_113) (fg_km2_d2 hn hn0_11 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_113) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_114) (fg_km2_d2 hn hn1_11 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_113)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_11 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_127 rfl (le_of_ble rfl) s_Grid3x3_spk_p_114) (fg_km2_d2 hn hn0_11 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_118) (fg_km1_d2 hn hn0_15 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_114) (fg_km1_d2 hn hn1_15 hr1_11 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_114)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_124 rfl (le_of_ble rfl) s_Grid3x3_spk_p_113) (fg_km2_d2 hn hn0_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_113) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_115) (fg_km2_d2 hn hn1_12 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_113)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_12 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_121 rfl (le_of_ble rfl) s_Grid3x3_spk_p_115) (fg_km2_d2 hn hn0_12 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_118) (fg_km1_d2 hn hn0_15 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_115) (fg_km1_d2 hn hn1_15 hr1_12 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_115)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_13 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_124 rfl (le_of_ble rfl) s_Grid3x3_spk_p_113) (fg_km2_d2 hn hn0_13 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_118) (fg_km1_d2 hn hn0_15 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_113) (fg_km1_d2 hn hn1_15 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_113)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_Grid3x3_spk_p_135 : FcLB (evalCNF [[9, 10], [9, 11], [10, 13], [11, 12], [13, 15], [12, 15, 17]]) 9 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_134

theorem s_Grid3x3_spk_p_136 : FcLB (evalCNF [[9, 10], [9, 11], [10, 13], [11, 12], [13, 15], [17, 19], [12, 15, 17]]) 10 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_135

theorem s_Grid3x3_spk_p_137 : FcLB (evalCNF [[11, 12], [13, 15], [12, 15, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_138 : FcLB (evalCNF [[13, 15], [17, 19], [12, 15, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_139 : FcLB (evalCNF [[11, 12], [13, 15]]) 3 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_97

theorem s_Grid3x3_spk_p_140 : FcLB (evalCNF [[17], [11, 12], [13, 15]]) 4 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_139

theorem s_Grid3x3_spk_p_141 : FcLB (evalCNF [[13, 15], [17, 19]]) 3 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_100

theorem s_Grid3x3_spk_p_142 : FcLB (evalCNF [[12], [13, 15], [17, 19]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_141

theorem s_Grid3x3_spk_p_143 : FcLB (evalCNF [[13, 15]]) 1 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_103

theorem s_Grid3x3_spk_p_144 : FcLB (evalCNF [[12], [13, 15]]) 2 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_143

theorem s_Grid3x3_spk_p_145 : FcLB (evalCNF [[12], [17], [13, 15]]) 3 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_144

theorem s_Grid3x3_spk_p_146 : FcLB (evalCNF [[11, 12], [13, 15], [17, 19], [12, 15, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 19) (v2 := 11) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_spk_p_137 s_Grid3x3_spk_p_138 s_Grid3x3_spk_p_140 s_Grid3x3_spk_p_142 s_Grid3x3_spk_p_145

theorem s_Grid3x3_spk_p_147 : FcLB (evalCNF [[9], [11, 12], [13, 15], [17, 19], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_146

theorem s_Grid3x3_spk_p_148 : FcLB (evalCNF [[9, 11], [11, 12], [13, 15], [17, 19], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_146

theorem s_Grid3x3_spk_p_149 : FcLB (evalCNF [[9, 10], [9, 11], [11, 12], [13, 15], [17, 19], [12, 15, 17]]) 10 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_147 s_Grid3x3_spk_p_148

theorem s_Grid3x3_spk_p_150 : FcLB (evalCNF [[9, 10], [9, 11], [11, 12], [13, 15], [17, 19], [10, 13, 14], [12, 15, 17]]) 12 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_136 s_Grid3x3_spk_p_149

theorem s_Grid3x3_spk_p_151 : FcLB (evalCNF [[9, 10], [9, 11], [11, 12], [17, 19], [10, 13, 14], [12, 15, 17], [13, 15, 16]]) 13 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_150

theorem s_Grid3x3_spk_p_152 : FcLB (evalCNF [[13, 14], [14, 18], [17, 19], [18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_153 : FcLB (evalCNF [[13, 14], [13, 15], [15, 17], [17, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_154 : FcLB (evalCNF [[13, 15], [15, 17], [17, 19], [18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_155 : FcLB (evalCNF [[13, 14], [13, 15], [14, 18], [15, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_156 : FcLB (evalCNF [[13, 14], [13, 15], [14, 18], [18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_157 : FcLB (evalCNF [[14, 18], [15, 17], [17, 19], [18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_158 : FcLB (evalCNF [[15, 17], [17, 19]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Grid3x3_spk_p_159 : FcLB (evalCNF [[18], [15, 17], [17, 19]]) 3 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_158

theorem s_Grid3x3_spk_p_160 : FcLB (evalCNF [[13], [18], [15, 17], [17, 19]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_159

theorem s_Grid3x3_spk_p_161 : FcLB (evalCNF [[14, 18], [18, 19]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Grid3x3_spk_p_162 : FcLB (evalCNF [[17], [14, 18], [18, 19]]) 3 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_161

theorem s_Grid3x3_spk_p_163 : FcLB (evalCNF [[13], [17], [14, 18], [18, 19]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_162

theorem s_Grid3x3_spk_p_164 : FcLB (evalCNF [[13, 15], [15, 17]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Grid3x3_spk_p_165 : FcLB (evalCNF [[14], [13, 15], [15, 17]]) 3 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_164

theorem s_Grid3x3_spk_p_166 : FcLB (evalCNF [[14], [19], [13, 15], [15, 17]]) 4 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_165

theorem s_Grid3x3_spk_p_167 : FcLB (evalCNF [[13, 14], [14, 18]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Grid3x3_spk_p_168 : FcLB (evalCNF [[15], [13, 14], [14, 18]]) 3 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_167

theorem s_Grid3x3_spk_p_169 : FcLB (evalCNF [[15], [19], [13, 14], [14, 18]]) 4 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_168

theorem s_Grid3x3_spk_p_170 : FcLB (evalCNF [[13, 14], [13, 15]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Grid3x3_spk_p_171 : FcLB (evalCNF [[18], [13, 14], [13, 15]]) 3 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_170

theorem s_Grid3x3_spk_p_172 : FcLB (evalCNF [[17], [18], [13, 14], [13, 15]]) 4 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_171

theorem s_Grid3x3_spk_p_173 : FcLB (evalCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]]) 8 :=
  have hn : isNormCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] = true := rfl
  have hr0_13 : restrictCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 13 false = [[14], [15], [17, 19], [18, 19]] := rfl
  have hn0_13 : isNormCNF [[14], [15], [17, 19], [18, 19]] = true := rfl
  have hr1_13 : restrictCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 13 true = [[14, 18], [15, 17], [17, 19], [18, 19]] := rfl
  have hn1_13 : isNormCNF [[14, 18], [15, 17], [17, 19], [18, 19]] = true := rfl
  have hr0_14 : restrictCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 14 false = [[13], [18], [15, 17], [17, 19]] := rfl
  have hn0_14 : isNormCNF [[13], [18], [15, 17], [17, 19]] = true := rfl
  have hr1_14 : restrictCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 14 true = [[13, 15], [15, 17], [17, 19], [18, 19]] := rfl
  have hn1_14 : isNormCNF [[13, 15], [15, 17], [17, 19], [18, 19]] = true := rfl
  have hr0_15 : restrictCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 15 false = [[13], [17], [14, 18], [18, 19]] := rfl
  have hn0_15 : isNormCNF [[13], [17], [14, 18], [18, 19]] = true := rfl
  have hr1_15 : restrictCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 15 true = [[13, 14], [14, 18], [17, 19], [18, 19]] := rfl
  have hr0_17 : restrictCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 17 false = [[15], [19], [13, 14], [14, 18]] := rfl
  have hn0_17 : isNormCNF [[15], [19], [13, 14], [14, 18]] = true := rfl
  have hr1_17 : restrictCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 17 true = [[13, 14], [13, 15], [14, 18], [18, 19]] := rfl
  have hn1_17 : isNormCNF [[13, 14], [13, 15], [14, 18], [18, 19]] = true := rfl
  have hr0_18 : restrictCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 18 false = [[14], [19], [13, 15], [15, 17]] := rfl
  have hn0_18 : isNormCNF [[14], [19], [13, 15], [15, 17]] = true := rfl
  have hr1_18 : restrictCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 18 true = [[13, 14], [13, 15], [15, 17], [17, 19]] := rfl
  have hn1_18 : isNormCNF [[13, 14], [13, 15], [15, 17], [17, 19]] = true := rfl
  have hr0_19 : restrictCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 19 false = [[17], [18], [13, 14], [13, 15]] := rfl
  have hn0_19 : isNormCNF [[17], [18], [13, 14], [13, 15]] = true := rfl
  have hr1_19 : restrictCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 19 true = [[13, 14], [13, 15], [14, 18], [15, 17]] := rfl
  have hn1_19 : isNormCNF [[13, 14], [13, 15], [14, 18], [15, 17]] = true := rfl
  cnf_first_gate (vs := [13, 14, 15, 17, 18, 19]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_160 rfl (le_of_ble rfl) s_Grid3x3_spk_p_154) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_154) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_157) (fg_km2_d2 hn hn1_13 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_154)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_163 rfl (le_of_ble rfl) s_Grid3x3_spk_p_152) (fg_km2_d2 hn hn0_13 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_152) (fg_km1_d2 hn hn0_15 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_157) (fg_km2_d2 hn hn1_13 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_152)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_169 rfl (le_of_ble rfl) s_Grid3x3_spk_p_156) (fg_km2_d2 hn hn0_13 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_156) (fg_km1_d2 hn hn0_17 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_157) (fg_km2_d2 hn hn1_13 hr1_13 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_156)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_166 rfl (le_of_ble rfl) s_Grid3x3_spk_p_153) (fg_km2_d2 hn hn0_13 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_153) (fg_km1_d2 hn hn0_18 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_157) (fg_km2_d2 hn hn1_13 hr1_13 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_153)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_19 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_172 rfl (le_of_ble rfl) s_Grid3x3_spk_p_155) (fg_km2_d2 hn hn0_13 hr0_13 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_155) (fg_km1_d2 hn hn0_19 hr1_13 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_157) (fg_km2_d2 hn hn1_13 hr1_13 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_155)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_14 hr0_14 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_163 rfl (le_of_ble rfl) s_Grid3x3_spk_p_152) (fg_km2_d2 hn hn0_14 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_152) (fg_km1_d2 hn hn0_15 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_154) (fg_km2_d2 hn hn1_14 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_152)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_14 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_160 rfl (le_of_ble rfl) s_Grid3x3_spk_p_154) (fg_km2_d2 hn hn0_14 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_156) (fg_km1_d2 hn hn0_17 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_154) (fg_km1_d2 hn hn1_17 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_154)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_14 hr0_14 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_166 rfl (le_of_ble rfl) s_Grid3x3_spk_p_153) (fg_km2_d2 hn hn0_14 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_153) (fg_km1_d2 hn hn0_18 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_154) (fg_km2_d2 hn hn1_14 hr1_14 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_153)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_19 hr0_14 hr1_14 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_160 rfl (le_of_ble rfl) s_Grid3x3_spk_p_154) (fg_km2_d2 hn hn0_14 hr0_14 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_155) (fg_km1_d2 hn hn0_19 hr1_14 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_154) (fg_km1_d2 hn hn1_19 hr1_14 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_154)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_15 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_163 rfl (le_of_ble rfl) s_Grid3x3_spk_p_152) (fg_km2_d2 hn hn0_15 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_156) (fg_km1_d2 hn hn0_17 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_152) (fg_km1_d2 hn hn1_17 hr1_15 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_152)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_15 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_163 rfl (le_of_ble rfl) s_Grid3x3_spk_p_152) (fg_km2_d2 hn hn0_15 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_153) (fg_km1_d2 hn hn0_18 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_152) (fg_km1_d2 hn hn1_18 hr1_15 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_152)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_19 hr0_15 hr1_15 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_163 rfl (le_of_ble rfl) s_Grid3x3_spk_p_152) (fg_km2_d2 hn hn0_15 hr0_15 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_155) (fg_km1_d2 hn hn0_19 hr1_15 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_152) (fg_km1_d2 hn hn1_19 hr1_15 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_152)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_17 hr0_17 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_166 rfl (le_of_ble rfl) s_Grid3x3_spk_p_153) (fg_km2_d2 hn hn0_17 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_153) (fg_km1_d2 hn hn0_18 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_156) (fg_km2_d2 hn hn1_17 hr1_17 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_153)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_17 hr0_17 hr0_19 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_172 rfl (le_of_ble rfl) s_Grid3x3_spk_p_155) (fg_km2_d2 hn hn0_17 hr0_17 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_155) (fg_km1_d2 hn hn0_19 hr1_17 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_156) (fg_km2_d2 hn hn1_17 hr1_17 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_155)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_19 hr0_18 hr1_18 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_166 rfl (le_of_ble rfl) s_Grid3x3_spk_p_153) (fg_km2_d2 hn hn0_18 hr0_18 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_155) (fg_km1_d2 hn hn0_19 hr1_18 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_153) (fg_km1_d2 hn hn1_19 hr1_18 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_153)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_Grid3x3_spk_p_174 : FcLB (evalCNF [[13, 14], [14, 18], [15, 17], [17, 19], [13, 15, 16], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_173

theorem s_Grid3x3_spk_p_175 : FcLB (evalCNF [[13, 14], [14, 18], [17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_174

theorem s_Grid3x3_spk_p_176 : FcLB (evalCNF [[15, 16], [15, 17], [17, 19]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_177 : FcLB (evalCNF [[18], [15, 16], [15, 17], [17, 19]]) 5 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_176

theorem s_Grid3x3_spk_p_178 : FcLB (evalCNF [[15, 16], [15, 17], [17, 19], [16, 18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_179 : FcLB (evalCNF [[14, 18], [15, 16], [15, 17], [17, 19], [16, 18, 19]]) 7 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_177 s_Grid3x3_spk_p_178

theorem s_Grid3x3_spk_p_180 : FcLB (evalCNF [[14, 18], [15, 16], [16, 18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_181 : FcLB (evalCNF [[15, 16], [17, 19], [16, 18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_182 : FcLB (evalCNF [[16], [14, 18]]) 2 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_32

theorem s_Grid3x3_spk_p_183 : FcLB (evalCNF [[14, 18], [15, 16]]) 3 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_182

theorem s_Grid3x3_spk_p_184 : FcLB (evalCNF [[19], [14, 18], [15, 16]]) 4 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_183

theorem s_Grid3x3_spk_p_185 : FcLB (evalCNF [[17]]) 0 :=
  cnf_triv [[17]]

theorem s_Grid3x3_spk_p_186 : FcLB (evalCNF [[17, 19]]) 1 :=
  cnf_pin1 (v := 19) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_185

theorem s_Grid3x3_spk_p_187 : FcLB (evalCNF [[16], [17, 19]]) 2 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_186

theorem s_Grid3x3_spk_p_188 : FcLB (evalCNF [[15, 16], [17, 19]]) 3 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_187

theorem s_Grid3x3_spk_p_189 : FcLB (evalCNF [[18], [15, 16], [17, 19]]) 4 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_188

theorem s_Grid3x3_spk_p_190 : FcLB (evalCNF [[15, 16]]) 1 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_62

theorem s_Grid3x3_spk_p_191 : FcLB (evalCNF [[18], [15, 16]]) 2 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_190

theorem s_Grid3x3_spk_p_192 : FcLB (evalCNF [[18], [19], [15, 16]]) 3 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_191

theorem s_Grid3x3_spk_p_193 : FcLB (evalCNF [[14, 18], [15, 16], [17, 19], [16, 18, 19]]) 7 :=
  cnf_f1_pair_cc (v1 := 17) (v2 := 14) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_spk_p_180 s_Grid3x3_spk_p_181 s_Grid3x3_spk_p_184 s_Grid3x3_spk_p_189 s_Grid3x3_spk_p_192

theorem s_Grid3x3_spk_p_194 : FcLB (evalCNF [[14, 18], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]]) 9 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_179 s_Grid3x3_spk_p_193

theorem s_Grid3x3_spk_p_195 : FcLB (evalCNF [[14, 18], [17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_194

theorem s_Grid3x3_spk_p_196 : FcLB (evalCNF [[14, 18], [17, 19], [10, 13, 14], [12, 15, 17], [13, 15, 16], [16, 18, 19]]) 12 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_175 s_Grid3x3_spk_p_195

theorem s_Grid3x3_spk_p_197 : FcLB (evalCNF [[11, 12], [14, 18], [17, 19], [10, 13, 14], [12, 15, 17], [13, 15, 16], [16, 18, 19]]) 13 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_196

theorem s_Grid3x3_spk_p_198 : FcLB (evalCNF [[13, 16], [14, 18], [16, 18]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_199 : FcLB (evalCNF [[10], [13, 16], [14, 18], [16, 18]]) 5 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_198

theorem s_Grid3x3_spk_p_200 : FcLB (evalCNF [[13, 16], [14, 18], [16, 18], [10, 13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_201 : FcLB (evalCNF [[9, 10], [13, 16], [14, 18], [16, 18], [10, 13, 14]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_199 s_Grid3x3_spk_p_200

theorem s_Grid3x3_spk_p_202 : FcLB (evalCNF [[9, 10], [13, 16], [10, 13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_203 : FcLB (evalCNF [[13, 16], [14, 18], [10, 13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_204 : FcLB (evalCNF [[9, 10], [13, 16]]) 3 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_28

theorem s_Grid3x3_spk_p_205 : FcLB (evalCNF [[14], [9, 10], [13, 16]]) 4 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_204

theorem s_Grid3x3_spk_p_206 : FcLB (evalCNF [[13, 16], [14, 18]]) 3 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_33

theorem s_Grid3x3_spk_p_207 : FcLB (evalCNF [[10], [13, 16], [14, 18]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_206

theorem s_Grid3x3_spk_p_208 : FcLB (evalCNF [[10], [13, 16]]) 2 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_78

theorem s_Grid3x3_spk_p_209 : FcLB (evalCNF [[10], [14], [13, 16]]) 3 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_208

theorem s_Grid3x3_spk_p_210 : FcLB (evalCNF [[9, 10], [13, 16], [14, 18], [10, 13, 14]]) 7 :=
  cnf_f1_pair_cc (v1 := 18) (v2 := 9) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_spk_p_202 s_Grid3x3_spk_p_203 s_Grid3x3_spk_p_205 s_Grid3x3_spk_p_207 s_Grid3x3_spk_p_209

theorem s_Grid3x3_spk_p_211 : FcLB (evalCNF [[9, 10], [13, 16], [14, 18], [10, 13, 14], [16, 18, 19]]) 9 :=
  cnf_split2 (v := 19) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_201 s_Grid3x3_spk_p_210

theorem s_Grid3x3_spk_p_212 : FcLB (evalCNF [[11], [9, 10], [13, 16], [14, 18], [10, 13, 14], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_211

theorem s_Grid3x3_spk_p_213 : FcLB (evalCNF [[9, 10], [9, 11], [13, 16], [14, 18], [10, 13, 14], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_211

theorem s_Grid3x3_spk_p_214 : FcLB (evalCNF [[9, 10], [9, 11], [11, 12], [13, 16], [14, 18], [10, 13, 14], [16, 18, 19]]) 12 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_212 s_Grid3x3_spk_p_213

theorem s_Grid3x3_spk_p_215 : FcLB (evalCNF [[9, 10], [9, 11], [11, 12], [14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]]) 13 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_214

theorem s_Grid3x3_spk_p_216 : FcLB (evalCNF [[11], [14, 18], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_194

theorem s_Grid3x3_spk_p_217 : FcLB (evalCNF [[15, 16], [15, 17], [17, 19]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_218 : FcLB (evalCNF [[18], [15, 16], [15, 17], [17, 19]]) 5 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_217

theorem s_Grid3x3_spk_p_219 : FcLB (evalCNF [[15, 16], [15, 17], [17, 19], [16, 18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_220 : FcLB (evalCNF [[14, 18], [15, 16], [15, 17], [17, 19], [16, 18, 19]]) 7 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_218 s_Grid3x3_spk_p_219

theorem s_Grid3x3_spk_p_221 : FcLB (evalCNF [[14, 18], [17, 19], [16, 18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_222 : FcLB (evalCNF [[15, 16], [17, 19], [16, 18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_223 : FcLB (evalCNF [[14, 18], [17, 19]]) 3 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_82

theorem s_Grid3x3_spk_p_224 : FcLB (evalCNF [[16], [14, 18], [17, 19]]) 4 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_223

theorem s_Grid3x3_spk_p_225 : FcLB (evalCNF [[19], [15, 16]]) 2 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_104

theorem s_Grid3x3_spk_p_226 : FcLB (evalCNF [[15, 16], [17, 19]]) 3 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_225

theorem s_Grid3x3_spk_p_227 : FcLB (evalCNF [[18], [15, 16], [17, 19]]) 4 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_226

theorem s_Grid3x3_spk_p_228 : FcLB (evalCNF [[16], [18], [17, 19]]) 3 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_75

theorem s_Grid3x3_spk_p_229 : FcLB (evalCNF [[14, 18], [15, 16], [17, 19], [16, 18, 19]]) 7 :=
  cnf_f1_pair_cc (v1 := 15) (v2 := 14) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_spk_p_221 s_Grid3x3_spk_p_222 s_Grid3x3_spk_p_224 s_Grid3x3_spk_p_227 s_Grid3x3_spk_p_228

theorem s_Grid3x3_spk_p_230 : FcLB (evalCNF [[14, 18], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]]) 9 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_220 s_Grid3x3_spk_p_229

theorem s_Grid3x3_spk_p_231 : FcLB (evalCNF [[11, 12], [14, 18], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_230

theorem s_Grid3x3_spk_p_232 : FcLB (evalCNF [[9, 11], [11, 12], [14, 18], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]]) 12 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_216 s_Grid3x3_spk_p_231

theorem s_Grid3x3_spk_p_233 : FcLB (evalCNF [[9, 11], [11, 12], [14, 18], [17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]]) 13 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_232

theorem s_Grid3x3_spk_p_234 : FcLB (evalCNF [[14, 18], [15, 17], [17, 19], [18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_235 : FcLB (evalCNF [[13, 14], [13, 15], [14, 18], [15, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_236 : FcLB (evalCNF [[13, 14], [13, 15], [14, 18], [18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_237 : FcLB (evalCNF [[13, 14], [13, 15], [15, 17], [17, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_238 : FcLB (evalCNF [[13, 15], [15, 17], [17, 19], [18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_239 : FcLB (evalCNF [[13, 14], [14, 18], [17, 19], [18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_240 : FcLB (evalCNF [[13, 14], [14, 18]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Grid3x3_spk_p_241 : FcLB (evalCNF [[19], [13, 14], [14, 18]]) 3 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_240

theorem s_Grid3x3_spk_p_242 : FcLB (evalCNF [[15], [19], [13, 14], [14, 18]]) 4 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_241

theorem s_Grid3x3_spk_p_243 : FcLB (evalCNF [[17, 19], [18, 19]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Grid3x3_spk_p_244 : FcLB (evalCNF [[14], [17, 19], [18, 19]]) 3 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_243

theorem s_Grid3x3_spk_p_245 : FcLB (evalCNF [[14], [15], [17, 19], [18, 19]]) 4 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_244

theorem s_Grid3x3_spk_p_246 : FcLB (evalCNF [[13, 14], [13, 15]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Grid3x3_spk_p_247 : FcLB (evalCNF [[17], [13, 14], [13, 15]]) 3 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_246

theorem s_Grid3x3_spk_p_248 : FcLB (evalCNF [[17], [18], [13, 14], [13, 15]]) 4 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_247

theorem s_Grid3x3_spk_p_249 : FcLB (evalCNF [[15, 17], [17, 19]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

end FcKernel.Certs
