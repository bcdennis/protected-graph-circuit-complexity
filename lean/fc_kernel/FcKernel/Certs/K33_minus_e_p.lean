import FcKernel.CertHelpers

namespace FcKernel.Certs

theorem s_K33_minus_e_p_0 : FcLB (evalCNF [[9, 11], [9, 12]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_K33_minus_e_p_1 : FcLB (evalCNF [[13], [9, 11], [9, 12]]) 3 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_0

theorem s_K33_minus_e_p_2 : FcLB (evalCNF [[8], [13], [9, 11], [9, 12]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_1

theorem s_K33_minus_e_p_3 : FcLB (evalCNF [[8, 11], [9, 11], [9, 12], [12, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K33_minus_e_p_4 : FcLB (evalCNF [[7, 13], [9, 11], [9, 12], [12, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K33_minus_e_p_5 : FcLB (evalCNF [[7, 8], [7, 13], [8, 11], [12, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K33_minus_e_p_6 : FcLB (evalCNF [[7, 8], [7, 13], [9, 12], [12, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K33_minus_e_p_7 : FcLB (evalCNF [[7, 8], [7, 13], [8, 11], [9, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K33_minus_e_p_8 : FcLB (evalCNF [[7, 8], [8, 11], [9, 11], [9, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K33_minus_e_p_9 : FcLB (evalCNF [[9, 12], [12, 13]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_K33_minus_e_p_10 : FcLB (evalCNF [[11], [9, 12], [12, 13]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_9

theorem s_K33_minus_e_p_11 : FcLB (evalCNF [[7], [11], [9, 12], [12, 13]]) 4 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_10

theorem s_K33_minus_e_p_12 : FcLB (evalCNF [[7, 8], [7, 13]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_K33_minus_e_p_13 : FcLB (evalCNF [[12], [7, 8], [7, 13]]) 3 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_12

theorem s_K33_minus_e_p_14 : FcLB (evalCNF [[11], [12], [7, 8], [7, 13]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_13

theorem s_K33_minus_e_p_15 : FcLB (evalCNF [[7, 13], [12, 13]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_K33_minus_e_p_16 : FcLB (evalCNF [[9], [7, 13], [12, 13]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_15

theorem s_K33_minus_e_p_17 : FcLB (evalCNF [[8], [9], [7, 13], [12, 13]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_16

theorem s_K33_minus_e_p_18 : FcLB (evalCNF [[7, 8], [8, 11]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_K33_minus_e_p_19 : FcLB (evalCNF [[13], [7, 8], [8, 11]]) 3 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_18

theorem s_K33_minus_e_p_20 : FcLB (evalCNF [[9], [13], [7, 8], [8, 11]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_19

theorem s_K33_minus_e_p_21 : FcLB (evalCNF [[7, 8], [7, 13], [8, 11], [9, 11], [9, 12], [12, 13]]) 8 :=
  have hn : isNormCNF [[7, 8], [7, 13], [8, 11], [9, 11], [9, 12], [12, 13]] = true := rfl
  have hr0_7 : restrictCNF [[7, 8], [7, 13], [8, 11], [9, 11], [9, 12], [12, 13]] 7 false = [[8], [13], [9, 11], [9, 12]] := rfl
  have hn0_7 : isNormCNF [[8], [13], [9, 11], [9, 12]] = true := rfl
  have hr1_7 : restrictCNF [[7, 8], [7, 13], [8, 11], [9, 11], [9, 12], [12, 13]] 7 true = [[8, 11], [9, 11], [9, 12], [12, 13]] := rfl
  have hr0_8 : restrictCNF [[7, 8], [7, 13], [8, 11], [9, 11], [9, 12], [12, 13]] 8 false = [[7], [11], [9, 12], [12, 13]] := rfl
  have hn0_8 : isNormCNF [[7], [11], [9, 12], [12, 13]] = true := rfl
  have hr1_8 : restrictCNF [[7, 8], [7, 13], [8, 11], [9, 11], [9, 12], [12, 13]] 8 true = [[7, 13], [9, 11], [9, 12], [12, 13]] := rfl
  have hn1_8 : isNormCNF [[7, 13], [9, 11], [9, 12], [12, 13]] = true := rfl
  have hr0_9 : restrictCNF [[7, 8], [7, 13], [8, 11], [9, 11], [9, 12], [12, 13]] 9 false = [[11], [12], [7, 8], [7, 13]] := rfl
  have hn0_9 : isNormCNF [[11], [12], [7, 8], [7, 13]] = true := rfl
  have hr1_9 : restrictCNF [[7, 8], [7, 13], [8, 11], [9, 11], [9, 12], [12, 13]] 9 true = [[7, 8], [7, 13], [8, 11], [12, 13]] := rfl
  have hn1_9 : isNormCNF [[7, 8], [7, 13], [8, 11], [12, 13]] = true := rfl
  have hr0_11 : restrictCNF [[7, 8], [7, 13], [8, 11], [9, 11], [9, 12], [12, 13]] 11 false = [[8], [9], [7, 13], [12, 13]] := rfl
  have hn0_11 : isNormCNF [[8], [9], [7, 13], [12, 13]] = true := rfl
  have hr1_11 : restrictCNF [[7, 8], [7, 13], [8, 11], [9, 11], [9, 12], [12, 13]] 11 true = [[7, 8], [7, 13], [9, 12], [12, 13]] := rfl
  have hn1_11 : isNormCNF [[7, 8], [7, 13], [9, 12], [12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[7, 8], [7, 13], [8, 11], [9, 11], [9, 12], [12, 13]] 12 false = [[9], [13], [7, 8], [8, 11]] := rfl
  have hn0_12 : isNormCNF [[9], [13], [7, 8], [8, 11]] = true := rfl
  have hr1_12 : restrictCNF [[7, 8], [7, 13], [8, 11], [9, 11], [9, 12], [12, 13]] 12 true = [[7, 8], [7, 13], [8, 11], [9, 11]] := rfl
  have hn1_12 : isNormCNF [[7, 8], [7, 13], [8, 11], [9, 11]] = true := rfl
  have hr0_13 : restrictCNF [[7, 8], [7, 13], [8, 11], [9, 11], [9, 12], [12, 13]] 13 false = [[7], [12], [8, 11], [9, 11]] := rfl
  have hn0_13 : isNormCNF [[7], [12], [8, 11], [9, 11]] = true := rfl
  have hr1_13 : restrictCNF [[7, 8], [7, 13], [8, 11], [9, 11], [9, 12], [12, 13]] 13 true = [[7, 8], [8, 11], [9, 11], [9, 12]] := rfl
  have hn1_13 : isNormCNF [[7, 8], [8, 11], [9, 11], [9, 12]] = true := rfl
  cnf_first_gate (vs := [7, 8, 9, 11, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_2 rfl (le_of_ble rfl) s_K33_minus_e_p_3) (fg_km2_d2 hn hn0_7 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_4) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_3) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_3)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_2 rfl (le_of_ble rfl) s_K33_minus_e_p_3) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_5) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_3) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_3)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_2 rfl (le_of_ble rfl) s_K33_minus_e_p_3) (fg_km2_d2 hn hn0_7 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_6) (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_3) (fg_km1_d2 hn hn1_11 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_3)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_2 rfl (le_of_ble rfl) s_K33_minus_e_p_3) (fg_km2_d2 hn hn0_7 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_7) (fg_km1_d2 hn hn0_12 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_3) (fg_km1_d2 hn hn1_12 hr1_7 hr1_12 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_3)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_2 rfl (le_of_ble rfl) s_K33_minus_e_p_3) (fg_km2_d2 hn hn0_7 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_8) (fg_km1_d2 hn hn0_13 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_3) (fg_km1_d2 hn hn1_13 hr1_7 hr1_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_3)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_11 rfl (le_of_ble rfl) s_K33_minus_e_p_4) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_5) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_4) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_4)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_11 rfl (le_of_ble rfl) s_K33_minus_e_p_4) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_6) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_4) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_4)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_11 rfl (le_of_ble rfl) s_K33_minus_e_p_4) (fg_km2_d2 hn hn0_8 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_7) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_4) (fg_km1_d2 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_4)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_11 rfl (le_of_ble rfl) s_K33_minus_e_p_4) (fg_km2_d2 hn hn0_8 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_8) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_4) (fg_km1_d2 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_4)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_14 rfl (le_of_ble rfl) s_K33_minus_e_p_5) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_6) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_5) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_5)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_14 rfl (le_of_ble rfl) s_K33_minus_e_p_5) (fg_km2_d2 hn hn0_9 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_7) (fg_km1_d2 hn hn0_12 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_5) (fg_km1_d2 hn hn1_12 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_5)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_14 rfl (le_of_ble rfl) s_K33_minus_e_p_5) (fg_km2_d2 hn hn0_9 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_8) (fg_km1_d2 hn hn0_13 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_5) (fg_km1_d2 hn hn1_13 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_5)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_17 rfl (le_of_ble rfl) s_K33_minus_e_p_6) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_7) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_6) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_6)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_17 rfl (le_of_ble rfl) s_K33_minus_e_p_6) (fg_km2_d2 hn hn0_11 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_8) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_6) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_6)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_20 rfl (le_of_ble rfl) s_K33_minus_e_p_7) (fg_km2_d2 hn hn0_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_8) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_7) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_7)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_K33_minus_e_p_22 : FcLB (evalCNF [[7, 8], [8, 11], [9, 12], [12, 13], [7, 10, 13], [9, 10, 11]]) 9 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_21

theorem s_K33_minus_e_p_23 : FcLB (evalCNF [[10, 11], [10, 13]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_K33_minus_e_p_24 : FcLB (evalCNF [[12], [10, 11], [10, 13]]) 3 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_23

theorem s_K33_minus_e_p_25 : FcLB (evalCNF [[8], [12], [10, 11], [10, 13]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_24

theorem s_K33_minus_e_p_26 : FcLB (evalCNF [[8, 11], [10, 11], [10, 13], [12, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K33_minus_e_p_27 : FcLB (evalCNF [[6, 12], [10, 11], [10, 13], [12, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K33_minus_e_p_28 : FcLB (evalCNF [[6, 8], [6, 12], [8, 11], [12, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K33_minus_e_p_29 : FcLB (evalCNF [[6, 8], [6, 12], [10, 13], [12, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K33_minus_e_p_30 : FcLB (evalCNF [[6, 8], [8, 11], [10, 11], [10, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K33_minus_e_p_31 : FcLB (evalCNF [[6, 8], [6, 12], [8, 11], [10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K33_minus_e_p_32 : FcLB (evalCNF [[10, 13], [12, 13]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_K33_minus_e_p_33 : FcLB (evalCNF [[11], [10, 13], [12, 13]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_32

theorem s_K33_minus_e_p_34 : FcLB (evalCNF [[6], [11], [10, 13], [12, 13]]) 4 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_33

theorem s_K33_minus_e_p_35 : FcLB (evalCNF [[6, 8], [6, 12]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_K33_minus_e_p_36 : FcLB (evalCNF [[13], [6, 8], [6, 12]]) 3 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_35

theorem s_K33_minus_e_p_37 : FcLB (evalCNF [[11], [13], [6, 8], [6, 12]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_36

theorem s_K33_minus_e_p_38 : FcLB (evalCNF [[6, 12], [12, 13]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_K33_minus_e_p_39 : FcLB (evalCNF [[10], [6, 12], [12, 13]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_38

theorem s_K33_minus_e_p_40 : FcLB (evalCNF [[8], [10], [6, 12], [12, 13]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_39

theorem s_K33_minus_e_p_41 : FcLB (evalCNF [[8, 11], [10, 11]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_K33_minus_e_p_42 : FcLB (evalCNF [[13], [8, 11], [10, 11]]) 3 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_41

theorem s_K33_minus_e_p_43 : FcLB (evalCNF [[6], [13], [8, 11], [10, 11]]) 4 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_42

theorem s_K33_minus_e_p_44 : FcLB (evalCNF [[6, 8], [6, 12], [8, 11], [10, 11], [10, 13], [12, 13]]) 8 :=
  have hn : isNormCNF [[6, 8], [6, 12], [8, 11], [10, 11], [10, 13], [12, 13]] = true := rfl
  have hr0_6 : restrictCNF [[6, 8], [6, 12], [8, 11], [10, 11], [10, 13], [12, 13]] 6 false = [[8], [12], [10, 11], [10, 13]] := rfl
  have hn0_6 : isNormCNF [[8], [12], [10, 11], [10, 13]] = true := rfl
  have hr1_6 : restrictCNF [[6, 8], [6, 12], [8, 11], [10, 11], [10, 13], [12, 13]] 6 true = [[8, 11], [10, 11], [10, 13], [12, 13]] := rfl
  have hr0_8 : restrictCNF [[6, 8], [6, 12], [8, 11], [10, 11], [10, 13], [12, 13]] 8 false = [[6], [11], [10, 13], [12, 13]] := rfl
  have hn0_8 : isNormCNF [[6], [11], [10, 13], [12, 13]] = true := rfl
  have hr1_8 : restrictCNF [[6, 8], [6, 12], [8, 11], [10, 11], [10, 13], [12, 13]] 8 true = [[6, 12], [10, 11], [10, 13], [12, 13]] := rfl
  have hn1_8 : isNormCNF [[6, 12], [10, 11], [10, 13], [12, 13]] = true := rfl
  have hr0_10 : restrictCNF [[6, 8], [6, 12], [8, 11], [10, 11], [10, 13], [12, 13]] 10 false = [[11], [13], [6, 8], [6, 12]] := rfl
  have hn0_10 : isNormCNF [[11], [13], [6, 8], [6, 12]] = true := rfl
  have hr1_10 : restrictCNF [[6, 8], [6, 12], [8, 11], [10, 11], [10, 13], [12, 13]] 10 true = [[6, 8], [6, 12], [8, 11], [12, 13]] := rfl
  have hn1_10 : isNormCNF [[6, 8], [6, 12], [8, 11], [12, 13]] = true := rfl
  have hr0_11 : restrictCNF [[6, 8], [6, 12], [8, 11], [10, 11], [10, 13], [12, 13]] 11 false = [[8], [10], [6, 12], [12, 13]] := rfl
  have hn0_11 : isNormCNF [[8], [10], [6, 12], [12, 13]] = true := rfl
  have hr1_11 : restrictCNF [[6, 8], [6, 12], [8, 11], [10, 11], [10, 13], [12, 13]] 11 true = [[6, 8], [6, 12], [10, 13], [12, 13]] := rfl
  have hn1_11 : isNormCNF [[6, 8], [6, 12], [10, 13], [12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[6, 8], [6, 12], [8, 11], [10, 11], [10, 13], [12, 13]] 12 false = [[6], [13], [8, 11], [10, 11]] := rfl
  have hn0_12 : isNormCNF [[6], [13], [8, 11], [10, 11]] = true := rfl
  have hr1_12 : restrictCNF [[6, 8], [6, 12], [8, 11], [10, 11], [10, 13], [12, 13]] 12 true = [[6, 8], [8, 11], [10, 11], [10, 13]] := rfl
  have hn1_12 : isNormCNF [[6, 8], [8, 11], [10, 11], [10, 13]] = true := rfl
  have hr0_13 : restrictCNF [[6, 8], [6, 12], [8, 11], [10, 11], [10, 13], [12, 13]] 13 false = [[10], [12], [6, 8], [8, 11]] := rfl
  have hn0_13 : isNormCNF [[10], [12], [6, 8], [8, 11]] = true := rfl
  have hr1_13 : restrictCNF [[6, 8], [6, 12], [8, 11], [10, 11], [10, 13], [12, 13]] 13 true = [[6, 8], [6, 12], [8, 11], [10, 11]] := rfl
  have hn1_13 : isNormCNF [[6, 8], [6, 12], [8, 11], [10, 11]] = true := rfl
  cnf_first_gate (vs := [6, 8, 10, 11, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_25 rfl (le_of_ble rfl) s_K33_minus_e_p_26) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_27) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_26) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_26)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_25 rfl (le_of_ble rfl) s_K33_minus_e_p_26) (fg_km2_d2 hn hn0_6 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_28) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_26) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_26)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_25 rfl (le_of_ble rfl) s_K33_minus_e_p_26) (fg_km2_d2 hn hn0_6 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_29) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_26) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_26)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_25 rfl (le_of_ble rfl) s_K33_minus_e_p_26) (fg_km2_d2 hn hn0_6 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_30) (fg_km1_d2 hn hn0_12 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_26) (fg_km1_d2 hn hn1_12 hr1_6 hr1_12 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_26)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_25 rfl (le_of_ble rfl) s_K33_minus_e_p_26) (fg_km2_d2 hn hn0_6 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_31) (fg_km1_d2 hn hn0_13 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_26) (fg_km1_d2 hn hn1_13 hr1_6 hr1_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_26)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_34 rfl (le_of_ble rfl) s_K33_minus_e_p_27) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_28) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_27) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_27)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_34 rfl (le_of_ble rfl) s_K33_minus_e_p_27) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_29) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_27) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_27)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_34 rfl (le_of_ble rfl) s_K33_minus_e_p_27) (fg_km2_d2 hn hn0_8 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_30) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_27) (fg_km1_d2 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_27)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_34 rfl (le_of_ble rfl) s_K33_minus_e_p_27) (fg_km2_d2 hn hn0_8 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_31) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_27) (fg_km1_d2 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_27)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_37 rfl (le_of_ble rfl) s_K33_minus_e_p_28) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_29) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_28) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_28)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_37 rfl (le_of_ble rfl) s_K33_minus_e_p_28) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_30) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_28) (fg_km1_d2 hn hn1_12 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_28)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_37 rfl (le_of_ble rfl) s_K33_minus_e_p_28) (fg_km2_d2 hn hn0_10 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_31) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_28) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_28)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_40 rfl (le_of_ble rfl) s_K33_minus_e_p_29) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_30) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_29) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_29)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_40 rfl (le_of_ble rfl) s_K33_minus_e_p_29) (fg_km2_d2 hn hn0_11 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_31) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_29) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_29)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_43 rfl (le_of_ble rfl) s_K33_minus_e_p_30) (fg_km2_d2 hn hn0_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_31) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_30) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_30)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_K33_minus_e_p_45 : FcLB (evalCNF [[6, 8], [8, 11], [10, 13], [12, 13], [6, 9, 12], [9, 10, 11]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_44

theorem s_K33_minus_e_p_46 : FcLB (evalCNF [[6, 7], [6, 12], [12, 13], [7, 10, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K33_minus_e_p_47 : FcLB (evalCNF [[6, 7], [12, 13], [7, 10, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K33_minus_e_p_48 : FcLB (evalCNF [[6, 7], [12, 13], [6, 9, 12], [7, 10, 13]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K33_minus_e_p_46 s_K33_minus_e_p_47

theorem s_K33_minus_e_p_49 : FcLB (evalCNF [[11], [6, 7], [12, 13], [6, 9, 12], [7, 10, 13]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_48

theorem s_K33_minus_e_p_50 : FcLB (evalCNF [[9, 12], [10, 13], [12, 13], [9, 10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K33_minus_e_p_51 : FcLB (evalCNF [[9, 10], [9, 12], [12, 13]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K33_minus_e_p_52 : FcLB (evalCNF [[9, 12], [12, 13], [9, 10, 11]]) 5 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_51

theorem s_K33_minus_e_p_53 : FcLB (evalCNF [[9, 12], [12, 13], [7, 10, 13], [9, 10, 11]]) 7 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K33_minus_e_p_50 s_K33_minus_e_p_52

theorem s_K33_minus_e_p_54 : FcLB (evalCNF [[12, 13], [6, 9, 12], [7, 10, 13], [9, 10, 11]]) 8 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_53

theorem s_K33_minus_e_p_55 : FcLB (evalCNF [[6, 12], [8, 11], [10, 11], [12, 13], [6, 7, 8], [7, 10, 13]]) 9 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_44

theorem s_K33_minus_e_p_56 : FcLB (evalCNF [[7, 13], [8, 11], [9, 11], [12, 13], [6, 7, 8], [6, 9, 12]]) 9 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_21

theorem s_K33_minus_e_p_57 : FcLB (evalCNF [[9, 10], [9, 12], [12, 13], [7, 10, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K33_minus_e_p_58 : FcLB (evalCNF [[9, 10], [12, 13], [7, 10, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K33_minus_e_p_59 : FcLB (evalCNF [[9, 10], [12, 13], [6, 9, 12], [7, 10, 13]]) 7 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K33_minus_e_p_57 s_K33_minus_e_p_58

theorem s_K33_minus_e_p_60 : FcLB (evalCNF [[8], [9, 10], [12, 13], [6, 9, 12], [7, 10, 13]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_59

theorem s_K33_minus_e_p_61 : FcLB (evalCNF [[12, 13], [6, 7, 8], [6, 9, 12], [7, 10, 13]]) 8 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_48

theorem s_K33_minus_e_p_62 : FcLB (evalCNF [[6, 8], [6, 9], [8, 11], [9, 10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K33_minus_e_p_63 : FcLB (evalCNF [[6, 9], [8, 11], [9, 10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K33_minus_e_p_64 : FcLB (evalCNF [[6, 9], [8, 11], [6, 7, 8], [9, 10, 11]]) 7 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K33_minus_e_p_62 s_K33_minus_e_p_63

theorem s_K33_minus_e_p_65 : FcLB (evalCNF [[13], [6, 9], [8, 11], [6, 7, 8], [9, 10, 11]]) 8 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_64

theorem s_K33_minus_e_p_66 : FcLB (evalCNF [[7, 8], [8, 11], [10, 11], [7, 10, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K33_minus_e_p_67 : FcLB (evalCNF [[7, 8], [7, 10], [8, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K33_minus_e_p_68 : FcLB (evalCNF [[7, 8], [8, 11], [7, 10, 13]]) 5 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_67

theorem s_K33_minus_e_p_69 : FcLB (evalCNF [[7, 8], [8, 11], [7, 10, 13], [9, 10, 11]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K33_minus_e_p_66 s_K33_minus_e_p_68

theorem s_K33_minus_e_p_70 : FcLB (evalCNF [[8, 11], [6, 7, 8], [7, 10, 13], [9, 10, 11]]) 8 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_69

theorem s_K33_minus_e_p_71 : FcLB (evalCNF [[7, 8], [7, 10], [8, 11], [9, 10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K33_minus_e_p_72 : FcLB (evalCNF [[7, 10], [8, 11], [9, 10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K33_minus_e_p_73 : FcLB (evalCNF [[7, 10], [8, 11], [6, 7, 8], [9, 10, 11]]) 7 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K33_minus_e_p_71 s_K33_minus_e_p_72

theorem s_K33_minus_e_p_74 : FcLB (evalCNF [[12], [7, 10], [8, 11], [6, 7, 8], [9, 10, 11]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_73

theorem s_K33_minus_e_p_75 : FcLB (evalCNF [[6, 8], [8, 11], [9, 11], [6, 9, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K33_minus_e_p_76 : FcLB (evalCNF [[6, 8], [6, 9], [8, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K33_minus_e_p_77 : FcLB (evalCNF [[6, 8], [8, 11], [6, 9, 12]]) 5 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_76

theorem s_K33_minus_e_p_78 : FcLB (evalCNF [[6, 8], [8, 11], [6, 9, 12], [9, 10, 11]]) 7 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K33_minus_e_p_75 s_K33_minus_e_p_77

theorem s_K33_minus_e_p_79 : FcLB (evalCNF [[8, 11], [6, 7, 8], [6, 9, 12], [9, 10, 11]]) 8 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_78

theorem s_K33_minus_e_p_80 : FcLB (evalCNF [[8, 11], [12, 13], [6, 7, 8], [6, 9, 12], [7, 10, 13], [9, 10, 11]]) 11 :=
  have hn : isNormCNF [[8, 11], [12, 13], [6, 7, 8], [6, 9, 12], [7, 10, 13], [9, 10, 11]] = true := rfl
  have hr0_6 : restrictCNF [[8, 11], [12, 13], [6, 7, 8], [6, 9, 12], [7, 10, 13], [9, 10, 11]] 6 false = [[7, 8], [8, 11], [9, 12], [12, 13], [7, 10, 13], [9, 10, 11]] := rfl
  have hr1_6 : restrictCNF [[8, 11], [12, 13], [6, 7, 8], [6, 9, 12], [7, 10, 13], [9, 10, 11]] 6 true = [[8, 11], [12, 13], [7, 10, 13], [9, 10, 11]] := rfl
  have hn1_6 : isNormCNF [[8, 11], [12, 13], [7, 10, 13], [9, 10, 11]] = true := rfl
  have hr0_7 : restrictCNF [[8, 11], [12, 13], [6, 7, 8], [6, 9, 12], [7, 10, 13], [9, 10, 11]] 7 false = [[6, 8], [8, 11], [10, 13], [12, 13], [6, 9, 12], [9, 10, 11]] := rfl
  have hn0_7 : isNormCNF [[6, 8], [8, 11], [10, 13], [12, 13], [6, 9, 12], [9, 10, 11]] = true := rfl
  have hr1_7 : restrictCNF [[8, 11], [12, 13], [6, 7, 8], [6, 9, 12], [7, 10, 13], [9, 10, 11]] 7 true = [[8, 11], [12, 13], [6, 9, 12], [9, 10, 11]] := rfl
  have hn1_7 : isNormCNF [[8, 11], [12, 13], [6, 9, 12], [9, 10, 11]] = true := rfl
  have hr0_8 : restrictCNF [[8, 11], [12, 13], [6, 7, 8], [6, 9, 12], [7, 10, 13], [9, 10, 11]] 8 false = [[11], [6, 7], [12, 13], [6, 9, 12], [7, 10, 13]] := rfl
  have hn0_8 : isNormCNF [[11], [6, 7], [12, 13], [6, 9, 12], [7, 10, 13]] = true := rfl
  have hr1_8 : restrictCNF [[8, 11], [12, 13], [6, 7, 8], [6, 9, 12], [7, 10, 13], [9, 10, 11]] 8 true = [[12, 13], [6, 9, 12], [7, 10, 13], [9, 10, 11]] := rfl
  have hn1_8 : isNormCNF [[12, 13], [6, 9, 12], [7, 10, 13], [9, 10, 11]] = true := rfl
  have hr0_9 : restrictCNF [[8, 11], [12, 13], [6, 7, 8], [6, 9, 12], [7, 10, 13], [9, 10, 11]] 9 false = [[6, 12], [8, 11], [10, 11], [12, 13], [6, 7, 8], [7, 10, 13]] := rfl
  have hn0_9 : isNormCNF [[6, 12], [8, 11], [10, 11], [12, 13], [6, 7, 8], [7, 10, 13]] = true := rfl
  have hr1_9 : restrictCNF [[8, 11], [12, 13], [6, 7, 8], [6, 9, 12], [7, 10, 13], [9, 10, 11]] 9 true = [[8, 11], [12, 13], [6, 7, 8], [7, 10, 13]] := rfl
  have hn1_9 : isNormCNF [[8, 11], [12, 13], [6, 7, 8], [7, 10, 13]] = true := rfl
  have hr0_10 : restrictCNF [[8, 11], [12, 13], [6, 7, 8], [6, 9, 12], [7, 10, 13], [9, 10, 11]] 10 false = [[7, 13], [8, 11], [9, 11], [12, 13], [6, 7, 8], [6, 9, 12]] := rfl
  have hn0_10 : isNormCNF [[7, 13], [8, 11], [9, 11], [12, 13], [6, 7, 8], [6, 9, 12]] = true := rfl
  have hr1_10 : restrictCNF [[8, 11], [12, 13], [6, 7, 8], [6, 9, 12], [7, 10, 13], [9, 10, 11]] 10 true = [[8, 11], [12, 13], [6, 7, 8], [6, 9, 12]] := rfl
  have hn1_10 : isNormCNF [[8, 11], [12, 13], [6, 7, 8], [6, 9, 12]] = true := rfl
  have hr0_11 : restrictCNF [[8, 11], [12, 13], [6, 7, 8], [6, 9, 12], [7, 10, 13], [9, 10, 11]] 11 false = [[8], [9, 10], [12, 13], [6, 9, 12], [7, 10, 13]] := rfl
  have hn0_11 : isNormCNF [[8], [9, 10], [12, 13], [6, 9, 12], [7, 10, 13]] = true := rfl
  have hr1_11 : restrictCNF [[8, 11], [12, 13], [6, 7, 8], [6, 9, 12], [7, 10, 13], [9, 10, 11]] 11 true = [[12, 13], [6, 7, 8], [6, 9, 12], [7, 10, 13]] := rfl
  have hn1_11 : isNormCNF [[12, 13], [6, 7, 8], [6, 9, 12], [7, 10, 13]] = true := rfl
  have hr0_12 : restrictCNF [[8, 11], [12, 13], [6, 7, 8], [6, 9, 12], [7, 10, 13], [9, 10, 11]] 12 false = [[13], [6, 9], [8, 11], [6, 7, 8], [9, 10, 11]] := rfl
  have hn0_12 : isNormCNF [[13], [6, 9], [8, 11], [6, 7, 8], [9, 10, 11]] = true := rfl
  have hr1_12 : restrictCNF [[8, 11], [12, 13], [6, 7, 8], [6, 9, 12], [7, 10, 13], [9, 10, 11]] 12 true = [[8, 11], [6, 7, 8], [7, 10, 13], [9, 10, 11]] := rfl
  have hn1_12 : isNormCNF [[8, 11], [6, 7, 8], [7, 10, 13], [9, 10, 11]] = true := rfl
  have hr0_13 : restrictCNF [[8, 11], [12, 13], [6, 7, 8], [6, 9, 12], [7, 10, 13], [9, 10, 11]] 13 false = [[12], [7, 10], [8, 11], [6, 7, 8], [9, 10, 11]] := rfl
  have hn0_13 : isNormCNF [[12], [7, 10], [8, 11], [6, 7, 8], [9, 10, 11]] = true := rfl
  have hr1_13 : restrictCNF [[8, 11], [12, 13], [6, 7, 8], [6, 9, 12], [7, 10, 13], [9, 10, 11]] 13 true = [[8, 11], [6, 7, 8], [6, 9, 12], [9, 10, 11]] := rfl
  have hn1_13 : isNormCNF [[8, 11], [6, 7, 8], [6, 9, 12], [9, 10, 11]] = true := rfl
  cnf_first_gate (vs := [6, 7, 8, 9, 10, 11, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_22) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_22) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_45) (fg_km3 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_22)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_22) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_22) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_49) (fg_km2_d2 hn hn1_6 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_54)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_22) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_22) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_55) (fg_km3 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_22)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_22) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_22) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_56) (fg_km3 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_22)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_22) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_22) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_60) (fg_km2_d2 hn hn1_6 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_61)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_22) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_22) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_65) (fg_km2_d2 hn hn1_6 hr1_6 hr1_12 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_70)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_22) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_22) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_74) (fg_km2_d2 hn hn1_6 hr1_6 hr1_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_79)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_45) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_45) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_49) (fg_km2_d2 hn hn1_7 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_54)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_45) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_45) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_55) (fg_km3 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_45)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_45) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_45) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_56) (fg_km3 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_45)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_45) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_45) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_60) (fg_km2_d2 hn hn1_7 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_61)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_45) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_45) (fg_km2_d2 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_65) (fg_km2_d2 hn hn1_7 hr1_7 hr1_12 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_70)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_45) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_45) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_74) (fg_km2_d2 hn hn1_7 hr1_7 hr1_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_79)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_49) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_49) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_54) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_54)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_49) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_49) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_54) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_54)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_49) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_49) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_54) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_54)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_49) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_49) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_54) (fg_km1_d2 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_54)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_49) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_49) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_54) (fg_km1_d2 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_54)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_55) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_55) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_56) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_55)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_55) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_55) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_60) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_61)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_55) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_55) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_65) (fg_km2_d2 hn hn1_9 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_70)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_55) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_55) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_74) (fg_km2_d2 hn hn1_9 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_79)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_56) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_56) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_60) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_61)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_56) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_56) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_65) (fg_km2_d2 hn hn1_10 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_70)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_56) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_56) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_74) (fg_km2_d2 hn hn1_10 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_79)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_60) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_60) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_61) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_61)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_60) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_60) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_61) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_61)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_65) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_65) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_70) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_70)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K33_minus_e_p_81 : FcLB (evalCNF [[8, 11], [12, 13], [6, 7, 8], [6, 9, 12], [9, 10, 11], [4, 7, 10, 13]]) 12 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_80

theorem s_K33_minus_e_p_82 : FcLB (evalCNF [[8, 11], [12, 13], [6, 7, 8], [9, 10, 11], [3, 6, 9, 12], [4, 7, 10, 13]]) 13 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_81

theorem s_K33_minus_e_p_83 : FcLB (evalCNF [[8, 11], [2, 12, 13], [6, 7, 8], [9, 10, 11], [3, 6, 9, 12], [4, 7, 10, 13]]) 14 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_82

theorem s_K33_minus_e_p_84 : FcLB (evalCNF [[7], [9, 10], [9, 12], [12, 13]]) 5 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_51

theorem s_K33_minus_e_p_85 : FcLB (evalCNF [[9, 10], [10, 13], [12, 13]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K33_minus_e_p_86 : FcLB (evalCNF [[6], [9, 10], [10, 13], [12, 13]]) 5 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_85

theorem s_K33_minus_e_p_87 : FcLB (evalCNF [[9, 10], [12, 13], [6, 9, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K33_minus_e_p_88 : FcLB (evalCNF [[6, 7], [6, 12], [12, 13]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K33_minus_e_p_89 : FcLB (evalCNF [[10], [6, 7], [6, 12], [12, 13]]) 5 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_88

theorem s_K33_minus_e_p_90 : FcLB (evalCNF [[6, 7], [7, 13], [12, 13]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K33_minus_e_p_91 : FcLB (evalCNF [[9], [6, 7], [7, 13], [12, 13]]) 5 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_90

theorem s_K33_minus_e_p_92 : FcLB (evalCNF [[6, 7], [12, 13], [6, 9, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K33_minus_e_p_93 : FcLB (evalCNF [[6, 7], [6, 9], [9, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K33_minus_e_p_94 : FcLB (evalCNF [[13], [6, 7], [6, 9], [9, 10]]) 5 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_93

theorem s_K33_minus_e_p_95 : FcLB (evalCNF [[6, 7], [9, 10], [7, 10, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K33_minus_e_p_96 : FcLB (evalCNF [[6, 7], [9, 10], [12, 13], [6, 9, 12], [7, 10, 13]]) 8 :=
  have hn : isNormCNF [[6, 7], [9, 10], [12, 13], [6, 9, 12], [7, 10, 13]] = true := rfl
  have hr0_6 : restrictCNF [[6, 7], [9, 10], [12, 13], [6, 9, 12], [7, 10, 13]] 6 false = [[7], [9, 10], [9, 12], [12, 13]] := rfl
  have hr1_6 : restrictCNF [[6, 7], [9, 10], [12, 13], [6, 9, 12], [7, 10, 13]] 6 true = [[9, 10], [12, 13], [7, 10, 13]] := rfl
  have hr0_7 : restrictCNF [[6, 7], [9, 10], [12, 13], [6, 9, 12], [7, 10, 13]] 7 false = [[6], [9, 10], [10, 13], [12, 13]] := rfl
  have hn0_7 : isNormCNF [[6], [9, 10], [10, 13], [12, 13]] = true := rfl
  have hr1_7 : restrictCNF [[6, 7], [9, 10], [12, 13], [6, 9, 12], [7, 10, 13]] 7 true = [[9, 10], [12, 13], [6, 9, 12]] := rfl
  have hn1_7 : isNormCNF [[9, 10], [12, 13], [6, 9, 12]] = true := rfl
  have hr0_9 : restrictCNF [[6, 7], [9, 10], [12, 13], [6, 9, 12], [7, 10, 13]] 9 false = [[10], [6, 7], [6, 12], [12, 13]] := rfl
  have hn0_9 : isNormCNF [[10], [6, 7], [6, 12], [12, 13]] = true := rfl
  have hr1_9 : restrictCNF [[6, 7], [9, 10], [12, 13], [6, 9, 12], [7, 10, 13]] 9 true = [[6, 7], [12, 13], [7, 10, 13]] := rfl
  have hn1_9 : isNormCNF [[6, 7], [12, 13], [7, 10, 13]] = true := rfl
  have hr0_10 : restrictCNF [[6, 7], [9, 10], [12, 13], [6, 9, 12], [7, 10, 13]] 10 false = [[9], [6, 7], [7, 13], [12, 13]] := rfl
  have hn0_10 : isNormCNF [[9], [6, 7], [7, 13], [12, 13]] = true := rfl
  have hr1_10 : restrictCNF [[6, 7], [9, 10], [12, 13], [6, 9, 12], [7, 10, 13]] 10 true = [[6, 7], [12, 13], [6, 9, 12]] := rfl
  have hn1_10 : isNormCNF [[6, 7], [12, 13], [6, 9, 12]] = true := rfl
  have hr0_12 : restrictCNF [[6, 7], [9, 10], [12, 13], [6, 9, 12], [7, 10, 13]] 12 false = [[13], [6, 7], [6, 9], [9, 10]] := rfl
  have hn0_12 : isNormCNF [[13], [6, 7], [6, 9], [9, 10]] = true := rfl
  have hr1_12 : restrictCNF [[6, 7], [9, 10], [12, 13], [6, 9, 12], [7, 10, 13]] 12 true = [[6, 7], [9, 10], [7, 10, 13]] := rfl
  have hn1_12 : isNormCNF [[6, 7], [9, 10], [7, 10, 13]] = true := rfl
  have hr0_13 : restrictCNF [[6, 7], [9, 10], [12, 13], [6, 9, 12], [7, 10, 13]] 13 false = [[12], [6, 7], [7, 10], [9, 10]] := rfl
  have hn0_13 : isNormCNF [[12], [6, 7], [7, 10], [9, 10]] = true := rfl
  have hr1_13 : restrictCNF [[6, 7], [9, 10], [12, 13], [6, 9, 12], [7, 10, 13]] 13 true = [[6, 7], [9, 10], [6, 9, 12]] := rfl
  have hn1_13 : isNormCNF [[6, 7], [9, 10], [6, 9, 12]] = true := rfl
  cnf_first_gate (vs := [6, 7, 9, 10, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_84) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_84) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_58) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_58)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_84) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_84) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_58) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_58)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_84) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_84) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_58) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_58)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_84) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_84) (fg_km1_d2 hn hn0_12 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_58) (fg_km1_d2 hn hn1_12 hr1_6 hr1_12 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_58)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_84) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_84) (fg_km1_d2 hn hn0_13 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_58) (fg_km1_d2 hn hn1_13 hr1_6 hr1_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_58)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_86) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_86) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_87) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_87)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_86) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_86) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_87) (fg_km1_d2 hn hn1_10 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_87)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_86) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_86) (fg_km1_d2 hn hn0_12 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_87) (fg_km1_d2 hn hn1_12 hr1_7 hr1_12 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_87)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_86) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_86) (fg_km1_d2 hn hn0_13 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_87) (fg_km1_d2 hn hn1_13 hr1_7 hr1_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_87)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_89) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_89) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_47) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_47)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_89) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_89) (fg_km1_d2 hn hn0_12 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_47) (fg_km1_d2 hn hn1_12 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_47)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_89) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_89) (fg_km1_d2 hn hn0_13 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_47) (fg_km1_d2 hn hn1_13 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_47)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_91) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_91) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_92) (fg_km1_d2 hn hn1_12 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_92)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_91) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_91) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_92) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_92)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_94) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_94) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_95) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_95)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_K33_minus_e_p_97 : FcLB (evalCNF [[6, 7], [12, 13], [6, 9, 12], [7, 10, 13], [9, 10, 11]]) 9 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_96

theorem s_K33_minus_e_p_98 : FcLB (evalCNF [[12, 13], [6, 7, 8], [6, 9, 12], [7, 10, 13], [9, 10, 11]]) 10 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_97

theorem s_K33_minus_e_p_99 : FcLB (evalCNF [[12, 13], [6, 7, 8], [6, 9, 12], [9, 10, 11], [4, 7, 10, 13]]) 11 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_98

theorem s_K33_minus_e_p_100 : FcLB (evalCNF [[12, 13], [6, 7, 8], [9, 10, 11], [3, 6, 9, 12], [4, 7, 10, 13]]) 12 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_99

theorem s_K33_minus_e_p_101 : FcLB (evalCNF [[6, 7], [6, 9], [7, 10], [9, 10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K33_minus_e_p_102 : FcLB (evalCNF [[6, 9], [7, 10], [9, 10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K33_minus_e_p_103 : FcLB (evalCNF [[6, 9], [7, 10], [6, 7, 8], [9, 10, 11]]) 7 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K33_minus_e_p_101 s_K33_minus_e_p_102

theorem s_K33_minus_e_p_104 : FcLB (evalCNF [[6, 9], [4, 7, 10], [6, 7, 8], [9, 10, 11]]) 8 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_103

theorem s_K33_minus_e_p_105 : FcLB (evalCNF [[3, 6, 9], [4, 7, 10], [6, 7, 8], [9, 10, 11]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_104

theorem s_K33_minus_e_p_106 : FcLB (evalCNF [[3, 6, 9], [6, 7, 8], [9, 10, 11], [4, 7, 10, 13]]) 10 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_105

theorem s_K33_minus_e_p_107 : FcLB (evalCNF [[6, 7, 8], [9, 10, 11], [3, 6, 9, 12], [4, 7, 10, 13]]) 11 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_106

theorem s_K33_minus_e_p_108 : FcLB (evalCNF [[6, 7], [6, 9], [9, 10], [7, 10, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K33_minus_e_p_109 : FcLB (evalCNF [[2, 13], [6, 7], [6, 9], [9, 10], [7, 10, 13]]) 7 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K33_minus_e_p_94 s_K33_minus_e_p_108

theorem s_K33_minus_e_p_110 : FcLB (evalCNF [[2, 13], [9, 10], [7, 10, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K33_minus_e_p_111 : FcLB (evalCNF [[9]]) 0 :=
  cnf_triv [[9]]

theorem s_K33_minus_e_p_112 : FcLB (evalCNF [[9, 10]]) 1 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_111

theorem s_K33_minus_e_p_113 : FcLB (evalCNF [[6], [9, 10]]) 2 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_112

theorem s_K33_minus_e_p_114 : FcLB (evalCNF [[6, 7], [9, 10]]) 3 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_113

theorem s_K33_minus_e_p_115 : FcLB (evalCNF [[13], [6, 7], [9, 10]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_114

theorem s_K33_minus_e_p_116 : FcLB (evalCNF [[2]]) 0 :=
  cnf_triv [[2]]

theorem s_K33_minus_e_p_117 : FcLB (evalCNF [[2, 13]]) 1 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_116

theorem s_K33_minus_e_p_118 : FcLB (evalCNF [[9], [2, 13]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_117

theorem s_K33_minus_e_p_119 : FcLB (evalCNF [[2, 13], [9, 10]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_118

theorem s_K33_minus_e_p_120 : FcLB (evalCNF [[7], [2, 13], [9, 10]]) 4 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_119

theorem s_K33_minus_e_p_121 : FcLB (evalCNF [[13], [9, 10]]) 2 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_112

theorem s_K33_minus_e_p_122 : FcLB (evalCNF [[7], [13], [9, 10]]) 3 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_121

theorem s_K33_minus_e_p_123 : FcLB (evalCNF [[2, 13], [6, 7], [9, 10], [7, 10, 13]]) 7 :=
  cnf_f1_pair_cc (v1 := 2) (v2 := 6) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_K33_minus_e_p_95 s_K33_minus_e_p_110 s_K33_minus_e_p_115 s_K33_minus_e_p_120 s_K33_minus_e_p_122

theorem s_K33_minus_e_p_124 : FcLB (evalCNF [[2, 13], [6, 7], [9, 10], [3, 6, 9], [7, 10, 13]]) 9 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K33_minus_e_p_109 s_K33_minus_e_p_123

theorem s_K33_minus_e_p_125 : FcLB (evalCNF [[2, 13], [6, 7], [3, 6, 9], [7, 10, 13], [9, 10, 11]]) 10 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_124

theorem s_K33_minus_e_p_126 : FcLB (evalCNF [[2, 13], [3, 6, 9], [6, 7, 8], [7, 10, 13], [9, 10, 11]]) 11 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_125

theorem s_K33_minus_e_p_127 : FcLB (evalCNF [[2, 13], [3, 6, 9], [6, 7, 8], [9, 10, 11], [4, 7, 10, 13]]) 12 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_126

theorem s_K33_minus_e_p_128 : FcLB (evalCNF [[6, 7], [7, 10], [9, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K33_minus_e_p_129 : FcLB (evalCNF [[12], [6, 7], [7, 10], [9, 10]]) 5 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_128

theorem s_K33_minus_e_p_130 : FcLB (evalCNF [[6, 7], [7, 10], [9, 10], [6, 9, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K33_minus_e_p_131 : FcLB (evalCNF [[2, 12], [6, 7], [7, 10], [9, 10], [6, 9, 12]]) 7 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K33_minus_e_p_129 s_K33_minus_e_p_130

theorem s_K33_minus_e_p_132 : FcLB (evalCNF [[6, 7], [9, 10], [6, 9, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K33_minus_e_p_133 : FcLB (evalCNF [[2, 12], [9, 10], [6, 9, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K33_minus_e_p_134 : FcLB (evalCNF [[12], [6, 7], [9, 10]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_114

theorem s_K33_minus_e_p_135 : FcLB (evalCNF [[2]]) 0 :=
  cnf_triv [[2]]

theorem s_K33_minus_e_p_136 : FcLB (evalCNF [[2, 12]]) 1 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_135

theorem s_K33_minus_e_p_137 : FcLB (evalCNF [[9], [2, 12]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_136

theorem s_K33_minus_e_p_138 : FcLB (evalCNF [[2, 12], [9, 10]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_137

theorem s_K33_minus_e_p_139 : FcLB (evalCNF [[6], [2, 12], [9, 10]]) 4 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_138

theorem s_K33_minus_e_p_140 : FcLB (evalCNF [[12], [9, 10]]) 2 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_112

theorem s_K33_minus_e_p_141 : FcLB (evalCNF [[6], [12], [9, 10]]) 3 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_140

theorem s_K33_minus_e_p_142 : FcLB (evalCNF [[2, 12], [6, 7], [9, 10], [6, 9, 12]]) 7 :=
  cnf_f1_pair_cc (v1 := 2) (v2 := 7) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_K33_minus_e_p_132 s_K33_minus_e_p_133 s_K33_minus_e_p_134 s_K33_minus_e_p_139 s_K33_minus_e_p_141

theorem s_K33_minus_e_p_143 : FcLB (evalCNF [[2, 12], [6, 7], [9, 10], [4, 7, 10], [6, 9, 12]]) 9 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K33_minus_e_p_131 s_K33_minus_e_p_142

theorem s_K33_minus_e_p_144 : FcLB (evalCNF [[2, 12], [6, 7], [4, 7, 10], [6, 9, 12], [9, 10, 11]]) 10 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_143

theorem s_K33_minus_e_p_145 : FcLB (evalCNF [[2, 12], [4, 7, 10], [6, 7, 8], [6, 9, 12], [9, 10, 11]]) 11 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_144

theorem s_K33_minus_e_p_146 : FcLB (evalCNF [[2, 12], [4, 7, 10], [6, 7, 8], [9, 10, 11], [3, 6, 9, 12]]) 12 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_145

theorem s_K33_minus_e_p_147 : FcLB (evalCNF [[2, 12, 13], [6, 7, 8], [6, 9, 12], [9, 10, 11], [4, 7, 10, 13]]) 12 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_99

theorem s_K33_minus_e_p_148 : FcLB (evalCNF [[2, 13], [6, 7], [9, 10], [4, 7, 10, 13]]) 8 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_123

theorem s_K33_minus_e_p_149 : FcLB (evalCNF [[6, 7], [9, 10], [2, 12, 13], [4, 7, 10, 13]]) 9 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_148

theorem s_K33_minus_e_p_150 : FcLB (evalCNF [[6, 7], [2, 12, 13], [9, 10, 11], [4, 7, 10, 13]]) 10 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_149

theorem s_K33_minus_e_p_151 : FcLB (evalCNF [[2, 12, 13], [6, 7, 8], [9, 10, 11], [4, 7, 10, 13]]) 11 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_150

theorem s_K33_minus_e_p_152 : FcLB (evalCNF [[7, 8], [9, 10], [9, 12], [12, 13], [7, 10, 13]]) 7 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K33_minus_e_p_84 s_K33_minus_e_p_57

theorem s_K33_minus_e_p_153 : FcLB (evalCNF [[7, 8], [12, 13], [7, 10, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K33_minus_e_p_154 : FcLB (evalCNF [[12]]) 0 :=
  cnf_triv [[12]]

theorem s_K33_minus_e_p_155 : FcLB (evalCNF [[12, 13]]) 1 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_154

theorem s_K33_minus_e_p_156 : FcLB (evalCNF [[9], [12, 13]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_155

theorem s_K33_minus_e_p_157 : FcLB (evalCNF [[9, 10], [12, 13]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_156

theorem s_K33_minus_e_p_158 : FcLB (evalCNF [[7], [9, 10], [12, 13]]) 4 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_157

theorem s_K33_minus_e_p_159 : FcLB (evalCNF [[7], [12, 13]]) 2 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_155

theorem s_K33_minus_e_p_160 : FcLB (evalCNF [[7, 8], [12, 13]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_159

theorem s_K33_minus_e_p_161 : FcLB (evalCNF [[10], [7, 8], [12, 13]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_160

theorem s_K33_minus_e_p_162 : FcLB (evalCNF [[10], [12, 13]]) 2 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_155

theorem s_K33_minus_e_p_163 : FcLB (evalCNF [[7], [10], [12, 13]]) 3 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_162

theorem s_K33_minus_e_p_164 : FcLB (evalCNF [[7, 8], [9, 10], [12, 13], [7, 10, 13]]) 7 :=
  cnf_f1_pair_cc (v1 := 8) (v2 := 9) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_K33_minus_e_p_58 s_K33_minus_e_p_153 s_K33_minus_e_p_158 s_K33_minus_e_p_161 s_K33_minus_e_p_163

theorem s_K33_minus_e_p_165 : FcLB (evalCNF [[7, 8], [9, 10], [12, 13], [3, 9, 12], [7, 10, 13]]) 9 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K33_minus_e_p_152 s_K33_minus_e_p_164

theorem s_K33_minus_e_p_166 : FcLB (evalCNF [[7, 8], [12, 13], [3, 9, 12], [7, 10, 13], [9, 10, 11]]) 10 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_165

theorem s_K33_minus_e_p_167 : FcLB (evalCNF [[7, 8], [12, 13], [3, 9, 12], [9, 10, 11], [4, 7, 10, 13]]) 11 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_166

theorem s_K33_minus_e_p_168 : FcLB (evalCNF [[7, 8], [2, 12, 13], [3, 9, 12], [9, 10, 11], [4, 7, 10, 13]]) 12 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_167

theorem s_K33_minus_e_p_169 : FcLB (evalCNF [[6, 7], [6, 12], [10, 11], [12, 13], [7, 10, 13]]) 7 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K33_minus_e_p_89 s_K33_minus_e_p_46

theorem s_K33_minus_e_p_170 : FcLB (evalCNF [[10, 11], [12, 13], [7, 10, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K33_minus_e_p_171 : FcLB (evalCNF [[10, 11], [12, 13]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_162

theorem s_K33_minus_e_p_172 : FcLB (evalCNF [[7], [10, 11], [12, 13]]) 4 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_171

theorem s_K33_minus_e_p_173 : FcLB (evalCNF [[6], [12, 13]]) 2 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_155

theorem s_K33_minus_e_p_174 : FcLB (evalCNF [[6, 7], [12, 13]]) 3 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_173

theorem s_K33_minus_e_p_175 : FcLB (evalCNF [[10], [6, 7], [12, 13]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_174

theorem s_K33_minus_e_p_176 : FcLB (evalCNF [[6, 7], [10, 11], [12, 13], [7, 10, 13]]) 7 :=
  cnf_f1_pair_cc (v1 := 6) (v2 := 11) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_K33_minus_e_p_170 s_K33_minus_e_p_47 s_K33_minus_e_p_172 s_K33_minus_e_p_175 s_K33_minus_e_p_163

theorem s_K33_minus_e_p_177 : FcLB (evalCNF [[6, 7], [10, 11], [12, 13], [3, 6, 12], [7, 10, 13]]) 9 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K33_minus_e_p_169 s_K33_minus_e_p_176

theorem s_K33_minus_e_p_178 : FcLB (evalCNF [[10, 11], [12, 13], [3, 6, 12], [6, 7, 8], [7, 10, 13]]) 10 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_177

theorem s_K33_minus_e_p_179 : FcLB (evalCNF [[10, 11], [12, 13], [3, 6, 12], [6, 7, 8], [4, 7, 10, 13]]) 11 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_178

theorem s_K33_minus_e_p_180 : FcLB (evalCNF [[10, 11], [2, 12, 13], [3, 6, 12], [6, 7, 8], [4, 7, 10, 13]]) 12 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_179

theorem s_K33_minus_e_p_181 : FcLB (evalCNF [[12, 13], [6, 7, 8], [7, 10, 13], [9, 10, 11], [3, 6, 9, 12]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_98

theorem s_K33_minus_e_p_182 : FcLB (evalCNF [[2, 12, 13], [6, 7, 8], [7, 10, 13], [9, 10, 11], [3, 6, 9, 12]]) 12 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_181

theorem s_K33_minus_e_p_183 : FcLB (evalCNF [[2, 12], [6, 7], [9, 10], [3, 6, 9, 12]]) 8 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_142

theorem s_K33_minus_e_p_184 : FcLB (evalCNF [[6, 7], [9, 10], [2, 12, 13], [3, 6, 9, 12]]) 9 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_183

theorem s_K33_minus_e_p_185 : FcLB (evalCNF [[6, 7], [2, 12, 13], [9, 10, 11], [3, 6, 9, 12]]) 10 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_184

theorem s_K33_minus_e_p_186 : FcLB (evalCNF [[2, 12, 13], [6, 7, 8], [9, 10, 11], [3, 6, 9, 12]]) 11 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_185

theorem s_K33_minus_e_p_187 : FcLB (evalCNF [[9, 10], [10, 13], [12, 13], [6, 9, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K33_minus_e_p_188 : FcLB (evalCNF [[6, 8], [9, 10], [10, 13], [12, 13], [6, 9, 12]]) 7 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K33_minus_e_p_86 s_K33_minus_e_p_187

theorem s_K33_minus_e_p_189 : FcLB (evalCNF [[6, 8], [12, 13], [6, 9, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K33_minus_e_p_190 : FcLB (evalCNF [[6], [9, 10], [12, 13]]) 4 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_157

theorem s_K33_minus_e_p_191 : FcLB (evalCNF [[6, 8], [12, 13]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_173

theorem s_K33_minus_e_p_192 : FcLB (evalCNF [[9], [6, 8], [12, 13]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_191

theorem s_K33_minus_e_p_193 : FcLB (evalCNF [[6], [9], [12, 13]]) 3 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_156

theorem s_K33_minus_e_p_194 : FcLB (evalCNF [[6, 8], [9, 10], [12, 13], [6, 9, 12]]) 7 :=
  cnf_f1_pair_cc (v1 := 8) (v2 := 10) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_K33_minus_e_p_87 s_K33_minus_e_p_189 s_K33_minus_e_p_190 s_K33_minus_e_p_192 s_K33_minus_e_p_193

theorem s_K33_minus_e_p_195 : FcLB (evalCNF [[6, 8], [9, 10], [12, 13], [4, 10, 13], [6, 9, 12]]) 9 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K33_minus_e_p_188 s_K33_minus_e_p_194

theorem s_K33_minus_e_p_196 : FcLB (evalCNF [[6, 8], [12, 13], [4, 10, 13], [6, 9, 12], [9, 10, 11]]) 10 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_195

theorem s_K33_minus_e_p_197 : FcLB (evalCNF [[6, 8], [12, 13], [4, 10, 13], [9, 10, 11], [3, 6, 9, 12]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_196

theorem s_K33_minus_e_p_198 : FcLB (evalCNF [[6, 8], [2, 12, 13], [4, 10, 13], [9, 10, 11], [3, 6, 9, 12]]) 12 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_197

theorem s_K33_minus_e_p_199 : FcLB (evalCNF [[6, 7], [7, 13], [12, 13], [6, 9, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K33_minus_e_p_200 : FcLB (evalCNF [[6, 7], [7, 13], [9, 11], [12, 13], [6, 9, 12]]) 7 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K33_minus_e_p_91 s_K33_minus_e_p_199

theorem s_K33_minus_e_p_201 : FcLB (evalCNF [[9, 11], [12, 13], [6, 9, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K33_minus_e_p_202 : FcLB (evalCNF [[9, 11], [12, 13]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_156

theorem s_K33_minus_e_p_203 : FcLB (evalCNF [[6], [9, 11], [12, 13]]) 4 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_202

theorem s_K33_minus_e_p_204 : FcLB (evalCNF [[9], [6, 7], [12, 13]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_174

theorem s_K33_minus_e_p_205 : FcLB (evalCNF [[6, 7], [9, 11], [12, 13], [6, 9, 12]]) 7 :=
  cnf_f1_pair_cc (v1 := 7) (v2 := 11) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_K33_minus_e_p_201 s_K33_minus_e_p_92 s_K33_minus_e_p_203 s_K33_minus_e_p_204 s_K33_minus_e_p_193

theorem s_K33_minus_e_p_206 : FcLB (evalCNF [[6, 7], [9, 11], [12, 13], [4, 7, 13], [6, 9, 12]]) 9 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K33_minus_e_p_200 s_K33_minus_e_p_205

theorem s_K33_minus_e_p_207 : FcLB (evalCNF [[9, 11], [12, 13], [4, 7, 13], [6, 7, 8], [6, 9, 12]]) 10 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_206

theorem s_K33_minus_e_p_208 : FcLB (evalCNF [[9, 11], [12, 13], [4, 7, 13], [6, 7, 8], [3, 6, 9, 12]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_207

theorem s_K33_minus_e_p_209 : FcLB (evalCNF [[9, 11], [2, 12, 13], [4, 7, 13], [6, 7, 8], [3, 6, 9, 12]]) 12 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_208

theorem s_K33_minus_e_p_210 : FcLB (evalCNF [[6, 7], [12, 13], [6, 9, 12], [9, 10, 11], [4, 7, 10, 13]]) 10 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_97

theorem s_K33_minus_e_p_211 : FcLB (evalCNF [[6, 7], [12, 13], [9, 10, 11], [3, 6, 9, 12], [4, 7, 10, 13]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_210

theorem s_K33_minus_e_p_212 : FcLB (evalCNF [[6, 7], [2, 12, 13], [9, 10, 11], [3, 6, 9, 12], [4, 7, 10, 13]]) 12 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_211

theorem s_K33_minus_e_p_213 : FcLB (evalCNF [[9, 10], [12, 13], [6, 7, 8], [6, 9, 12], [7, 10, 13]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_96

theorem s_K33_minus_e_p_214 : FcLB (evalCNF [[9, 10], [12, 13], [6, 7, 8], [6, 9, 12], [4, 7, 10, 13]]) 10 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_213

theorem s_K33_minus_e_p_215 : FcLB (evalCNF [[9, 10], [12, 13], [6, 7, 8], [3, 6, 9, 12], [4, 7, 10, 13]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_214

theorem s_K33_minus_e_p_216 : FcLB (evalCNF [[9, 10], [2, 12, 13], [6, 7, 8], [3, 6, 9, 12], [4, 7, 10, 13]]) 12 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_215

theorem s_K33_minus_e_p_217 : FcLB (evalCNF [[6, 12], [7, 13], [12, 13], [6, 7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K33_minus_e_p_218 : FcLB (evalCNF [[6, 12], [12, 13], [6, 7, 8]]) 5 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_88

theorem s_K33_minus_e_p_219 : FcLB (evalCNF [[6, 12], [12, 13], [4, 7, 13], [6, 7, 8]]) 7 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K33_minus_e_p_217 s_K33_minus_e_p_218

theorem s_K33_minus_e_p_220 : FcLB (evalCNF [[12, 13], [3, 6, 12], [4, 7, 13], [6, 7, 8]]) 8 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_219

theorem s_K33_minus_e_p_221 : FcLB (evalCNF [[2, 12, 13], [3, 6, 12], [4, 7, 13], [6, 7, 8]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_220

theorem s_K33_minus_e_p_222 : FcLB (evalCNF [[2, 12, 13], [3, 6, 12], [6, 7, 8], [4, 7, 10, 13]]) 10 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_221

theorem s_K33_minus_e_p_223 : FcLB (evalCNF [[2, 12, 13], [6, 7, 8], [3, 6, 9, 12], [4, 7, 10, 13]]) 11 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_222

theorem s_K33_minus_e_p_224 : FcLB (evalCNF [[9, 12], [12, 13], [4, 10, 13], [9, 10, 11]]) 7 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K33_minus_e_p_50 s_K33_minus_e_p_52

theorem s_K33_minus_e_p_225 : FcLB (evalCNF [[12, 13], [3, 9, 12], [4, 10, 13], [9, 10, 11]]) 8 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_224

theorem s_K33_minus_e_p_226 : FcLB (evalCNF [[2, 12, 13], [3, 9, 12], [4, 10, 13], [9, 10, 11]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_225

theorem s_K33_minus_e_p_227 : FcLB (evalCNF [[2, 12, 13], [3, 9, 12], [9, 10, 11], [4, 7, 10, 13]]) 10 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_226

theorem s_K33_minus_e_p_228 : FcLB (evalCNF [[2, 12, 13], [9, 10, 11], [3, 6, 9, 12], [4, 7, 10, 13]]) 11 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_227

theorem s_K33_minus_e_p_229 : FcLB (evalCNF [[2, 12, 13], [6, 7, 8], [9, 10, 11], [3, 6, 9, 12], [4, 7, 10, 13]]) 14 :=
  have hn : isNormCNF [[2, 12, 13], [6, 7, 8], [9, 10, 11], [3, 6, 9, 12], [4, 7, 10, 13]] = true := rfl
  have hr0_2 : restrictCNF [[2, 12, 13], [6, 7, 8], [9, 10, 11], [3, 6, 9, 12], [4, 7, 10, 13]] 2 false = [[12, 13], [6, 7, 8], [9, 10, 11], [3, 6, 9, 12], [4, 7, 10, 13]] := rfl
  have hr1_2 : restrictCNF [[2, 12, 13], [6, 7, 8], [9, 10, 11], [3, 6, 9, 12], [4, 7, 10, 13]] 2 true = [[6, 7, 8], [9, 10, 11], [3, 6, 9, 12], [4, 7, 10, 13]] := rfl
  have hn1_2 : isNormCNF [[6, 7, 8], [9, 10, 11], [3, 6, 9, 12], [4, 7, 10, 13]] = true := rfl
  have hr0_3 : restrictCNF [[2, 12, 13], [6, 7, 8], [9, 10, 11], [3, 6, 9, 12], [4, 7, 10, 13]] 3 false = [[2, 12, 13], [6, 7, 8], [6, 9, 12], [9, 10, 11], [4, 7, 10, 13]] := rfl
  have hn0_3 : isNormCNF [[2, 12, 13], [6, 7, 8], [6, 9, 12], [9, 10, 11], [4, 7, 10, 13]] = true := rfl
  have hr1_3 : restrictCNF [[2, 12, 13], [6, 7, 8], [9, 10, 11], [3, 6, 9, 12], [4, 7, 10, 13]] 3 true = [[2, 12, 13], [6, 7, 8], [9, 10, 11], [4, 7, 10, 13]] := rfl
  have hn1_3 : isNormCNF [[2, 12, 13], [6, 7, 8], [9, 10, 11], [4, 7, 10, 13]] = true := rfl
  have hr0_4 : restrictCNF [[2, 12, 13], [6, 7, 8], [9, 10, 11], [3, 6, 9, 12], [4, 7, 10, 13]] 4 false = [[2, 12, 13], [6, 7, 8], [7, 10, 13], [9, 10, 11], [3, 6, 9, 12]] := rfl
  have hn0_4 : isNormCNF [[2, 12, 13], [6, 7, 8], [7, 10, 13], [9, 10, 11], [3, 6, 9, 12]] = true := rfl
  have hr1_4 : restrictCNF [[2, 12, 13], [6, 7, 8], [9, 10, 11], [3, 6, 9, 12], [4, 7, 10, 13]] 4 true = [[2, 12, 13], [6, 7, 8], [9, 10, 11], [3, 6, 9, 12]] := rfl
  have hn1_4 : isNormCNF [[2, 12, 13], [6, 7, 8], [9, 10, 11], [3, 6, 9, 12]] = true := rfl
  have hr0_6 : restrictCNF [[2, 12, 13], [6, 7, 8], [9, 10, 11], [3, 6, 9, 12], [4, 7, 10, 13]] 6 false = [[7, 8], [2, 12, 13], [3, 9, 12], [9, 10, 11], [4, 7, 10, 13]] := rfl
  have hn0_6 : isNormCNF [[7, 8], [2, 12, 13], [3, 9, 12], [9, 10, 11], [4, 7, 10, 13]] = true := rfl
  have hr1_6 : restrictCNF [[2, 12, 13], [6, 7, 8], [9, 10, 11], [3, 6, 9, 12], [4, 7, 10, 13]] 6 true = [[2, 12, 13], [9, 10, 11], [4, 7, 10, 13]] := rfl
  have hn1_6 : isNormCNF [[2, 12, 13], [9, 10, 11], [4, 7, 10, 13]] = true := rfl
  have hr0_7 : restrictCNF [[2, 12, 13], [6, 7, 8], [9, 10, 11], [3, 6, 9, 12], [4, 7, 10, 13]] 7 false = [[6, 8], [2, 12, 13], [4, 10, 13], [9, 10, 11], [3, 6, 9, 12]] := rfl
  have hn0_7 : isNormCNF [[6, 8], [2, 12, 13], [4, 10, 13], [9, 10, 11], [3, 6, 9, 12]] = true := rfl
  have hr1_7 : restrictCNF [[2, 12, 13], [6, 7, 8], [9, 10, 11], [3, 6, 9, 12], [4, 7, 10, 13]] 7 true = [[2, 12, 13], [9, 10, 11], [3, 6, 9, 12]] := rfl
  have hn1_7 : isNormCNF [[2, 12, 13], [9, 10, 11], [3, 6, 9, 12]] = true := rfl
  have hr0_8 : restrictCNF [[2, 12, 13], [6, 7, 8], [9, 10, 11], [3, 6, 9, 12], [4, 7, 10, 13]] 8 false = [[6, 7], [2, 12, 13], [9, 10, 11], [3, 6, 9, 12], [4, 7, 10, 13]] := rfl
  have hn0_8 : isNormCNF [[6, 7], [2, 12, 13], [9, 10, 11], [3, 6, 9, 12], [4, 7, 10, 13]] = true := rfl
  have hr1_8 : restrictCNF [[2, 12, 13], [6, 7, 8], [9, 10, 11], [3, 6, 9, 12], [4, 7, 10, 13]] 8 true = [[2, 12, 13], [9, 10, 11], [3, 6, 9, 12], [4, 7, 10, 13]] := rfl
  have hn1_8 : isNormCNF [[2, 12, 13], [9, 10, 11], [3, 6, 9, 12], [4, 7, 10, 13]] = true := rfl
  have hr0_9 : restrictCNF [[2, 12, 13], [6, 7, 8], [9, 10, 11], [3, 6, 9, 12], [4, 7, 10, 13]] 9 false = [[10, 11], [2, 12, 13], [3, 6, 12], [6, 7, 8], [4, 7, 10, 13]] := rfl
  have hn0_9 : isNormCNF [[10, 11], [2, 12, 13], [3, 6, 12], [6, 7, 8], [4, 7, 10, 13]] = true := rfl
  have hr1_9 : restrictCNF [[2, 12, 13], [6, 7, 8], [9, 10, 11], [3, 6, 9, 12], [4, 7, 10, 13]] 9 true = [[2, 12, 13], [6, 7, 8], [4, 7, 10, 13]] := rfl
  have hn1_9 : isNormCNF [[2, 12, 13], [6, 7, 8], [4, 7, 10, 13]] = true := rfl
  have hr0_10 : restrictCNF [[2, 12, 13], [6, 7, 8], [9, 10, 11], [3, 6, 9, 12], [4, 7, 10, 13]] 10 false = [[9, 11], [2, 12, 13], [4, 7, 13], [6, 7, 8], [3, 6, 9, 12]] := rfl
  have hn0_10 : isNormCNF [[9, 11], [2, 12, 13], [4, 7, 13], [6, 7, 8], [3, 6, 9, 12]] = true := rfl
  have hr1_10 : restrictCNF [[2, 12, 13], [6, 7, 8], [9, 10, 11], [3, 6, 9, 12], [4, 7, 10, 13]] 10 true = [[2, 12, 13], [6, 7, 8], [3, 6, 9, 12]] := rfl
  have hn1_10 : isNormCNF [[2, 12, 13], [6, 7, 8], [3, 6, 9, 12]] = true := rfl
  have hr0_11 : restrictCNF [[2, 12, 13], [6, 7, 8], [9, 10, 11], [3, 6, 9, 12], [4, 7, 10, 13]] 11 false = [[9, 10], [2, 12, 13], [6, 7, 8], [3, 6, 9, 12], [4, 7, 10, 13]] := rfl
  have hn0_11 : isNormCNF [[9, 10], [2, 12, 13], [6, 7, 8], [3, 6, 9, 12], [4, 7, 10, 13]] = true := rfl
  have hr1_11 : restrictCNF [[2, 12, 13], [6, 7, 8], [9, 10, 11], [3, 6, 9, 12], [4, 7, 10, 13]] 11 true = [[2, 12, 13], [6, 7, 8], [3, 6, 9, 12], [4, 7, 10, 13]] := rfl
  have hn1_11 : isNormCNF [[2, 12, 13], [6, 7, 8], [3, 6, 9, 12], [4, 7, 10, 13]] = true := rfl
  have hr0_12 : restrictCNF [[2, 12, 13], [6, 7, 8], [9, 10, 11], [3, 6, 9, 12], [4, 7, 10, 13]] 12 false = [[2, 13], [3, 6, 9], [6, 7, 8], [9, 10, 11], [4, 7, 10, 13]] := rfl
  have hn0_12 : isNormCNF [[2, 13], [3, 6, 9], [6, 7, 8], [9, 10, 11], [4, 7, 10, 13]] = true := rfl
  have hr1_12 : restrictCNF [[2, 12, 13], [6, 7, 8], [9, 10, 11], [3, 6, 9, 12], [4, 7, 10, 13]] 12 true = [[6, 7, 8], [9, 10, 11], [4, 7, 10, 13]] := rfl
  have hn1_12 : isNormCNF [[6, 7, 8], [9, 10, 11], [4, 7, 10, 13]] = true := rfl
  have hr0_13 : restrictCNF [[2, 12, 13], [6, 7, 8], [9, 10, 11], [3, 6, 9, 12], [4, 7, 10, 13]] 13 false = [[2, 12], [4, 7, 10], [6, 7, 8], [9, 10, 11], [3, 6, 9, 12]] := rfl
  have hn0_13 : isNormCNF [[2, 12], [4, 7, 10], [6, 7, 8], [9, 10, 11], [3, 6, 9, 12]] = true := rfl
  have hr1_13 : restrictCNF [[2, 12, 13], [6, 7, 8], [9, 10, 11], [3, 6, 9, 12], [4, 7, 10, 13]] 13 true = [[6, 7, 8], [9, 10, 11], [3, 6, 9, 12]] := rfl
  have hn1_13 : isNormCNF [[6, 7, 8], [9, 10, 11], [3, 6, 9, 12]] = true := rfl
  cnf_first_gate (vs := [2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_100) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_100) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_107) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_107)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_100) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_100) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_107) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_107)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_100) (fg_km1_d2 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_100) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_107) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_107)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_100) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_100) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_107) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_107)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_100) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_100) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_107) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_107)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_100) (fg_km1_d2 hn hn1_9 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_100) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_107) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_107)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_100) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_100) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_107) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_107)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_100) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_100) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_107) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_107)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_100) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K33_minus_e_p_100) (fg_km1_d2 hn hn0_12 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_107) (fg_km4 hn hn1_2 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_127)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_100) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K33_minus_e_p_100) (fg_km1_d2 hn hn0_13 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_107) (fg_km4 hn hn1_2 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_146)) forall_mem_nil)))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_147) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_147) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_151) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_151)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_147) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K33_minus_e_p_147) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_151) (fg_km4 hn hn1_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_168)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_147) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_147) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_151) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_151)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_147) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_147) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_151) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_151)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_147) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K33_minus_e_p_147) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_151) (fg_km4 hn hn1_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_180)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_147) (fg_km1_d2 hn hn1_10 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_147) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_151) (fg_km1_d2 hn hn1_10 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_151)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_147) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_147) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_151) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_151)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_147) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K33_minus_e_p_147) (fg_km1_d2 hn hn0_12 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_151) (fg_km4 hn hn1_3 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_127)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_147) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_147) (fg_km1_d2 hn hn0_13 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_151) (fg_km1_d2 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_151)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_182) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_182) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_186) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_186)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_182) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K33_minus_e_p_182) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_186) (fg_km4 hn hn1_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_198)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_182) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_182) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_186) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_186)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_182) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_182) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_186) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_186)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_182) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K33_minus_e_p_182) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_186) (fg_km4 hn hn1_4 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_209)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_182) (fg_km1_d2 hn hn1_11 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_182) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_186) (fg_km1_d2 hn hn1_11 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_186)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_182) (fg_km1_d2 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_182) (fg_km1_d2 hn hn0_12 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_186) (fg_km1_d2 hn hn1_12 hr1_4 hr1_12 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_186)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_182) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K33_minus_e_p_182) (fg_km1_d2 hn hn0_13 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_186) (fg_km4 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_146)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_168) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_168) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_198) (fg_km3 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_168)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_168) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_168) (fg_km2_d1 hn hr0_8 rfl (le_of_ble rfl) s_K33_minus_e_p_212) (fg_km3 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_168)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_168) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_168) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_180) (fg_km3 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_168)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_168) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_168) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_209) (fg_km3 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_168)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_168) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_168) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_216) (fg_km2_d2 hn hn1_6 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_223)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_168) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_168) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_127) (fg_km3 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_168)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_168) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_168) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_146) (fg_km3 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_168)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_198) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_198) (fg_km2_d1 hn hr0_8 rfl (le_of_ble rfl) s_K33_minus_e_p_212) (fg_km3 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_198)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_198) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_198) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_180) (fg_km3 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_198)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_198) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_198) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_209) (fg_km3 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_198)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_198) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_198) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_216) (fg_km2_d2 hn hn1_7 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_223)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_198) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_198) (fg_km2_d2 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_127) (fg_km3 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_198)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_198) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_198) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_146) (fg_km3 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_198)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_212) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_212) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_228) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_228)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_212) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_212) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_228) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_228)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_212) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_212) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_228) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_228)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_212) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_212) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_228) (fg_km1_d2 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_228)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_212) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_212) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_228) (fg_km1_d2 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_228)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_180) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_180) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_209) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_180)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_180) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_180) (fg_km2_d1 hn hr0_11 rfl (le_of_ble rfl) s_K33_minus_e_p_216) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_180)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_180) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_180) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_127) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_180)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_180) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_180) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_146) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_180)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_209) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_209) (fg_km2_d1 hn hr0_11 rfl (le_of_ble rfl) s_K33_minus_e_p_216) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_209)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_209) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_209) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_127) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_209)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_209) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_209) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_146) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_209)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_216) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_216) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_223) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_223)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_216) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_216) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_223) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_223)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_127) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_127) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_146) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K33_minus_e_p_127)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K33_minus_e_p_230 : FcLB (evalCNF [[2, 12, 13], [5, 8, 11], [6, 7, 8], [9, 10, 11], [3, 6, 9, 12], [4, 7, 10, 13]]) 16 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K33_minus_e_p_83 s_K33_minus_e_p_229

theorem s_K33_minus_e_p_231 : FcLB (evalCNF [[2, 12, 13], [5, 8, 11], [6, 7, 8], [1, 9, 10, 11], [3, 6, 9, 12], [4, 7, 10, 13]]) 17 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_230

theorem s_K33_minus_e_p_232 : FcLB (evalCNF [[2, 12, 13], [5, 8, 11], [0, 6, 7, 8], [1, 9, 10, 11], [3, 6, 9, 12], [4, 7, 10, 13]]) 18 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K33_minus_e_p_231

theorem cert_K33_minus_e_p : FcLB (evalCNF [[2, 12, 13], [5, 8, 11], [0, 6, 7, 8], [1, 9, 10, 11], [3, 6, 9, 12], [4, 7, 10, 13]]) 18 :=
  s_K33_minus_e_p_232

end FcKernel.Certs
