import FcKernel.CertHelpers

namespace FcKernel.Certs

theorem s_K4_minus_e_p_0 : FcLB (evalCNF [[5, 6], [5, 7], [6, 8], [7, 8]]) 3 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_K4_minus_e_p_1 : FcLB (evalCNF [[6]]) 0 :=
  cnf_triv [[6]]

theorem s_K4_minus_e_p_2 : FcLB (evalCNF [[6, 8]]) 1 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K4_minus_e_p_1

theorem s_K4_minus_e_p_3 : FcLB (evalCNF [[5], [6, 8]]) 2 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K4_minus_e_p_2

theorem s_K4_minus_e_p_4 : FcLB (evalCNF [[5, 7], [6, 8]]) 3 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K4_minus_e_p_3

theorem s_K4_minus_e_p_5 : FcLB (evalCNF [[4, 6], [6, 8]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_K4_minus_e_p_6 : FcLB (evalCNF [[7], [4, 6], [6, 8]]) 3 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K4_minus_e_p_5

theorem s_K4_minus_e_p_7 : FcLB (evalCNF [[4, 8], [6, 8]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_K4_minus_e_p_8 : FcLB (evalCNF [[6, 8], [4, 7, 8]]) 3 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K4_minus_e_p_7

theorem s_K4_minus_e_p_9 : FcLB (evalCNF [[4, 5], [5, 7]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_K4_minus_e_p_10 : FcLB (evalCNF [[8], [4, 5], [5, 7]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K4_minus_e_p_9

theorem s_K4_minus_e_p_11 : FcLB (evalCNF [[4, 7], [5, 7]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_K4_minus_e_p_12 : FcLB (evalCNF [[5, 7], [4, 7, 8]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K4_minus_e_p_11

theorem s_K4_minus_e_p_13 : FcLB (evalCNF [[5], [4, 8], [6, 8]]) 3 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K4_minus_e_p_7

theorem s_K4_minus_e_p_14 : FcLB (evalCNF [[6, 8], [4, 5, 6]]) 3 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K4_minus_e_p_5

theorem s_K4_minus_e_p_15 : FcLB (evalCNF [[5, 7], [6, 8], [4, 5, 6], [4, 7, 8]]) 6 :=
  have hn : isNormCNF [[5, 7], [6, 8], [4, 5, 6], [4, 7, 8]] = true := rfl
  have hr0_4 : restrictCNF [[5, 7], [6, 8], [4, 5, 6], [4, 7, 8]] 4 false = [[5, 6], [5, 7], [6, 8], [7, 8]] := rfl
  have hr1_4 : restrictCNF [[5, 7], [6, 8], [4, 5, 6], [4, 7, 8]] 4 true = [[5, 7], [6, 8]] := rfl
  have hr0_5 : restrictCNF [[5, 7], [6, 8], [4, 5, 6], [4, 7, 8]] 5 false = [[7], [4, 6], [6, 8]] := rfl
  have hn0_5 : isNormCNF [[7], [4, 6], [6, 8]] = true := rfl
  have hr1_5 : restrictCNF [[5, 7], [6, 8], [4, 5, 6], [4, 7, 8]] 5 true = [[6, 8], [4, 7, 8]] := rfl
  have hn1_5 : isNormCNF [[6, 8], [4, 7, 8]] = true := rfl
  have hr0_6 : restrictCNF [[5, 7], [6, 8], [4, 5, 6], [4, 7, 8]] 6 false = [[8], [4, 5], [5, 7]] := rfl
  have hn0_6 : isNormCNF [[8], [4, 5], [5, 7]] = true := rfl
  have hr1_6 : restrictCNF [[5, 7], [6, 8], [4, 5, 6], [4, 7, 8]] 6 true = [[5, 7], [4, 7, 8]] := rfl
  have hn1_6 : isNormCNF [[5, 7], [4, 7, 8]] = true := rfl
  have hr0_7 : restrictCNF [[5, 7], [6, 8], [4, 5, 6], [4, 7, 8]] 7 false = [[5], [4, 8], [6, 8]] := rfl
  have hn0_7 : isNormCNF [[5], [4, 8], [6, 8]] = true := rfl
  have hr1_7 : restrictCNF [[5, 7], [6, 8], [4, 5, 6], [4, 7, 8]] 7 true = [[6, 8], [4, 5, 6]] := rfl
  have hn1_7 : isNormCNF [[6, 8], [4, 5, 6]] = true := rfl
  have hr0_8 : restrictCNF [[5, 7], [6, 8], [4, 5, 6], [4, 7, 8]] 8 false = [[6], [4, 7], [5, 7]] := rfl
  have hn0_8 : isNormCNF [[6], [4, 7], [5, 7]] = true := rfl
  have hr1_8 : restrictCNF [[5, 7], [6, 8], [4, 5, 6], [4, 7, 8]] 8 true = [[5, 7], [4, 5, 6]] := rfl
  have hn1_8 : isNormCNF [[5, 7], [4, 5, 6]] = true := rfl
  cnf_first_gate (vs := [4, 5, 6, 7, 8]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_K4_minus_e_p_0) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_K4_minus_e_p_0) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_K4_minus_e_p_4) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_K4_minus_e_p_4)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_K4_minus_e_p_0) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_K4_minus_e_p_0) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_K4_minus_e_p_4) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_K4_minus_e_p_4)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_K4_minus_e_p_0) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_K4_minus_e_p_0) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_K4_minus_e_p_4) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_K4_minus_e_p_4)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_K4_minus_e_p_0) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_K4_minus_e_p_0) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_K4_minus_e_p_4) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_K4_minus_e_p_4)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_K4_minus_e_p_6) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_K4_minus_e_p_6) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_K4_minus_e_p_8) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_K4_minus_e_p_8)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_K4_minus_e_p_6) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_K4_minus_e_p_6) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_K4_minus_e_p_8) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_K4_minus_e_p_8)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_K4_minus_e_p_6) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K4_minus_e_p_6) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_K4_minus_e_p_8) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_K4_minus_e_p_8)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_K4_minus_e_p_10) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_K4_minus_e_p_10) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_K4_minus_e_p_12) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_K4_minus_e_p_12)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_K4_minus_e_p_10) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_K4_minus_e_p_10) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_K4_minus_e_p_12) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_K4_minus_e_p_12)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_K4_minus_e_p_13) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K4_minus_e_p_13) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_K4_minus_e_p_14) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_K4_minus_e_p_14)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_K4_minus_e_p_16 : FcLB (evalCNF [[7]]) 0 :=
  cnf_triv [[7]]

theorem s_K4_minus_e_p_17 : FcLB (evalCNF [[5], [7]]) 1 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K4_minus_e_p_16

theorem s_K4_minus_e_p_18 : FcLB (evalCNF [[5]]) 0 :=
  cnf_triv [[5]]

theorem s_K4_minus_e_p_19 : FcLB (evalCNF [[5, 7]]) 1 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K4_minus_e_p_18

theorem s_K4_minus_e_p_20 : FcLB (evalCNF [[7]]) 0 :=
  cnf_triv [[7]]

theorem s_K4_minus_e_p_21 : FcLB (evalCNF [[4], [7]]) 1 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K4_minus_e_p_20

theorem s_K4_minus_e_p_22 : FcLB (evalCNF [[4]]) 0 :=
  cnf_triv [[4]]

theorem s_K4_minus_e_p_23 : FcLB (evalCNF [[4, 7]]) 1 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K4_minus_e_p_22

theorem s_K4_minus_e_p_24 : FcLB (evalCNF [[4, 5], [4, 7], [5, 7]]) 4 :=
  have hn : isNormCNF [[4, 5], [4, 7], [5, 7]] = true := rfl
  have hr0_4 : restrictCNF [[4, 5], [4, 7], [5, 7]] 4 false = [[5], [7]] := rfl
  have hr1_4 : restrictCNF [[4, 5], [4, 7], [5, 7]] 4 true = [[5, 7]] := rfl
  have hr0_5 : restrictCNF [[4, 5], [4, 7], [5, 7]] 5 false = [[4], [7]] := rfl
  have hn0_5 : isNormCNF [[4], [7]] = true := rfl
  have hr1_5 : restrictCNF [[4, 5], [4, 7], [5, 7]] 5 true = [[4, 7]] := rfl
  have hn1_5 : isNormCNF [[4, 7]] = true := rfl
  have hr0_7 : restrictCNF [[4, 5], [4, 7], [5, 7]] 7 false = [[4], [5]] := rfl
  have hn0_7 : isNormCNF [[4], [5]] = true := rfl
  have hr1_7 : restrictCNF [[4, 5], [4, 7], [5, 7]] 7 true = [[4, 5]] := rfl
  have hn1_7 : isNormCNF [[4, 5]] = true := rfl
  cnf_first_gate (vs := [4, 5, 7]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_K4_minus_e_p_17) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_K4_minus_e_p_17) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_K4_minus_e_p_19) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_K4_minus_e_p_19)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_K4_minus_e_p_17) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_K4_minus_e_p_17) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_K4_minus_e_p_19) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_K4_minus_e_p_19)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_K4_minus_e_p_21) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_K4_minus_e_p_21) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_K4_minus_e_p_23) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_K4_minus_e_p_23)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩

theorem s_K4_minus_e_p_25 : FcLB (evalCNF [[4, 5], [5, 7], [4, 7, 8]]) 5 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K4_minus_e_p_24

theorem s_K4_minus_e_p_26 : FcLB (evalCNF [[5, 7], [4, 5, 6], [4, 7, 8]]) 6 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K4_minus_e_p_25

theorem s_K4_minus_e_p_27 : FcLB (evalCNF [[5, 7], [3, 6, 8], [4, 5, 6], [4, 7, 8]]) 8 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K4_minus_e_p_15 s_K4_minus_e_p_26

theorem s_K4_minus_e_p_28 : FcLB (evalCNF [[2, 5, 7], [3, 6, 8], [4, 5, 6], [4, 7, 8]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K4_minus_e_p_27

theorem s_K4_minus_e_p_29 : FcLB (evalCNF [[2, 5, 7], [3, 6, 8], [4, 5, 6], [1, 4, 7, 8]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K4_minus_e_p_28

theorem s_K4_minus_e_p_30 : FcLB (evalCNF [[2, 5, 7], [3, 6, 8], [0, 4, 5, 6], [1, 4, 7, 8]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K4_minus_e_p_29

theorem cert_K4_minus_e_p : FcLB (evalCNF [[2, 5, 7], [3, 6, 8], [0, 4, 5, 6], [1, 4, 7, 8]]) 11 :=
  s_K4_minus_e_p_30

end FcKernel.Certs
