import FcKernel.CertHelpers

namespace FcKernel.Certs

theorem s_COVER_K23_0 : FcLB (evalCNF [[1, 2], [1, 4], [2, 5]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_K23_1 : FcLB (evalCNF [[3], [1, 2], [1, 4], [2, 5]]) 5 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K23_0

theorem s_COVER_K23_2 : FcLB (evalCNF [[1, 4], [2, 5], [3, 4, 5]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_K23_3 : FcLB (evalCNF [[0, 2], [0, 3], [2, 5]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_K23_4 : FcLB (evalCNF [[4], [0, 2], [0, 3], [2, 5]]) 5 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K23_3

theorem s_COVER_K23_5 : FcLB (evalCNF [[0, 3], [2, 5], [3, 4, 5]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_K23_6 : FcLB (evalCNF [[0, 1], [0, 3], [1, 4]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_K23_7 : FcLB (evalCNF [[5], [0, 1], [0, 3], [1, 4]]) 5 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K23_6

theorem s_COVER_K23_8 : FcLB (evalCNF [[0, 3], [1, 4], [3, 4, 5]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_K23_9 : FcLB (evalCNF [[1, 4], [2, 5], [4, 5]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_K23_10 : FcLB (evalCNF [[0], [1, 4], [2, 5], [4, 5]]) 5 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K23_9

theorem s_COVER_K23_11 : FcLB (evalCNF [[1, 4], [2, 5], [0, 1, 2]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_K23_12 : FcLB (evalCNF [[0, 3], [2, 5], [3, 5]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_K23_13 : FcLB (evalCNF [[1], [0, 3], [2, 5], [3, 5]]) 5 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_K23_12

theorem s_COVER_K23_14 : FcLB (evalCNF [[0, 3], [2, 5], [0, 1, 2]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_K23_15 : FcLB (evalCNF [[0, 3], [1, 4], [2, 5], [0, 1, 2], [3, 4, 5]]) 8 :=
  have hn : isNormCNF [[0, 3], [1, 4], [2, 5], [0, 1, 2], [3, 4, 5]] = true := rfl
  have hr0_0 : restrictCNF [[0, 3], [1, 4], [2, 5], [0, 1, 2], [3, 4, 5]] 0 false = [[3], [1, 2], [1, 4], [2, 5]] := rfl
  have hr1_0 : restrictCNF [[0, 3], [1, 4], [2, 5], [0, 1, 2], [3, 4, 5]] 0 true = [[1, 4], [2, 5], [3, 4, 5]] := rfl
  have hr0_1 : restrictCNF [[0, 3], [1, 4], [2, 5], [0, 1, 2], [3, 4, 5]] 1 false = [[4], [0, 2], [0, 3], [2, 5]] := rfl
  have hn0_1 : isNormCNF [[4], [0, 2], [0, 3], [2, 5]] = true := rfl
  have hr1_1 : restrictCNF [[0, 3], [1, 4], [2, 5], [0, 1, 2], [3, 4, 5]] 1 true = [[0, 3], [2, 5], [3, 4, 5]] := rfl
  have hn1_1 : isNormCNF [[0, 3], [2, 5], [3, 4, 5]] = true := rfl
  have hr0_2 : restrictCNF [[0, 3], [1, 4], [2, 5], [0, 1, 2], [3, 4, 5]] 2 false = [[5], [0, 1], [0, 3], [1, 4]] := rfl
  have hn0_2 : isNormCNF [[5], [0, 1], [0, 3], [1, 4]] = true := rfl
  have hr1_2 : restrictCNF [[0, 3], [1, 4], [2, 5], [0, 1, 2], [3, 4, 5]] 2 true = [[0, 3], [1, 4], [3, 4, 5]] := rfl
  have hn1_2 : isNormCNF [[0, 3], [1, 4], [3, 4, 5]] = true := rfl
  have hr0_3 : restrictCNF [[0, 3], [1, 4], [2, 5], [0, 1, 2], [3, 4, 5]] 3 false = [[0], [1, 4], [2, 5], [4, 5]] := rfl
  have hn0_3 : isNormCNF [[0], [1, 4], [2, 5], [4, 5]] = true := rfl
  have hr1_3 : restrictCNF [[0, 3], [1, 4], [2, 5], [0, 1, 2], [3, 4, 5]] 3 true = [[1, 4], [2, 5], [0, 1, 2]] := rfl
  have hn1_3 : isNormCNF [[1, 4], [2, 5], [0, 1, 2]] = true := rfl
  have hr0_4 : restrictCNF [[0, 3], [1, 4], [2, 5], [0, 1, 2], [3, 4, 5]] 4 false = [[1], [0, 3], [2, 5], [3, 5]] := rfl
  have hn0_4 : isNormCNF [[1], [0, 3], [2, 5], [3, 5]] = true := rfl
  have hr1_4 : restrictCNF [[0, 3], [1, 4], [2, 5], [0, 1, 2], [3, 4, 5]] 4 true = [[0, 3], [2, 5], [0, 1, 2]] := rfl
  have hn1_4 : isNormCNF [[0, 3], [2, 5], [0, 1, 2]] = true := rfl
  have hr0_5 : restrictCNF [[0, 3], [1, 4], [2, 5], [0, 1, 2], [3, 4, 5]] 5 false = [[2], [0, 3], [1, 4], [3, 4]] := rfl
  have hn0_5 : isNormCNF [[2], [0, 3], [1, 4], [3, 4]] = true := rfl
  have hr1_5 : restrictCNF [[0, 3], [1, 4], [2, 5], [0, 1, 2], [3, 4, 5]] 5 true = [[0, 3], [1, 4], [0, 1, 2]] := rfl
  have hn1_5 : isNormCNF [[0, 3], [1, 4], [0, 1, 2]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 4, 5]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_K23_1) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_K23_1) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_K23_2) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_K23_2)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_K23_1) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_K23_1) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_K23_2) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_K23_2)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_K23_1) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_K23_1) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_K23_2) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_K23_2)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_K23_1) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_K23_1) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_K23_2) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_K23_2)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K23_1) (fg_km1_d2 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K23_1) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K23_2) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K23_2)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_K23_4) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_K23_4) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_K23_5) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_K23_5)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_K23_4) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_K23_4) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_K23_5) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_K23_5)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_K23_4) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_K23_4) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_K23_5) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_K23_5)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K23_4) (fg_km1_d2 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K23_4) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K23_5) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K23_5)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_K23_7) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_K23_7) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_K23_8) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_K23_8)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_K23_7) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_K23_7) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_K23_8) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_K23_8)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K23_7) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K23_7) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K23_8) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K23_8)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_K23_10) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_K23_10) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_K23_11) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_K23_11)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K23_10) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K23_10) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K23_11) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K23_11)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K23_13) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K23_13) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_K23_14) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_K23_14)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem cert_COVER_K23 : FcLB (evalCNF [[0, 3], [1, 4], [2, 5], [0, 1, 2], [3, 4, 5]]) 8 :=
  s_COVER_K23_15

end FcKernel.Certs
