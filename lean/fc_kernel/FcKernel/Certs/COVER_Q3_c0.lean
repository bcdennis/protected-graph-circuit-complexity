import FcKernel.CertHelpers

namespace FcKernel.Certs

theorem s_COVER_Q3_0 : FcLB (evalCNF [[6, 11], [10, 11]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_1 : FcLB (evalCNF [[5], [6, 11], [10, 11]]) 3 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_0

theorem s_COVER_Q3_2 : FcLB (evalCNF [[4], [5], [6, 11], [10, 11]]) 4 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1

theorem s_COVER_Q3_3 : FcLB (evalCNF [[4, 10], [5, 6], [6, 11], [10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_4 : FcLB (evalCNF [[3, 5], [5, 6], [6, 11], [10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_5 : FcLB (evalCNF [[3, 4], [4, 10], [6, 11], [10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_6 : FcLB (evalCNF [[3, 4], [3, 5], [4, 10], [10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_7 : FcLB (evalCNF [[3, 4], [3, 5], [5, 6], [6, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_8 : FcLB (evalCNF [[3, 4], [3, 5], [4, 10], [5, 6]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_9 : FcLB (evalCNF [[5, 6], [6, 11]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_10 : FcLB (evalCNF [[10], [5, 6], [6, 11]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_9

theorem s_COVER_Q3_11 : FcLB (evalCNF [[3], [10], [5, 6], [6, 11]]) 4 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_10

theorem s_COVER_Q3_12 : FcLB (evalCNF [[4, 10], [10, 11]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_13 : FcLB (evalCNF [[6], [4, 10], [10, 11]]) 3 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_12

theorem s_COVER_Q3_14 : FcLB (evalCNF [[3], [6], [4, 10], [10, 11]]) 4 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_13

theorem s_COVER_Q3_15 : FcLB (evalCNF [[3, 4], [4, 10]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_16 : FcLB (evalCNF [[11], [3, 4], [4, 10]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_15

theorem s_COVER_Q3_17 : FcLB (evalCNF [[5], [11], [3, 4], [4, 10]]) 4 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_16

theorem s_COVER_Q3_18 : FcLB (evalCNF [[3, 5], [5, 6]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_19 : FcLB (evalCNF [[11], [3, 5], [5, 6]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_18

theorem s_COVER_Q3_20 : FcLB (evalCNF [[4], [11], [3, 5], [5, 6]]) 4 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19

theorem s_COVER_Q3_21 : FcLB (evalCNF [[3, 4], [3, 5], [4, 10], [5, 6], [6, 11], [10, 11]]) 8 :=
  have hn : isNormCNF [[3, 4], [3, 5], [4, 10], [5, 6], [6, 11], [10, 11]] = true := rfl
  have hr0_3 : restrictCNF [[3, 4], [3, 5], [4, 10], [5, 6], [6, 11], [10, 11]] 3 false = [[4], [5], [6, 11], [10, 11]] := rfl
  have hn0_3 : isNormCNF [[4], [5], [6, 11], [10, 11]] = true := rfl
  have hr1_3 : restrictCNF [[3, 4], [3, 5], [4, 10], [5, 6], [6, 11], [10, 11]] 3 true = [[4, 10], [5, 6], [6, 11], [10, 11]] := rfl
  have hr0_4 : restrictCNF [[3, 4], [3, 5], [4, 10], [5, 6], [6, 11], [10, 11]] 4 false = [[3], [10], [5, 6], [6, 11]] := rfl
  have hn0_4 : isNormCNF [[3], [10], [5, 6], [6, 11]] = true := rfl
  have hr1_4 : restrictCNF [[3, 4], [3, 5], [4, 10], [5, 6], [6, 11], [10, 11]] 4 true = [[3, 5], [5, 6], [6, 11], [10, 11]] := rfl
  have hn1_4 : isNormCNF [[3, 5], [5, 6], [6, 11], [10, 11]] = true := rfl
  have hr0_5 : restrictCNF [[3, 4], [3, 5], [4, 10], [5, 6], [6, 11], [10, 11]] 5 false = [[3], [6], [4, 10], [10, 11]] := rfl
  have hn0_5 : isNormCNF [[3], [6], [4, 10], [10, 11]] = true := rfl
  have hr1_5 : restrictCNF [[3, 4], [3, 5], [4, 10], [5, 6], [6, 11], [10, 11]] 5 true = [[3, 4], [4, 10], [6, 11], [10, 11]] := rfl
  have hn1_5 : isNormCNF [[3, 4], [4, 10], [6, 11], [10, 11]] = true := rfl
  have hr0_6 : restrictCNF [[3, 4], [3, 5], [4, 10], [5, 6], [6, 11], [10, 11]] 6 false = [[5], [11], [3, 4], [4, 10]] := rfl
  have hn0_6 : isNormCNF [[5], [11], [3, 4], [4, 10]] = true := rfl
  have hr1_6 : restrictCNF [[3, 4], [3, 5], [4, 10], [5, 6], [6, 11], [10, 11]] 6 true = [[3, 4], [3, 5], [4, 10], [10, 11]] := rfl
  have hn1_6 : isNormCNF [[3, 4], [3, 5], [4, 10], [10, 11]] = true := rfl
  have hr0_10 : restrictCNF [[3, 4], [3, 5], [4, 10], [5, 6], [6, 11], [10, 11]] 10 false = [[4], [11], [3, 5], [5, 6]] := rfl
  have hn0_10 : isNormCNF [[4], [11], [3, 5], [5, 6]] = true := rfl
  have hr1_10 : restrictCNF [[3, 4], [3, 5], [4, 10], [5, 6], [6, 11], [10, 11]] 10 true = [[3, 4], [3, 5], [5, 6], [6, 11]] := rfl
  have hn1_10 : isNormCNF [[3, 4], [3, 5], [5, 6], [6, 11]] = true := rfl
  have hr0_11 : restrictCNF [[3, 4], [3, 5], [4, 10], [5, 6], [6, 11], [10, 11]] 11 false = [[6], [10], [3, 4], [3, 5]] := rfl
  have hn0_11 : isNormCNF [[6], [10], [3, 4], [3, 5]] = true := rfl
  have hr1_11 : restrictCNF [[3, 4], [3, 5], [4, 10], [5, 6], [6, 11], [10, 11]] 11 true = [[3, 4], [3, 5], [4, 10], [5, 6]] := rfl
  have hn1_11 : isNormCNF [[3, 4], [3, 5], [4, 10], [5, 6]] = true := rfl
  cnf_first_gate (vs := [3, 4, 5, 6, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_2 rfl (le_of_ble rfl) s_COVER_Q3_3) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_4) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_3) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_3)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_2 rfl (le_of_ble rfl) s_COVER_Q3_3) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_5) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_3) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_3)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_2 rfl (le_of_ble rfl) s_COVER_Q3_3) (fg_km2_d2 hn hn0_3 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_6) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_3) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_3)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_2 rfl (le_of_ble rfl) s_COVER_Q3_3) (fg_km2_d2 hn hn0_3 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_7) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_3) (fg_km1_d2 hn hn1_10 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_3)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_3 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_2 rfl (le_of_ble rfl) s_COVER_Q3_3) (fg_km2_d2 hn hn0_3 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_8) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_3) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_3)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_11 rfl (le_of_ble rfl) s_COVER_Q3_4) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_5) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_4) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_4)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_11 rfl (le_of_ble rfl) s_COVER_Q3_4) (fg_km2_d2 hn hn0_4 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_6) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_4) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_4)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_4 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_11 rfl (le_of_ble rfl) s_COVER_Q3_4) (fg_km2_d2 hn hn0_4 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_7) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_4) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_4)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_11 rfl (le_of_ble rfl) s_COVER_Q3_4) (fg_km2_d2 hn hn0_4 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_8) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_4) (fg_km1_d2 hn hn1_11 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_4)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_14 rfl (le_of_ble rfl) s_COVER_Q3_5) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_6) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_5) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_5)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_14 rfl (le_of_ble rfl) s_COVER_Q3_5) (fg_km2_d2 hn hn0_5 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_7) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_5) (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_5)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_14 rfl (le_of_ble rfl) s_COVER_Q3_5) (fg_km2_d2 hn hn0_5 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_8) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_5) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_5)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_17 rfl (le_of_ble rfl) s_COVER_Q3_6) (fg_km2_d2 hn hn0_6 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_7) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_6) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_6)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_17 rfl (le_of_ble rfl) s_COVER_Q3_6) (fg_km2_d2 hn hn0_6 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_8) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_6) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_6)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_20 rfl (le_of_ble rfl) s_COVER_Q3_7) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_8) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_7) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_7)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_COVER_Q3_22 : FcLB (evalCNF [[3, 4], [3, 5], [4, 10], [5, 6], [10, 11], [6, 9, 11]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_21

theorem s_COVER_Q3_23 : FcLB (evalCNF [[3, 4], [4, 10], [5, 6], [3, 5, 7], [6, 9, 11], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_22

theorem s_COVER_Q3_24 : FcLB (evalCNF [[5, 6], [6, 11], [7, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_25 : FcLB (evalCNF [[3], [5, 6], [6, 11], [7, 11]]) 5 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_24

theorem s_COVER_Q3_26 : FcLB (evalCNF [[5, 6], [6, 11], [7, 11], [3, 5, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_27 : FcLB (evalCNF [[3, 4], [5, 6], [6, 11], [7, 11], [3, 5, 7]]) 7 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_25 s_COVER_Q3_26

theorem s_COVER_Q3_28 : FcLB (evalCNF [[5, 6], [7, 11], [3, 5, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_29 : FcLB (evalCNF [[3, 4], [7, 11], [3, 5, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_30 : FcLB (evalCNF [[7]]) 0 :=
  cnf_triv [[7]]

theorem s_COVER_Q3_31 : FcLB (evalCNF [[7, 11]]) 1 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_30

theorem s_COVER_Q3_32 : FcLB (evalCNF [[5], [7, 11]]) 2 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_31

theorem s_COVER_Q3_33 : FcLB (evalCNF [[5, 6], [7, 11]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_32

theorem s_COVER_Q3_34 : FcLB (evalCNF [[3], [5, 6], [7, 11]]) 4 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_33

theorem s_COVER_Q3_35 : FcLB (evalCNF [[3], [7, 11]]) 2 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_31

theorem s_COVER_Q3_36 : FcLB (evalCNF [[3, 4], [7, 11]]) 3 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_35

theorem s_COVER_Q3_37 : FcLB (evalCNF [[5], [3, 4], [7, 11]]) 4 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_36

theorem s_COVER_Q3_38 : FcLB (evalCNF [[3], [5], [7, 11]]) 3 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_32

theorem s_COVER_Q3_39 : FcLB (evalCNF [[3, 4], [5, 6], [7, 11], [3, 5, 7]]) 7 :=
  cnf_f1_pair_cc (v1 := 4) (v2 := 6) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_28 s_COVER_Q3_29 s_COVER_Q3_34 s_COVER_Q3_37 s_COVER_Q3_38

theorem s_COVER_Q3_40 : FcLB (evalCNF [[3, 4], [5, 6], [7, 11], [3, 5, 7], [6, 9, 11]]) 9 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_27 s_COVER_Q3_39

theorem s_COVER_Q3_41 : FcLB (evalCNF [[3, 4], [5, 6], [3, 5, 7], [6, 9, 11], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_40

theorem s_COVER_Q3_42 : FcLB (evalCNF [[3, 4], [5, 6], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 12 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_23 s_COVER_Q3_41

theorem s_COVER_Q3_43 : FcLB (evalCNF [[2], [3, 4], [5, 6], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 13 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_42

theorem s_COVER_Q3_44 : FcLB (evalCNF [[8, 9], [9, 11]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_45 : FcLB (evalCNF [[7], [8, 9], [9, 11]]) 3 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_44

theorem s_COVER_Q3_46 : FcLB (evalCNF [[4], [7], [8, 9], [9, 11]]) 4 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_45

theorem s_COVER_Q3_47 : FcLB (evalCNF [[4, 8], [7, 11], [8, 9], [9, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_48 : FcLB (evalCNF [[3, 7], [7, 11], [8, 9], [9, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_49 : FcLB (evalCNF [[3, 4], [4, 8], [8, 9], [9, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_50 : FcLB (evalCNF [[3, 4], [3, 7], [7, 11], [9, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_51 : FcLB (evalCNF [[3, 4], [3, 7], [4, 8], [7, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_52 : FcLB (evalCNF [[3, 4], [3, 7], [4, 8], [8, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_53 : FcLB (evalCNF [[7, 11], [9, 11]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_54 : FcLB (evalCNF [[8], [7, 11], [9, 11]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_53

theorem s_COVER_Q3_55 : FcLB (evalCNF [[3], [8], [7, 11], [9, 11]]) 4 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_54

theorem s_COVER_Q3_56 : FcLB (evalCNF [[4, 8], [8, 9]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_57 : FcLB (evalCNF [[11], [4, 8], [8, 9]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_56

theorem s_COVER_Q3_58 : FcLB (evalCNF [[3], [11], [4, 8], [8, 9]]) 4 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_57

theorem s_COVER_Q3_59 : FcLB (evalCNF [[3, 7], [7, 11]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_60 : FcLB (evalCNF [[9], [3, 7], [7, 11]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_59

theorem s_COVER_Q3_61 : FcLB (evalCNF [[4], [9], [3, 7], [7, 11]]) 4 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_60

theorem s_COVER_Q3_62 : FcLB (evalCNF [[3, 4], [3, 7]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_63 : FcLB (evalCNF [[11], [3, 4], [3, 7]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_62

theorem s_COVER_Q3_64 : FcLB (evalCNF [[8], [11], [3, 4], [3, 7]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_63

theorem s_COVER_Q3_65 : FcLB (evalCNF [[3, 4], [3, 7], [4, 8], [7, 11], [8, 9], [9, 11]]) 8 :=
  have hn : isNormCNF [[3, 4], [3, 7], [4, 8], [7, 11], [8, 9], [9, 11]] = true := rfl
  have hr0_3 : restrictCNF [[3, 4], [3, 7], [4, 8], [7, 11], [8, 9], [9, 11]] 3 false = [[4], [7], [8, 9], [9, 11]] := rfl
  have hn0_3 : isNormCNF [[4], [7], [8, 9], [9, 11]] = true := rfl
  have hr1_3 : restrictCNF [[3, 4], [3, 7], [4, 8], [7, 11], [8, 9], [9, 11]] 3 true = [[4, 8], [7, 11], [8, 9], [9, 11]] := rfl
  have hr0_4 : restrictCNF [[3, 4], [3, 7], [4, 8], [7, 11], [8, 9], [9, 11]] 4 false = [[3], [8], [7, 11], [9, 11]] := rfl
  have hn0_4 : isNormCNF [[3], [8], [7, 11], [9, 11]] = true := rfl
  have hr1_4 : restrictCNF [[3, 4], [3, 7], [4, 8], [7, 11], [8, 9], [9, 11]] 4 true = [[3, 7], [7, 11], [8, 9], [9, 11]] := rfl
  have hn1_4 : isNormCNF [[3, 7], [7, 11], [8, 9], [9, 11]] = true := rfl
  have hr0_7 : restrictCNF [[3, 4], [3, 7], [4, 8], [7, 11], [8, 9], [9, 11]] 7 false = [[3], [11], [4, 8], [8, 9]] := rfl
  have hn0_7 : isNormCNF [[3], [11], [4, 8], [8, 9]] = true := rfl
  have hr1_7 : restrictCNF [[3, 4], [3, 7], [4, 8], [7, 11], [8, 9], [9, 11]] 7 true = [[3, 4], [4, 8], [8, 9], [9, 11]] := rfl
  have hn1_7 : isNormCNF [[3, 4], [4, 8], [8, 9], [9, 11]] = true := rfl
  have hr0_8 : restrictCNF [[3, 4], [3, 7], [4, 8], [7, 11], [8, 9], [9, 11]] 8 false = [[4], [9], [3, 7], [7, 11]] := rfl
  have hn0_8 : isNormCNF [[4], [9], [3, 7], [7, 11]] = true := rfl
  have hr1_8 : restrictCNF [[3, 4], [3, 7], [4, 8], [7, 11], [8, 9], [9, 11]] 8 true = [[3, 4], [3, 7], [7, 11], [9, 11]] := rfl
  have hn1_8 : isNormCNF [[3, 4], [3, 7], [7, 11], [9, 11]] = true := rfl
  have hr0_9 : restrictCNF [[3, 4], [3, 7], [4, 8], [7, 11], [8, 9], [9, 11]] 9 false = [[8], [11], [3, 4], [3, 7]] := rfl
  have hn0_9 : isNormCNF [[8], [11], [3, 4], [3, 7]] = true := rfl
  have hr1_9 : restrictCNF [[3, 4], [3, 7], [4, 8], [7, 11], [8, 9], [9, 11]] 9 true = [[3, 4], [3, 7], [4, 8], [7, 11]] := rfl
  have hn1_9 : isNormCNF [[3, 4], [3, 7], [4, 8], [7, 11]] = true := rfl
  have hr0_11 : restrictCNF [[3, 4], [3, 7], [4, 8], [7, 11], [8, 9], [9, 11]] 11 false = [[7], [9], [3, 4], [4, 8]] := rfl
  have hn0_11 : isNormCNF [[7], [9], [3, 4], [4, 8]] = true := rfl
  have hr1_11 : restrictCNF [[3, 4], [3, 7], [4, 8], [7, 11], [8, 9], [9, 11]] 11 true = [[3, 4], [3, 7], [4, 8], [8, 9]] := rfl
  have hn1_11 : isNormCNF [[3, 4], [3, 7], [4, 8], [8, 9]] = true := rfl
  cnf_first_gate (vs := [3, 4, 7, 8, 9, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_46 rfl (le_of_ble rfl) s_COVER_Q3_47) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_48) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_47) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_47)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_46 rfl (le_of_ble rfl) s_COVER_Q3_47) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_49) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_47) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_47)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_46 rfl (le_of_ble rfl) s_COVER_Q3_47) (fg_km2_d2 hn hn0_3 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_50) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_47) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_47)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_46 rfl (le_of_ble rfl) s_COVER_Q3_47) (fg_km2_d2 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_51) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_47) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_47)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_3 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_46 rfl (le_of_ble rfl) s_COVER_Q3_47) (fg_km2_d2 hn hn0_3 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_52) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_47) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_47)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_55 rfl (le_of_ble rfl) s_COVER_Q3_48) (fg_km2_d2 hn hn0_4 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_49) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_48) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_48)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_55 rfl (le_of_ble rfl) s_COVER_Q3_48) (fg_km2_d2 hn hn0_4 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_50) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_48) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_48)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_55 rfl (le_of_ble rfl) s_COVER_Q3_48) (fg_km2_d2 hn hn0_4 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_51) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_48) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_48)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_55 rfl (le_of_ble rfl) s_COVER_Q3_48) (fg_km2_d2 hn hn0_4 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_52) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_48) (fg_km1_d2 hn hn1_11 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_48)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_58 rfl (le_of_ble rfl) s_COVER_Q3_49) (fg_km2_d2 hn hn0_7 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_50) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_49) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_49)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_58 rfl (le_of_ble rfl) s_COVER_Q3_49) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_51) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_49) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_49)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_58 rfl (le_of_ble rfl) s_COVER_Q3_49) (fg_km2_d2 hn hn0_7 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_52) (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_49) (fg_km1_d2 hn hn1_11 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_49)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_61 rfl (le_of_ble rfl) s_COVER_Q3_50) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_51) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_50) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_50)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_61 rfl (le_of_ble rfl) s_COVER_Q3_50) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_52) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_50) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_50)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_64 rfl (le_of_ble rfl) s_COVER_Q3_51) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_52) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_51) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_51)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_COVER_Q3_66 : FcLB (evalCNF [[3, 4], [3, 7], [8, 9], [9, 11], [4, 8, 10], [7, 10, 11]]) 9 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_65

theorem s_COVER_Q3_67 : FcLB (evalCNF [[3, 4], [3, 7], [8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_66

theorem s_COVER_Q3_68 : FcLB (evalCNF [[8, 9], [9, 11], [10, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_69 : FcLB (evalCNF [[4], [8, 9], [9, 11], [10, 11]]) 5 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_68

theorem s_COVER_Q3_70 : FcLB (evalCNF [[8, 9], [9, 11], [10, 11], [4, 8, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_71 : FcLB (evalCNF [[3, 4], [8, 9], [9, 11], [10, 11], [4, 8, 10]]) 7 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_69 s_COVER_Q3_70

theorem s_COVER_Q3_72 : FcLB (evalCNF [[8, 9], [10, 11], [4, 8, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_73 : FcLB (evalCNF [[3, 4], [10, 11], [4, 8, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_74 : FcLB (evalCNF [[10]]) 0 :=
  cnf_triv [[10]]

theorem s_COVER_Q3_75 : FcLB (evalCNF [[10, 11]]) 1 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_74

theorem s_COVER_Q3_76 : FcLB (evalCNF [[8], [10, 11]]) 2 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_75

theorem s_COVER_Q3_77 : FcLB (evalCNF [[8, 9], [10, 11]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_76

theorem s_COVER_Q3_78 : FcLB (evalCNF [[4], [8, 9], [10, 11]]) 4 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_77

theorem s_COVER_Q3_79 : FcLB (evalCNF [[3], [10, 11]]) 2 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_75

theorem s_COVER_Q3_80 : FcLB (evalCNF [[3, 4], [10, 11]]) 3 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_79

theorem s_COVER_Q3_81 : FcLB (evalCNF [[8], [3, 4], [10, 11]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_80

theorem s_COVER_Q3_82 : FcLB (evalCNF [[4], [8], [10, 11]]) 3 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_76

theorem s_COVER_Q3_83 : FcLB (evalCNF [[3, 4], [8, 9], [10, 11], [4, 8, 10]]) 7 :=
  cnf_f1_pair_cc (v1 := 3) (v2 := 9) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_72 s_COVER_Q3_73 s_COVER_Q3_78 s_COVER_Q3_81 s_COVER_Q3_82

theorem s_COVER_Q3_84 : FcLB (evalCNF [[3, 4], [8, 9], [10, 11], [4, 8, 10], [6, 9, 11]]) 9 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_71 s_COVER_Q3_83

theorem s_COVER_Q3_85 : FcLB (evalCNF [[3, 4], [8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_84

theorem s_COVER_Q3_86 : FcLB (evalCNF [[3, 4], [8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 12 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_67 s_COVER_Q3_85

theorem s_COVER_Q3_87 : FcLB (evalCNF [[3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 13 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_86

theorem s_COVER_Q3_88 : FcLB (evalCNF [[1], [3, 4], [8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 13 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_86

theorem s_COVER_Q3_89 : FcLB (evalCNF [[3, 4], [1, 5, 6], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 13 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_42

theorem s_COVER_Q3_90 : FcLB (evalCNF [[5], [7, 11], [9, 11]]) 3 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_53

theorem s_COVER_Q3_91 : FcLB (evalCNF [[2], [5], [7, 11], [9, 11]]) 4 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_90

theorem s_COVER_Q3_92 : FcLB (evalCNF [[2, 9], [5, 7], [7, 11], [9, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_93 : FcLB (evalCNF [[1, 5], [5, 7], [7, 11], [9, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_94 : FcLB (evalCNF [[1, 2], [2, 9], [7, 11], [9, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_95 : FcLB (evalCNF [[1, 2], [1, 5], [2, 9], [9, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_96 : FcLB (evalCNF [[1, 2], [1, 5], [5, 7], [7, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_97 : FcLB (evalCNF [[1, 2], [1, 5], [2, 9], [5, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_98 : FcLB (evalCNF [[5, 7], [7, 11]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_99 : FcLB (evalCNF [[9], [5, 7], [7, 11]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_98

theorem s_COVER_Q3_100 : FcLB (evalCNF [[1], [9], [5, 7], [7, 11]]) 4 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_99

theorem s_COVER_Q3_101 : FcLB (evalCNF [[2, 9], [9, 11]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_102 : FcLB (evalCNF [[7], [2, 9], [9, 11]]) 3 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_101

theorem s_COVER_Q3_103 : FcLB (evalCNF [[1], [7], [2, 9], [9, 11]]) 4 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_102

theorem s_COVER_Q3_104 : FcLB (evalCNF [[1, 2], [2, 9]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_105 : FcLB (evalCNF [[11], [1, 2], [2, 9]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_104

theorem s_COVER_Q3_106 : FcLB (evalCNF [[5], [11], [1, 2], [2, 9]]) 4 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_105

theorem s_COVER_Q3_107 : FcLB (evalCNF [[1, 5], [5, 7]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_108 : FcLB (evalCNF [[11], [1, 5], [5, 7]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_107

theorem s_COVER_Q3_109 : FcLB (evalCNF [[2], [11], [1, 5], [5, 7]]) 4 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_108

theorem s_COVER_Q3_110 : FcLB (evalCNF [[1, 2], [1, 5], [2, 9], [5, 7], [7, 11], [9, 11]]) 8 :=
  have hn : isNormCNF [[1, 2], [1, 5], [2, 9], [5, 7], [7, 11], [9, 11]] = true := rfl
  have hr0_1 : restrictCNF [[1, 2], [1, 5], [2, 9], [5, 7], [7, 11], [9, 11]] 1 false = [[2], [5], [7, 11], [9, 11]] := rfl
  have hn0_1 : isNormCNF [[2], [5], [7, 11], [9, 11]] = true := rfl
  have hr1_1 : restrictCNF [[1, 2], [1, 5], [2, 9], [5, 7], [7, 11], [9, 11]] 1 true = [[2, 9], [5, 7], [7, 11], [9, 11]] := rfl
  have hr0_2 : restrictCNF [[1, 2], [1, 5], [2, 9], [5, 7], [7, 11], [9, 11]] 2 false = [[1], [9], [5, 7], [7, 11]] := rfl
  have hn0_2 : isNormCNF [[1], [9], [5, 7], [7, 11]] = true := rfl
  have hr1_2 : restrictCNF [[1, 2], [1, 5], [2, 9], [5, 7], [7, 11], [9, 11]] 2 true = [[1, 5], [5, 7], [7, 11], [9, 11]] := rfl
  have hn1_2 : isNormCNF [[1, 5], [5, 7], [7, 11], [9, 11]] = true := rfl
  have hr0_5 : restrictCNF [[1, 2], [1, 5], [2, 9], [5, 7], [7, 11], [9, 11]] 5 false = [[1], [7], [2, 9], [9, 11]] := rfl
  have hn0_5 : isNormCNF [[1], [7], [2, 9], [9, 11]] = true := rfl
  have hr1_5 : restrictCNF [[1, 2], [1, 5], [2, 9], [5, 7], [7, 11], [9, 11]] 5 true = [[1, 2], [2, 9], [7, 11], [9, 11]] := rfl
  have hn1_5 : isNormCNF [[1, 2], [2, 9], [7, 11], [9, 11]] = true := rfl
  have hr0_7 : restrictCNF [[1, 2], [1, 5], [2, 9], [5, 7], [7, 11], [9, 11]] 7 false = [[5], [11], [1, 2], [2, 9]] := rfl
  have hn0_7 : isNormCNF [[5], [11], [1, 2], [2, 9]] = true := rfl
  have hr1_7 : restrictCNF [[1, 2], [1, 5], [2, 9], [5, 7], [7, 11], [9, 11]] 7 true = [[1, 2], [1, 5], [2, 9], [9, 11]] := rfl
  have hn1_7 : isNormCNF [[1, 2], [1, 5], [2, 9], [9, 11]] = true := rfl
  have hr0_9 : restrictCNF [[1, 2], [1, 5], [2, 9], [5, 7], [7, 11], [9, 11]] 9 false = [[2], [11], [1, 5], [5, 7]] := rfl
  have hn0_9 : isNormCNF [[2], [11], [1, 5], [5, 7]] = true := rfl
  have hr1_9 : restrictCNF [[1, 2], [1, 5], [2, 9], [5, 7], [7, 11], [9, 11]] 9 true = [[1, 2], [1, 5], [5, 7], [7, 11]] := rfl
  have hn1_9 : isNormCNF [[1, 2], [1, 5], [5, 7], [7, 11]] = true := rfl
  have hr0_11 : restrictCNF [[1, 2], [1, 5], [2, 9], [5, 7], [7, 11], [9, 11]] 11 false = [[7], [9], [1, 2], [1, 5]] := rfl
  have hn0_11 : isNormCNF [[7], [9], [1, 2], [1, 5]] = true := rfl
  have hr1_11 : restrictCNF [[1, 2], [1, 5], [2, 9], [5, 7], [7, 11], [9, 11]] 11 true = [[1, 2], [1, 5], [2, 9], [5, 7]] := rfl
  have hn1_11 : isNormCNF [[1, 2], [1, 5], [2, 9], [5, 7]] = true := rfl
  cnf_first_gate (vs := [1, 2, 5, 7, 9, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_2 hr0_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_91 rfl (le_of_ble rfl) s_COVER_Q3_92) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_93) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_92) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_92)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_91 rfl (le_of_ble rfl) s_COVER_Q3_92) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_94) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_92) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_92)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_91 rfl (le_of_ble rfl) s_COVER_Q3_92) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_95) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_92) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_92)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_91 rfl (le_of_ble rfl) s_COVER_Q3_92) (fg_km2_d2 hn hn0_1 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_96) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_92) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_92)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_91 rfl (le_of_ble rfl) s_COVER_Q3_92) (fg_km2_d2 hn hn0_1 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_97) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_92) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_92)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_100 rfl (le_of_ble rfl) s_COVER_Q3_93) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_94) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_93) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_93)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_100 rfl (le_of_ble rfl) s_COVER_Q3_93) (fg_km2_d2 hn hn0_2 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_95) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_93) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_93)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_100 rfl (le_of_ble rfl) s_COVER_Q3_93) (fg_km2_d2 hn hn0_2 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_96) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_93) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_93)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_2 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_100 rfl (le_of_ble rfl) s_COVER_Q3_93) (fg_km2_d2 hn hn0_2 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_97) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_93) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_93)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_103 rfl (le_of_ble rfl) s_COVER_Q3_94) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_95) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_94) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_94)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_103 rfl (le_of_ble rfl) s_COVER_Q3_94) (fg_km2_d2 hn hn0_5 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_96) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_94) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_94)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_103 rfl (le_of_ble rfl) s_COVER_Q3_94) (fg_km2_d2 hn hn0_5 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_97) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_94) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_94)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_106 rfl (le_of_ble rfl) s_COVER_Q3_95) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_96) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_95) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_95)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_106 rfl (le_of_ble rfl) s_COVER_Q3_95) (fg_km2_d2 hn hn0_7 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_97) (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_95) (fg_km1_d2 hn hn1_11 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_95)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_109 rfl (le_of_ble rfl) s_COVER_Q3_96) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_97) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_96) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_96)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_COVER_Q3_111 : FcLB (evalCNF [[1, 2], [1, 5], [2, 9], [5, 7], [9, 11], [7, 10, 11]]) 9 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_110

theorem s_COVER_Q3_112 : FcLB (evalCNF [[1, 2], [2, 9], [5, 7], [1, 5, 6], [6, 9, 11], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_111

theorem s_COVER_Q3_113 : FcLB (evalCNF [[5, 7], [6, 11], [7, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_114 : FcLB (evalCNF [[1], [5, 7], [6, 11], [7, 11]]) 5 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_113

theorem s_COVER_Q3_115 : FcLB (evalCNF [[5, 7], [6, 11], [7, 11], [1, 5, 6]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_116 : FcLB (evalCNF [[1, 2], [5, 7], [6, 11], [7, 11], [1, 5, 6]]) 7 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_114 s_COVER_Q3_115

theorem s_COVER_Q3_117 : FcLB (evalCNF [[5, 7], [6, 11], [1, 5, 6]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_118 : FcLB (evalCNF [[1, 2], [6, 11], [1, 5, 6]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_119 : FcLB (evalCNF [[6]]) 0 :=
  cnf_triv [[6]]

theorem s_COVER_Q3_120 : FcLB (evalCNF [[6, 11]]) 1 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_119

theorem s_COVER_Q3_121 : FcLB (evalCNF [[5], [6, 11]]) 2 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_120

theorem s_COVER_Q3_122 : FcLB (evalCNF [[5, 7], [6, 11]]) 3 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_121

theorem s_COVER_Q3_123 : FcLB (evalCNF [[1], [5, 7], [6, 11]]) 4 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_122

theorem s_COVER_Q3_124 : FcLB (evalCNF [[1], [6, 11]]) 2 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_120

theorem s_COVER_Q3_125 : FcLB (evalCNF [[1, 2], [6, 11]]) 3 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_124

theorem s_COVER_Q3_126 : FcLB (evalCNF [[5], [1, 2], [6, 11]]) 4 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_125

theorem s_COVER_Q3_127 : FcLB (evalCNF [[1], [5], [6, 11]]) 3 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_121

theorem s_COVER_Q3_128 : FcLB (evalCNF [[1, 2], [5, 7], [6, 11], [1, 5, 6]]) 7 :=
  cnf_f1_pair_cc (v1 := 2) (v2 := 7) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_117 s_COVER_Q3_118 s_COVER_Q3_123 s_COVER_Q3_126 s_COVER_Q3_127

theorem s_COVER_Q3_129 : FcLB (evalCNF [[1, 2], [5, 7], [6, 11], [1, 5, 6], [7, 10, 11]]) 9 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_116 s_COVER_Q3_128

theorem s_COVER_Q3_130 : FcLB (evalCNF [[1, 2], [5, 7], [1, 5, 6], [6, 9, 11], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_129

theorem s_COVER_Q3_131 : FcLB (evalCNF [[1, 2], [5, 7], [1, 5, 6], [2, 8, 9], [6, 9, 11], [7, 10, 11]]) 12 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_112 s_COVER_Q3_130

theorem s_COVER_Q3_132 : FcLB (evalCNF [[4], [1, 2], [5, 7], [1, 5, 6], [2, 8, 9], [6, 9, 11], [7, 10, 11]]) 13 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_131

theorem s_COVER_Q3_133 : FcLB (evalCNF [[8, 10], [10, 11]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_134 : FcLB (evalCNF [[6], [8, 10], [10, 11]]) 3 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_133

theorem s_COVER_Q3_135 : FcLB (evalCNF [[2], [6], [8, 10], [10, 11]]) 4 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_134

theorem s_COVER_Q3_136 : FcLB (evalCNF [[2, 8], [6, 11], [8, 10], [10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_137 : FcLB (evalCNF [[1, 6], [6, 11], [8, 10], [10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_138 : FcLB (evalCNF [[1, 2], [2, 8], [8, 10], [10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_139 : FcLB (evalCNF [[1, 2], [1, 6], [6, 11], [10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_140 : FcLB (evalCNF [[1, 2], [1, 6], [2, 8], [6, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_141 : FcLB (evalCNF [[1, 2], [1, 6], [2, 8], [8, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_142 : FcLB (evalCNF [[8], [6, 11], [10, 11]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_0

theorem s_COVER_Q3_143 : FcLB (evalCNF [[1], [8], [6, 11], [10, 11]]) 4 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_142

theorem s_COVER_Q3_144 : FcLB (evalCNF [[2, 8], [8, 10]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_145 : FcLB (evalCNF [[11], [2, 8], [8, 10]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_144

theorem s_COVER_Q3_146 : FcLB (evalCNF [[1], [11], [2, 8], [8, 10]]) 4 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_145

theorem s_COVER_Q3_147 : FcLB (evalCNF [[1, 6], [6, 11]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_148 : FcLB (evalCNF [[10], [1, 6], [6, 11]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_147

theorem s_COVER_Q3_149 : FcLB (evalCNF [[2], [10], [1, 6], [6, 11]]) 4 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_148

theorem s_COVER_Q3_150 : FcLB (evalCNF [[1, 2], [1, 6]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_151 : FcLB (evalCNF [[11], [1, 2], [1, 6]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_150

theorem s_COVER_Q3_152 : FcLB (evalCNF [[8], [11], [1, 2], [1, 6]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_151

theorem s_COVER_Q3_153 : FcLB (evalCNF [[1, 2], [1, 6], [2, 8], [6, 11], [8, 10], [10, 11]]) 8 :=
  have hn : isNormCNF [[1, 2], [1, 6], [2, 8], [6, 11], [8, 10], [10, 11]] = true := rfl
  have hr0_1 : restrictCNF [[1, 2], [1, 6], [2, 8], [6, 11], [8, 10], [10, 11]] 1 false = [[2], [6], [8, 10], [10, 11]] := rfl
  have hn0_1 : isNormCNF [[2], [6], [8, 10], [10, 11]] = true := rfl
  have hr1_1 : restrictCNF [[1, 2], [1, 6], [2, 8], [6, 11], [8, 10], [10, 11]] 1 true = [[2, 8], [6, 11], [8, 10], [10, 11]] := rfl
  have hr0_2 : restrictCNF [[1, 2], [1, 6], [2, 8], [6, 11], [8, 10], [10, 11]] 2 false = [[1], [8], [6, 11], [10, 11]] := rfl
  have hn0_2 : isNormCNF [[1], [8], [6, 11], [10, 11]] = true := rfl
  have hr1_2 : restrictCNF [[1, 2], [1, 6], [2, 8], [6, 11], [8, 10], [10, 11]] 2 true = [[1, 6], [6, 11], [8, 10], [10, 11]] := rfl
  have hn1_2 : isNormCNF [[1, 6], [6, 11], [8, 10], [10, 11]] = true := rfl
  have hr0_6 : restrictCNF [[1, 2], [1, 6], [2, 8], [6, 11], [8, 10], [10, 11]] 6 false = [[1], [11], [2, 8], [8, 10]] := rfl
  have hn0_6 : isNormCNF [[1], [11], [2, 8], [8, 10]] = true := rfl
  have hr1_6 : restrictCNF [[1, 2], [1, 6], [2, 8], [6, 11], [8, 10], [10, 11]] 6 true = [[1, 2], [2, 8], [8, 10], [10, 11]] := rfl
  have hn1_6 : isNormCNF [[1, 2], [2, 8], [8, 10], [10, 11]] = true := rfl
  have hr0_8 : restrictCNF [[1, 2], [1, 6], [2, 8], [6, 11], [8, 10], [10, 11]] 8 false = [[2], [10], [1, 6], [6, 11]] := rfl
  have hn0_8 : isNormCNF [[2], [10], [1, 6], [6, 11]] = true := rfl
  have hr1_8 : restrictCNF [[1, 2], [1, 6], [2, 8], [6, 11], [8, 10], [10, 11]] 8 true = [[1, 2], [1, 6], [6, 11], [10, 11]] := rfl
  have hn1_8 : isNormCNF [[1, 2], [1, 6], [6, 11], [10, 11]] = true := rfl
  have hr0_10 : restrictCNF [[1, 2], [1, 6], [2, 8], [6, 11], [8, 10], [10, 11]] 10 false = [[8], [11], [1, 2], [1, 6]] := rfl
  have hn0_10 : isNormCNF [[8], [11], [1, 2], [1, 6]] = true := rfl
  have hr1_10 : restrictCNF [[1, 2], [1, 6], [2, 8], [6, 11], [8, 10], [10, 11]] 10 true = [[1, 2], [1, 6], [2, 8], [6, 11]] := rfl
  have hn1_10 : isNormCNF [[1, 2], [1, 6], [2, 8], [6, 11]] = true := rfl
  have hr0_11 : restrictCNF [[1, 2], [1, 6], [2, 8], [6, 11], [8, 10], [10, 11]] 11 false = [[6], [10], [1, 2], [2, 8]] := rfl
  have hn0_11 : isNormCNF [[6], [10], [1, 2], [2, 8]] = true := rfl
  have hr1_11 : restrictCNF [[1, 2], [1, 6], [2, 8], [6, 11], [8, 10], [10, 11]] 11 true = [[1, 2], [1, 6], [2, 8], [8, 10]] := rfl
  have hn1_11 : isNormCNF [[1, 2], [1, 6], [2, 8], [8, 10]] = true := rfl
  cnf_first_gate (vs := [1, 2, 6, 8, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_2 hr0_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_135 rfl (le_of_ble rfl) s_COVER_Q3_136) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_137) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_136) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_136)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_135 rfl (le_of_ble rfl) s_COVER_Q3_136) (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_138) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_136) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_136)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_135 rfl (le_of_ble rfl) s_COVER_Q3_136) (fg_km2_d2 hn hn0_1 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_139) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_136) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_136)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_135 rfl (le_of_ble rfl) s_COVER_Q3_136) (fg_km2_d2 hn hn0_1 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_140) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_136) (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_136)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_135 rfl (le_of_ble rfl) s_COVER_Q3_136) (fg_km2_d2 hn hn0_1 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_141) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_136) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_136)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_143 rfl (le_of_ble rfl) s_COVER_Q3_137) (fg_km2_d2 hn hn0_2 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_138) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_137) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_137)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_143 rfl (le_of_ble rfl) s_COVER_Q3_137) (fg_km2_d2 hn hn0_2 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_139) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_137) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_137)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_2 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_143 rfl (le_of_ble rfl) s_COVER_Q3_137) (fg_km2_d2 hn hn0_2 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_140) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_137) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_137)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_2 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_143 rfl (le_of_ble rfl) s_COVER_Q3_137) (fg_km2_d2 hn hn0_2 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_141) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_137) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_137)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_146 rfl (le_of_ble rfl) s_COVER_Q3_138) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_139) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_138) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_138)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_146 rfl (le_of_ble rfl) s_COVER_Q3_138) (fg_km2_d2 hn hn0_6 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_140) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_138) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_138)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_146 rfl (le_of_ble rfl) s_COVER_Q3_138) (fg_km2_d2 hn hn0_6 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_141) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_138) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_138)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_149 rfl (le_of_ble rfl) s_COVER_Q3_139) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_140) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_139) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_139)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_149 rfl (le_of_ble rfl) s_COVER_Q3_139) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_141) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_139) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_139)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_152 rfl (le_of_ble rfl) s_COVER_Q3_140) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_141) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_140) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_140)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_COVER_Q3_154 : FcLB (evalCNF [[1, 2], [1, 6], [8, 10], [10, 11], [2, 8, 9], [6, 9, 11]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_153

theorem s_COVER_Q3_155 : FcLB (evalCNF [[1, 2], [1, 6], [8, 10], [2, 8, 9], [6, 9, 11], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_154

theorem s_COVER_Q3_156 : FcLB (evalCNF [[8, 10], [9, 11], [10, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_157 : FcLB (evalCNF [[2], [8, 10], [9, 11], [10, 11]]) 5 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_156

theorem s_COVER_Q3_158 : FcLB (evalCNF [[8, 10], [9, 11], [10, 11], [2, 8, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_159 : FcLB (evalCNF [[1, 2], [8, 10], [9, 11], [10, 11], [2, 8, 9]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_157 s_COVER_Q3_158

theorem s_COVER_Q3_160 : FcLB (evalCNF [[8, 10], [9, 11], [2, 8, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_161 : FcLB (evalCNF [[1, 2], [9, 11], [2, 8, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_162 : FcLB (evalCNF [[9]]) 0 :=
  cnf_triv [[9]]

theorem s_COVER_Q3_163 : FcLB (evalCNF [[9, 11]]) 1 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_162

theorem s_COVER_Q3_164 : FcLB (evalCNF [[8], [9, 11]]) 2 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_163

theorem s_COVER_Q3_165 : FcLB (evalCNF [[8, 10], [9, 11]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_164

theorem s_COVER_Q3_166 : FcLB (evalCNF [[2], [8, 10], [9, 11]]) 4 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_165

theorem s_COVER_Q3_167 : FcLB (evalCNF [[1], [9, 11]]) 2 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_163

theorem s_COVER_Q3_168 : FcLB (evalCNF [[1, 2], [9, 11]]) 3 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_167

theorem s_COVER_Q3_169 : FcLB (evalCNF [[8], [1, 2], [9, 11]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_168

theorem s_COVER_Q3_170 : FcLB (evalCNF [[2], [8], [9, 11]]) 3 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_164

theorem s_COVER_Q3_171 : FcLB (evalCNF [[1, 2], [8, 10], [9, 11], [2, 8, 9]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 10) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_160 s_COVER_Q3_161 s_COVER_Q3_166 s_COVER_Q3_169 s_COVER_Q3_170

theorem s_COVER_Q3_172 : FcLB (evalCNF [[1, 2], [8, 10], [9, 11], [2, 8, 9], [7, 10, 11]]) 9 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_159 s_COVER_Q3_171

theorem s_COVER_Q3_173 : FcLB (evalCNF [[1, 2], [8, 10], [2, 8, 9], [6, 9, 11], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_172

theorem s_COVER_Q3_174 : FcLB (evalCNF [[1, 2], [8, 10], [1, 5, 6], [2, 8, 9], [6, 9, 11], [7, 10, 11]]) 12 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_155 s_COVER_Q3_173

theorem s_COVER_Q3_175 : FcLB (evalCNF [[1, 2], [1, 5, 6], [2, 8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 13 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_174

theorem s_COVER_Q3_176 : FcLB (evalCNF [[3], [1, 2], [8, 10], [1, 5, 6], [2, 8, 9], [6, 9, 11], [7, 10, 11]]) 13 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_174

theorem s_COVER_Q3_177 : FcLB (evalCNF [[1, 2], [1, 5, 6], [2, 8, 9], [3, 5, 7], [6, 9, 11], [7, 10, 11]]) 13 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_131

theorem s_COVER_Q3_178 : FcLB (evalCNF [[6], [3, 4], [3, 7], [4, 8], [7, 11]]) 6 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_51

theorem s_COVER_Q3_179 : FcLB (evalCNF [[2], [6], [3, 4], [3, 7], [4, 8], [7, 11]]) 7 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_178

theorem s_COVER_Q3_180 : FcLB (evalCNF [[3, 4], [3, 7], [4, 8]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_181 : FcLB (evalCNF [[11], [3, 4], [3, 7], [4, 8]]) 5 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_180

theorem s_COVER_Q3_182 : FcLB (evalCNF [[3, 4], [3, 7], [4, 8], [6, 11], [7, 11]]) 7 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_181 s_COVER_Q3_51

theorem s_COVER_Q3_183 : FcLB (evalCNF [[2, 8], [3, 4], [3, 7], [4, 8], [6, 11], [7, 11]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_182

theorem s_COVER_Q3_184 : FcLB (evalCNF [[1, 6], [3, 4], [3, 7], [4, 8], [6, 11], [7, 11]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_182

theorem s_COVER_Q3_185 : FcLB (evalCNF [[1, 2], [1, 6], [2, 8]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_186 : FcLB (evalCNF [[11], [1, 2], [1, 6], [2, 8]]) 5 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_185

theorem s_COVER_Q3_187 : FcLB (evalCNF [[1, 2], [1, 6], [2, 8], [6, 11], [7, 11]]) 7 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_186 s_COVER_Q3_140

theorem s_COVER_Q3_188 : FcLB (evalCNF [[1, 2], [1, 6], [2, 8], [4, 8], [6, 11], [7, 11]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_187

theorem s_COVER_Q3_189 : FcLB (evalCNF [[1, 2], [1, 6], [2, 8], [3, 7], [6, 11], [7, 11]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_187

theorem s_COVER_Q3_190 : FcLB (evalCNF [[3, 4], [3, 7], [7, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_191 : FcLB (evalCNF [[8], [3, 4], [3, 7], [7, 11]]) 5 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_190

theorem s_COVER_Q3_192 : FcLB (evalCNF [[2, 8], [3, 4], [3, 7], [4, 8], [7, 11]]) 7 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_191 s_COVER_Q3_51

theorem s_COVER_Q3_193 : FcLB (evalCNF [[1, 2], [2, 8], [3, 4], [3, 7], [4, 8], [7, 11]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_192

theorem s_COVER_Q3_194 : FcLB (evalCNF [[1, 2], [1, 6], [6, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_195 : FcLB (evalCNF [[8], [1, 2], [1, 6], [6, 11]]) 5 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_194

theorem s_COVER_Q3_196 : FcLB (evalCNF [[1, 2], [1, 6], [2, 8], [4, 8], [6, 11]]) 7 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_195 s_COVER_Q3_140

theorem s_COVER_Q3_197 : FcLB (evalCNF [[1, 2], [1, 6], [2, 8], [3, 4], [4, 8], [6, 11]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_196

theorem s_COVER_Q3_198 : FcLB (evalCNF [[6], [3, 4], [3, 7], [7, 11]]) 5 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_190

theorem s_COVER_Q3_199 : FcLB (evalCNF [[3, 4], [3, 7], [6, 11], [7, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_200 : FcLB (evalCNF [[1, 6], [3, 4], [3, 7], [6, 11], [7, 11]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_198 s_COVER_Q3_199

theorem s_COVER_Q3_201 : FcLB (evalCNF [[1, 2], [1, 6], [3, 4], [3, 7], [6, 11], [7, 11]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_200

theorem s_COVER_Q3_202 : FcLB (evalCNF [[2], [3, 4], [3, 7], [4, 8]]) 5 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_180

theorem s_COVER_Q3_203 : FcLB (evalCNF [[2, 8], [3, 4], [3, 7], [4, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_204 : FcLB (evalCNF [[1, 2], [2, 8], [3, 4], [3, 7], [4, 8]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_202 s_COVER_Q3_203

theorem s_COVER_Q3_205 : FcLB (evalCNF [[1, 2], [1, 6], [2, 8], [3, 4], [3, 7], [4, 8]]) 8 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_204

theorem s_COVER_Q3_206 : FcLB (evalCNF [[8], [3, 4], [3, 7], [6, 11], [7, 11]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_199

theorem s_COVER_Q3_207 : FcLB (evalCNF [[1], [8], [3, 4], [3, 7], [6, 11], [7, 11]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_206

theorem s_COVER_Q3_208 : FcLB (evalCNF [[7], [1, 2], [1, 6], [2, 8], [6, 11]]) 6 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_140

theorem s_COVER_Q3_209 : FcLB (evalCNF [[4], [7], [1, 2], [1, 6], [2, 8], [6, 11]]) 7 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_208

theorem s_COVER_Q3_210 : FcLB (evalCNF [[1, 2], [1, 6], [6, 11], [7, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_211 : FcLB (evalCNF [[8], [1, 2], [1, 6], [6, 11], [7, 11]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_210

theorem s_COVER_Q3_212 : FcLB (evalCNF [[3], [8], [1, 2], [1, 6], [6, 11], [7, 11]]) 7 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_211

theorem s_COVER_Q3_213 : FcLB (evalCNF [[11], [2, 8], [3, 4], [3, 7], [4, 8]]) 6 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_203

theorem s_COVER_Q3_214 : FcLB (evalCNF [[1], [11], [2, 8], [3, 4], [3, 7], [4, 8]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_213

theorem s_COVER_Q3_215 : FcLB (evalCNF [[1, 2], [1, 6], [2, 8], [4, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_216 : FcLB (evalCNF [[11], [1, 2], [1, 6], [2, 8], [4, 8]]) 6 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_215

theorem s_COVER_Q3_217 : FcLB (evalCNF [[3], [11], [1, 2], [1, 6], [2, 8], [4, 8]]) 7 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_216

theorem s_COVER_Q3_218 : FcLB (evalCNF [[1, 6], [3, 7], [6, 11], [7, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_219 : FcLB (evalCNF [[4], [1, 6], [3, 7], [6, 11], [7, 11]]) 6 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_218

theorem s_COVER_Q3_220 : FcLB (evalCNF [[2], [4], [1, 6], [3, 7], [6, 11], [7, 11]]) 7 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_219

theorem s_COVER_Q3_221 : FcLB (evalCNF [[1, 2], [1, 6], [2, 8], [3, 4], [3, 7], [4, 8], [6, 11], [7, 11]]) 11 :=
  have hn : isNormCNF [[1, 2], [1, 6], [2, 8], [3, 4], [3, 7], [4, 8], [6, 11], [7, 11]] = true := rfl
  have hr0_1 : restrictCNF [[1, 2], [1, 6], [2, 8], [3, 4], [3, 7], [4, 8], [6, 11], [7, 11]] 1 false = [[2], [6], [3, 4], [3, 7], [4, 8], [7, 11]] := rfl
  have hn0_1 : isNormCNF [[2], [6], [3, 4], [3, 7], [4, 8], [7, 11]] = true := rfl
  have hr1_1 : restrictCNF [[1, 2], [1, 6], [2, 8], [3, 4], [3, 7], [4, 8], [6, 11], [7, 11]] 1 true = [[2, 8], [3, 4], [3, 7], [4, 8], [6, 11], [7, 11]] := rfl
  have hr0_2 : restrictCNF [[1, 2], [1, 6], [2, 8], [3, 4], [3, 7], [4, 8], [6, 11], [7, 11]] 2 false = [[1], [8], [3, 4], [3, 7], [6, 11], [7, 11]] := rfl
  have hn0_2 : isNormCNF [[1], [8], [3, 4], [3, 7], [6, 11], [7, 11]] = true := rfl
  have hr1_2 : restrictCNF [[1, 2], [1, 6], [2, 8], [3, 4], [3, 7], [4, 8], [6, 11], [7, 11]] 2 true = [[1, 6], [3, 4], [3, 7], [4, 8], [6, 11], [7, 11]] := rfl
  have hn1_2 : isNormCNF [[1, 6], [3, 4], [3, 7], [4, 8], [6, 11], [7, 11]] = true := rfl
  have hr0_3 : restrictCNF [[1, 2], [1, 6], [2, 8], [3, 4], [3, 7], [4, 8], [6, 11], [7, 11]] 3 false = [[4], [7], [1, 2], [1, 6], [2, 8], [6, 11]] := rfl
  have hn0_3 : isNormCNF [[4], [7], [1, 2], [1, 6], [2, 8], [6, 11]] = true := rfl
  have hr1_3 : restrictCNF [[1, 2], [1, 6], [2, 8], [3, 4], [3, 7], [4, 8], [6, 11], [7, 11]] 3 true = [[1, 2], [1, 6], [2, 8], [4, 8], [6, 11], [7, 11]] := rfl
  have hn1_3 : isNormCNF [[1, 2], [1, 6], [2, 8], [4, 8], [6, 11], [7, 11]] = true := rfl
  have hr0_4 : restrictCNF [[1, 2], [1, 6], [2, 8], [3, 4], [3, 7], [4, 8], [6, 11], [7, 11]] 4 false = [[3], [8], [1, 2], [1, 6], [6, 11], [7, 11]] := rfl
  have hn0_4 : isNormCNF [[3], [8], [1, 2], [1, 6], [6, 11], [7, 11]] = true := rfl
  have hr1_4 : restrictCNF [[1, 2], [1, 6], [2, 8], [3, 4], [3, 7], [4, 8], [6, 11], [7, 11]] 4 true = [[1, 2], [1, 6], [2, 8], [3, 7], [6, 11], [7, 11]] := rfl
  have hn1_4 : isNormCNF [[1, 2], [1, 6], [2, 8], [3, 7], [6, 11], [7, 11]] = true := rfl
  have hr0_6 : restrictCNF [[1, 2], [1, 6], [2, 8], [3, 4], [3, 7], [4, 8], [6, 11], [7, 11]] 6 false = [[1], [11], [2, 8], [3, 4], [3, 7], [4, 8]] := rfl
  have hn0_6 : isNormCNF [[1], [11], [2, 8], [3, 4], [3, 7], [4, 8]] = true := rfl
  have hr1_6 : restrictCNF [[1, 2], [1, 6], [2, 8], [3, 4], [3, 7], [4, 8], [6, 11], [7, 11]] 6 true = [[1, 2], [2, 8], [3, 4], [3, 7], [4, 8], [7, 11]] := rfl
  have hn1_6 : isNormCNF [[1, 2], [2, 8], [3, 4], [3, 7], [4, 8], [7, 11]] = true := rfl
  have hr0_7 : restrictCNF [[1, 2], [1, 6], [2, 8], [3, 4], [3, 7], [4, 8], [6, 11], [7, 11]] 7 false = [[3], [11], [1, 2], [1, 6], [2, 8], [4, 8]] := rfl
  have hn0_7 : isNormCNF [[3], [11], [1, 2], [1, 6], [2, 8], [4, 8]] = true := rfl
  have hr1_7 : restrictCNF [[1, 2], [1, 6], [2, 8], [3, 4], [3, 7], [4, 8], [6, 11], [7, 11]] 7 true = [[1, 2], [1, 6], [2, 8], [3, 4], [4, 8], [6, 11]] := rfl
  have hn1_7 : isNormCNF [[1, 2], [1, 6], [2, 8], [3, 4], [4, 8], [6, 11]] = true := rfl
  have hr0_8 : restrictCNF [[1, 2], [1, 6], [2, 8], [3, 4], [3, 7], [4, 8], [6, 11], [7, 11]] 8 false = [[2], [4], [1, 6], [3, 7], [6, 11], [7, 11]] := rfl
  have hn0_8 : isNormCNF [[2], [4], [1, 6], [3, 7], [6, 11], [7, 11]] = true := rfl
  have hr1_8 : restrictCNF [[1, 2], [1, 6], [2, 8], [3, 4], [3, 7], [4, 8], [6, 11], [7, 11]] 8 true = [[1, 2], [1, 6], [3, 4], [3, 7], [6, 11], [7, 11]] := rfl
  have hn1_8 : isNormCNF [[1, 2], [1, 6], [3, 4], [3, 7], [6, 11], [7, 11]] = true := rfl
  have hr0_11 : restrictCNF [[1, 2], [1, 6], [2, 8], [3, 4], [3, 7], [4, 8], [6, 11], [7, 11]] 11 false = [[6], [7], [1, 2], [2, 8], [3, 4], [4, 8]] := rfl
  have hn0_11 : isNormCNF [[6], [7], [1, 2], [2, 8], [3, 4], [4, 8]] = true := rfl
  have hr1_11 : restrictCNF [[1, 2], [1, 6], [2, 8], [3, 4], [3, 7], [4, 8], [6, 11], [7, 11]] 11 true = [[1, 2], [1, 6], [2, 8], [3, 4], [3, 7], [4, 8]] := rfl
  have hn1_11 : isNormCNF [[1, 2], [1, 6], [2, 8], [3, 4], [3, 7], [4, 8]] = true := rfl
  cnf_first_gate (vs := [1, 2, 3, 4, 6, 7, 8, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_2 hr0_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_179 rfl (le_of_ble rfl) s_COVER_Q3_183) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_184) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_183) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_183)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_179 rfl (le_of_ble rfl) s_COVER_Q3_183) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_188) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_183) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_183)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_179 rfl (le_of_ble rfl) s_COVER_Q3_183) (fg_km2_d2 hn hn0_1 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_189) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_183) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_183)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_179 rfl (le_of_ble rfl) s_COVER_Q3_183) (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_193) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_183) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_183)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_179 rfl (le_of_ble rfl) s_COVER_Q3_183) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_197) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_183) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_183)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_179 rfl (le_of_ble rfl) s_COVER_Q3_183) (fg_km2_d2 hn hn0_1 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_201) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_183) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_183)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_179 rfl (le_of_ble rfl) s_COVER_Q3_183) (fg_km2_d2 hn hn0_1 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_205) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_183) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_183)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_207 rfl (le_of_ble rfl) s_COVER_Q3_184) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_188) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_184) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_184)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_207 rfl (le_of_ble rfl) s_COVER_Q3_184) (fg_km2_d2 hn hn0_2 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_189) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_184) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_184)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_207 rfl (le_of_ble rfl) s_COVER_Q3_184) (fg_km2_d2 hn hn0_2 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_193) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_184) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_184)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_207 rfl (le_of_ble rfl) s_COVER_Q3_184) (fg_km2_d2 hn hn0_2 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_197) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_184) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_184)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_207 rfl (le_of_ble rfl) s_COVER_Q3_184) (fg_km2_d2 hn hn0_2 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_201) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_184) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_184)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_2 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_207 rfl (le_of_ble rfl) s_COVER_Q3_184) (fg_km2_d2 hn hn0_2 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_205) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_184) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_184)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_209 rfl (le_of_ble rfl) s_COVER_Q3_188) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_189) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_188) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_188)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_209 rfl (le_of_ble rfl) s_COVER_Q3_188) (fg_km2_d2 hn hn0_3 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_193) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_188) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_188)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_209 rfl (le_of_ble rfl) s_COVER_Q3_188) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_197) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_188) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_188)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_209 rfl (le_of_ble rfl) s_COVER_Q3_188) (fg_km2_d2 hn hn0_3 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_201) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_188) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_188)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_3 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_209 rfl (le_of_ble rfl) s_COVER_Q3_188) (fg_km2_d2 hn hn0_3 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_205) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_188) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_188)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_212 rfl (le_of_ble rfl) s_COVER_Q3_189) (fg_km2_d2 hn hn0_4 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_193) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_189) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_189)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_212 rfl (le_of_ble rfl) s_COVER_Q3_189) (fg_km2_d2 hn hn0_4 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_197) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_189) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_189)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_212 rfl (le_of_ble rfl) s_COVER_Q3_189) (fg_km2_d2 hn hn0_4 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_201) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_189) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_189)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_212 rfl (le_of_ble rfl) s_COVER_Q3_189) (fg_km2_d2 hn hn0_4 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_205) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_189) (fg_km1_d2 hn hn1_11 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_189)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_214 rfl (le_of_ble rfl) s_COVER_Q3_193) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_197) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_193) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_193)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_214 rfl (le_of_ble rfl) s_COVER_Q3_193) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_201) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_193) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_193)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_214 rfl (le_of_ble rfl) s_COVER_Q3_193) (fg_km2_d2 hn hn0_6 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_205) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_193) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_193)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_217 rfl (le_of_ble rfl) s_COVER_Q3_197) (fg_km2_d2 hn hn0_7 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_201) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_197) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_197)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_217 rfl (le_of_ble rfl) s_COVER_Q3_197) (fg_km2_d2 hn hn0_7 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_205) (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_197) (fg_km1_d2 hn hn1_11 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_197)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_220 rfl (le_of_ble rfl) s_COVER_Q3_201) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_205) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_201) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_201)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_Q3_222 : FcLB (evalCNF [[1, 2], [1, 6], [2, 8], [3, 4], [3, 7], [6, 11], [4, 8, 10], [7, 10, 11]]) 12 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_221

theorem s_COVER_Q3_223 : FcLB (evalCNF [[1, 2], [1, 6], [3, 4], [3, 7], [2, 8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 13 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_222

theorem s_COVER_Q3_224 : FcLB (evalCNF [[3, 4], [8, 9], [9, 11], [3, 5, 7], [4, 8, 10], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_66

theorem s_COVER_Q3_225 : FcLB (evalCNF [[1], [3, 4], [8, 9], [9, 11], [3, 5, 7], [4, 8, 10], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_224

theorem s_COVER_Q3_226 : FcLB (evalCNF [[3, 4], [4, 10], [7, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_227 : FcLB (evalCNF [[5], [3, 4], [4, 10], [7, 10]]) 5 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_226

theorem s_COVER_Q3_228 : FcLB (evalCNF [[3, 4], [4, 10], [7, 10], [3, 5, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_229 : FcLB (evalCNF [[1, 5], [3, 4], [4, 10], [7, 10], [3, 5, 7]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_227 s_COVER_Q3_228

theorem s_COVER_Q3_230 : FcLB (evalCNF [[3, 4], [7, 10], [3, 5, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_231 : FcLB (evalCNF [[1, 5], [7, 10], [3, 5, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_232 : FcLB (evalCNF [[7]]) 0 :=
  cnf_triv [[7]]

theorem s_COVER_Q3_233 : FcLB (evalCNF [[7, 10]]) 1 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_232

theorem s_COVER_Q3_234 : FcLB (evalCNF [[3], [7, 10]]) 2 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_233

theorem s_COVER_Q3_235 : FcLB (evalCNF [[3, 4], [7, 10]]) 3 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_234

theorem s_COVER_Q3_236 : FcLB (evalCNF [[5], [3, 4], [7, 10]]) 4 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_235

theorem s_COVER_Q3_237 : FcLB (evalCNF [[1], [7, 10]]) 2 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_233

theorem s_COVER_Q3_238 : FcLB (evalCNF [[1, 5], [7, 10]]) 3 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_237

theorem s_COVER_Q3_239 : FcLB (evalCNF [[3], [1, 5], [7, 10]]) 4 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_238

theorem s_COVER_Q3_240 : FcLB (evalCNF [[5], [7, 10]]) 2 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_233

theorem s_COVER_Q3_241 : FcLB (evalCNF [[3], [5], [7, 10]]) 3 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_240

theorem s_COVER_Q3_242 : FcLB (evalCNF [[1, 5], [3, 4], [7, 10], [3, 5, 7]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 4) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_230 s_COVER_Q3_231 s_COVER_Q3_236 s_COVER_Q3_239 s_COVER_Q3_241

theorem s_COVER_Q3_243 : FcLB (evalCNF [[1, 5], [3, 4], [7, 10], [3, 5, 7], [4, 8, 10]]) 9 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_229 s_COVER_Q3_242

theorem s_COVER_Q3_244 : FcLB (evalCNF [[1, 5], [3, 4], [3, 5, 7], [4, 8, 10], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_243

theorem s_COVER_Q3_245 : FcLB (evalCNF [[1, 5], [3, 4], [9, 11], [3, 5, 7], [4, 8, 10], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_244

theorem s_COVER_Q3_246 : FcLB (evalCNF [[3, 4], [9, 11], [2, 8, 9], [3, 5, 7], [4, 8, 10], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_224

theorem s_COVER_Q3_247 : FcLB (evalCNF [[1, 2], [1, 5], [5, 7], [9, 11], [2, 8, 9], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_111

theorem s_COVER_Q3_248 : FcLB (evalCNF [[4], [1, 2], [1, 5], [5, 7], [9, 11], [2, 8, 9], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_247

theorem s_COVER_Q3_249 : FcLB (evalCNF [[1, 2], [1, 5], [8, 10], [9, 11], [2, 8, 9], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_172

end FcKernel.Certs
