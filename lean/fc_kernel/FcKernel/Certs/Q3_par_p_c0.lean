import FcKernel.CertHelpers

namespace FcKernel.Certs

theorem s_Q3_par_p_0 : FcLB (evalCNF [[10, 11], [10, 13], [11, 14], [13, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_par_p_1 : FcLB (evalCNF [[12], [10, 11], [10, 13], [11, 14], [13, 17]]) 6 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_0

theorem s_Q3_par_p_2 : FcLB (evalCNF [[9], [12], [10, 11], [10, 13], [11, 14], [13, 17]]) 7 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_1

theorem s_Q3_par_p_3 : FcLB (evalCNF [[10, 11], [10, 13], [11, 14]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_par_p_4 : FcLB (evalCNF [[17], [10, 11], [10, 13], [11, 14]]) 5 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_3

theorem s_Q3_par_p_5 : FcLB (evalCNF [[10, 11], [10, 13], [11, 14], [12, 17], [13, 17]]) 7 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_par_p_4 s_Q3_par_p_0

theorem s_Q3_par_p_6 : FcLB (evalCNF [[9, 14], [10, 11], [10, 13], [11, 14], [12, 17], [13, 17]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_5

theorem s_Q3_par_p_7 : FcLB (evalCNF [[8, 12], [10, 11], [10, 13], [11, 14], [12, 17], [13, 17]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_5

theorem s_Q3_par_p_8 : FcLB (evalCNF [[8, 9], [8, 12], [9, 14]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_par_p_9 : FcLB (evalCNF [[17], [8, 9], [8, 12], [9, 14]]) 5 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_8

theorem s_Q3_par_p_10 : FcLB (evalCNF [[8, 9], [8, 12], [9, 14], [12, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_par_p_11 : FcLB (evalCNF [[8, 9], [8, 12], [9, 14], [12, 17], [13, 17]]) 7 :=
  cnf_split2 (v := 13) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_par_p_9 s_Q3_par_p_10

theorem s_Q3_par_p_12 : FcLB (evalCNF [[8, 9], [8, 12], [9, 14], [11, 14], [12, 17], [13, 17]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_11

theorem s_Q3_par_p_13 : FcLB (evalCNF [[8, 9], [8, 12], [9, 14], [10, 13], [12, 17], [13, 17]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_11

theorem s_Q3_par_p_14 : FcLB (evalCNF [[10, 11], [10, 13], [13, 17]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_par_p_15 : FcLB (evalCNF [[14], [10, 11], [10, 13], [13, 17]]) 5 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_14

theorem s_Q3_par_p_16 : FcLB (evalCNF [[9, 14], [10, 11], [10, 13], [11, 14], [13, 17]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_par_p_15 s_Q3_par_p_0

theorem s_Q3_par_p_17 : FcLB (evalCNF [[8, 9], [9, 14], [10, 11], [10, 13], [11, 14], [13, 17]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_16

theorem s_Q3_par_p_18 : FcLB (evalCNF [[8, 9], [8, 12], [12, 17]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_par_p_19 : FcLB (evalCNF [[14], [8, 9], [8, 12], [12, 17]]) 5 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_18

theorem s_Q3_par_p_20 : FcLB (evalCNF [[8, 9], [8, 12], [9, 14], [11, 14], [12, 17]]) 7 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_par_p_19 s_Q3_par_p_10

theorem s_Q3_par_p_21 : FcLB (evalCNF [[8, 9], [8, 12], [9, 14], [10, 11], [11, 14], [12, 17]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_20

theorem s_Q3_par_p_22 : FcLB (evalCNF [[12], [10, 11], [10, 13], [13, 17]]) 5 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_14

theorem s_Q3_par_p_23 : FcLB (evalCNF [[10, 11], [10, 13], [12, 17], [13, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_par_p_24 : FcLB (evalCNF [[8, 12], [10, 11], [10, 13], [12, 17], [13, 17]]) 7 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_par_p_22 s_Q3_par_p_23

theorem s_Q3_par_p_25 : FcLB (evalCNF [[8, 9], [8, 12], [10, 11], [10, 13], [12, 17], [13, 17]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_24

theorem s_Q3_par_p_26 : FcLB (evalCNF [[9], [10, 11], [10, 13], [11, 14]]) 5 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_3

theorem s_Q3_par_p_27 : FcLB (evalCNF [[9, 14], [10, 11], [10, 13], [11, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_par_p_28 : FcLB (evalCNF [[8, 9], [9, 14], [10, 11], [10, 13], [11, 14]]) 7 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_par_p_26 s_Q3_par_p_27

theorem s_Q3_par_p_29 : FcLB (evalCNF [[8, 9], [8, 12], [9, 14], [10, 11], [10, 13], [11, 14]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_28

theorem s_Q3_par_p_30 : FcLB (evalCNF [[14], [10, 11], [10, 13], [12, 17], [13, 17]]) 6 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_23

theorem s_Q3_par_p_31 : FcLB (evalCNF [[8], [14], [10, 11], [10, 13], [12, 17], [13, 17]]) 7 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_30

theorem s_Q3_par_p_32 : FcLB (evalCNF [[13], [8, 9], [8, 12], [9, 14], [12, 17]]) 6 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_10

theorem s_Q3_par_p_33 : FcLB (evalCNF [[11], [13], [8, 9], [8, 12], [9, 14], [12, 17]]) 7 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_32

theorem s_Q3_par_p_34 : FcLB (evalCNF [[8, 9], [8, 12], [12, 17], [13, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_par_p_35 : FcLB (evalCNF [[14], [8, 9], [8, 12], [12, 17], [13, 17]]) 6 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_34

theorem s_Q3_par_p_36 : FcLB (evalCNF [[10], [14], [8, 9], [8, 12], [12, 17], [13, 17]]) 7 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_35

theorem s_Q3_par_p_37 : FcLB (evalCNF [[17], [9, 14], [10, 11], [10, 13], [11, 14]]) 6 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_27

theorem s_Q3_par_p_38 : FcLB (evalCNF [[8], [17], [9, 14], [10, 11], [10, 13], [11, 14]]) 7 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_37

theorem s_Q3_par_p_39 : FcLB (evalCNF [[8, 9], [8, 12], [9, 14], [11, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_par_p_40 : FcLB (evalCNF [[17], [8, 9], [8, 12], [9, 14], [11, 14]]) 6 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_39

theorem s_Q3_par_p_41 : FcLB (evalCNF [[10], [17], [8, 9], [8, 12], [9, 14], [11, 14]]) 7 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_40

theorem s_Q3_par_p_42 : FcLB (evalCNF [[8, 12], [10, 13], [12, 17], [13, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_par_p_43 : FcLB (evalCNF [[11], [8, 12], [10, 13], [12, 17], [13, 17]]) 6 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_42

theorem s_Q3_par_p_44 : FcLB (evalCNF [[9], [11], [8, 12], [10, 13], [12, 17], [13, 17]]) 7 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_43

theorem s_Q3_par_p_45 : FcLB (evalCNF [[8, 9], [8, 12], [9, 14], [10, 11], [10, 13], [11, 14], [12, 17], [13, 17]]) 11 :=
  have hn : isNormCNF [[8, 9], [8, 12], [9, 14], [10, 11], [10, 13], [11, 14], [12, 17], [13, 17]] = true := rfl
  have hr0_8 : restrictCNF [[8, 9], [8, 12], [9, 14], [10, 11], [10, 13], [11, 14], [12, 17], [13, 17]] 8 false = [[9], [12], [10, 11], [10, 13], [11, 14], [13, 17]] := rfl
  have hn0_8 : isNormCNF [[9], [12], [10, 11], [10, 13], [11, 14], [13, 17]] = true := rfl
  have hr1_8 : restrictCNF [[8, 9], [8, 12], [9, 14], [10, 11], [10, 13], [11, 14], [12, 17], [13, 17]] 8 true = [[9, 14], [10, 11], [10, 13], [11, 14], [12, 17], [13, 17]] := rfl
  have hr0_9 : restrictCNF [[8, 9], [8, 12], [9, 14], [10, 11], [10, 13], [11, 14], [12, 17], [13, 17]] 9 false = [[8], [14], [10, 11], [10, 13], [12, 17], [13, 17]] := rfl
  have hn0_9 : isNormCNF [[8], [14], [10, 11], [10, 13], [12, 17], [13, 17]] = true := rfl
  have hr1_9 : restrictCNF [[8, 9], [8, 12], [9, 14], [10, 11], [10, 13], [11, 14], [12, 17], [13, 17]] 9 true = [[8, 12], [10, 11], [10, 13], [11, 14], [12, 17], [13, 17]] := rfl
  have hn1_9 : isNormCNF [[8, 12], [10, 11], [10, 13], [11, 14], [12, 17], [13, 17]] = true := rfl
  have hr0_10 : restrictCNF [[8, 9], [8, 12], [9, 14], [10, 11], [10, 13], [11, 14], [12, 17], [13, 17]] 10 false = [[11], [13], [8, 9], [8, 12], [9, 14], [12, 17]] := rfl
  have hn0_10 : isNormCNF [[11], [13], [8, 9], [8, 12], [9, 14], [12, 17]] = true := rfl
  have hr1_10 : restrictCNF [[8, 9], [8, 12], [9, 14], [10, 11], [10, 13], [11, 14], [12, 17], [13, 17]] 10 true = [[8, 9], [8, 12], [9, 14], [11, 14], [12, 17], [13, 17]] := rfl
  have hn1_10 : isNormCNF [[8, 9], [8, 12], [9, 14], [11, 14], [12, 17], [13, 17]] = true := rfl
  have hr0_11 : restrictCNF [[8, 9], [8, 12], [9, 14], [10, 11], [10, 13], [11, 14], [12, 17], [13, 17]] 11 false = [[10], [14], [8, 9], [8, 12], [12, 17], [13, 17]] := rfl
  have hn0_11 : isNormCNF [[10], [14], [8, 9], [8, 12], [12, 17], [13, 17]] = true := rfl
  have hr1_11 : restrictCNF [[8, 9], [8, 12], [9, 14], [10, 11], [10, 13], [11, 14], [12, 17], [13, 17]] 11 true = [[8, 9], [8, 12], [9, 14], [10, 13], [12, 17], [13, 17]] := rfl
  have hn1_11 : isNormCNF [[8, 9], [8, 12], [9, 14], [10, 13], [12, 17], [13, 17]] = true := rfl
  have hr0_12 : restrictCNF [[8, 9], [8, 12], [9, 14], [10, 11], [10, 13], [11, 14], [12, 17], [13, 17]] 12 false = [[8], [17], [9, 14], [10, 11], [10, 13], [11, 14]] := rfl
  have hn0_12 : isNormCNF [[8], [17], [9, 14], [10, 11], [10, 13], [11, 14]] = true := rfl
  have hr1_12 : restrictCNF [[8, 9], [8, 12], [9, 14], [10, 11], [10, 13], [11, 14], [12, 17], [13, 17]] 12 true = [[8, 9], [9, 14], [10, 11], [10, 13], [11, 14], [13, 17]] := rfl
  have hn1_12 : isNormCNF [[8, 9], [9, 14], [10, 11], [10, 13], [11, 14], [13, 17]] = true := rfl
  have hr0_13 : restrictCNF [[8, 9], [8, 12], [9, 14], [10, 11], [10, 13], [11, 14], [12, 17], [13, 17]] 13 false = [[10], [17], [8, 9], [8, 12], [9, 14], [11, 14]] := rfl
  have hn0_13 : isNormCNF [[10], [17], [8, 9], [8, 12], [9, 14], [11, 14]] = true := rfl
  have hr1_13 : restrictCNF [[8, 9], [8, 12], [9, 14], [10, 11], [10, 13], [11, 14], [12, 17], [13, 17]] 13 true = [[8, 9], [8, 12], [9, 14], [10, 11], [11, 14], [12, 17]] := rfl
  have hn1_13 : isNormCNF [[8, 9], [8, 12], [9, 14], [10, 11], [11, 14], [12, 17]] = true := rfl
  have hr0_14 : restrictCNF [[8, 9], [8, 12], [9, 14], [10, 11], [10, 13], [11, 14], [12, 17], [13, 17]] 14 false = [[9], [11], [8, 12], [10, 13], [12, 17], [13, 17]] := rfl
  have hn0_14 : isNormCNF [[9], [11], [8, 12], [10, 13], [12, 17], [13, 17]] = true := rfl
  have hr1_14 : restrictCNF [[8, 9], [8, 12], [9, 14], [10, 11], [10, 13], [11, 14], [12, 17], [13, 17]] 14 true = [[8, 9], [8, 12], [10, 11], [10, 13], [12, 17], [13, 17]] := rfl
  have hn1_14 : isNormCNF [[8, 9], [8, 12], [10, 11], [10, 13], [12, 17], [13, 17]] = true := rfl
  have hr0_17 : restrictCNF [[8, 9], [8, 12], [9, 14], [10, 11], [10, 13], [11, 14], [12, 17], [13, 17]] 17 false = [[12], [13], [8, 9], [9, 14], [10, 11], [11, 14]] := rfl
  have hn0_17 : isNormCNF [[12], [13], [8, 9], [9, 14], [10, 11], [11, 14]] = true := rfl
  have hr1_17 : restrictCNF [[8, 9], [8, 12], [9, 14], [10, 11], [10, 13], [11, 14], [12, 17], [13, 17]] 17 true = [[8, 9], [8, 12], [9, 14], [10, 11], [10, 13], [11, 14]] := rfl
  have hn1_17 : isNormCNF [[8, 9], [8, 12], [9, 14], [10, 11], [10, 13], [11, 14]] = true := rfl
  cnf_first_gate (vs := [8, 9, 10, 11, 12, 13, 14, 17]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_par_p_2 rfl (le_of_ble rfl) s_Q3_par_p_6) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_Q3_par_p_7) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_par_p_6) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_Q3_par_p_6)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_par_p_2 rfl (le_of_ble rfl) s_Q3_par_p_6) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_par_p_12) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_par_p_6) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_par_p_6)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_par_p_2 rfl (le_of_ble rfl) s_Q3_par_p_6) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_par_p_13) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_par_p_6) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_par_p_6)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_par_p_2 rfl (le_of_ble rfl) s_Q3_par_p_6) (fg_km2_d2 hn hn0_8 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_par_p_17) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_par_p_6) (fg_km1_d2 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_par_p_6)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_par_p_2 rfl (le_of_ble rfl) s_Q3_par_p_6) (fg_km2_d2 hn hn0_8 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_par_p_21) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_par_p_6) (fg_km1_d2 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_par_p_6)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_par_p_2 rfl (le_of_ble rfl) s_Q3_par_p_6) (fg_km2_d2 hn hn0_8 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_par_p_25) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_par_p_6) (fg_km1_d2 hn hn1_14 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_par_p_6)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_8 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_2 rfl (le_of_ble rfl) s_Q3_par_p_6) (fg_km2_d2 hn hn0_8 hr0_8 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_29) (fg_km1_d2 hn hn0_17 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_6) (fg_km1_d2 hn hn1_17 hr1_8 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_6)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_par_p_31 rfl (le_of_ble rfl) s_Q3_par_p_7) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_par_p_12) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_par_p_7) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_par_p_7)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_par_p_31 rfl (le_of_ble rfl) s_Q3_par_p_7) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_par_p_13) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_par_p_7) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_par_p_7)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_par_p_31 rfl (le_of_ble rfl) s_Q3_par_p_7) (fg_km2_d2 hn hn0_9 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_par_p_17) (fg_km1_d2 hn hn0_12 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_par_p_7) (fg_km1_d2 hn hn1_12 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_par_p_7)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_par_p_31 rfl (le_of_ble rfl) s_Q3_par_p_7) (fg_km2_d2 hn hn0_9 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_par_p_21) (fg_km1_d2 hn hn0_13 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_par_p_7) (fg_km1_d2 hn hn1_13 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_par_p_7)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_par_p_31 rfl (le_of_ble rfl) s_Q3_par_p_7) (fg_km2_d2 hn hn0_9 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_par_p_25) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_par_p_7) (fg_km1_d2 hn hn1_14 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_par_p_7)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_9 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_31 rfl (le_of_ble rfl) s_Q3_par_p_7) (fg_km2_d2 hn hn0_9 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_29) (fg_km1_d2 hn hn0_17 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_7) (fg_km1_d2 hn hn1_17 hr1_9 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_7)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_par_p_33 rfl (le_of_ble rfl) s_Q3_par_p_12) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_par_p_13) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_par_p_12) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_par_p_12)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_par_p_33 rfl (le_of_ble rfl) s_Q3_par_p_12) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_par_p_17) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_par_p_12) (fg_km1_d2 hn hn1_12 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_par_p_12)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_par_p_33 rfl (le_of_ble rfl) s_Q3_par_p_12) (fg_km2_d2 hn hn0_10 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_par_p_21) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_par_p_12) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_par_p_12)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_par_p_33 rfl (le_of_ble rfl) s_Q3_par_p_12) (fg_km2_d2 hn hn0_10 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_par_p_25) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_par_p_12) (fg_km1_d2 hn hn1_14 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_par_p_12)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_10 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_33 rfl (le_of_ble rfl) s_Q3_par_p_12) (fg_km2_d2 hn hn0_10 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_29) (fg_km1_d2 hn hn0_17 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_12) (fg_km1_d2 hn hn1_17 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_12)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_par_p_36 rfl (le_of_ble rfl) s_Q3_par_p_13) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_par_p_17) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_par_p_13) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_par_p_13)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_par_p_36 rfl (le_of_ble rfl) s_Q3_par_p_13) (fg_km2_d2 hn hn0_11 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_par_p_21) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_par_p_13) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_par_p_13)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_par_p_36 rfl (le_of_ble rfl) s_Q3_par_p_13) (fg_km2_d2 hn hn0_11 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_par_p_25) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_par_p_13) (fg_km1_d2 hn hn1_14 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_par_p_13)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_11 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_36 rfl (le_of_ble rfl) s_Q3_par_p_13) (fg_km2_d2 hn hn0_11 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_29) (fg_km1_d2 hn hn0_17 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_13) (fg_km1_d2 hn hn1_17 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_13)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_par_p_38 rfl (le_of_ble rfl) s_Q3_par_p_17) (fg_km2_d2 hn hn0_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_par_p_21) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_par_p_17) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_par_p_17)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_par_p_38 rfl (le_of_ble rfl) s_Q3_par_p_17) (fg_km2_d2 hn hn0_12 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_par_p_25) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_par_p_17) (fg_km1_d2 hn hn1_14 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_par_p_17)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_38 rfl (le_of_ble rfl) s_Q3_par_p_17) (fg_km2_d2 hn hn0_12 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_29) (fg_km1_d2 hn hn0_17 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_17) (fg_km1_d2 hn hn1_17 hr1_12 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_17)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_par_p_41 rfl (le_of_ble rfl) s_Q3_par_p_21) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_par_p_25) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_par_p_21) (fg_km1_d2 hn hn1_14 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_par_p_21)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_13 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_41 rfl (le_of_ble rfl) s_Q3_par_p_21) (fg_km2_d2 hn hn0_13 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_29) (fg_km1_d2 hn hn0_17 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_21) (fg_km1_d2 hn hn1_17 hr1_13 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_21)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_14 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_44 rfl (le_of_ble rfl) s_Q3_par_p_25) (fg_km2_d2 hn hn0_14 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_29) (fg_km1_d2 hn hn0_17 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_25) (fg_km1_d2 hn hn1_17 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_25)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_Q3_par_p_46 : FcLB (evalCNF [[8, 9], [8, 12], [9, 14], [10, 11], [10, 13], [12, 17], [11, 14, 16], [13, 16, 17]]) 12 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_45

theorem s_Q3_par_p_47 : FcLB (evalCNF [[8, 9], [8, 12], [10, 11], [10, 13], [9, 14, 15], [11, 14, 16], [12, 15, 17], [13, 16, 17]]) 13 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_46

theorem s_Q3_par_p_48 : FcLB (evalCNF [[10, 11], [10, 13], [11, 16]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_par_p_49 : FcLB (evalCNF [[17], [10, 11], [10, 13], [11, 16]]) 5 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_48

theorem s_Q3_par_p_50 : FcLB (evalCNF [[10, 11], [10, 13], [11, 16], [13, 16, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_par_p_51 : FcLB (evalCNF [[10, 11], [10, 13], [11, 16], [15, 17], [13, 16, 17]]) 7 :=
  cnf_split2 (v := 15) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_par_p_49 s_Q3_par_p_50

theorem s_Q3_par_p_52 : FcLB (evalCNF [[10, 11], [10, 13], [15, 17], [11, 14, 16], [13, 16, 17]]) 8 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_51

theorem s_Q3_par_p_53 : FcLB (evalCNF [[9], [10, 11], [10, 13], [15, 17], [11, 14, 16], [13, 16, 17]]) 9 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_52

theorem s_Q3_par_p_54 : FcLB (evalCNF [[14, 15], [15, 17]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Q3_par_p_55 : FcLB (evalCNF [[13], [14, 15], [15, 17]]) 3 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_54

theorem s_Q3_par_p_56 : FcLB (evalCNF [[11], [13], [14, 15], [15, 17]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_55

theorem s_Q3_par_p_57 : FcLB (evalCNF [[11, 14], [13, 17], [14, 15], [15, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_par_p_58 : FcLB (evalCNF [[10, 13], [13, 17], [14, 15], [15, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_par_p_59 : FcLB (evalCNF [[10, 11], [11, 14], [14, 15], [15, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_par_p_60 : FcLB (evalCNF [[10, 11], [10, 13], [13, 17], [15, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_par_p_61 : FcLB (evalCNF [[10, 11], [10, 13], [11, 14], [14, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_par_p_62 : FcLB (evalCNF [[13, 17], [15, 17]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Q3_par_p_63 : FcLB (evalCNF [[14], [13, 17], [15, 17]]) 3 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_62

theorem s_Q3_par_p_64 : FcLB (evalCNF [[10], [14], [13, 17], [15, 17]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_63

theorem s_Q3_par_p_65 : FcLB (evalCNF [[11, 14], [14, 15]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Q3_par_p_66 : FcLB (evalCNF [[17], [11, 14], [14, 15]]) 3 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_65

theorem s_Q3_par_p_67 : FcLB (evalCNF [[10], [17], [11, 14], [14, 15]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_66

theorem s_Q3_par_p_68 : FcLB (evalCNF [[10, 13], [13, 17]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Q3_par_p_69 : FcLB (evalCNF [[15], [10, 13], [13, 17]]) 3 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_68

theorem s_Q3_par_p_70 : FcLB (evalCNF [[11], [15], [10, 13], [13, 17]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_69

theorem s_Q3_par_p_71 : FcLB (evalCNF [[10, 11], [10, 13]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Q3_par_p_72 : FcLB (evalCNF [[17], [10, 11], [10, 13]]) 3 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_71

theorem s_Q3_par_p_73 : FcLB (evalCNF [[14], [17], [10, 11], [10, 13]]) 4 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_72

theorem s_Q3_par_p_74 : FcLB (evalCNF [[10, 11], [10, 13], [11, 14], [13, 17], [14, 15], [15, 17]]) 8 :=
  have hn : isNormCNF [[10, 11], [10, 13], [11, 14], [13, 17], [14, 15], [15, 17]] = true := rfl
  have hr0_10 : restrictCNF [[10, 11], [10, 13], [11, 14], [13, 17], [14, 15], [15, 17]] 10 false = [[11], [13], [14, 15], [15, 17]] := rfl
  have hn0_10 : isNormCNF [[11], [13], [14, 15], [15, 17]] = true := rfl
  have hr1_10 : restrictCNF [[10, 11], [10, 13], [11, 14], [13, 17], [14, 15], [15, 17]] 10 true = [[11, 14], [13, 17], [14, 15], [15, 17]] := rfl
  have hr0_11 : restrictCNF [[10, 11], [10, 13], [11, 14], [13, 17], [14, 15], [15, 17]] 11 false = [[10], [14], [13, 17], [15, 17]] := rfl
  have hn0_11 : isNormCNF [[10], [14], [13, 17], [15, 17]] = true := rfl
  have hr1_11 : restrictCNF [[10, 11], [10, 13], [11, 14], [13, 17], [14, 15], [15, 17]] 11 true = [[10, 13], [13, 17], [14, 15], [15, 17]] := rfl
  have hn1_11 : isNormCNF [[10, 13], [13, 17], [14, 15], [15, 17]] = true := rfl
  have hr0_13 : restrictCNF [[10, 11], [10, 13], [11, 14], [13, 17], [14, 15], [15, 17]] 13 false = [[10], [17], [11, 14], [14, 15]] := rfl
  have hn0_13 : isNormCNF [[10], [17], [11, 14], [14, 15]] = true := rfl
  have hr1_13 : restrictCNF [[10, 11], [10, 13], [11, 14], [13, 17], [14, 15], [15, 17]] 13 true = [[10, 11], [11, 14], [14, 15], [15, 17]] := rfl
  have hn1_13 : isNormCNF [[10, 11], [11, 14], [14, 15], [15, 17]] = true := rfl
  have hr0_14 : restrictCNF [[10, 11], [10, 13], [11, 14], [13, 17], [14, 15], [15, 17]] 14 false = [[11], [15], [10, 13], [13, 17]] := rfl
  have hn0_14 : isNormCNF [[11], [15], [10, 13], [13, 17]] = true := rfl
  have hr1_14 : restrictCNF [[10, 11], [10, 13], [11, 14], [13, 17], [14, 15], [15, 17]] 14 true = [[10, 11], [10, 13], [13, 17], [15, 17]] := rfl
  have hn1_14 : isNormCNF [[10, 11], [10, 13], [13, 17], [15, 17]] = true := rfl
  have hr0_15 : restrictCNF [[10, 11], [10, 13], [11, 14], [13, 17], [14, 15], [15, 17]] 15 false = [[14], [17], [10, 11], [10, 13]] := rfl
  have hn0_15 : isNormCNF [[14], [17], [10, 11], [10, 13]] = true := rfl
  have hr1_15 : restrictCNF [[10, 11], [10, 13], [11, 14], [13, 17], [14, 15], [15, 17]] 15 true = [[10, 11], [10, 13], [11, 14], [13, 17]] := rfl
  have hn1_15 : isNormCNF [[10, 11], [10, 13], [11, 14], [13, 17]] = true := rfl
  have hr0_17 : restrictCNF [[10, 11], [10, 13], [11, 14], [13, 17], [14, 15], [15, 17]] 17 false = [[13], [15], [10, 11], [11, 14]] := rfl
  have hn0_17 : isNormCNF [[13], [15], [10, 11], [11, 14]] = true := rfl
  have hr1_17 : restrictCNF [[10, 11], [10, 13], [11, 14], [13, 17], [14, 15], [15, 17]] 17 true = [[10, 11], [10, 13], [11, 14], [14, 15]] := rfl
  have hn1_17 : isNormCNF [[10, 11], [10, 13], [11, 14], [14, 15]] = true := rfl
  cnf_first_gate (vs := [10, 11, 13, 14, 15, 17]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_par_p_56 rfl (le_of_ble rfl) s_Q3_par_p_57) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_par_p_58) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_par_p_57) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_par_p_57)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_par_p_56 rfl (le_of_ble rfl) s_Q3_par_p_57) (fg_km2_d2 hn hn0_10 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_par_p_59) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_par_p_57) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_par_p_57)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_par_p_56 rfl (le_of_ble rfl) s_Q3_par_p_57) (fg_km2_d2 hn hn0_10 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_par_p_60) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_par_p_57) (fg_km1_d2 hn hn1_14 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_par_p_57)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_10 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_par_p_56 rfl (le_of_ble rfl) s_Q3_par_p_57) (fg_km2_d2 hn hn0_10 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_par_p_0) (fg_km1_d2 hn hn0_15 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_par_p_57) (fg_km1_d2 hn hn1_15 hr1_10 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_par_p_57)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_10 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_56 rfl (le_of_ble rfl) s_Q3_par_p_57) (fg_km2_d2 hn hn0_10 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_61) (fg_km1_d2 hn hn0_17 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_57) (fg_km1_d2 hn hn1_17 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_57)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_par_p_64 rfl (le_of_ble rfl) s_Q3_par_p_58) (fg_km2_d2 hn hn0_11 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_par_p_59) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_par_p_58) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_par_p_58)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_par_p_64 rfl (le_of_ble rfl) s_Q3_par_p_58) (fg_km2_d2 hn hn0_11 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_par_p_60) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_par_p_58) (fg_km1_d2 hn hn1_14 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_par_p_58)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_11 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_par_p_64 rfl (le_of_ble rfl) s_Q3_par_p_58) (fg_km2_d2 hn hn0_11 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_par_p_0) (fg_km1_d2 hn hn0_15 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_par_p_58) (fg_km1_d2 hn hn1_15 hr1_11 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_par_p_58)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_11 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_64 rfl (le_of_ble rfl) s_Q3_par_p_58) (fg_km2_d2 hn hn0_11 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_61) (fg_km1_d2 hn hn0_17 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_58) (fg_km1_d2 hn hn1_17 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_58)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_par_p_67 rfl (le_of_ble rfl) s_Q3_par_p_59) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_par_p_60) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_par_p_59) (fg_km1_d2 hn hn1_14 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_par_p_59)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_13 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_par_p_67 rfl (le_of_ble rfl) s_Q3_par_p_59) (fg_km2_d2 hn hn0_13 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_par_p_0) (fg_km1_d2 hn hn0_15 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_par_p_59) (fg_km1_d2 hn hn1_15 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_par_p_59)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_13 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_67 rfl (le_of_ble rfl) s_Q3_par_p_59) (fg_km2_d2 hn hn0_13 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_61) (fg_km1_d2 hn hn0_17 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_59) (fg_km1_d2 hn hn1_17 hr1_13 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_59)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_14 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_par_p_70 rfl (le_of_ble rfl) s_Q3_par_p_60) (fg_km2_d2 hn hn0_14 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_par_p_0) (fg_km1_d2 hn hn0_15 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_par_p_60) (fg_km1_d2 hn hn1_15 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_par_p_60)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_14 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_70 rfl (le_of_ble rfl) s_Q3_par_p_60) (fg_km2_d2 hn hn0_14 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_61) (fg_km1_d2 hn hn0_17 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_60) (fg_km1_d2 hn hn1_17 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_60)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_15 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_73 rfl (le_of_ble rfl) s_Q3_par_p_0) (fg_km2_d2 hn hn0_15 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_61) (fg_km1_d2 hn hn0_17 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_0) (fg_km1_d2 hn hn1_17 hr1_15 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_0)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_Q3_par_p_75 : FcLB (evalCNF [[10, 11], [10, 13], [14, 15], [15, 17], [11, 14, 16], [13, 16, 17]]) 9 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_74

theorem s_Q3_par_p_76 : FcLB (evalCNF [[8], [10, 11], [10, 13], [14, 15], [15, 17], [11, 14, 16], [13, 16, 17]]) 10 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_75

theorem s_Q3_par_p_77 : FcLB (evalCNF [[10, 11], [10, 13], [15, 17], [9, 14, 15], [11, 14, 16], [13, 16, 17]]) 10 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_75

theorem s_Q3_par_p_78 : FcLB (evalCNF [[14, 16], [15, 17], [16, 17]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_par_p_79 : FcLB (evalCNF [[9], [14, 16], [15, 17], [16, 17]]) 5 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_78

theorem s_Q3_par_p_80 : FcLB (evalCNF [[14, 16], [15, 17], [16, 17], [9, 14, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_par_p_81 : FcLB (evalCNF [[8, 9], [14, 16], [15, 17], [16, 17], [9, 14, 15]]) 7 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_par_p_79 s_Q3_par_p_80

theorem s_Q3_par_p_82 : FcLB (evalCNF [[14, 16], [15, 17], [9, 14, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_par_p_83 : FcLB (evalCNF [[8, 9], [15, 17], [9, 14, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_par_p_84 : FcLB (evalCNF [[15]]) 0 :=
  cnf_triv [[15]]

theorem s_Q3_par_p_85 : FcLB (evalCNF [[15, 17]]) 1 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_84

theorem s_Q3_par_p_86 : FcLB (evalCNF [[14], [15, 17]]) 2 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_85

theorem s_Q3_par_p_87 : FcLB (evalCNF [[14, 16], [15, 17]]) 3 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_86

theorem s_Q3_par_p_88 : FcLB (evalCNF [[9], [14, 16], [15, 17]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_87

theorem s_Q3_par_p_89 : FcLB (evalCNF [[8], [15, 17]]) 2 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_85

theorem s_Q3_par_p_90 : FcLB (evalCNF [[8, 9], [15, 17]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_89

theorem s_Q3_par_p_91 : FcLB (evalCNF [[14], [8, 9], [15, 17]]) 4 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_90

theorem s_Q3_par_p_92 : FcLB (evalCNF [[9], [14], [15, 17]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_86

theorem s_Q3_par_p_93 : FcLB (evalCNF [[8, 9], [14, 16], [15, 17], [9, 14, 15]]) 7 :=
  cnf_f1_pair_cc (v1 := 8) (v2 := 16) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Q3_par_p_82 s_Q3_par_p_83 s_Q3_par_p_88 s_Q3_par_p_91 s_Q3_par_p_92

theorem s_Q3_par_p_94 : FcLB (evalCNF [[8, 9], [14, 16], [15, 17], [9, 14, 15], [13, 16, 17]]) 9 :=
  cnf_split2 (v := 13) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_par_p_81 s_Q3_par_p_93

theorem s_Q3_par_p_95 : FcLB (evalCNF [[8, 9], [15, 17], [9, 14, 15], [11, 14, 16], [13, 16, 17]]) 10 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_94

theorem s_Q3_par_p_96 : FcLB (evalCNF [[10], [8, 9], [14, 16], [15, 17], [9, 14, 15], [13, 16, 17]]) 10 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_94

theorem s_Q3_par_p_97 : FcLB (evalCNF [[10, 13], [13, 17], [15, 17]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_par_p_98 : FcLB (evalCNF [[9], [10, 13], [13, 17], [15, 17]]) 5 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_97

theorem s_Q3_par_p_99 : FcLB (evalCNF [[9, 15], [10, 13], [13, 17], [15, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_par_p_100 : FcLB (evalCNF [[8, 9], [9, 15], [10, 13], [13, 17], [15, 17]]) 7 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_par_p_98 s_Q3_par_p_99

theorem s_Q3_par_p_101 : FcLB (evalCNF [[8, 9], [9, 15], [10, 13], [15, 17], [13, 16, 17]]) 8 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_100

theorem s_Q3_par_p_102 : FcLB (evalCNF [[8, 9], [10, 13], [15, 17], [9, 14, 15], [13, 16, 17]]) 9 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_101

theorem s_Q3_par_p_103 : FcLB (evalCNF [[14, 15], [15, 17], [16, 17], [11, 14, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_par_p_104 : FcLB (evalCNF [[11, 16], [15, 17], [16, 17]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_par_p_105 : FcLB (evalCNF [[15, 17], [16, 17], [11, 14, 16]]) 5 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_104

theorem s_Q3_par_p_106 : FcLB (evalCNF [[15, 17], [16, 17], [9, 14, 15], [11, 14, 16]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_par_p_103 s_Q3_par_p_105

theorem s_Q3_par_p_107 : FcLB (evalCNF [[8, 9], [15, 17], [16, 17], [9, 14, 15], [11, 14, 16]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_106

theorem s_Q3_par_p_108 : FcLB (evalCNF [[10], [8, 9], [15, 17], [16, 17], [9, 14, 15], [11, 14, 16]]) 9 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_107

theorem s_Q3_par_p_109 : FcLB (evalCNF [[11, 14], [15, 17], [9, 14, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_par_p_110 : FcLB (evalCNF [[11], [15, 17]]) 2 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_85

theorem s_Q3_par_p_111 : FcLB (evalCNF [[11, 14], [15, 17]]) 3 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_110

theorem s_Q3_par_p_112 : FcLB (evalCNF [[9], [11, 14], [15, 17]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_111

theorem s_Q3_par_p_113 : FcLB (evalCNF [[8, 9], [11, 14], [15, 17], [9, 14, 15]]) 7 :=
  cnf_f1_pair_cc (v1 := 8) (v2 := 11) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Q3_par_p_109 s_Q3_par_p_83 s_Q3_par_p_112 s_Q3_par_p_91 s_Q3_par_p_92

theorem s_Q3_par_p_114 : FcLB (evalCNF [[8, 9], [15, 17], [9, 14, 15], [11, 14, 16]]) 8 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_113

theorem s_Q3_par_p_115 : FcLB (evalCNF [[8, 9], [10, 11], [15, 17], [9, 14, 15], [11, 14, 16]]) 9 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_114

theorem s_Q3_par_p_116 : FcLB (evalCNF [[9], [10, 11], [10, 13], [11, 16], [15, 17], [13, 16, 17]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_51

theorem s_Q3_par_p_117 : FcLB (evalCNF [[9, 15], [10, 11], [10, 13], [11, 16], [15, 17], [13, 16, 17]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_51

theorem s_Q3_par_p_118 : FcLB (evalCNF [[8, 9], [9, 15], [10, 11], [10, 13], [11, 16], [15, 17], [13, 16, 17]]) 10 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_par_p_116 s_Q3_par_p_117

theorem s_Q3_par_p_119 : FcLB (evalCNF [[8, 9], [9, 14], [10, 11], [10, 13], [11, 14, 16]]) 8 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_28

theorem s_Q3_par_p_120 : FcLB (evalCNF [[17], [8, 9], [9, 14], [10, 11], [10, 13], [11, 14, 16]]) 9 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_119

theorem s_Q3_par_p_121 : FcLB (evalCNF [[10, 11], [10, 13], [13, 16]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_par_p_122 : FcLB (evalCNF [[10, 11], [10, 13], [13, 16, 17]]) 5 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_121

theorem s_Q3_par_p_123 : FcLB (evalCNF [[10, 11], [10, 13], [11, 14, 16], [13, 16, 17]]) 7 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_par_p_50 s_Q3_par_p_122

theorem s_Q3_par_p_124 : FcLB (evalCNF [[8], [10, 11], [10, 13], [11, 14, 16], [13, 16, 17]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_123

theorem s_Q3_par_p_125 : FcLB (evalCNF [[8, 9], [10, 11], [10, 13], [11, 14, 16], [13, 16, 17]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_124

theorem s_Q3_par_p_126 : FcLB (evalCNF [[10, 11], [10, 13], [11, 14], [13, 17], [15, 17], [9, 14, 15]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_74

theorem s_Q3_par_p_127 : FcLB (evalCNF [[8, 9], [10, 11], [10, 13], [11, 14], [13, 17], [15, 17], [9, 14, 15]]) 10 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_126

theorem s_Q3_par_p_128 : FcLB (evalCNF [[8, 9], [10, 11], [10, 13], [9, 14, 15], [11, 14, 16]]) 9 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_119

theorem s_Q3_par_p_129 : FcLB (evalCNF [[8, 9], [10, 11], [10, 13], [15, 17], [9, 14, 15], [11, 14, 16], [13, 16, 17]]) 12 :=
  have hn : isNormCNF [[8, 9], [10, 11], [10, 13], [15, 17], [9, 14, 15], [11, 14, 16], [13, 16, 17]] = true := rfl
  have hr0_8 : restrictCNF [[8, 9], [10, 11], [10, 13], [15, 17], [9, 14, 15], [11, 14, 16], [13, 16, 17]] 8 false = [[9], [10, 11], [10, 13], [15, 17], [11, 14, 16], [13, 16, 17]] := rfl
  have hn0_8 : isNormCNF [[9], [10, 11], [10, 13], [15, 17], [11, 14, 16], [13, 16, 17]] = true := rfl
  have hr1_8 : restrictCNF [[8, 9], [10, 11], [10, 13], [15, 17], [9, 14, 15], [11, 14, 16], [13, 16, 17]] 8 true = [[10, 11], [10, 13], [15, 17], [9, 14, 15], [11, 14, 16], [13, 16, 17]] := rfl
  have hr0_9 : restrictCNF [[8, 9], [10, 11], [10, 13], [15, 17], [9, 14, 15], [11, 14, 16], [13, 16, 17]] 9 false = [[8], [10, 11], [10, 13], [14, 15], [15, 17], [11, 14, 16], [13, 16, 17]] := rfl
  have hn0_9 : isNormCNF [[8], [10, 11], [10, 13], [14, 15], [15, 17], [11, 14, 16], [13, 16, 17]] = true := rfl
  have hr1_9 : restrictCNF [[8, 9], [10, 11], [10, 13], [15, 17], [9, 14, 15], [11, 14, 16], [13, 16, 17]] 9 true = [[10, 11], [10, 13], [15, 17], [11, 14, 16], [13, 16, 17]] := rfl
  have hn1_9 : isNormCNF [[10, 11], [10, 13], [15, 17], [11, 14, 16], [13, 16, 17]] = true := rfl
  have hr0_10 : restrictCNF [[8, 9], [10, 11], [10, 13], [15, 17], [9, 14, 15], [11, 14, 16], [13, 16, 17]] 10 false = [[11], [13], [8, 9], [15, 17], [9, 14, 15]] := rfl
  have hn0_10 : isNormCNF [[11], [13], [8, 9], [15, 17], [9, 14, 15]] = true := rfl
  have hr1_10 : restrictCNF [[8, 9], [10, 11], [10, 13], [15, 17], [9, 14, 15], [11, 14, 16], [13, 16, 17]] 10 true = [[8, 9], [15, 17], [9, 14, 15], [11, 14, 16], [13, 16, 17]] := rfl
  have hn1_10 : isNormCNF [[8, 9], [15, 17], [9, 14, 15], [11, 14, 16], [13, 16, 17]] = true := rfl
  have hr0_11 : restrictCNF [[8, 9], [10, 11], [10, 13], [15, 17], [9, 14, 15], [11, 14, 16], [13, 16, 17]] 11 false = [[10], [8, 9], [14, 16], [15, 17], [9, 14, 15], [13, 16, 17]] := rfl
  have hn0_11 : isNormCNF [[10], [8, 9], [14, 16], [15, 17], [9, 14, 15], [13, 16, 17]] = true := rfl
  have hr1_11 : restrictCNF [[8, 9], [10, 11], [10, 13], [15, 17], [9, 14, 15], [11, 14, 16], [13, 16, 17]] 11 true = [[8, 9], [10, 13], [15, 17], [9, 14, 15], [13, 16, 17]] := rfl
  have hn1_11 : isNormCNF [[8, 9], [10, 13], [15, 17], [9, 14, 15], [13, 16, 17]] = true := rfl
  have hr0_13 : restrictCNF [[8, 9], [10, 11], [10, 13], [15, 17], [9, 14, 15], [11, 14, 16], [13, 16, 17]] 13 false = [[10], [8, 9], [15, 17], [16, 17], [9, 14, 15], [11, 14, 16]] := rfl
  have hn0_13 : isNormCNF [[10], [8, 9], [15, 17], [16, 17], [9, 14, 15], [11, 14, 16]] = true := rfl
  have hr1_13 : restrictCNF [[8, 9], [10, 11], [10, 13], [15, 17], [9, 14, 15], [11, 14, 16], [13, 16, 17]] 13 true = [[8, 9], [10, 11], [15, 17], [9, 14, 15], [11, 14, 16]] := rfl
  have hn1_13 : isNormCNF [[8, 9], [10, 11], [15, 17], [9, 14, 15], [11, 14, 16]] = true := rfl
  have hr0_14 : restrictCNF [[8, 9], [10, 11], [10, 13], [15, 17], [9, 14, 15], [11, 14, 16], [13, 16, 17]] 14 false = [[8, 9], [9, 15], [10, 11], [10, 13], [11, 16], [15, 17], [13, 16, 17]] := rfl
  have hn0_14 : isNormCNF [[8, 9], [9, 15], [10, 11], [10, 13], [11, 16], [15, 17], [13, 16, 17]] = true := rfl
  have hr1_14 : restrictCNF [[8, 9], [10, 11], [10, 13], [15, 17], [9, 14, 15], [11, 14, 16], [13, 16, 17]] 14 true = [[8, 9], [10, 11], [10, 13], [15, 17], [13, 16, 17]] := rfl
  have hn1_14 : isNormCNF [[8, 9], [10, 11], [10, 13], [15, 17], [13, 16, 17]] = true := rfl
  have hr0_15 : restrictCNF [[8, 9], [10, 11], [10, 13], [15, 17], [9, 14, 15], [11, 14, 16], [13, 16, 17]] 15 false = [[17], [8, 9], [9, 14], [10, 11], [10, 13], [11, 14, 16]] := rfl
  have hn0_15 : isNormCNF [[17], [8, 9], [9, 14], [10, 11], [10, 13], [11, 14, 16]] = true := rfl
  have hr1_15 : restrictCNF [[8, 9], [10, 11], [10, 13], [15, 17], [9, 14, 15], [11, 14, 16], [13, 16, 17]] 15 true = [[8, 9], [10, 11], [10, 13], [11, 14, 16], [13, 16, 17]] := rfl
  have hn1_15 : isNormCNF [[8, 9], [10, 11], [10, 13], [11, 14, 16], [13, 16, 17]] = true := rfl
  have hr0_16 : restrictCNF [[8, 9], [10, 11], [10, 13], [15, 17], [9, 14, 15], [11, 14, 16], [13, 16, 17]] 16 false = [[8, 9], [10, 11], [10, 13], [11, 14], [13, 17], [15, 17], [9, 14, 15]] := rfl
  have hn0_16 : isNormCNF [[8, 9], [10, 11], [10, 13], [11, 14], [13, 17], [15, 17], [9, 14, 15]] = true := rfl
  have hr1_16 : restrictCNF [[8, 9], [10, 11], [10, 13], [15, 17], [9, 14, 15], [11, 14, 16], [13, 16, 17]] 16 true = [[8, 9], [10, 11], [10, 13], [15, 17], [9, 14, 15]] := rfl
  have hn1_16 : isNormCNF [[8, 9], [10, 11], [10, 13], [15, 17], [9, 14, 15]] = true := rfl
  have hr0_17 : restrictCNF [[8, 9], [10, 11], [10, 13], [15, 17], [9, 14, 15], [11, 14, 16], [13, 16, 17]] 17 false = [[15], [8, 9], [10, 11], [10, 13], [13, 16], [11, 14, 16]] := rfl
  have hn0_17 : isNormCNF [[15], [8, 9], [10, 11], [10, 13], [13, 16], [11, 14, 16]] = true := rfl
  have hr1_17 : restrictCNF [[8, 9], [10, 11], [10, 13], [15, 17], [9, 14, 15], [11, 14, 16], [13, 16, 17]] 17 true = [[8, 9], [10, 11], [10, 13], [9, 14, 15], [11, 14, 16]] := rfl
  have hn1_17 : isNormCNF [[8, 9], [10, 11], [10, 13], [9, 14, 15], [11, 14, 16]] = true := rfl
  cnf_first_gate (vs := [8, 9, 10, 11, 13, 14, 15, 16, 17]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_par_p_53) (fg_km4 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_par_p_76) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_par_p_77) (fg_km1_d1 hn hr1_8 rfl (le_of_ble rfl) s_Q3_par_p_77)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_par_p_53) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_par_p_53) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_par_p_77) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_par_p_77)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_par_p_53) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_par_p_53) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_par_p_77) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_par_p_77)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_par_p_53) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_par_p_53) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_par_p_77) (fg_km1_d2 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_par_p_77)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_par_p_53) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_par_p_53) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_par_p_77) (fg_km1_d2 hn hn1_14 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_par_p_77)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_8 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_par_p_53) (fg_km1_d2 hn hn1_15 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_par_p_53) (fg_km1_d2 hn hn0_15 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_par_p_77) (fg_km1_d2 hn hn1_15 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_par_p_77)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_8 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_par_p_53) (fg_km1_d2 hn hn1_16 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_par_p_53) (fg_km1_d2 hn hn0_16 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_par_p_77) (fg_km1_d2 hn hn1_16 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_par_p_77)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_8 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_53) (fg_km1_d2 hn hn1_17 hr0_8 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_53) (fg_km1_d2 hn hn0_17 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_77) (fg_km1_d2 hn hn1_17 hr1_8 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_77)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_par_p_76) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_par_p_76) (fg_km3 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_par_p_76) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_par_p_95)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_par_p_76) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_par_p_76) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_par_p_96) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_par_p_102)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_par_p_76) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_par_p_76) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_par_p_108) (fg_km2_d2 hn hn1_9 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_par_p_115)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_par_p_76) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_par_p_76) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_par_p_118) (fg_km3 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_par_p_76)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_9 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_par_p_76) (fg_km1_d2 hn hn1_15 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_par_p_76) (fg_km2_d2 hn hn1_9 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_par_p_120) (fg_km2_d2 hn hn1_9 hr1_9 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_par_p_125)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_par_p_76) (fg_km1_d2 hn hn1_16 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_par_p_76) (fg_km2_d2 hn hn1_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_par_p_127) (fg_km3 hn hn1_16 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_par_p_76)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_76) (fg_km1_d2 hn hn1_17 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_76) (fg_km3 hn hn0_17 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_76) (fg_km2_d2 hn hn1_9 hr1_9 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_128)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_par_p_96) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_par_p_102) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_par_p_95) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_par_p_95)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_par_p_108) (fg_km2_d2 hn hn0_10 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_par_p_115) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_par_p_95) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_par_p_95)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_par_p_118) (fg_km3 hn hn1_14 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_par_p_95) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_par_p_95) (fg_km1_d2 hn hn1_14 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_par_p_95)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_par_p_120) (fg_km2_d2 hn hn0_10 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_par_p_125) (fg_km1_d2 hn hn0_15 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_par_p_95) (fg_km1_d2 hn hn1_15 hr1_10 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_par_p_95)) (forall_mem_cons (forall_bool2 (fg_km2_d1 hn hr0_16 rfl (le_of_ble rfl) s_Q3_par_p_127) (fg_km3 hn hn1_16 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_par_p_95) (fg_km1_d2 hn hn0_16 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_par_p_95) (fg_km1_d2 hn hn1_16 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_par_p_95)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_17 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_95) (fg_km2_d2 hn hn0_10 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_128) (fg_km1_d2 hn hn0_17 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_95) (fg_km1_d2 hn hn1_17 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_95)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_par_p_96) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_par_p_96) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_par_p_102) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_par_p_102)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_par_p_96) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_par_p_96) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_par_p_102) (fg_km1_d2 hn hn1_14 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_par_p_102)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_11 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_par_p_96) (fg_km1_d2 hn hn1_15 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_par_p_96) (fg_km1_d2 hn hn0_15 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_par_p_102) (fg_km1_d2 hn hn1_15 hr1_11 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_par_p_102)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_11 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_par_p_96) (fg_km1_d2 hn hn1_16 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_par_p_96) (fg_km1_d2 hn hn0_16 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_par_p_102) (fg_km1_d2 hn hn1_16 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_par_p_102)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_11 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_96) (fg_km1_d2 hn hn1_17 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_96) (fg_km1_d2 hn hn0_17 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_102) (fg_km1_d2 hn hn1_17 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_102)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_par_p_108) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_par_p_108) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_par_p_115) (fg_km1_d2 hn hn1_14 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_par_p_115)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_13 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_par_p_108) (fg_km1_d2 hn hn1_15 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_par_p_108) (fg_km1_d2 hn hn0_15 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_par_p_115) (fg_km1_d2 hn hn1_15 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_par_p_115)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_13 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_par_p_108) (fg_km1_d2 hn hn1_16 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_par_p_108) (fg_km1_d2 hn hn0_16 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_par_p_115) (fg_km1_d2 hn hn1_16 hr1_13 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_par_p_115)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_108) (fg_km1_d2 hn hn1_17 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_108) (fg_km1_d2 hn hn0_17 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_115) (fg_km1_d2 hn hn1_17 hr1_13 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_115)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_14 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_par_p_118) (fg_km1_d2 hn hn1_15 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_par_p_118) (fg_km2_d2 hn hn1_14 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_par_p_120) (fg_km2_d2 hn hn1_14 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_par_p_125)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_par_p_118) (fg_km1_d2 hn hn1_16 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_par_p_118) (fg_km2_d2 hn hn1_14 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_par_p_127) (fg_km3 hn hn1_16 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_par_p_118)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_118) (fg_km1_d2 hn hn1_17 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_118) (fg_km3 hn hn0_17 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_118) (fg_km2_d2 hn hn1_14 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_128)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_par_p_120) (fg_km1_d2 hn hn1_16 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_par_p_120) (fg_km1_d2 hn hn0_16 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_par_p_125) (fg_km1_d2 hn hn1_16 hr1_15 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_par_p_125)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_15 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_120) (fg_km1_d2 hn hn1_17 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_120) (fg_km1_d2 hn hn0_17 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_125) (fg_km1_d2 hn hn1_17 hr1_15 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_125)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_127) (fg_km1_d2 hn hn1_17 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_127) (fg_km3 hn hn0_17 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_127) (fg_km2_d2 hn hn1_16 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_128)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_Q3_par_p_130 : FcLB (evalCNF [[8, 9], [10, 11], [10, 13], [9, 14, 15], [11, 14, 16], [12, 15, 17], [13, 16, 17]]) 13 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_129

theorem s_Q3_par_p_131 : FcLB (evalCNF [[8, 9], [10, 11], [10, 13], [2, 8, 12], [9, 14, 15], [11, 14, 16], [12, 15, 17], [13, 16, 17]]) 15 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_par_p_47 s_Q3_par_p_130

theorem s_Q3_par_p_132 : FcLB (evalCNF [[14, 15], [14, 16], [15, 17], [13, 16, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_par_p_133 : FcLB (evalCNF [[13, 16], [14, 15], [14, 16]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_par_p_134 : FcLB (evalCNF [[14, 15], [14, 16], [13, 16, 17]]) 5 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_133

theorem s_Q3_par_p_135 : FcLB (evalCNF [[14, 15], [14, 16], [12, 15, 17], [13, 16, 17]]) 7 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_par_p_132 s_Q3_par_p_134

theorem s_Q3_par_p_136 : FcLB (evalCNF [[10, 13], [14, 15], [14, 16], [12, 15, 17], [13, 16, 17]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_135

theorem s_Q3_par_p_137 : FcLB (evalCNF [[8], [10, 13], [14, 15], [14, 16], [12, 15, 17], [13, 16, 17]]) 9 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_136

theorem s_Q3_par_p_138 : FcLB (evalCNF [[12, 17], [14, 16], [13, 16, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_par_p_139 : FcLB (evalCNF [[10, 13], [14, 16], [13, 16, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_par_p_140 : FcLB (evalCNF [[12]]) 0 :=
  cnf_triv [[12]]

theorem s_Q3_par_p_141 : FcLB (evalCNF [[12, 17]]) 1 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_140

theorem s_Q3_par_p_142 : FcLB (evalCNF [[14], [12, 17]]) 2 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_141

theorem s_Q3_par_p_143 : FcLB (evalCNF [[12, 17], [14, 16]]) 3 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_142

theorem s_Q3_par_p_144 : FcLB (evalCNF [[13], [12, 17], [14, 16]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_143

theorem s_Q3_par_p_145 : FcLB (evalCNF [[14]]) 0 :=
  cnf_triv [[14]]

theorem s_Q3_par_p_146 : FcLB (evalCNF [[14, 16]]) 1 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_145

theorem s_Q3_par_p_147 : FcLB (evalCNF [[10], [14, 16]]) 2 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_146

theorem s_Q3_par_p_148 : FcLB (evalCNF [[10, 13], [14, 16]]) 3 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_147

theorem s_Q3_par_p_149 : FcLB (evalCNF [[17], [10, 13], [14, 16]]) 4 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_148

theorem s_Q3_par_p_150 : FcLB (evalCNF [[17], [14, 16]]) 2 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_146

theorem s_Q3_par_p_151 : FcLB (evalCNF [[13], [17], [14, 16]]) 3 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_150

theorem s_Q3_par_p_152 : FcLB (evalCNF [[10, 13], [12, 17], [14, 16], [13, 16, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 10) (v2 := 12) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Q3_par_p_138 s_Q3_par_p_139 s_Q3_par_p_144 s_Q3_par_p_149 s_Q3_par_p_151

theorem s_Q3_par_p_153 : FcLB (evalCNF [[10, 13], [14, 16], [12, 15, 17], [13, 16, 17]]) 8 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_152

theorem s_Q3_par_p_154 : FcLB (evalCNF [[8, 12], [10, 13], [14, 16], [12, 15, 17], [13, 16, 17]]) 9 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_153

theorem s_Q3_par_p_155 : FcLB (evalCNF [[14, 15], [14, 16], [15, 17]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_par_p_156 : FcLB (evalCNF [[13], [14, 15], [14, 16], [15, 17]]) 5 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_155

theorem s_Q3_par_p_157 : FcLB (evalCNF [[10, 13], [14, 15], [14, 16], [15, 17], [13, 16, 17]]) 7 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_par_p_156 s_Q3_par_p_132

theorem s_Q3_par_p_158 : FcLB (evalCNF [[14, 16], [15, 17], [13, 16, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_par_p_159 : FcLB (evalCNF [[10, 13], [15, 17], [13, 16, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_par_p_160 : FcLB (evalCNF [[13], [14, 16], [15, 17]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_87

theorem s_Q3_par_p_161 : FcLB (evalCNF [[10], [15, 17]]) 2 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_85

theorem s_Q3_par_p_162 : FcLB (evalCNF [[10, 13], [15, 17]]) 3 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_161

theorem s_Q3_par_p_163 : FcLB (evalCNF [[16], [10, 13], [15, 17]]) 4 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_162

theorem s_Q3_par_p_164 : FcLB (evalCNF [[16], [15, 17]]) 2 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_85

theorem s_Q3_par_p_165 : FcLB (evalCNF [[13], [16], [15, 17]]) 3 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_164

theorem s_Q3_par_p_166 : FcLB (evalCNF [[10, 13], [14, 16], [15, 17], [13, 16, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 10) (v2 := 14) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Q3_par_p_158 s_Q3_par_p_159 s_Q3_par_p_160 s_Q3_par_p_163 s_Q3_par_p_165

theorem s_Q3_par_p_167 : FcLB (evalCNF [[10, 13], [14, 16], [15, 17], [9, 14, 15], [13, 16, 17]]) 9 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_par_p_157 s_Q3_par_p_166

theorem s_Q3_par_p_168 : FcLB (evalCNF [[10, 13], [14, 16], [9, 14, 15], [12, 15, 17], [13, 16, 17]]) 10 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_167

theorem s_Q3_par_p_169 : FcLB (evalCNF [[8, 9], [8, 12], [9, 14], [12, 17], [14, 16]]) 7 :=
  cnf_split2 (v := 16) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_par_p_19 s_Q3_par_p_10

theorem s_Q3_par_p_170 : FcLB (evalCNF [[8, 9], [8, 12], [14, 16], [9, 14, 15], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_169

theorem s_Q3_par_p_171 : FcLB (evalCNF [[13], [8, 9], [8, 12], [14, 16], [9, 14, 15], [12, 15, 17]]) 9 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_170

theorem s_Q3_par_p_172 : FcLB (evalCNF [[14, 16], [16, 17]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Q3_par_p_173 : FcLB (evalCNF [[12], [14, 16], [16, 17]]) 3 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_172

theorem s_Q3_par_p_174 : FcLB (evalCNF [[9], [12], [14, 16], [16, 17]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_173

theorem s_Q3_par_p_175 : FcLB (evalCNF [[9, 14], [12, 17], [14, 16], [16, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_par_p_176 : FcLB (evalCNF [[8, 12], [12, 17], [14, 16], [16, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_par_p_177 : FcLB (evalCNF [[8, 9], [9, 14], [14, 16], [16, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_par_p_178 : FcLB (evalCNF [[8, 9], [8, 12], [12, 17], [16, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_par_p_179 : FcLB (evalCNF [[8, 9], [8, 12], [9, 14], [14, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_par_p_180 : FcLB (evalCNF [[12, 17], [16, 17]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Q3_par_p_181 : FcLB (evalCNF [[14], [12, 17], [16, 17]]) 3 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_180

theorem s_Q3_par_p_182 : FcLB (evalCNF [[8], [14], [12, 17], [16, 17]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_181

theorem s_Q3_par_p_183 : FcLB (evalCNF [[9, 14], [14, 16]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Q3_par_p_184 : FcLB (evalCNF [[17], [9, 14], [14, 16]]) 3 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_183

theorem s_Q3_par_p_185 : FcLB (evalCNF [[8], [17], [9, 14], [14, 16]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_184

theorem s_Q3_par_p_186 : FcLB (evalCNF [[8, 12], [12, 17]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Q3_par_p_187 : FcLB (evalCNF [[16], [8, 12], [12, 17]]) 3 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_186

theorem s_Q3_par_p_188 : FcLB (evalCNF [[9], [16], [8, 12], [12, 17]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_187

theorem s_Q3_par_p_189 : FcLB (evalCNF [[8, 9], [8, 12]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Q3_par_p_190 : FcLB (evalCNF [[17], [8, 9], [8, 12]]) 3 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_189

theorem s_Q3_par_p_191 : FcLB (evalCNF [[14], [17], [8, 9], [8, 12]]) 4 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_190

theorem s_Q3_par_p_192 : FcLB (evalCNF [[8, 9], [8, 12], [9, 14], [12, 17], [14, 16], [16, 17]]) 8 :=
  have hn : isNormCNF [[8, 9], [8, 12], [9, 14], [12, 17], [14, 16], [16, 17]] = true := rfl
  have hr0_8 : restrictCNF [[8, 9], [8, 12], [9, 14], [12, 17], [14, 16], [16, 17]] 8 false = [[9], [12], [14, 16], [16, 17]] := rfl
  have hn0_8 : isNormCNF [[9], [12], [14, 16], [16, 17]] = true := rfl
  have hr1_8 : restrictCNF [[8, 9], [8, 12], [9, 14], [12, 17], [14, 16], [16, 17]] 8 true = [[9, 14], [12, 17], [14, 16], [16, 17]] := rfl
  have hr0_9 : restrictCNF [[8, 9], [8, 12], [9, 14], [12, 17], [14, 16], [16, 17]] 9 false = [[8], [14], [12, 17], [16, 17]] := rfl
  have hn0_9 : isNormCNF [[8], [14], [12, 17], [16, 17]] = true := rfl
  have hr1_9 : restrictCNF [[8, 9], [8, 12], [9, 14], [12, 17], [14, 16], [16, 17]] 9 true = [[8, 12], [12, 17], [14, 16], [16, 17]] := rfl
  have hn1_9 : isNormCNF [[8, 12], [12, 17], [14, 16], [16, 17]] = true := rfl
  have hr0_12 : restrictCNF [[8, 9], [8, 12], [9, 14], [12, 17], [14, 16], [16, 17]] 12 false = [[8], [17], [9, 14], [14, 16]] := rfl
  have hn0_12 : isNormCNF [[8], [17], [9, 14], [14, 16]] = true := rfl
  have hr1_12 : restrictCNF [[8, 9], [8, 12], [9, 14], [12, 17], [14, 16], [16, 17]] 12 true = [[8, 9], [9, 14], [14, 16], [16, 17]] := rfl
  have hn1_12 : isNormCNF [[8, 9], [9, 14], [14, 16], [16, 17]] = true := rfl
  have hr0_14 : restrictCNF [[8, 9], [8, 12], [9, 14], [12, 17], [14, 16], [16, 17]] 14 false = [[9], [16], [8, 12], [12, 17]] := rfl
  have hn0_14 : isNormCNF [[9], [16], [8, 12], [12, 17]] = true := rfl
  have hr1_14 : restrictCNF [[8, 9], [8, 12], [9, 14], [12, 17], [14, 16], [16, 17]] 14 true = [[8, 9], [8, 12], [12, 17], [16, 17]] := rfl
  have hn1_14 : isNormCNF [[8, 9], [8, 12], [12, 17], [16, 17]] = true := rfl
  have hr0_16 : restrictCNF [[8, 9], [8, 12], [9, 14], [12, 17], [14, 16], [16, 17]] 16 false = [[14], [17], [8, 9], [8, 12]] := rfl
  have hn0_16 : isNormCNF [[14], [17], [8, 9], [8, 12]] = true := rfl
  have hr1_16 : restrictCNF [[8, 9], [8, 12], [9, 14], [12, 17], [14, 16], [16, 17]] 16 true = [[8, 9], [8, 12], [9, 14], [12, 17]] := rfl
  have hn1_16 : isNormCNF [[8, 9], [8, 12], [9, 14], [12, 17]] = true := rfl
  have hr0_17 : restrictCNF [[8, 9], [8, 12], [9, 14], [12, 17], [14, 16], [16, 17]] 17 false = [[12], [16], [8, 9], [9, 14]] := rfl
  have hn0_17 : isNormCNF [[12], [16], [8, 9], [9, 14]] = true := rfl
  have hr1_17 : restrictCNF [[8, 9], [8, 12], [9, 14], [12, 17], [14, 16], [16, 17]] 17 true = [[8, 9], [8, 12], [9, 14], [14, 16]] := rfl
  have hn1_17 : isNormCNF [[8, 9], [8, 12], [9, 14], [14, 16]] = true := rfl
  cnf_first_gate (vs := [8, 9, 12, 14, 16, 17]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_par_p_174 rfl (le_of_ble rfl) s_Q3_par_p_175) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_Q3_par_p_176) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_par_p_175) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_Q3_par_p_175)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_par_p_174 rfl (le_of_ble rfl) s_Q3_par_p_175) (fg_km2_d2 hn hn0_8 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_par_p_177) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_par_p_175) (fg_km1_d2 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_par_p_175)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_par_p_174 rfl (le_of_ble rfl) s_Q3_par_p_175) (fg_km2_d2 hn hn0_8 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_par_p_178) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_par_p_175) (fg_km1_d2 hn hn1_14 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_par_p_175)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_8 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_par_p_174 rfl (le_of_ble rfl) s_Q3_par_p_175) (fg_km2_d2 hn hn0_8 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_par_p_10) (fg_km1_d2 hn hn0_16 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_par_p_175) (fg_km1_d2 hn hn1_16 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_par_p_175)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_8 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_174 rfl (le_of_ble rfl) s_Q3_par_p_175) (fg_km2_d2 hn hn0_8 hr0_8 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_179) (fg_km1_d2 hn hn0_17 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_175) (fg_km1_d2 hn hn1_17 hr1_8 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_175)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_par_p_182 rfl (le_of_ble rfl) s_Q3_par_p_176) (fg_km2_d2 hn hn0_9 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_par_p_177) (fg_km1_d2 hn hn0_12 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_par_p_176) (fg_km1_d2 hn hn1_12 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_par_p_176)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_par_p_182 rfl (le_of_ble rfl) s_Q3_par_p_176) (fg_km2_d2 hn hn0_9 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_par_p_178) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_par_p_176) (fg_km1_d2 hn hn1_14 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_par_p_176)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_par_p_182 rfl (le_of_ble rfl) s_Q3_par_p_176) (fg_km2_d2 hn hn0_9 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_par_p_10) (fg_km1_d2 hn hn0_16 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_par_p_176) (fg_km1_d2 hn hn1_16 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_par_p_176)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_9 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_182 rfl (le_of_ble rfl) s_Q3_par_p_176) (fg_km2_d2 hn hn0_9 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_179) (fg_km1_d2 hn hn0_17 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_176) (fg_km1_d2 hn hn1_17 hr1_9 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_176)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_par_p_185 rfl (le_of_ble rfl) s_Q3_par_p_177) (fg_km2_d2 hn hn0_12 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_par_p_178) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_par_p_177) (fg_km1_d2 hn hn1_14 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_par_p_177)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_par_p_185 rfl (le_of_ble rfl) s_Q3_par_p_177) (fg_km2_d2 hn hn0_12 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_par_p_10) (fg_km1_d2 hn hn0_16 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_par_p_177) (fg_km1_d2 hn hn1_16 hr1_12 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_par_p_177)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_185 rfl (le_of_ble rfl) s_Q3_par_p_177) (fg_km2_d2 hn hn0_12 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_179) (fg_km1_d2 hn hn0_17 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_177) (fg_km1_d2 hn hn1_17 hr1_12 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_177)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_14 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_par_p_188 rfl (le_of_ble rfl) s_Q3_par_p_178) (fg_km2_d2 hn hn0_14 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_par_p_10) (fg_km1_d2 hn hn0_16 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_par_p_178) (fg_km1_d2 hn hn1_16 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_par_p_178)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_14 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_188 rfl (le_of_ble rfl) s_Q3_par_p_178) (fg_km2_d2 hn hn0_14 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_179) (fg_km1_d2 hn hn0_17 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_178) (fg_km1_d2 hn hn1_17 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_178)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_16 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_191 rfl (le_of_ble rfl) s_Q3_par_p_10) (fg_km2_d2 hn hn0_16 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_179) (fg_km1_d2 hn hn0_17 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_10) (fg_km1_d2 hn hn1_17 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_10)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_Q3_par_p_193 : FcLB (evalCNF [[8, 9], [8, 12], [14, 16], [16, 17], [9, 14, 15], [12, 15, 17]]) 9 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_192

theorem s_Q3_par_p_194 : FcLB (evalCNF [[8, 9], [8, 12], [14, 16], [9, 14, 15], [12, 15, 17], [13, 16, 17]]) 10 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_193

theorem s_Q3_par_p_195 : FcLB (evalCNF [[8], [10, 13], [14, 16], [15, 17], [9, 14, 15], [13, 16, 17]]) 10 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_167

theorem s_Q3_par_p_196 : FcLB (evalCNF [[10, 13], [13, 16], [14, 16]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_par_p_197 : FcLB (evalCNF [[9], [10, 13], [13, 16], [14, 16]]) 5 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_196

theorem s_Q3_par_p_198 : FcLB (evalCNF [[9, 14], [10, 13], [13, 16], [14, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_par_p_199 : FcLB (evalCNF [[8, 9], [9, 14], [10, 13], [13, 16], [14, 16]]) 7 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_par_p_197 s_Q3_par_p_198

theorem s_Q3_par_p_200 : FcLB (evalCNF [[8, 9], [9, 14], [10, 13], [14, 16], [13, 16, 17]]) 8 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_199

theorem s_Q3_par_p_201 : FcLB (evalCNF [[8, 9], [10, 13], [14, 16], [9, 14, 15], [13, 16, 17]]) 9 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_200

theorem s_Q3_par_p_202 : FcLB (evalCNF [[10], [8, 9], [8, 12], [14, 16], [16, 17], [9, 14, 15], [12, 15, 17]]) 10 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_193

theorem s_Q3_par_p_203 : FcLB (evalCNF [[10, 13], [12, 17], [13, 17]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_par_p_204 : FcLB (evalCNF [[8], [10, 13], [12, 17], [13, 17]]) 5 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_203

theorem s_Q3_par_p_205 : FcLB (evalCNF [[8, 9], [8, 12], [10, 13], [12, 17], [13, 17]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_par_p_204 s_Q3_par_p_42

theorem s_Q3_par_p_206 : FcLB (evalCNF [[8, 9], [8, 12], [10, 13], [12, 17], [13, 16, 17]]) 8 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_205

theorem s_Q3_par_p_207 : FcLB (evalCNF [[8, 9], [8, 12], [10, 13], [12, 15, 17], [13, 16, 17]]) 9 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_206

theorem s_Q3_par_p_208 : FcLB (evalCNF [[8, 9], [8, 12], [9, 14], [12, 17], [14, 16], [13, 16, 17]]) 9 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_192

theorem s_Q3_par_p_209 : FcLB (evalCNF [[8, 9], [8, 12], [9, 14], [10, 13], [12, 17], [14, 16], [13, 16, 17]]) 10 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_208

theorem s_Q3_par_p_210 : FcLB (evalCNF [[8, 9], [8, 12], [10, 13], [13, 17], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_205

theorem s_Q3_par_p_211 : FcLB (evalCNF [[14], [8, 9], [8, 12], [10, 13], [13, 17], [12, 15, 17]]) 9 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_210

theorem s_Q3_par_p_212 : FcLB (evalCNF [[8, 9], [8, 12], [9, 15], [12, 15, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_par_p_213 : FcLB (evalCNF [[8, 9], [8, 12], [12, 15]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_par_p_214 : FcLB (evalCNF [[8, 9], [8, 12], [12, 15, 17]]) 5 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_213

theorem s_Q3_par_p_215 : FcLB (evalCNF [[8, 9], [8, 12], [9, 14, 15], [12, 15, 17]]) 7 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_par_p_212 s_Q3_par_p_214

theorem s_Q3_par_p_216 : FcLB (evalCNF [[10], [8, 9], [8, 12], [9, 14, 15], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_215

theorem s_Q3_par_p_217 : FcLB (evalCNF [[8, 9], [8, 12], [10, 13], [9, 14, 15], [12, 15, 17]]) 9 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_216

theorem s_Q3_par_p_218 : FcLB (evalCNF [[14], [8, 9], [8, 12], [12, 15]]) 5 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_213

theorem s_Q3_par_p_219 : FcLB (evalCNF [[8, 9], [8, 12], [12, 15], [9, 14, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_par_p_220 : FcLB (evalCNF [[8, 9], [8, 12], [12, 15], [14, 16], [9, 14, 15]]) 7 :=
  cnf_split2 (v := 16) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_par_p_218 s_Q3_par_p_219

theorem s_Q3_par_p_221 : FcLB (evalCNF [[13], [8, 9], [8, 12], [12, 15], [14, 16], [9, 14, 15]]) 8 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_220

theorem s_Q3_par_p_222 : FcLB (evalCNF [[8, 9], [8, 12], [12, 15], [13, 16], [14, 16], [9, 14, 15]]) 8 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_220

theorem s_Q3_par_p_223 : FcLB (evalCNF [[8, 9], [8, 12], [10, 13], [12, 15], [13, 16], [14, 16], [9, 14, 15]]) 10 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_par_p_221 s_Q3_par_p_222

theorem s_Q3_par_p_224 : FcLB (evalCNF [[8, 9], [8, 12], [10, 13], [14, 16], [9, 14, 15], [12, 15, 17], [13, 16, 17]]) 12 :=
  have hn : isNormCNF [[8, 9], [8, 12], [10, 13], [14, 16], [9, 14, 15], [12, 15, 17], [13, 16, 17]] = true := rfl
  have hr0_8 : restrictCNF [[8, 9], [8, 12], [10, 13], [14, 16], [9, 14, 15], [12, 15, 17], [13, 16, 17]] 8 false = [[9], [12], [10, 13], [14, 16], [13, 16, 17]] := rfl
  have hn0_8 : isNormCNF [[9], [12], [10, 13], [14, 16], [13, 16, 17]] = true := rfl
  have hr1_8 : restrictCNF [[8, 9], [8, 12], [10, 13], [14, 16], [9, 14, 15], [12, 15, 17], [13, 16, 17]] 8 true = [[10, 13], [14, 16], [9, 14, 15], [12, 15, 17], [13, 16, 17]] := rfl
  have hr0_9 : restrictCNF [[8, 9], [8, 12], [10, 13], [14, 16], [9, 14, 15], [12, 15, 17], [13, 16, 17]] 9 false = [[8], [10, 13], [14, 15], [14, 16], [12, 15, 17], [13, 16, 17]] := rfl
  have hn0_9 : isNormCNF [[8], [10, 13], [14, 15], [14, 16], [12, 15, 17], [13, 16, 17]] = true := rfl
  have hr1_9 : restrictCNF [[8, 9], [8, 12], [10, 13], [14, 16], [9, 14, 15], [12, 15, 17], [13, 16, 17]] 9 true = [[8, 12], [10, 13], [14, 16], [12, 15, 17], [13, 16, 17]] := rfl
  have hn1_9 : isNormCNF [[8, 12], [10, 13], [14, 16], [12, 15, 17], [13, 16, 17]] = true := rfl
  have hr0_10 : restrictCNF [[8, 9], [8, 12], [10, 13], [14, 16], [9, 14, 15], [12, 15, 17], [13, 16, 17]] 10 false = [[13], [8, 9], [8, 12], [14, 16], [9, 14, 15], [12, 15, 17]] := rfl
  have hn0_10 : isNormCNF [[13], [8, 9], [8, 12], [14, 16], [9, 14, 15], [12, 15, 17]] = true := rfl
  have hr1_10 : restrictCNF [[8, 9], [8, 12], [10, 13], [14, 16], [9, 14, 15], [12, 15, 17], [13, 16, 17]] 10 true = [[8, 9], [8, 12], [14, 16], [9, 14, 15], [12, 15, 17], [13, 16, 17]] := rfl
  have hn1_10 : isNormCNF [[8, 9], [8, 12], [14, 16], [9, 14, 15], [12, 15, 17], [13, 16, 17]] = true := rfl
  have hr0_12 : restrictCNF [[8, 9], [8, 12], [10, 13], [14, 16], [9, 14, 15], [12, 15, 17], [13, 16, 17]] 12 false = [[8], [10, 13], [14, 16], [15, 17], [9, 14, 15], [13, 16, 17]] := rfl
  have hn0_12 : isNormCNF [[8], [10, 13], [14, 16], [15, 17], [9, 14, 15], [13, 16, 17]] = true := rfl
  have hr1_12 : restrictCNF [[8, 9], [8, 12], [10, 13], [14, 16], [9, 14, 15], [12, 15, 17], [13, 16, 17]] 12 true = [[8, 9], [10, 13], [14, 16], [9, 14, 15], [13, 16, 17]] := rfl
  have hn1_12 : isNormCNF [[8, 9], [10, 13], [14, 16], [9, 14, 15], [13, 16, 17]] = true := rfl
  have hr0_13 : restrictCNF [[8, 9], [8, 12], [10, 13], [14, 16], [9, 14, 15], [12, 15, 17], [13, 16, 17]] 13 false = [[10], [8, 9], [8, 12], [14, 16], [16, 17], [9, 14, 15], [12, 15, 17]] := rfl
  have hn0_13 : isNormCNF [[10], [8, 9], [8, 12], [14, 16], [16, 17], [9, 14, 15], [12, 15, 17]] = true := rfl
  have hr1_13 : restrictCNF [[8, 9], [8, 12], [10, 13], [14, 16], [9, 14, 15], [12, 15, 17], [13, 16, 17]] 13 true = [[8, 9], [8, 12], [14, 16], [9, 14, 15], [12, 15, 17]] := rfl
  have hn1_13 : isNormCNF [[8, 9], [8, 12], [14, 16], [9, 14, 15], [12, 15, 17]] = true := rfl
  have hr0_14 : restrictCNF [[8, 9], [8, 12], [10, 13], [14, 16], [9, 14, 15], [12, 15, 17], [13, 16, 17]] 14 false = [[16], [8, 9], [8, 12], [9, 15], [10, 13], [12, 15, 17]] := rfl
  have hn0_14 : isNormCNF [[16], [8, 9], [8, 12], [9, 15], [10, 13], [12, 15, 17]] = true := rfl
  have hr1_14 : restrictCNF [[8, 9], [8, 12], [10, 13], [14, 16], [9, 14, 15], [12, 15, 17], [13, 16, 17]] 14 true = [[8, 9], [8, 12], [10, 13], [12, 15, 17], [13, 16, 17]] := rfl
  have hn1_14 : isNormCNF [[8, 9], [8, 12], [10, 13], [12, 15, 17], [13, 16, 17]] = true := rfl
  have hr0_15 : restrictCNF [[8, 9], [8, 12], [10, 13], [14, 16], [9, 14, 15], [12, 15, 17], [13, 16, 17]] 15 false = [[8, 9], [8, 12], [9, 14], [10, 13], [12, 17], [14, 16], [13, 16, 17]] := rfl
  have hn0_15 : isNormCNF [[8, 9], [8, 12], [9, 14], [10, 13], [12, 17], [14, 16], [13, 16, 17]] = true := rfl
  have hr1_15 : restrictCNF [[8, 9], [8, 12], [10, 13], [14, 16], [9, 14, 15], [12, 15, 17], [13, 16, 17]] 15 true = [[8, 9], [8, 12], [10, 13], [14, 16], [13, 16, 17]] := rfl
  have hn1_15 : isNormCNF [[8, 9], [8, 12], [10, 13], [14, 16], [13, 16, 17]] = true := rfl
  have hr0_16 : restrictCNF [[8, 9], [8, 12], [10, 13], [14, 16], [9, 14, 15], [12, 15, 17], [13, 16, 17]] 16 false = [[14], [8, 9], [8, 12], [10, 13], [13, 17], [12, 15, 17]] := rfl
  have hn0_16 : isNormCNF [[14], [8, 9], [8, 12], [10, 13], [13, 17], [12, 15, 17]] = true := rfl
  have hr1_16 : restrictCNF [[8, 9], [8, 12], [10, 13], [14, 16], [9, 14, 15], [12, 15, 17], [13, 16, 17]] 16 true = [[8, 9], [8, 12], [10, 13], [9, 14, 15], [12, 15, 17]] := rfl
  have hn1_16 : isNormCNF [[8, 9], [8, 12], [10, 13], [9, 14, 15], [12, 15, 17]] = true := rfl
  have hr0_17 : restrictCNF [[8, 9], [8, 12], [10, 13], [14, 16], [9, 14, 15], [12, 15, 17], [13, 16, 17]] 17 false = [[8, 9], [8, 12], [10, 13], [12, 15], [13, 16], [14, 16], [9, 14, 15]] := rfl
  have hn0_17 : isNormCNF [[8, 9], [8, 12], [10, 13], [12, 15], [13, 16], [14, 16], [9, 14, 15]] = true := rfl
  have hr1_17 : restrictCNF [[8, 9], [8, 12], [10, 13], [14, 16], [9, 14, 15], [12, 15, 17], [13, 16, 17]] 17 true = [[8, 9], [8, 12], [10, 13], [14, 16], [9, 14, 15]] := rfl
  have hn1_17 : isNormCNF [[8, 9], [8, 12], [10, 13], [14, 16], [9, 14, 15]] = true := rfl
  cnf_first_gate (vs := [8, 9, 10, 12, 13, 14, 15, 16, 17]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_par_p_137) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_Q3_par_p_154) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_par_p_168) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_Q3_par_p_168)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_par_p_171) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_par_p_194) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_par_p_168) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_par_p_168)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_par_p_195) (fg_km2_d2 hn hn0_8 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_par_p_201) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_par_p_168) (fg_km1_d2 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_par_p_168)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_par_p_202) (fg_km3 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_par_p_168) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_par_p_168) (fg_km1_d2 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_par_p_168)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_par_p_168) (fg_km2_d2 hn hn0_8 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_par_p_207) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_par_p_168) (fg_km1_d2 hn hn1_14 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_par_p_168)) (forall_mem_cons (forall_bool2 (fg_km2_d1 hn hr0_15 rfl (le_of_ble rfl) s_Q3_par_p_209) (fg_km3 hn hn1_15 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_par_p_168) (fg_km1_d2 hn hn0_15 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_par_p_168) (fg_km1_d2 hn hn1_15 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_par_p_168)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_par_p_211) (fg_km2_d2 hn hn0_8 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_par_p_217) (fg_km1_d2 hn hn0_16 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_par_p_168) (fg_km1_d2 hn hn1_16 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_par_p_168)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_223) (fg_km3 hn hn1_17 hr1_8 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_168) (fg_km1_d2 hn hn0_17 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_168) (fg_km1_d2 hn hn1_17 hr1_8 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_168)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_par_p_137) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_par_p_137) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_par_p_154) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_par_p_154)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_par_p_137) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_par_p_137) (fg_km1_d2 hn hn0_12 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_par_p_154) (fg_km1_d2 hn hn1_12 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_par_p_154)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_par_p_137) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_par_p_137) (fg_km1_d2 hn hn0_13 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_par_p_154) (fg_km1_d2 hn hn1_13 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_par_p_154)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_par_p_137) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_par_p_137) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_par_p_154) (fg_km1_d2 hn hn1_14 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_par_p_154)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_9 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_par_p_137) (fg_km1_d2 hn hn1_15 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_par_p_137) (fg_km1_d2 hn hn0_15 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_par_p_154) (fg_km1_d2 hn hn1_15 hr1_9 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_par_p_154)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_par_p_137) (fg_km1_d2 hn hn1_16 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_par_p_137) (fg_km1_d2 hn hn0_16 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_par_p_154) (fg_km1_d2 hn hn1_16 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_par_p_154)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_137) (fg_km1_d2 hn hn1_17 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_137) (fg_km1_d2 hn hn0_17 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_154) (fg_km1_d2 hn hn1_17 hr1_9 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_154)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_par_p_171) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_par_p_171) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_par_p_194) (fg_km1_d2 hn hn1_12 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_par_p_194)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_par_p_171) (fg_km4 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_par_p_202) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_par_p_194) (fg_km1_d1 hn hr1_10 rfl (le_of_ble rfl) s_Q3_par_p_194)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_par_p_171) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_par_p_171) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_par_p_194) (fg_km1_d2 hn hn1_14 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_par_p_194)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_10 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_par_p_171) (fg_km1_d2 hn hn1_15 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_par_p_171) (fg_km1_d2 hn hn0_15 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_par_p_194) (fg_km1_d2 hn hn1_15 hr1_10 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_par_p_194)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_par_p_171) (fg_km1_d2 hn hn1_16 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_par_p_171) (fg_km1_d2 hn hn0_16 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_par_p_194) (fg_km1_d2 hn hn1_16 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_par_p_194)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_10 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_171) (fg_km1_d2 hn hn1_17 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_171) (fg_km1_d2 hn hn0_17 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_194) (fg_km1_d2 hn hn1_17 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_194)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_par_p_195) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_par_p_195) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_par_p_201) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_par_p_201)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_par_p_195) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_par_p_195) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_par_p_201) (fg_km1_d2 hn hn1_14 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_par_p_201)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_12 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_par_p_195) (fg_km1_d2 hn hn1_15 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_par_p_195) (fg_km1_d2 hn hn0_15 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_par_p_201) (fg_km1_d2 hn hn1_15 hr1_12 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_par_p_201)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_12 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_par_p_195) (fg_km1_d2 hn hn1_16 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_par_p_195) (fg_km1_d2 hn hn0_16 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_par_p_201) (fg_km1_d2 hn hn1_16 hr1_12 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_par_p_201)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_12 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_195) (fg_km1_d2 hn hn1_17 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_195) (fg_km1_d2 hn hn0_17 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_201) (fg_km1_d2 hn hn1_17 hr1_12 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_201)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_par_p_202) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_par_p_202) (fg_km3 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_par_p_202) (fg_km2_d2 hn hn1_13 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_par_p_207)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_13 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_par_p_202) (fg_km1_d2 hn hn1_15 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_par_p_202) (fg_km2_d2 hn hn1_13 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_par_p_209) (fg_km3 hn hn1_15 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_par_p_202)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_13 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_par_p_202) (fg_km1_d2 hn hn1_16 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_par_p_202) (fg_km2_d2 hn hn1_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_par_p_211) (fg_km2_d2 hn hn1_13 hr1_13 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_par_p_217)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_202) (fg_km1_d2 hn hn1_17 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_202) (fg_km2_d2 hn hn1_13 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_223) (fg_km3 hn hn1_17 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_202)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_par_p_209) (fg_km4 hn hn0_14 hr0_14 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_par_p_209) (fg_km1_d2 hn hn0_15 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_par_p_207) (fg_km1_d2 hn hn1_15 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_par_p_207)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_par_p_211) (fg_km2_d2 hn hn0_14 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_par_p_217) (fg_km1_d2 hn hn0_16 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_par_p_207) (fg_km1_d2 hn hn1_16 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_par_p_207)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_223) (fg_km4 hn hn0_14 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_223) (fg_km1_d2 hn hn0_17 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_207) (fg_km1_d2 hn hn1_17 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_207)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_par_p_209) (fg_km1_d2 hn hn1_16 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_par_p_209) (fg_km2_d2 hn hn1_15 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_par_p_211) (fg_km2_d2 hn hn1_15 hr1_15 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_par_p_217)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_15 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_209) (fg_km1_d2 hn hn1_17 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_209) (fg_km2_d2 hn hn1_15 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_223) (fg_km3 hn hn1_17 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_209)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_211) (fg_km1_d2 hn hn1_17 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_211) (fg_km1_d2 hn hn0_17 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_217) (fg_km1_d2 hn hn1_17 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_217)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_Q3_par_p_225 : FcLB (evalCNF [[8, 9], [8, 12], [10, 13], [9, 14, 15], [11, 14, 16], [12, 15, 17], [13, 16, 17]]) 13 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_224

theorem s_Q3_par_p_226 : FcLB (evalCNF [[11, 16], [12, 17], [13, 16, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_par_p_227 : FcLB (evalCNF [[10, 13], [12, 17], [13, 16, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_par_p_228 : FcLB (evalCNF [[11], [12, 17]]) 2 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_141

theorem s_Q3_par_p_229 : FcLB (evalCNF [[11, 16], [12, 17]]) 3 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_228

theorem s_Q3_par_p_230 : FcLB (evalCNF [[13], [11, 16], [12, 17]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_229

theorem s_Q3_par_p_231 : FcLB (evalCNF [[10], [12, 17]]) 2 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_141

theorem s_Q3_par_p_232 : FcLB (evalCNF [[10, 13], [12, 17]]) 3 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_231

theorem s_Q3_par_p_233 : FcLB (evalCNF [[16], [10, 13], [12, 17]]) 4 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_232

theorem s_Q3_par_p_234 : FcLB (evalCNF [[16], [12, 17]]) 2 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_141

theorem s_Q3_par_p_235 : FcLB (evalCNF [[13], [16], [12, 17]]) 3 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_234

theorem s_Q3_par_p_236 : FcLB (evalCNF [[10, 13], [11, 16], [12, 17], [13, 16, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 10) (v2 := 11) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Q3_par_p_226 s_Q3_par_p_227 s_Q3_par_p_230 s_Q3_par_p_233 s_Q3_par_p_235

theorem s_Q3_par_p_237 : FcLB (evalCNF [[10, 13], [11, 16], [12, 15, 17], [13, 16, 17]]) 8 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_236

theorem s_Q3_par_p_238 : FcLB (evalCNF [[10, 13], [11, 14, 16], [12, 15, 17], [13, 16, 17]]) 9 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_237

theorem s_Q3_par_p_239 : FcLB (evalCNF [[9], [10, 13], [11, 14, 16], [12, 15, 17], [13, 16, 17]]) 10 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_238

theorem s_Q3_par_p_240 : FcLB (evalCNF [[14, 15], [11, 14, 16], [12, 15, 17], [13, 16, 17]]) 8 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_135

theorem s_Q3_par_p_241 : FcLB (evalCNF [[10, 13], [14, 15], [11, 14, 16], [12, 15, 17], [13, 16, 17]]) 9 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_240

theorem s_Q3_par_p_242 : FcLB (evalCNF [[8], [10, 13], [14, 15], [11, 14, 16], [12, 15, 17], [13, 16, 17]]) 10 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_241

theorem s_Q3_par_p_243 : FcLB (evalCNF [[10, 13], [9, 14, 15], [11, 14, 16], [12, 15, 17], [13, 16, 17]]) 11 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_168

theorem s_Q3_par_p_244 : FcLB (evalCNF [[11, 14], [12, 15], [9, 14, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_par_p_245 : FcLB (evalCNF [[8, 9], [12, 15], [9, 14, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_par_p_246 : FcLB (evalCNF [[12]]) 0 :=
  cnf_triv [[12]]

theorem s_Q3_par_p_247 : FcLB (evalCNF [[12, 15]]) 1 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_246

theorem s_Q3_par_p_248 : FcLB (evalCNF [[11], [12, 15]]) 2 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_247

theorem s_Q3_par_p_249 : FcLB (evalCNF [[11, 14], [12, 15]]) 3 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_248

end FcKernel.Certs
