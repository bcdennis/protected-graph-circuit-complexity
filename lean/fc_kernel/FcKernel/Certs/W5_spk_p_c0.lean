import FcKernel.CertHelpers

namespace FcKernel.Certs

theorem s_W5_spk_p_0 : FcLB (evalCNF [[6, 8], [6, 14], [10, 12], [12, 13, 14]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_1 : FcLB (evalCNF [[9, 10], [9, 13], [10, 12], [12, 13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_2 : FcLB (evalCNF [[9, 13], [10, 12], [12, 13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_3 : FcLB (evalCNF [[9, 13], [10, 12], [8, 9, 10], [12, 13, 14]]) 7 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W5_spk_p_1 s_W5_spk_p_2

theorem s_W5_spk_p_4 : FcLB (evalCNF [[6, 8], [6, 14], [9, 13], [12, 13, 14]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_5 : FcLB (evalCNF [[6, 8], [6, 14], [10, 12], [8, 9, 10]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_6 : FcLB (evalCNF [[6, 14], [10, 12], [12, 13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_7 : FcLB (evalCNF [[6, 14], [9, 13], [12, 13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_8 : FcLB (evalCNF [[12]]) 0 :=
  cnf_triv [[12]]

theorem s_W5_spk_p_9 : FcLB (evalCNF [[10, 12]]) 1 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_8

theorem s_W5_spk_p_10 : FcLB (evalCNF [[14], [10, 12]]) 2 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_9

theorem s_W5_spk_p_11 : FcLB (evalCNF [[6, 14], [10, 12]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_10

theorem s_W5_spk_p_12 : FcLB (evalCNF [[13], [6, 14], [10, 12]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_11

theorem s_W5_spk_p_13 : FcLB (evalCNF [[9]]) 0 :=
  cnf_triv [[9]]

theorem s_W5_spk_p_14 : FcLB (evalCNF [[9, 13]]) 1 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_13

theorem s_W5_spk_p_15 : FcLB (evalCNF [[14], [9, 13]]) 2 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_14

theorem s_W5_spk_p_16 : FcLB (evalCNF [[6, 14], [9, 13]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_15

theorem s_W5_spk_p_17 : FcLB (evalCNF [[12], [6, 14], [9, 13]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_16

theorem s_W5_spk_p_18 : FcLB (evalCNF [[14]]) 0 :=
  cnf_triv [[14]]

theorem s_W5_spk_p_19 : FcLB (evalCNF [[6, 14]]) 1 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_18

theorem s_W5_spk_p_20 : FcLB (evalCNF [[12], [6, 14]]) 2 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_19

theorem s_W5_spk_p_21 : FcLB (evalCNF [[12], [13], [6, 14]]) 3 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_20

theorem s_W5_spk_p_22 : FcLB (evalCNF [[6, 14], [9, 13], [10, 12], [12, 13, 14]]) 7 :=
  cnf_f1_pair_cc (v1 := 9) (v2 := 10) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_W5_spk_p_6 s_W5_spk_p_7 s_W5_spk_p_12 s_W5_spk_p_17 s_W5_spk_p_21

theorem s_W5_spk_p_23 : FcLB (evalCNF [[6, 8], [6, 14], [9, 13], [8, 9, 10]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_24 : FcLB (evalCNF [[6, 8], [6, 14], [8, 9], [9, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_25 : FcLB (evalCNF [[12], [6, 8], [6, 14], [8, 9], [9, 13]]) 6 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_24

theorem s_W5_spk_p_26 : FcLB (evalCNF [[6, 8], [6, 14], [8, 10], [10, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_27 : FcLB (evalCNF [[13], [6, 8], [6, 14], [8, 10], [10, 12]]) 6 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_26

theorem s_W5_spk_p_28 : FcLB (evalCNF [[9, 10], [9, 13], [10, 12], [12, 13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_29 : FcLB (evalCNF [[6], [9, 10], [9, 13], [10, 12], [12, 13, 14]]) 6 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_28

theorem s_W5_spk_p_30 : FcLB (evalCNF [[6, 8], [6, 14], [9, 13], [13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_31 : FcLB (evalCNF [[10], [6, 8], [6, 14], [9, 13], [13, 14]]) 6 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_30

theorem s_W5_spk_p_32 : FcLB (evalCNF [[6, 8], [6, 14], [10, 12], [12, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_33 : FcLB (evalCNF [[9], [6, 8], [6, 14], [10, 12], [12, 14]]) 6 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_32

theorem s_W5_spk_p_34 : FcLB (evalCNF [[6, 8], [9, 13], [8, 9, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_35 : FcLB (evalCNF [[9, 13], [10, 12], [8, 9, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_36 : FcLB (evalCNF [[8]]) 0 :=
  cnf_triv [[8]]

theorem s_W5_spk_p_37 : FcLB (evalCNF [[6, 8]]) 1 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_36

theorem s_W5_spk_p_38 : FcLB (evalCNF [[9], [6, 8]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_37

theorem s_W5_spk_p_39 : FcLB (evalCNF [[6, 8], [9, 13]]) 3 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_38

theorem s_W5_spk_p_40 : FcLB (evalCNF [[10], [6, 8], [9, 13]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_39

theorem s_W5_spk_p_41 : FcLB (evalCNF [[9], [10, 12]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_9

theorem s_W5_spk_p_42 : FcLB (evalCNF [[9, 13], [10, 12]]) 3 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_41

theorem s_W5_spk_p_43 : FcLB (evalCNF [[8], [9, 13], [10, 12]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_42

theorem s_W5_spk_p_44 : FcLB (evalCNF [[8], [9, 13]]) 2 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_14

theorem s_W5_spk_p_45 : FcLB (evalCNF [[8], [10], [9, 13]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_44

theorem s_W5_spk_p_46 : FcLB (evalCNF [[6, 8], [9, 13], [10, 12], [8, 9, 10]]) 7 :=
  cnf_f1_pair_cc (v1 := 12) (v2 := 6) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_W5_spk_p_34 s_W5_spk_p_35 s_W5_spk_p_40 s_W5_spk_p_43 s_W5_spk_p_45

theorem s_W5_spk_p_47 : FcLB (evalCNF [[9, 13], [10, 12], [12, 13], [8, 9, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_48 : FcLB (evalCNF [[6], [9, 13], [10, 12], [12, 13], [8, 9, 10]]) 6 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_47

theorem s_W5_spk_p_49 : FcLB (evalCNF [[6, 8], [6, 14], [9, 13], [10, 12], [8, 9, 10], [12, 13, 14]]) 9 :=
  have hn : isNormCNF [[6, 8], [6, 14], [9, 13], [10, 12], [8, 9, 10], [12, 13, 14]] = true := rfl
  have hr0_6 : restrictCNF [[6, 8], [6, 14], [9, 13], [10, 12], [8, 9, 10], [12, 13, 14]] 6 false = [[8], [14], [9, 13], [10, 12]] := rfl
  have hn0_6 : isNormCNF [[8], [14], [9, 13], [10, 12]] = true := rfl
  have hr1_6 : restrictCNF [[6, 8], [6, 14], [9, 13], [10, 12], [8, 9, 10], [12, 13, 14]] 6 true = [[9, 13], [10, 12], [8, 9, 10], [12, 13, 14]] := rfl
  have hn1_6 : isNormCNF [[9, 13], [10, 12], [8, 9, 10], [12, 13, 14]] = true := rfl
  have hr0_8 : restrictCNF [[6, 8], [6, 14], [9, 13], [10, 12], [8, 9, 10], [12, 13, 14]] 8 false = [[6], [9, 10], [9, 13], [10, 12], [12, 13, 14]] := rfl
  have hn0_8 : isNormCNF [[6], [9, 10], [9, 13], [10, 12], [12, 13, 14]] = true := rfl
  have hr1_8 : restrictCNF [[6, 8], [6, 14], [9, 13], [10, 12], [8, 9, 10], [12, 13, 14]] 8 true = [[6, 14], [9, 13], [10, 12], [12, 13, 14]] := rfl
  have hn1_8 : isNormCNF [[6, 14], [9, 13], [10, 12], [12, 13, 14]] = true := rfl
  have hr0_9 : restrictCNF [[6, 8], [6, 14], [9, 13], [10, 12], [8, 9, 10], [12, 13, 14]] 9 false = [[13], [6, 8], [6, 14], [8, 10], [10, 12]] := rfl
  have hn0_9 : isNormCNF [[13], [6, 8], [6, 14], [8, 10], [10, 12]] = true := rfl
  have hr1_9 : restrictCNF [[6, 8], [6, 14], [9, 13], [10, 12], [8, 9, 10], [12, 13, 14]] 9 true = [[6, 8], [6, 14], [10, 12], [12, 13, 14]] := rfl
  have hn1_9 : isNormCNF [[6, 8], [6, 14], [10, 12], [12, 13, 14]] = true := rfl
  have hr0_10 : restrictCNF [[6, 8], [6, 14], [9, 13], [10, 12], [8, 9, 10], [12, 13, 14]] 10 false = [[12], [6, 8], [6, 14], [8, 9], [9, 13]] := rfl
  have hn0_10 : isNormCNF [[12], [6, 8], [6, 14], [8, 9], [9, 13]] = true := rfl
  have hr1_10 : restrictCNF [[6, 8], [6, 14], [9, 13], [10, 12], [8, 9, 10], [12, 13, 14]] 10 true = [[6, 8], [6, 14], [9, 13], [12, 13, 14]] := rfl
  have hn1_10 : isNormCNF [[6, 8], [6, 14], [9, 13], [12, 13, 14]] = true := rfl
  have hr0_12 : restrictCNF [[6, 8], [6, 14], [9, 13], [10, 12], [8, 9, 10], [12, 13, 14]] 12 false = [[10], [6, 8], [6, 14], [9, 13], [13, 14]] := rfl
  have hn0_12 : isNormCNF [[10], [6, 8], [6, 14], [9, 13], [13, 14]] = true := rfl
  have hr1_12 : restrictCNF [[6, 8], [6, 14], [9, 13], [10, 12], [8, 9, 10], [12, 13, 14]] 12 true = [[6, 8], [6, 14], [9, 13], [8, 9, 10]] := rfl
  have hn1_12 : isNormCNF [[6, 8], [6, 14], [9, 13], [8, 9, 10]] = true := rfl
  have hr0_13 : restrictCNF [[6, 8], [6, 14], [9, 13], [10, 12], [8, 9, 10], [12, 13, 14]] 13 false = [[9], [6, 8], [6, 14], [10, 12], [12, 14]] := rfl
  have hr1_13 : restrictCNF [[6, 8], [6, 14], [9, 13], [10, 12], [8, 9, 10], [12, 13, 14]] 13 true = [[6, 8], [6, 14], [10, 12], [8, 9, 10]] := rfl
  have hr0_14 : restrictCNF [[6, 8], [6, 14], [9, 13], [10, 12], [8, 9, 10], [12, 13, 14]] 14 false = [[6], [9, 13], [10, 12], [12, 13], [8, 9, 10]] := rfl
  have hn0_14 : isNormCNF [[6], [9, 13], [10, 12], [12, 13], [8, 9, 10]] = true := rfl
  have hr1_14 : restrictCNF [[6, 8], [6, 14], [9, 13], [10, 12], [8, 9, 10], [12, 13, 14]] 14 true = [[6, 8], [9, 13], [10, 12], [8, 9, 10]] := rfl
  have hn1_14 : isNormCNF [[6, 8], [9, 13], [10, 12], [8, 9, 10]] = true := rfl
  cnf_first_gate (vs := [6, 8, 9, 10, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_29) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_22) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_3) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_3)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_27) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_0) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_3) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_3)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_25) (fg_km2_d2 hn hn0_6 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_4) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_3) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_3)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_31) (fg_km2_d2 hn hn0_6 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_23) (fg_km1_d2 hn hn0_12 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_3) (fg_km1_d2 hn hn1_12 hr1_6 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_3)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_33) (fg_km2_d2 hn hn0_6 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_5) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_33) (fg_km2_d2 hn hn1_6 hr1_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_5)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_48) (fg_km2_d2 hn hn0_6 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_46) (fg_km1_d2 hn hn0_14 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_3) (fg_km1_d2 hn hn1_14 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_3)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_27) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_0) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_27) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_0)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_25) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_4) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_25) (fg_km2_d2 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_4)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_31) (fg_km2_d2 hn hn0_8 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_23) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_31) (fg_km2_d2 hn hn1_8 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_23)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_33) (fg_km2_d2 hn hn0_8 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_5) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_33) (fg_km2_d2 hn hn1_8 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_5)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_29) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_29) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_22) (fg_km1_d2 hn hn1_14 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_22)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_25) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_4) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_25) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_4)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_27) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_27) (fg_km1_d2 hn hn0_12 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_0) (fg_km1_d2 hn hn1_12 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_0)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_33) (fg_km2_d2 hn hn0_9 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_5) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_33) (fg_km2_d2 hn hn1_9 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_5)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_27) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_27) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_0) (fg_km1_d2 hn hn1_14 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_0)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_25) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_25) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_4) (fg_km1_d2 hn hn1_12 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_4)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_33) (fg_km2_d2 hn hn0_10 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_5) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_33) (fg_km2_d2 hn hn1_10 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_5)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_25) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_25) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_4) (fg_km1_d2 hn hn1_14 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_4)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_33) (fg_km2_d2 hn hn0_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_5) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_33) (fg_km2_d2 hn hn1_12 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_5)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_31) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_31) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_23) (fg_km1_d2 hn hn1_14 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_23)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_33) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_33) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_5) (fg_km1_d2 hn hn1_14 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_5)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_W5_spk_p_50 : FcLB (evalCNF [[6, 8], [6, 14], [13, 14]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_51 : FcLB (evalCNF [[8, 9], [9, 13], [13, 14]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_52 : FcLB (evalCNF [[6, 8], [6, 14], [8, 9]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_53 : FcLB (evalCNF [[6, 14], [9, 13], [13, 14]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_54 : FcLB (evalCNF [[6, 8], [8, 9], [9, 13]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_55 : FcLB (evalCNF [[13]]) 0 :=
  cnf_triv [[13]]

theorem s_W5_spk_p_56 : FcLB (evalCNF [[13, 14]]) 1 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_55

theorem s_W5_spk_p_57 : FcLB (evalCNF [[9], [13, 14]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_56

theorem s_W5_spk_p_58 : FcLB (evalCNF [[6], [9], [13, 14]]) 3 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_57

theorem s_W5_spk_p_59 : FcLB (evalCNF [[9, 13]]) 1 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_55

theorem s_W5_spk_p_60 : FcLB (evalCNF [[14], [9, 13]]) 2 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_59

theorem s_W5_spk_p_61 : FcLB (evalCNF [[8], [14], [9, 13]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_60

theorem s_W5_spk_p_62 : FcLB (evalCNF [[6]]) 0 :=
  cnf_triv [[6]]

theorem s_W5_spk_p_63 : FcLB (evalCNF [[6, 8]]) 1 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_62

theorem s_W5_spk_p_64 : FcLB (evalCNF [[14], [6, 8]]) 2 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_63

theorem s_W5_spk_p_65 : FcLB (evalCNF [[9], [14], [6, 8]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_64

theorem s_W5_spk_p_66 : FcLB (evalCNF [[6, 14]]) 1 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_62

theorem s_W5_spk_p_67 : FcLB (evalCNF [[8], [6, 14]]) 2 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_66

theorem s_W5_spk_p_68 : FcLB (evalCNF [[8], [13], [6, 14]]) 3 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_67

theorem s_W5_spk_p_69 : FcLB (evalCNF [[6, 8], [6, 14], [8, 9], [9, 13], [13, 14]]) 7 :=
  have hn : isNormCNF [[6, 8], [6, 14], [8, 9], [9, 13], [13, 14]] = true := rfl
  have hr0_6 : restrictCNF [[6, 8], [6, 14], [8, 9], [9, 13], [13, 14]] 6 false = [[8], [14], [9, 13]] := rfl
  have hn0_6 : isNormCNF [[8], [14], [9, 13]] = true := rfl
  have hr1_6 : restrictCNF [[6, 8], [6, 14], [8, 9], [9, 13], [13, 14]] 6 true = [[8, 9], [9, 13], [13, 14]] := rfl
  have hr0_8 : restrictCNF [[6, 8], [6, 14], [8, 9], [9, 13], [13, 14]] 8 false = [[6], [9], [13, 14]] := rfl
  have hn0_8 : isNormCNF [[6], [9], [13, 14]] = true := rfl
  have hr1_8 : restrictCNF [[6, 8], [6, 14], [8, 9], [9, 13], [13, 14]] 8 true = [[6, 14], [9, 13], [13, 14]] := rfl
  have hn1_8 : isNormCNF [[6, 14], [9, 13], [13, 14]] = true := rfl
  have hr0_9 : restrictCNF [[6, 8], [6, 14], [8, 9], [9, 13], [13, 14]] 9 false = [[8], [13], [6, 14]] := rfl
  have hn0_9 : isNormCNF [[8], [13], [6, 14]] = true := rfl
  have hr1_9 : restrictCNF [[6, 8], [6, 14], [8, 9], [9, 13], [13, 14]] 9 true = [[6, 8], [6, 14], [13, 14]] := rfl
  have hn1_9 : isNormCNF [[6, 8], [6, 14], [13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[6, 8], [6, 14], [8, 9], [9, 13], [13, 14]] 13 false = [[9], [14], [6, 8]] := rfl
  have hn0_13 : isNormCNF [[9], [14], [6, 8]] = true := rfl
  have hr1_13 : restrictCNF [[6, 8], [6, 14], [8, 9], [9, 13], [13, 14]] 13 true = [[6, 8], [6, 14], [8, 9]] := rfl
  have hn1_13 : isNormCNF [[6, 8], [6, 14], [8, 9]] = true := rfl
  have hr0_14 : restrictCNF [[6, 8], [6, 14], [8, 9], [9, 13], [13, 14]] 14 false = [[6], [13], [8, 9]] := rfl
  have hn0_14 : isNormCNF [[6], [13], [8, 9]] = true := rfl
  have hr1_14 : restrictCNF [[6, 8], [6, 14], [8, 9], [9, 13], [13, 14]] 14 true = [[6, 8], [8, 9], [9, 13]] := rfl
  have hn1_14 : isNormCNF [[6, 8], [8, 9], [9, 13]] = true := rfl
  cnf_first_gate (vs := [6, 8, 9, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_61 rfl (le_of_ble rfl) s_W5_spk_p_51) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_53) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_51) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_51)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_61 rfl (le_of_ble rfl) s_W5_spk_p_51) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_50) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_51) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_51)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_61 rfl (le_of_ble rfl) s_W5_spk_p_51) (fg_km2_d2 hn hn0_6 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_52) (fg_km1_d2 hn hn0_13 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_51) (fg_km1_d2 hn hn1_13 hr1_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_51)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_61 rfl (le_of_ble rfl) s_W5_spk_p_51) (fg_km2_d2 hn hn0_6 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_54) (fg_km1_d2 hn hn0_14 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_51) (fg_km1_d2 hn hn1_14 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_51)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_58 rfl (le_of_ble rfl) s_W5_spk_p_53) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_50) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_53) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_53)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_65 rfl (le_of_ble rfl) s_W5_spk_p_52) (fg_km2_d2 hn hn0_8 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_52) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_53) (fg_km2_d2 hn hn1_8 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_52)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_58 rfl (le_of_ble rfl) s_W5_spk_p_53) (fg_km2_d2 hn hn0_8 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_54) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_53) (fg_km1_d2 hn hn1_14 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_53)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_65 rfl (le_of_ble rfl) s_W5_spk_p_52) (fg_km2_d2 hn hn0_9 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_52) (fg_km1_d2 hn hn0_13 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_50) (fg_km2_d2 hn hn1_9 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_52)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_68 rfl (le_of_ble rfl) s_W5_spk_p_50) (fg_km2_d2 hn hn0_9 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_54) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_50) (fg_km1_d2 hn hn1_14 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_50)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_65 rfl (le_of_ble rfl) s_W5_spk_p_52) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_54) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_52) (fg_km1_d2 hn hn1_14 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_52)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_W5_spk_p_70 : FcLB (evalCNF [[6, 8], [6, 14], [8, 9], [9, 13], [12, 13, 14]]) 8 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_69

theorem s_W5_spk_p_71 : FcLB (evalCNF [[6, 8], [6, 14], [9, 13], [8, 9, 10], [12, 13, 14]]) 9 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_70

theorem s_W5_spk_p_72 : FcLB (evalCNF [[6, 8], [6, 14], [9, 13], [4, 10, 12], [8, 9, 10], [12, 13, 14]]) 11 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W5_spk_p_49 s_W5_spk_p_71

theorem s_W5_spk_p_73 : FcLB (evalCNF [[6, 8], [6, 14], [0, 9, 13], [4, 10, 12], [8, 9, 10], [12, 13, 14]]) 12 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_72

theorem s_W5_spk_p_74 : FcLB (evalCNF [[12, 13]]) 1 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_55

theorem s_W5_spk_p_75 : FcLB (evalCNF [[9], [12, 13]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_74

theorem s_W5_spk_p_76 : FcLB (evalCNF [[9, 10], [12, 13]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_75

theorem s_W5_spk_p_77 : FcLB (evalCNF [[11, 13], [12, 13]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_W5_spk_p_78 : FcLB (evalCNF [[12, 13], [9, 11, 13]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_77

theorem s_W5_spk_p_79 : FcLB (evalCNF [[11, 12], [12, 13]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_W5_spk_p_80 : FcLB (evalCNF [[12, 13], [10, 11, 12]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_79

theorem s_W5_spk_p_81 : FcLB (evalCNF [[9, 10], [9, 13]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_W5_spk_p_82 : FcLB (evalCNF [[9, 10], [9, 11, 13]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_81

theorem s_W5_spk_p_83 : FcLB (evalCNF [[11, 13], [12, 13]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_W5_spk_p_84 : FcLB (evalCNF [[10], [11, 13], [12, 13]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_83

theorem s_W5_spk_p_85 : FcLB (evalCNF [[9], [11, 12], [12, 13]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_79

theorem s_W5_spk_p_86 : FcLB (evalCNF [[9, 10], [10, 11]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_W5_spk_p_87 : FcLB (evalCNF [[13], [9, 10], [10, 11]]) 3 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_86

theorem s_W5_spk_p_88 : FcLB (evalCNF [[9, 10], [9, 13], [10, 12], [12, 13]]) 3 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_W5_spk_p_89 : FcLB (evalCNF [[9, 10], [12, 13], [9, 11, 13], [10, 11, 12]]) 6 :=
  have hn : isNormCNF [[9, 10], [12, 13], [9, 11, 13], [10, 11, 12]] = true := rfl
  have hr0_9 : restrictCNF [[9, 10], [12, 13], [9, 11, 13], [10, 11, 12]] 9 false = [[10], [11, 13], [12, 13]] := rfl
  have hn0_9 : isNormCNF [[10], [11, 13], [12, 13]] = true := rfl
  have hr1_9 : restrictCNF [[9, 10], [12, 13], [9, 11, 13], [10, 11, 12]] 9 true = [[12, 13], [10, 11, 12]] := rfl
  have hn1_9 : isNormCNF [[12, 13], [10, 11, 12]] = true := rfl
  have hr0_10 : restrictCNF [[9, 10], [12, 13], [9, 11, 13], [10, 11, 12]] 10 false = [[9], [11, 12], [12, 13]] := rfl
  have hr1_10 : restrictCNF [[9, 10], [12, 13], [9, 11, 13], [10, 11, 12]] 10 true = [[12, 13], [9, 11, 13]] := rfl
  have hr0_11 : restrictCNF [[9, 10], [12, 13], [9, 11, 13], [10, 11, 12]] 11 false = [[9, 10], [9, 13], [10, 12], [12, 13]] := rfl
  have hn0_11 : isNormCNF [[9, 10], [9, 13], [10, 12], [12, 13]] = true := rfl
  have hr1_11 : restrictCNF [[9, 10], [12, 13], [9, 11, 13], [10, 11, 12]] 11 true = [[9, 10], [12, 13]] := rfl
  have hn1_11 : isNormCNF [[9, 10], [12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[9, 10], [12, 13], [9, 11, 13], [10, 11, 12]] 12 false = [[13], [9, 10], [10, 11]] := rfl
  have hn0_12 : isNormCNF [[13], [9, 10], [10, 11]] = true := rfl
  have hr1_12 : restrictCNF [[9, 10], [12, 13], [9, 11, 13], [10, 11, 12]] 12 true = [[9, 10], [9, 11, 13]] := rfl
  have hn1_12 : isNormCNF [[9, 10], [9, 11, 13]] = true := rfl
  have hr0_13 : restrictCNF [[9, 10], [12, 13], [9, 11, 13], [10, 11, 12]] 13 false = [[12], [9, 10], [9, 11]] := rfl
  have hn0_13 : isNormCNF [[12], [9, 10], [9, 11]] = true := rfl
  have hr1_13 : restrictCNF [[9, 10], [12, 13], [9, 11, 13], [10, 11, 12]] 13 true = [[9, 10], [10, 11, 12]] := rfl
  have hn1_13 : isNormCNF [[9, 10], [10, 11, 12]] = true := rfl
  cnf_first_gate (vs := [9, 10, 11, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_85) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_78) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_85) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_78)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_84) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_84) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_80) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_80)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_84) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_84) (fg_km1_d2 hn hn0_12 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_80) (fg_km1_d2 hn hn1_12 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_80)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_84) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_84) (fg_km1_d2 hn hn0_13 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_80) (fg_km1_d2 hn hn1_13 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_80)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_85) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_85) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_78) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_78)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_85) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_85) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_78) (fg_km1_d2 hn hn1_12 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_78)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_85) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_85) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_78) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_78)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_87) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_82) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_87) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_82)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_88) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_88) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_76) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_76)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_87) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_87) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_82) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_82)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_W5_spk_p_90 : FcLB (evalCNF [[11]]) 0 :=
  cnf_triv [[11]]

theorem s_W5_spk_p_91 : FcLB (evalCNF [[9, 11]]) 1 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_90

theorem s_W5_spk_p_92 : FcLB (evalCNF [[10]]) 0 :=
  cnf_triv [[10]]

theorem s_W5_spk_p_93 : FcLB (evalCNF [[9, 10]]) 1 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_92

theorem s_W5_spk_p_94 : FcLB (evalCNF [[11]]) 0 :=
  cnf_triv [[11]]

theorem s_W5_spk_p_95 : FcLB (evalCNF [[9], [11]]) 1 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_94

theorem s_W5_spk_p_96 : FcLB (evalCNF [[10]]) 0 :=
  cnf_triv [[10]]

theorem s_W5_spk_p_97 : FcLB (evalCNF [[9], [10]]) 1 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_96

theorem s_W5_spk_p_98 : FcLB (evalCNF [[9, 10], [9, 11], [10, 11]]) 4 :=
  have hn : isNormCNF [[9, 10], [9, 11], [10, 11]] = true := rfl
  have hr0_9 : restrictCNF [[9, 10], [9, 11], [10, 11]] 9 false = [[10], [11]] := rfl
  have hn0_9 : isNormCNF [[10], [11]] = true := rfl
  have hr1_9 : restrictCNF [[9, 10], [9, 11], [10, 11]] 9 true = [[10, 11]] := rfl
  have hn1_9 : isNormCNF [[10, 11]] = true := rfl
  have hr0_10 : restrictCNF [[9, 10], [9, 11], [10, 11]] 10 false = [[9], [11]] := rfl
  have hr1_10 : restrictCNF [[9, 10], [9, 11], [10, 11]] 10 true = [[9, 11]] := rfl
  have hr0_11 : restrictCNF [[9, 10], [9, 11], [10, 11]] 11 false = [[9], [10]] := rfl
  have hn0_11 : isNormCNF [[9], [10]] = true := rfl
  have hr1_11 : restrictCNF [[9, 10], [9, 11], [10, 11]] 11 true = [[9, 10]] := rfl
  have hn1_11 : isNormCNF [[9, 10]] = true := rfl
  cnf_first_gate (vs := [9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_95) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_91) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_95) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_91)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_97) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_93) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_97) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_93)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_95) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_95) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_91) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_91)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩

theorem s_W5_spk_p_99 : FcLB (evalCNF [[9, 10], [10, 11], [9, 11, 13]]) 5 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_98

theorem s_W5_spk_p_100 : FcLB (evalCNF [[9, 10], [9, 11, 13], [10, 11, 12]]) 6 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_99

theorem s_W5_spk_p_101 : FcLB (evalCNF [[9, 10], [9, 11, 13], [10, 11, 12], [12, 13, 14]]) 8 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W5_spk_p_89 s_W5_spk_p_100

theorem s_W5_spk_p_102 : FcLB (evalCNF [[9, 10], [10, 11, 12], [12, 13, 14], [0, 9, 11, 13]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_101

theorem s_W5_spk_p_103 : FcLB (evalCNF [[9, 10], [12, 13, 14], [0, 9, 11, 13], [4, 10, 11, 12]]) 10 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_102

theorem s_W5_spk_p_104 : FcLB (evalCNF [[8, 9, 10], [12, 13, 14], [0, 9, 11, 13], [4, 10, 11, 12]]) 11 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_103

theorem s_W5_spk_p_105 : FcLB (evalCNF [[6, 8], [8, 9], [9, 11], [11, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_106 : FcLB (evalCNF [[6, 8], [6, 14], [11, 12], [12, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_107 : FcLB (evalCNF [[6, 8], [6, 14], [8, 9], [12, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_108 : FcLB (evalCNF [[6, 14], [9, 11], [11, 12], [12, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_109 : FcLB (evalCNF [[8, 9], [9, 11], [11, 12], [12, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_110 : FcLB (evalCNF [[6, 8], [6, 14], [8, 9], [9, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_111 : FcLB (evalCNF [[6, 8], [6, 14]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_W5_spk_p_112 : FcLB (evalCNF [[9], [6, 8], [6, 14]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_111

theorem s_W5_spk_p_113 : FcLB (evalCNF [[9], [12], [6, 8], [6, 14]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_112

theorem s_W5_spk_p_114 : FcLB (evalCNF [[8, 9], [9, 11]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_W5_spk_p_115 : FcLB (evalCNF [[6], [8, 9], [9, 11]]) 3 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_114

theorem s_W5_spk_p_116 : FcLB (evalCNF [[6], [12], [8, 9], [9, 11]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_115

theorem s_W5_spk_p_117 : FcLB (evalCNF [[6, 14], [12, 14]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_W5_spk_p_118 : FcLB (evalCNF [[11], [6, 14], [12, 14]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_117

theorem s_W5_spk_p_119 : FcLB (evalCNF [[8], [11], [6, 14], [12, 14]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_118

theorem s_W5_spk_p_120 : FcLB (evalCNF [[9, 11], [11, 12]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_W5_spk_p_121 : FcLB (evalCNF [[14], [9, 11], [11, 12]]) 3 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_120

theorem s_W5_spk_p_122 : FcLB (evalCNF [[8], [14], [9, 11], [11, 12]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_121

theorem s_W5_spk_p_123 : FcLB (evalCNF [[11, 12], [12, 14]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_W5_spk_p_124 : FcLB (evalCNF [[9], [11, 12], [12, 14]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_123

theorem s_W5_spk_p_125 : FcLB (evalCNF [[6], [9], [11, 12], [12, 14]]) 4 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_124

theorem s_W5_spk_p_126 : FcLB (evalCNF [[6, 8], [6, 14], [8, 9], [9, 11], [11, 12], [12, 14]]) 8 :=
  have hn : isNormCNF [[6, 8], [6, 14], [8, 9], [9, 11], [11, 12], [12, 14]] = true := rfl
  have hr0_6 : restrictCNF [[6, 8], [6, 14], [8, 9], [9, 11], [11, 12], [12, 14]] 6 false = [[8], [14], [9, 11], [11, 12]] := rfl
  have hn0_6 : isNormCNF [[8], [14], [9, 11], [11, 12]] = true := rfl
  have hr1_6 : restrictCNF [[6, 8], [6, 14], [8, 9], [9, 11], [11, 12], [12, 14]] 6 true = [[8, 9], [9, 11], [11, 12], [12, 14]] := rfl
  have hn1_6 : isNormCNF [[8, 9], [9, 11], [11, 12], [12, 14]] = true := rfl
  have hr0_8 : restrictCNF [[6, 8], [6, 14], [8, 9], [9, 11], [11, 12], [12, 14]] 8 false = [[6], [9], [11, 12], [12, 14]] := rfl
  have hn0_8 : isNormCNF [[6], [9], [11, 12], [12, 14]] = true := rfl
  have hr1_8 : restrictCNF [[6, 8], [6, 14], [8, 9], [9, 11], [11, 12], [12, 14]] 8 true = [[6, 14], [9, 11], [11, 12], [12, 14]] := rfl
  have hn1_8 : isNormCNF [[6, 14], [9, 11], [11, 12], [12, 14]] = true := rfl
  have hr0_9 : restrictCNF [[6, 8], [6, 14], [8, 9], [9, 11], [11, 12], [12, 14]] 9 false = [[8], [11], [6, 14], [12, 14]] := rfl
  have hn0_9 : isNormCNF [[8], [11], [6, 14], [12, 14]] = true := rfl
  have hr1_9 : restrictCNF [[6, 8], [6, 14], [8, 9], [9, 11], [11, 12], [12, 14]] 9 true = [[6, 8], [6, 14], [11, 12], [12, 14]] := rfl
  have hn1_9 : isNormCNF [[6, 8], [6, 14], [11, 12], [12, 14]] = true := rfl
  have hr0_11 : restrictCNF [[6, 8], [6, 14], [8, 9], [9, 11], [11, 12], [12, 14]] 11 false = [[9], [12], [6, 8], [6, 14]] := rfl
  have hn0_11 : isNormCNF [[9], [12], [6, 8], [6, 14]] = true := rfl
  have hr1_11 : restrictCNF [[6, 8], [6, 14], [8, 9], [9, 11], [11, 12], [12, 14]] 11 true = [[6, 8], [6, 14], [8, 9], [12, 14]] := rfl
  have hn1_11 : isNormCNF [[6, 8], [6, 14], [8, 9], [12, 14]] = true := rfl
  have hr0_12 : restrictCNF [[6, 8], [6, 14], [8, 9], [9, 11], [11, 12], [12, 14]] 12 false = [[11], [14], [6, 8], [8, 9]] := rfl
  have hn0_12 : isNormCNF [[11], [14], [6, 8], [8, 9]] = true := rfl
  have hr1_12 : restrictCNF [[6, 8], [6, 14], [8, 9], [9, 11], [11, 12], [12, 14]] 12 true = [[6, 8], [6, 14], [8, 9], [9, 11]] := rfl
  have hn1_12 : isNormCNF [[6, 8], [6, 14], [8, 9], [9, 11]] = true := rfl
  have hr0_14 : restrictCNF [[6, 8], [6, 14], [8, 9], [9, 11], [11, 12], [12, 14]] 14 false = [[6], [12], [8, 9], [9, 11]] := rfl
  have hn0_14 : isNormCNF [[6], [12], [8, 9], [9, 11]] = true := rfl
  have hr1_14 : restrictCNF [[6, 8], [6, 14], [8, 9], [9, 11], [11, 12], [12, 14]] 14 true = [[6, 8], [8, 9], [9, 11], [11, 12]] := rfl
  cnf_first_gate (vs := [6, 8, 9, 11, 12, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_125 rfl (le_of_ble rfl) s_W5_spk_p_108) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_108) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_109) (fg_km2_d2 hn hn1_6 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_108)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_119 rfl (le_of_ble rfl) s_W5_spk_p_106) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_106) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_109) (fg_km2_d2 hn hn1_6 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_106)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_113 rfl (le_of_ble rfl) s_W5_spk_p_107) (fg_km2_d2 hn hn0_6 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_107) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_109) (fg_km2_d2 hn hn1_6 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_107)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_122 rfl (le_of_ble rfl) s_W5_spk_p_109) (fg_km2_d2 hn hn0_6 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_110) (fg_km1_d2 hn hn0_12 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_109) (fg_km1_d2 hn hn1_12 hr1_6 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_109)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_116 rfl (le_of_ble rfl) s_W5_spk_p_105) (fg_km2_d2 hn hn0_6 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_105) (fg_km1_d2 hn hn0_14 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_109) (fg_km2_d2 hn hn1_6 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_105)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_119 rfl (le_of_ble rfl) s_W5_spk_p_106) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_106) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_108) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_106)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_113 rfl (le_of_ble rfl) s_W5_spk_p_107) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_107) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_108) (fg_km2_d2 hn hn1_8 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_107)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_125 rfl (le_of_ble rfl) s_W5_spk_p_108) (fg_km2_d2 hn hn0_8 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_110) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_108) (fg_km1_d2 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_108)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_116 rfl (le_of_ble rfl) s_W5_spk_p_105) (fg_km2_d2 hn hn0_8 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_105) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_108) (fg_km2_d2 hn hn1_8 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_105)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_119 rfl (le_of_ble rfl) s_W5_spk_p_106) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_107) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_106) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_106)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_119 rfl (le_of_ble rfl) s_W5_spk_p_106) (fg_km2_d2 hn hn0_9 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_110) (fg_km1_d2 hn hn0_12 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_106) (fg_km1_d2 hn hn1_12 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_106)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_116 rfl (le_of_ble rfl) s_W5_spk_p_105) (fg_km2_d2 hn hn0_9 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_105) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_106) (fg_km2_d2 hn hn1_9 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_105)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_113 rfl (le_of_ble rfl) s_W5_spk_p_107) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_110) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_107) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_107)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_116 rfl (le_of_ble rfl) s_W5_spk_p_105) (fg_km2_d2 hn hn0_11 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_105) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_107) (fg_km2_d2 hn hn1_11 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_105)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_116 rfl (le_of_ble rfl) s_W5_spk_p_105) (fg_km2_d2 hn hn0_12 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_105) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_110) (fg_km2_d2 hn hn1_12 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_105)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_W5_spk_p_127 : FcLB (evalCNF [[6, 8], [6, 14], [8, 9], [11, 12], [9, 11, 13], [12, 13, 14]]) 9 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_126

theorem s_W5_spk_p_128 : FcLB (evalCNF [[6, 14], [9, 13], [13, 14]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_129 : FcLB (evalCNF [[6, 8], [8, 9], [9, 13]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_130 : FcLB (evalCNF [[6, 8], [6, 14], [13, 14]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_131 : FcLB (evalCNF [[8, 9], [9, 13], [13, 14]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_132 : FcLB (evalCNF [[8], [14], [9, 13]]) 3 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_44

theorem s_W5_spk_p_133 : FcLB (evalCNF [[8, 9]]) 1 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_13

theorem s_W5_spk_p_134 : FcLB (evalCNF [[13], [8, 9]]) 2 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_133

theorem s_W5_spk_p_135 : FcLB (evalCNF [[6], [13], [8, 9]]) 3 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_134

theorem s_W5_spk_p_136 : FcLB (evalCNF [[13], [6, 14]]) 2 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_19

theorem s_W5_spk_p_137 : FcLB (evalCNF [[8], [13], [6, 14]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_136

theorem s_W5_spk_p_138 : FcLB (evalCNF [[13, 14]]) 1 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_18

theorem s_W5_spk_p_139 : FcLB (evalCNF [[6], [13, 14]]) 2 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_138

theorem s_W5_spk_p_140 : FcLB (evalCNF [[6], [9], [13, 14]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_139

theorem s_W5_spk_p_141 : FcLB (evalCNF [[6, 8], [6, 14], [8, 9], [9, 13], [13, 14]]) 7 :=
  have hn : isNormCNF [[6, 8], [6, 14], [8, 9], [9, 13], [13, 14]] = true := rfl
  have hr0_6 : restrictCNF [[6, 8], [6, 14], [8, 9], [9, 13], [13, 14]] 6 false = [[8], [14], [9, 13]] := rfl
  have hn0_6 : isNormCNF [[8], [14], [9, 13]] = true := rfl
  have hr1_6 : restrictCNF [[6, 8], [6, 14], [8, 9], [9, 13], [13, 14]] 6 true = [[8, 9], [9, 13], [13, 14]] := rfl
  have hn1_6 : isNormCNF [[8, 9], [9, 13], [13, 14]] = true := rfl
  have hr0_8 : restrictCNF [[6, 8], [6, 14], [8, 9], [9, 13], [13, 14]] 8 false = [[6], [9], [13, 14]] := rfl
  have hn0_8 : isNormCNF [[6], [9], [13, 14]] = true := rfl
  have hr1_8 : restrictCNF [[6, 8], [6, 14], [8, 9], [9, 13], [13, 14]] 8 true = [[6, 14], [9, 13], [13, 14]] := rfl
  have hn1_8 : isNormCNF [[6, 14], [9, 13], [13, 14]] = true := rfl
  have hr0_9 : restrictCNF [[6, 8], [6, 14], [8, 9], [9, 13], [13, 14]] 9 false = [[8], [13], [6, 14]] := rfl
  have hn0_9 : isNormCNF [[8], [13], [6, 14]] = true := rfl
  have hr1_9 : restrictCNF [[6, 8], [6, 14], [8, 9], [9, 13], [13, 14]] 9 true = [[6, 8], [6, 14], [13, 14]] := rfl
  have hn1_9 : isNormCNF [[6, 8], [6, 14], [13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[6, 8], [6, 14], [8, 9], [9, 13], [13, 14]] 13 false = [[9], [14], [6, 8]] := rfl
  have hn0_13 : isNormCNF [[9], [14], [6, 8]] = true := rfl
  have hr1_13 : restrictCNF [[6, 8], [6, 14], [8, 9], [9, 13], [13, 14]] 13 true = [[6, 8], [6, 14], [8, 9]] := rfl
  have hn1_13 : isNormCNF [[6, 8], [6, 14], [8, 9]] = true := rfl
  have hr0_14 : restrictCNF [[6, 8], [6, 14], [8, 9], [9, 13], [13, 14]] 14 false = [[6], [13], [8, 9]] := rfl
  have hn0_14 : isNormCNF [[6], [13], [8, 9]] = true := rfl
  have hr1_14 : restrictCNF [[6, 8], [6, 14], [8, 9], [9, 13], [13, 14]] 14 true = [[6, 8], [8, 9], [9, 13]] := rfl
  cnf_first_gate (vs := [6, 8, 9, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_132 rfl (le_of_ble rfl) s_W5_spk_p_131) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_128) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_131) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_131)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_137 rfl (le_of_ble rfl) s_W5_spk_p_130) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_130) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_131) (fg_km2_d2 hn hn1_6 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_130)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_132 rfl (le_of_ble rfl) s_W5_spk_p_131) (fg_km2_d2 hn hn0_6 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_52) (fg_km1_d2 hn hn0_13 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_131) (fg_km1_d2 hn hn1_13 hr1_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_131)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_135 rfl (le_of_ble rfl) s_W5_spk_p_129) (fg_km2_d2 hn hn0_6 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_129) (fg_km1_d2 hn hn0_14 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_131) (fg_km2_d2 hn hn1_6 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_129)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_137 rfl (le_of_ble rfl) s_W5_spk_p_130) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_130) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_128) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_130)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_140 rfl (le_of_ble rfl) s_W5_spk_p_128) (fg_km2_d2 hn hn0_8 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_52) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_128) (fg_km1_d2 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_128)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_135 rfl (le_of_ble rfl) s_W5_spk_p_129) (fg_km2_d2 hn hn0_8 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_129) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_128) (fg_km2_d2 hn hn1_8 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_129)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_137 rfl (le_of_ble rfl) s_W5_spk_p_130) (fg_km2_d2 hn hn0_9 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_52) (fg_km1_d2 hn hn0_13 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_130) (fg_km1_d2 hn hn1_13 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_130)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_135 rfl (le_of_ble rfl) s_W5_spk_p_129) (fg_km2_d2 hn hn0_9 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_129) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_130) (fg_km2_d2 hn hn1_9 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_129)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_135 rfl (le_of_ble rfl) s_W5_spk_p_129) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_129) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_52) (fg_km2_d2 hn hn1_13 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_129)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_W5_spk_p_142 : FcLB (evalCNF [[6, 8], [6, 14], [8, 9], [13, 14], [9, 11, 13]]) 8 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_141

theorem s_W5_spk_p_143 : FcLB (evalCNF [[6, 8], [6, 14], [8, 9], [9, 11, 13], [12, 13, 14]]) 9 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_142

theorem s_W5_spk_p_144 : FcLB (evalCNF [[6, 8], [6, 14], [8, 9], [4, 11, 12], [9, 11, 13], [12, 13, 14]]) 11 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W5_spk_p_127 s_W5_spk_p_143

theorem s_W5_spk_p_145 : FcLB (evalCNF [[6, 8], [6, 14], [8, 9], [4, 11, 12], [12, 13, 14], [0, 9, 11, 13]]) 12 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_144

theorem s_W5_spk_p_146 : FcLB (evalCNF [[6, 14], [10, 11], [11, 13], [13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_147 : FcLB (evalCNF [[6, 8], [6, 14], [8, 10], [10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_148 : FcLB (evalCNF [[6, 8], [6, 14], [8, 10], [13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_149 : FcLB (evalCNF [[6, 8], [8, 10], [10, 11], [11, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_150 : FcLB (evalCNF [[8, 10], [10, 11], [11, 13], [13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_151 : FcLB (evalCNF [[6, 8], [6, 14], [11, 13], [13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_152 : FcLB (evalCNF [[6, 8], [6, 14]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_W5_spk_p_153 : FcLB (evalCNF [[13], [6, 8], [6, 14]]) 3 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_152

theorem s_W5_spk_p_154 : FcLB (evalCNF [[10], [13], [6, 8], [6, 14]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_153

theorem s_W5_spk_p_155 : FcLB (evalCNF [[11, 13], [13, 14]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_W5_spk_p_156 : FcLB (evalCNF [[6], [11, 13], [13, 14]]) 3 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_155

theorem s_W5_spk_p_157 : FcLB (evalCNF [[6], [10], [11, 13], [13, 14]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_156

theorem s_W5_spk_p_158 : FcLB (evalCNF [[6, 8], [8, 10]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_W5_spk_p_159 : FcLB (evalCNF [[11], [6, 8], [8, 10]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_158

theorem s_W5_spk_p_160 : FcLB (evalCNF [[11], [14], [6, 8], [8, 10]]) 4 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_159

theorem s_W5_spk_p_161 : FcLB (evalCNF [[10, 11], [11, 13]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_W5_spk_p_162 : FcLB (evalCNF [[8], [10, 11], [11, 13]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_161

theorem s_W5_spk_p_163 : FcLB (evalCNF [[8], [14], [10, 11], [11, 13]]) 4 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_162

theorem s_W5_spk_p_164 : FcLB (evalCNF [[8, 10], [10, 11]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_W5_spk_p_165 : FcLB (evalCNF [[13], [8, 10], [10, 11]]) 3 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_164

theorem s_W5_spk_p_166 : FcLB (evalCNF [[6], [13], [8, 10], [10, 11]]) 4 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_165

theorem s_W5_spk_p_167 : FcLB (evalCNF [[6, 8], [6, 14], [8, 10], [10, 11], [11, 13], [13, 14]]) 8 :=
  have hn : isNormCNF [[6, 8], [6, 14], [8, 10], [10, 11], [11, 13], [13, 14]] = true := rfl
  have hr0_6 : restrictCNF [[6, 8], [6, 14], [8, 10], [10, 11], [11, 13], [13, 14]] 6 false = [[8], [14], [10, 11], [11, 13]] := rfl
  have hn0_6 : isNormCNF [[8], [14], [10, 11], [11, 13]] = true := rfl
  have hr1_6 : restrictCNF [[6, 8], [6, 14], [8, 10], [10, 11], [11, 13], [13, 14]] 6 true = [[8, 10], [10, 11], [11, 13], [13, 14]] := rfl
  have hn1_6 : isNormCNF [[8, 10], [10, 11], [11, 13], [13, 14]] = true := rfl
  have hr0_8 : restrictCNF [[6, 8], [6, 14], [8, 10], [10, 11], [11, 13], [13, 14]] 8 false = [[6], [10], [11, 13], [13, 14]] := rfl
  have hn0_8 : isNormCNF [[6], [10], [11, 13], [13, 14]] = true := rfl
  have hr1_8 : restrictCNF [[6, 8], [6, 14], [8, 10], [10, 11], [11, 13], [13, 14]] 8 true = [[6, 14], [10, 11], [11, 13], [13, 14]] := rfl
  have hr0_10 : restrictCNF [[6, 8], [6, 14], [8, 10], [10, 11], [11, 13], [13, 14]] 10 false = [[8], [11], [6, 14], [13, 14]] := rfl
  have hn0_10 : isNormCNF [[8], [11], [6, 14], [13, 14]] = true := rfl
  have hr1_10 : restrictCNF [[6, 8], [6, 14], [8, 10], [10, 11], [11, 13], [13, 14]] 10 true = [[6, 8], [6, 14], [11, 13], [13, 14]] := rfl
  have hn1_10 : isNormCNF [[6, 8], [6, 14], [11, 13], [13, 14]] = true := rfl
  have hr0_11 : restrictCNF [[6, 8], [6, 14], [8, 10], [10, 11], [11, 13], [13, 14]] 11 false = [[10], [13], [6, 8], [6, 14]] := rfl
  have hn0_11 : isNormCNF [[10], [13], [6, 8], [6, 14]] = true := rfl
  have hr1_11 : restrictCNF [[6, 8], [6, 14], [8, 10], [10, 11], [11, 13], [13, 14]] 11 true = [[6, 8], [6, 14], [8, 10], [13, 14]] := rfl
  have hn1_11 : isNormCNF [[6, 8], [6, 14], [8, 10], [13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[6, 8], [6, 14], [8, 10], [10, 11], [11, 13], [13, 14]] 13 false = [[11], [14], [6, 8], [8, 10]] := rfl
  have hn0_13 : isNormCNF [[11], [14], [6, 8], [8, 10]] = true := rfl
  have hr1_13 : restrictCNF [[6, 8], [6, 14], [8, 10], [10, 11], [11, 13], [13, 14]] 13 true = [[6, 8], [6, 14], [8, 10], [10, 11]] := rfl
  have hn1_13 : isNormCNF [[6, 8], [6, 14], [8, 10], [10, 11]] = true := rfl
  have hr0_14 : restrictCNF [[6, 8], [6, 14], [8, 10], [10, 11], [11, 13], [13, 14]] 14 false = [[6], [13], [8, 10], [10, 11]] := rfl
  have hn0_14 : isNormCNF [[6], [13], [8, 10], [10, 11]] = true := rfl
  have hr1_14 : restrictCNF [[6, 8], [6, 14], [8, 10], [10, 11], [11, 13], [13, 14]] 14 true = [[6, 8], [8, 10], [10, 11], [11, 13]] := rfl
  have hn1_14 : isNormCNF [[6, 8], [8, 10], [10, 11], [11, 13]] = true := rfl
  cnf_first_gate (vs := [6, 8, 10, 11, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_157 rfl (le_of_ble rfl) s_W5_spk_p_146) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_146) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_150) (fg_km2_d2 hn hn1_6 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_146)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_163 rfl (le_of_ble rfl) s_W5_spk_p_150) (fg_km2_d2 hn hn0_6 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_151) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_150) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_150)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_154 rfl (le_of_ble rfl) s_W5_spk_p_148) (fg_km2_d2 hn hn0_6 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_148) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_150) (fg_km2_d2 hn hn1_6 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_148)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_160 rfl (le_of_ble rfl) s_W5_spk_p_147) (fg_km2_d2 hn hn0_6 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_147) (fg_km1_d2 hn hn0_13 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_150) (fg_km2_d2 hn hn1_6 hr1_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_147)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_166 rfl (le_of_ble rfl) s_W5_spk_p_149) (fg_km2_d2 hn hn0_6 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_149) (fg_km1_d2 hn hn0_14 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_150) (fg_km2_d2 hn hn1_6 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_149)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_157 rfl (le_of_ble rfl) s_W5_spk_p_146) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_151) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_146) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_146)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_157 rfl (le_of_ble rfl) s_W5_spk_p_146) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_148) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_146) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_146)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_157 rfl (le_of_ble rfl) s_W5_spk_p_146) (fg_km2_d2 hn hn0_8 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_147) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_146) (fg_km1_d2 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_146)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_157 rfl (le_of_ble rfl) s_W5_spk_p_146) (fg_km2_d2 hn hn0_8 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_149) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_146) (fg_km1_d2 hn hn1_14 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_146)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_154 rfl (le_of_ble rfl) s_W5_spk_p_148) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_148) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_151) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_148)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_160 rfl (le_of_ble rfl) s_W5_spk_p_147) (fg_km2_d2 hn hn0_10 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_147) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_151) (fg_km2_d2 hn hn1_10 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_147)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_166 rfl (le_of_ble rfl) s_W5_spk_p_149) (fg_km2_d2 hn hn0_10 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_149) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_151) (fg_km2_d2 hn hn1_10 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_149)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_160 rfl (le_of_ble rfl) s_W5_spk_p_147) (fg_km2_d2 hn hn0_11 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_147) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_148) (fg_km2_d2 hn hn1_11 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_147)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_154 rfl (le_of_ble rfl) s_W5_spk_p_148) (fg_km2_d2 hn hn0_11 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_149) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_148) (fg_km1_d2 hn hn1_14 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_148)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_160 rfl (le_of_ble rfl) s_W5_spk_p_147) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_149) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_147) (fg_km1_d2 hn hn1_14 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_147)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_W5_spk_p_168 : FcLB (evalCNF [[6, 8], [6, 14], [10, 11], [13, 14], [8, 9, 10], [9, 11, 13]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_167

theorem s_W5_spk_p_169 : FcLB (evalCNF [[6, 8], [6, 14], [8, 9]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_170 : FcLB (evalCNF [[9], [14], [6, 8]]) 3 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_38

theorem s_W5_spk_p_171 : FcLB (evalCNF [[8, 9]]) 1 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_36

theorem s_W5_spk_p_172 : FcLB (evalCNF [[6], [8, 9]]) 2 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_171

theorem s_W5_spk_p_173 : FcLB (evalCNF [[6], [13], [8, 9]]) 3 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_172

theorem s_W5_spk_p_174 : FcLB (evalCNF [[6, 8], [6, 14], [8, 9], [9, 13], [13, 14]]) 7 :=
  have hn : isNormCNF [[6, 8], [6, 14], [8, 9], [9, 13], [13, 14]] = true := rfl
  have hr0_6 : restrictCNF [[6, 8], [6, 14], [8, 9], [9, 13], [13, 14]] 6 false = [[8], [14], [9, 13]] := rfl
  have hn0_6 : isNormCNF [[8], [14], [9, 13]] = true := rfl
  have hr1_6 : restrictCNF [[6, 8], [6, 14], [8, 9], [9, 13], [13, 14]] 6 true = [[8, 9], [9, 13], [13, 14]] := rfl
  have hn1_6 : isNormCNF [[8, 9], [9, 13], [13, 14]] = true := rfl
  have hr0_8 : restrictCNF [[6, 8], [6, 14], [8, 9], [9, 13], [13, 14]] 8 false = [[6], [9], [13, 14]] := rfl
  have hn0_8 : isNormCNF [[6], [9], [13, 14]] = true := rfl
  have hr1_8 : restrictCNF [[6, 8], [6, 14], [8, 9], [9, 13], [13, 14]] 8 true = [[6, 14], [9, 13], [13, 14]] := rfl
  have hr0_9 : restrictCNF [[6, 8], [6, 14], [8, 9], [9, 13], [13, 14]] 9 false = [[8], [13], [6, 14]] := rfl
  have hn0_9 : isNormCNF [[8], [13], [6, 14]] = true := rfl
  have hr1_9 : restrictCNF [[6, 8], [6, 14], [8, 9], [9, 13], [13, 14]] 9 true = [[6, 8], [6, 14], [13, 14]] := rfl
  have hn1_9 : isNormCNF [[6, 8], [6, 14], [13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[6, 8], [6, 14], [8, 9], [9, 13], [13, 14]] 13 false = [[9], [14], [6, 8]] := rfl
  have hn0_13 : isNormCNF [[9], [14], [6, 8]] = true := rfl
  have hr1_13 : restrictCNF [[6, 8], [6, 14], [8, 9], [9, 13], [13, 14]] 13 true = [[6, 8], [6, 14], [8, 9]] := rfl
  have hn1_13 : isNormCNF [[6, 8], [6, 14], [8, 9]] = true := rfl
  have hr0_14 : restrictCNF [[6, 8], [6, 14], [8, 9], [9, 13], [13, 14]] 14 false = [[6], [13], [8, 9]] := rfl
  have hn0_14 : isNormCNF [[6], [13], [8, 9]] = true := rfl
  have hr1_14 : restrictCNF [[6, 8], [6, 14], [8, 9], [9, 13], [13, 14]] 14 true = [[6, 8], [8, 9], [9, 13]] := rfl
  have hn1_14 : isNormCNF [[6, 8], [8, 9], [9, 13]] = true := rfl
  cnf_first_gate (vs := [6, 8, 9, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_58 rfl (le_of_ble rfl) s_W5_spk_p_53) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_53) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_51) (fg_km2_d2 hn hn1_6 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_53)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_61 rfl (le_of_ble rfl) s_W5_spk_p_51) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_50) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_51) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_51)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_170 rfl (le_of_ble rfl) s_W5_spk_p_169) (fg_km2_d2 hn hn0_6 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_169) (fg_km1_d2 hn hn0_13 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_51) (fg_km2_d2 hn hn1_6 hr1_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_169)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_61 rfl (le_of_ble rfl) s_W5_spk_p_51) (fg_km2_d2 hn hn0_6 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_54) (fg_km1_d2 hn hn0_14 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_51) (fg_km1_d2 hn hn1_14 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_51)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_58 rfl (le_of_ble rfl) s_W5_spk_p_53) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_50) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_53) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_53)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_58 rfl (le_of_ble rfl) s_W5_spk_p_53) (fg_km2_d2 hn hn0_8 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_169) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_53) (fg_km1_d2 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_53)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_58 rfl (le_of_ble rfl) s_W5_spk_p_53) (fg_km2_d2 hn hn0_8 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_54) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_53) (fg_km1_d2 hn hn1_14 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_53)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_170 rfl (le_of_ble rfl) s_W5_spk_p_169) (fg_km2_d2 hn hn0_9 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_169) (fg_km1_d2 hn hn0_13 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_50) (fg_km2_d2 hn hn1_9 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_169)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_173 rfl (le_of_ble rfl) s_W5_spk_p_54) (fg_km2_d2 hn hn0_9 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_54) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_50) (fg_km2_d2 hn hn1_9 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_54)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_170 rfl (le_of_ble rfl) s_W5_spk_p_169) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_54) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_169) (fg_km1_d2 hn hn1_14 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_169)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_W5_spk_p_175 : FcLB (evalCNF [[6, 8], [6, 14], [8, 9], [13, 14], [9, 11, 13]]) 8 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_174

theorem s_W5_spk_p_176 : FcLB (evalCNF [[6, 8], [6, 14], [13, 14], [8, 9, 10], [9, 11, 13]]) 9 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_175

theorem s_W5_spk_p_177 : FcLB (evalCNF [[6, 8], [6, 14], [13, 14], [4, 10, 11], [8, 9, 10], [9, 11, 13]]) 11 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W5_spk_p_168 s_W5_spk_p_176

theorem s_W5_spk_p_178 : FcLB (evalCNF [[6, 8], [6, 14], [13, 14], [4, 10, 11], [8, 9, 10], [0, 9, 11, 13]]) 12 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_177

theorem s_W5_spk_p_179 : FcLB (evalCNF [[6, 14], [9, 11], [11, 12], [12, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_180 : FcLB (evalCNF [[6, 8], [6, 14], [8, 9], [9, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_181 : FcLB (evalCNF [[6, 8], [6, 14], [8, 9], [12, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_182 : FcLB (evalCNF [[6, 8], [8, 9], [9, 11], [11, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_183 : FcLB (evalCNF [[8, 9], [9, 11], [11, 12], [12, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_184 : FcLB (evalCNF [[6, 8], [6, 14], [11, 12], [12, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_185 : FcLB (evalCNF [[12], [6, 8], [6, 14]]) 3 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_152

theorem s_W5_spk_p_186 : FcLB (evalCNF [[9], [12], [6, 8], [6, 14]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_185

theorem s_W5_spk_p_187 : FcLB (evalCNF [[11, 12], [12, 14]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_W5_spk_p_188 : FcLB (evalCNF [[6], [11, 12], [12, 14]]) 3 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_187

theorem s_W5_spk_p_189 : FcLB (evalCNF [[6], [9], [11, 12], [12, 14]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_188

theorem s_W5_spk_p_190 : FcLB (evalCNF [[6, 8], [8, 9]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_W5_spk_p_191 : FcLB (evalCNF [[11], [6, 8], [8, 9]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_190

theorem s_W5_spk_p_192 : FcLB (evalCNF [[11], [14], [6, 8], [8, 9]]) 4 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_191

theorem s_W5_spk_p_193 : FcLB (evalCNF [[9, 11], [11, 12]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_W5_spk_p_194 : FcLB (evalCNF [[8], [9, 11], [11, 12]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_193

theorem s_W5_spk_p_195 : FcLB (evalCNF [[8], [14], [9, 11], [11, 12]]) 4 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_194

theorem s_W5_spk_p_196 : FcLB (evalCNF [[8, 9], [9, 11]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_W5_spk_p_197 : FcLB (evalCNF [[12], [8, 9], [9, 11]]) 3 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_196

theorem s_W5_spk_p_198 : FcLB (evalCNF [[6], [12], [8, 9], [9, 11]]) 4 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_197

theorem s_W5_spk_p_199 : FcLB (evalCNF [[6, 8], [6, 14], [8, 9], [9, 11], [11, 12], [12, 14]]) 8 :=
  have hn : isNormCNF [[6, 8], [6, 14], [8, 9], [9, 11], [11, 12], [12, 14]] = true := rfl
  have hr0_6 : restrictCNF [[6, 8], [6, 14], [8, 9], [9, 11], [11, 12], [12, 14]] 6 false = [[8], [14], [9, 11], [11, 12]] := rfl
  have hn0_6 : isNormCNF [[8], [14], [9, 11], [11, 12]] = true := rfl
  have hr1_6 : restrictCNF [[6, 8], [6, 14], [8, 9], [9, 11], [11, 12], [12, 14]] 6 true = [[8, 9], [9, 11], [11, 12], [12, 14]] := rfl
  have hn1_6 : isNormCNF [[8, 9], [9, 11], [11, 12], [12, 14]] = true := rfl
  have hr0_8 : restrictCNF [[6, 8], [6, 14], [8, 9], [9, 11], [11, 12], [12, 14]] 8 false = [[6], [9], [11, 12], [12, 14]] := rfl
  have hn0_8 : isNormCNF [[6], [9], [11, 12], [12, 14]] = true := rfl
  have hr1_8 : restrictCNF [[6, 8], [6, 14], [8, 9], [9, 11], [11, 12], [12, 14]] 8 true = [[6, 14], [9, 11], [11, 12], [12, 14]] := rfl
  have hr0_9 : restrictCNF [[6, 8], [6, 14], [8, 9], [9, 11], [11, 12], [12, 14]] 9 false = [[8], [11], [6, 14], [12, 14]] := rfl
  have hn0_9 : isNormCNF [[8], [11], [6, 14], [12, 14]] = true := rfl
  have hr1_9 : restrictCNF [[6, 8], [6, 14], [8, 9], [9, 11], [11, 12], [12, 14]] 9 true = [[6, 8], [6, 14], [11, 12], [12, 14]] := rfl
  have hn1_9 : isNormCNF [[6, 8], [6, 14], [11, 12], [12, 14]] = true := rfl
  have hr0_11 : restrictCNF [[6, 8], [6, 14], [8, 9], [9, 11], [11, 12], [12, 14]] 11 false = [[9], [12], [6, 8], [6, 14]] := rfl
  have hn0_11 : isNormCNF [[9], [12], [6, 8], [6, 14]] = true := rfl
  have hr1_11 : restrictCNF [[6, 8], [6, 14], [8, 9], [9, 11], [11, 12], [12, 14]] 11 true = [[6, 8], [6, 14], [8, 9], [12, 14]] := rfl
  have hn1_11 : isNormCNF [[6, 8], [6, 14], [8, 9], [12, 14]] = true := rfl
  have hr0_12 : restrictCNF [[6, 8], [6, 14], [8, 9], [9, 11], [11, 12], [12, 14]] 12 false = [[11], [14], [6, 8], [8, 9]] := rfl
  have hn0_12 : isNormCNF [[11], [14], [6, 8], [8, 9]] = true := rfl
  have hr1_12 : restrictCNF [[6, 8], [6, 14], [8, 9], [9, 11], [11, 12], [12, 14]] 12 true = [[6, 8], [6, 14], [8, 9], [9, 11]] := rfl
  have hn1_12 : isNormCNF [[6, 8], [6, 14], [8, 9], [9, 11]] = true := rfl
  have hr0_14 : restrictCNF [[6, 8], [6, 14], [8, 9], [9, 11], [11, 12], [12, 14]] 14 false = [[6], [12], [8, 9], [9, 11]] := rfl
  have hn0_14 : isNormCNF [[6], [12], [8, 9], [9, 11]] = true := rfl
  have hr1_14 : restrictCNF [[6, 8], [6, 14], [8, 9], [9, 11], [11, 12], [12, 14]] 14 true = [[6, 8], [8, 9], [9, 11], [11, 12]] := rfl
  have hn1_14 : isNormCNF [[6, 8], [8, 9], [9, 11], [11, 12]] = true := rfl
  cnf_first_gate (vs := [6, 8, 9, 11, 12, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_189 rfl (le_of_ble rfl) s_W5_spk_p_179) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_179) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_183) (fg_km2_d2 hn hn1_6 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_179)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_195 rfl (le_of_ble rfl) s_W5_spk_p_183) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_184) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_183) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_183)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_186 rfl (le_of_ble rfl) s_W5_spk_p_181) (fg_km2_d2 hn hn0_6 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_181) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_183) (fg_km2_d2 hn hn1_6 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_181)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_192 rfl (le_of_ble rfl) s_W5_spk_p_180) (fg_km2_d2 hn hn0_6 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_180) (fg_km1_d2 hn hn0_12 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_183) (fg_km2_d2 hn hn1_6 hr1_6 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_180)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_198 rfl (le_of_ble rfl) s_W5_spk_p_182) (fg_km2_d2 hn hn0_6 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_182) (fg_km1_d2 hn hn0_14 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_183) (fg_km2_d2 hn hn1_6 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_182)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_189 rfl (le_of_ble rfl) s_W5_spk_p_179) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_184) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_179) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_179)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_189 rfl (le_of_ble rfl) s_W5_spk_p_179) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_181) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_179) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_179)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_189 rfl (le_of_ble rfl) s_W5_spk_p_179) (fg_km2_d2 hn hn0_8 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_180) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_179) (fg_km1_d2 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_179)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_189 rfl (le_of_ble rfl) s_W5_spk_p_179) (fg_km2_d2 hn hn0_8 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_182) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_179) (fg_km1_d2 hn hn1_14 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_179)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_186 rfl (le_of_ble rfl) s_W5_spk_p_181) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_181) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_184) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_181)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_192 rfl (le_of_ble rfl) s_W5_spk_p_180) (fg_km2_d2 hn hn0_9 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_180) (fg_km1_d2 hn hn0_12 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_184) (fg_km2_d2 hn hn1_9 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_180)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_198 rfl (le_of_ble rfl) s_W5_spk_p_182) (fg_km2_d2 hn hn0_9 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_182) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_184) (fg_km2_d2 hn hn1_9 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_182)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_192 rfl (le_of_ble rfl) s_W5_spk_p_180) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_180) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_181) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_180)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_186 rfl (le_of_ble rfl) s_W5_spk_p_181) (fg_km2_d2 hn hn0_11 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_182) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_181) (fg_km1_d2 hn hn1_14 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_181)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_192 rfl (le_of_ble rfl) s_W5_spk_p_180) (fg_km2_d2 hn hn0_12 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_182) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_180) (fg_km1_d2 hn hn1_14 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_180)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_W5_spk_p_200 : FcLB (evalCNF [[6, 8], [6, 14], [9, 11], [12, 14], [8, 9, 10], [10, 11, 12]]) 9 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_199

theorem s_W5_spk_p_201 : FcLB (evalCNF [[6, 8], [8, 10], [10, 12]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_202 : FcLB (evalCNF [[6, 14], [10, 12], [12, 14]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_203 : FcLB (evalCNF [[6, 8], [6, 14], [8, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_204 : FcLB (evalCNF [[8, 10], [10, 12], [12, 14]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_205 : FcLB (evalCNF [[6, 8], [6, 14], [12, 14]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_206 : FcLB (evalCNF [[8], [14], [10, 12]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_10

theorem s_W5_spk_p_207 : FcLB (evalCNF [[12, 14]]) 1 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_8

theorem s_W5_spk_p_208 : FcLB (evalCNF [[10], [12, 14]]) 2 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_207

theorem s_W5_spk_p_209 : FcLB (evalCNF [[6], [10], [12, 14]]) 3 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_208

theorem s_W5_spk_p_210 : FcLB (evalCNF [[10], [6, 8]]) 2 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_37

theorem s_W5_spk_p_211 : FcLB (evalCNF [[10], [14], [6, 8]]) 3 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_210

theorem s_W5_spk_p_212 : FcLB (evalCNF [[8, 10]]) 1 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_36

theorem s_W5_spk_p_213 : FcLB (evalCNF [[6], [8, 10]]) 2 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_212

theorem s_W5_spk_p_214 : FcLB (evalCNF [[6], [12], [8, 10]]) 3 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_213

theorem s_W5_spk_p_215 : FcLB (evalCNF [[6, 8], [6, 14], [8, 10], [10, 12], [12, 14]]) 7 :=
  have hn : isNormCNF [[6, 8], [6, 14], [8, 10], [10, 12], [12, 14]] = true := rfl
  have hr0_6 : restrictCNF [[6, 8], [6, 14], [8, 10], [10, 12], [12, 14]] 6 false = [[8], [14], [10, 12]] := rfl
  have hn0_6 : isNormCNF [[8], [14], [10, 12]] = true := rfl
  have hr1_6 : restrictCNF [[6, 8], [6, 14], [8, 10], [10, 12], [12, 14]] 6 true = [[8, 10], [10, 12], [12, 14]] := rfl
  have hn1_6 : isNormCNF [[8, 10], [10, 12], [12, 14]] = true := rfl
  have hr0_8 : restrictCNF [[6, 8], [6, 14], [8, 10], [10, 12], [12, 14]] 8 false = [[6], [10], [12, 14]] := rfl
  have hn0_8 : isNormCNF [[6], [10], [12, 14]] = true := rfl
  have hr1_8 : restrictCNF [[6, 8], [6, 14], [8, 10], [10, 12], [12, 14]] 8 true = [[6, 14], [10, 12], [12, 14]] := rfl
  have hr0_10 : restrictCNF [[6, 8], [6, 14], [8, 10], [10, 12], [12, 14]] 10 false = [[8], [12], [6, 14]] := rfl
  have hn0_10 : isNormCNF [[8], [12], [6, 14]] = true := rfl
  have hr1_10 : restrictCNF [[6, 8], [6, 14], [8, 10], [10, 12], [12, 14]] 10 true = [[6, 8], [6, 14], [12, 14]] := rfl
  have hn1_10 : isNormCNF [[6, 8], [6, 14], [12, 14]] = true := rfl
  have hr0_12 : restrictCNF [[6, 8], [6, 14], [8, 10], [10, 12], [12, 14]] 12 false = [[10], [14], [6, 8]] := rfl
  have hn0_12 : isNormCNF [[10], [14], [6, 8]] = true := rfl
  have hr1_12 : restrictCNF [[6, 8], [6, 14], [8, 10], [10, 12], [12, 14]] 12 true = [[6, 8], [6, 14], [8, 10]] := rfl
  have hn1_12 : isNormCNF [[6, 8], [6, 14], [8, 10]] = true := rfl
  have hr0_14 : restrictCNF [[6, 8], [6, 14], [8, 10], [10, 12], [12, 14]] 14 false = [[6], [12], [8, 10]] := rfl
  have hn0_14 : isNormCNF [[6], [12], [8, 10]] = true := rfl
  have hr1_14 : restrictCNF [[6, 8], [6, 14], [8, 10], [10, 12], [12, 14]] 14 true = [[6, 8], [8, 10], [10, 12]] := rfl
  have hn1_14 : isNormCNF [[6, 8], [8, 10], [10, 12]] = true := rfl
  cnf_first_gate (vs := [6, 8, 10, 12, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_209 rfl (le_of_ble rfl) s_W5_spk_p_202) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_202) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_204) (fg_km2_d2 hn hn1_6 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_202)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_206 rfl (le_of_ble rfl) s_W5_spk_p_204) (fg_km2_d2 hn hn0_6 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_205) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_204) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_204)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_211 rfl (le_of_ble rfl) s_W5_spk_p_203) (fg_km2_d2 hn hn0_6 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_203) (fg_km1_d2 hn hn0_12 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_204) (fg_km2_d2 hn hn1_6 hr1_6 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_203)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_206 rfl (le_of_ble rfl) s_W5_spk_p_204) (fg_km2_d2 hn hn0_6 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_201) (fg_km1_d2 hn hn0_14 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_204) (fg_km1_d2 hn hn1_14 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_204)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_209 rfl (le_of_ble rfl) s_W5_spk_p_202) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_205) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_202) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_202)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_209 rfl (le_of_ble rfl) s_W5_spk_p_202) (fg_km2_d2 hn hn0_8 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_203) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_202) (fg_km1_d2 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_202)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_209 rfl (le_of_ble rfl) s_W5_spk_p_202) (fg_km2_d2 hn hn0_8 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_201) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_202) (fg_km1_d2 hn hn1_14 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_202)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_211 rfl (le_of_ble rfl) s_W5_spk_p_203) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_203) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_205) (fg_km2_d2 hn hn1_10 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_203)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_214 rfl (le_of_ble rfl) s_W5_spk_p_201) (fg_km2_d2 hn hn0_10 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_201) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_205) (fg_km2_d2 hn hn1_10 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_201)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_211 rfl (le_of_ble rfl) s_W5_spk_p_203) (fg_km2_d2 hn hn0_12 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_201) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_203) (fg_km1_d2 hn hn1_14 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_203)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_W5_spk_p_216 : FcLB (evalCNF [[6, 8], [6, 14], [8, 10], [12, 14], [10, 11, 12]]) 8 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_215

theorem s_W5_spk_p_217 : FcLB (evalCNF [[6, 8], [6, 14], [12, 14], [8, 9, 10], [10, 11, 12]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_216

theorem s_W5_spk_p_218 : FcLB (evalCNF [[6, 8], [6, 14], [12, 14], [0, 9, 11], [8, 9, 10], [10, 11, 12]]) 11 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W5_spk_p_200 s_W5_spk_p_217

theorem s_W5_spk_p_219 : FcLB (evalCNF [[6, 8], [6, 14], [12, 14], [0, 9, 11], [8, 9, 10], [4, 10, 11, 12]]) 12 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_218

theorem s_W5_spk_p_220 : FcLB (evalCNF [[6, 8], [8, 10], [10, 11], [11, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_221 : FcLB (evalCNF [[6, 8], [6, 14], [11, 13], [13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_222 : FcLB (evalCNF [[6, 8], [6, 14], [8, 10], [13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_223 : FcLB (evalCNF [[6, 14], [10, 11], [11, 13], [13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_224 : FcLB (evalCNF [[8, 10], [10, 11], [11, 13], [13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_225 : FcLB (evalCNF [[6, 8], [6, 14], [8, 10], [10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_226 : FcLB (evalCNF [[10], [6, 8], [6, 14]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_111

theorem s_W5_spk_p_227 : FcLB (evalCNF [[10], [13], [6, 8], [6, 14]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_226

theorem s_W5_spk_p_228 : FcLB (evalCNF [[8, 10], [10, 11]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_W5_spk_p_229 : FcLB (evalCNF [[6], [8, 10], [10, 11]]) 3 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_228

theorem s_W5_spk_p_230 : FcLB (evalCNF [[6], [13], [8, 10], [10, 11]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_229

theorem s_W5_spk_p_231 : FcLB (evalCNF [[6, 14], [13, 14]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_W5_spk_p_232 : FcLB (evalCNF [[11], [6, 14], [13, 14]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_231

theorem s_W5_spk_p_233 : FcLB (evalCNF [[8], [11], [6, 14], [13, 14]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_232

theorem s_W5_spk_p_234 : FcLB (evalCNF [[10, 11], [11, 13]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_W5_spk_p_235 : FcLB (evalCNF [[14], [10, 11], [11, 13]]) 3 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_234

theorem s_W5_spk_p_236 : FcLB (evalCNF [[8], [14], [10, 11], [11, 13]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_235

theorem s_W5_spk_p_237 : FcLB (evalCNF [[11, 13], [13, 14]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_W5_spk_p_238 : FcLB (evalCNF [[10], [11, 13], [13, 14]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_237

theorem s_W5_spk_p_239 : FcLB (evalCNF [[6], [10], [11, 13], [13, 14]]) 4 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_238

theorem s_W5_spk_p_240 : FcLB (evalCNF [[6, 8], [6, 14], [8, 10], [10, 11], [11, 13], [13, 14]]) 8 :=
  have hn : isNormCNF [[6, 8], [6, 14], [8, 10], [10, 11], [11, 13], [13, 14]] = true := rfl
  have hr0_6 : restrictCNF [[6, 8], [6, 14], [8, 10], [10, 11], [11, 13], [13, 14]] 6 false = [[8], [14], [10, 11], [11, 13]] := rfl
  have hn0_6 : isNormCNF [[8], [14], [10, 11], [11, 13]] = true := rfl
  have hr1_6 : restrictCNF [[6, 8], [6, 14], [8, 10], [10, 11], [11, 13], [13, 14]] 6 true = [[8, 10], [10, 11], [11, 13], [13, 14]] := rfl
  have hn1_6 : isNormCNF [[8, 10], [10, 11], [11, 13], [13, 14]] = true := rfl
  have hr0_8 : restrictCNF [[6, 8], [6, 14], [8, 10], [10, 11], [11, 13], [13, 14]] 8 false = [[6], [10], [11, 13], [13, 14]] := rfl
  have hn0_8 : isNormCNF [[6], [10], [11, 13], [13, 14]] = true := rfl
  have hr1_8 : restrictCNF [[6, 8], [6, 14], [8, 10], [10, 11], [11, 13], [13, 14]] 8 true = [[6, 14], [10, 11], [11, 13], [13, 14]] := rfl
  have hn1_8 : isNormCNF [[6, 14], [10, 11], [11, 13], [13, 14]] = true := rfl
  have hr0_10 : restrictCNF [[6, 8], [6, 14], [8, 10], [10, 11], [11, 13], [13, 14]] 10 false = [[8], [11], [6, 14], [13, 14]] := rfl
  have hn0_10 : isNormCNF [[8], [11], [6, 14], [13, 14]] = true := rfl
  have hr1_10 : restrictCNF [[6, 8], [6, 14], [8, 10], [10, 11], [11, 13], [13, 14]] 10 true = [[6, 8], [6, 14], [11, 13], [13, 14]] := rfl
  have hn1_10 : isNormCNF [[6, 8], [6, 14], [11, 13], [13, 14]] = true := rfl
  have hr0_11 : restrictCNF [[6, 8], [6, 14], [8, 10], [10, 11], [11, 13], [13, 14]] 11 false = [[10], [13], [6, 8], [6, 14]] := rfl
  have hn0_11 : isNormCNF [[10], [13], [6, 8], [6, 14]] = true := rfl
  have hr1_11 : restrictCNF [[6, 8], [6, 14], [8, 10], [10, 11], [11, 13], [13, 14]] 11 true = [[6, 8], [6, 14], [8, 10], [13, 14]] := rfl
  have hn1_11 : isNormCNF [[6, 8], [6, 14], [8, 10], [13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[6, 8], [6, 14], [8, 10], [10, 11], [11, 13], [13, 14]] 13 false = [[11], [14], [6, 8], [8, 10]] := rfl
  have hn0_13 : isNormCNF [[11], [14], [6, 8], [8, 10]] = true := rfl
  have hr1_13 : restrictCNF [[6, 8], [6, 14], [8, 10], [10, 11], [11, 13], [13, 14]] 13 true = [[6, 8], [6, 14], [8, 10], [10, 11]] := rfl
  have hn1_13 : isNormCNF [[6, 8], [6, 14], [8, 10], [10, 11]] = true := rfl
  have hr0_14 : restrictCNF [[6, 8], [6, 14], [8, 10], [10, 11], [11, 13], [13, 14]] 14 false = [[6], [13], [8, 10], [10, 11]] := rfl
  have hn0_14 : isNormCNF [[6], [13], [8, 10], [10, 11]] = true := rfl
  have hr1_14 : restrictCNF [[6, 8], [6, 14], [8, 10], [10, 11], [11, 13], [13, 14]] 14 true = [[6, 8], [8, 10], [10, 11], [11, 13]] := rfl
  cnf_first_gate (vs := [6, 8, 10, 11, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_239 rfl (le_of_ble rfl) s_W5_spk_p_223) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_223) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_224) (fg_km2_d2 hn hn1_6 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_223)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_233 rfl (le_of_ble rfl) s_W5_spk_p_221) (fg_km2_d2 hn hn0_6 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_221) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_224) (fg_km2_d2 hn hn1_6 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_221)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_227 rfl (le_of_ble rfl) s_W5_spk_p_222) (fg_km2_d2 hn hn0_6 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_222) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_224) (fg_km2_d2 hn hn1_6 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_222)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_236 rfl (le_of_ble rfl) s_W5_spk_p_224) (fg_km2_d2 hn hn0_6 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_225) (fg_km1_d2 hn hn0_13 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_224) (fg_km1_d2 hn hn1_13 hr1_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_224)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_230 rfl (le_of_ble rfl) s_W5_spk_p_220) (fg_km2_d2 hn hn0_6 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_220) (fg_km1_d2 hn hn0_14 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_224) (fg_km2_d2 hn hn1_6 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_220)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_233 rfl (le_of_ble rfl) s_W5_spk_p_221) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_221) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_223) (fg_km2_d2 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_221)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_227 rfl (le_of_ble rfl) s_W5_spk_p_222) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_222) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_223) (fg_km2_d2 hn hn1_8 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_222)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_239 rfl (le_of_ble rfl) s_W5_spk_p_223) (fg_km2_d2 hn hn0_8 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_225) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_223) (fg_km1_d2 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_223)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_230 rfl (le_of_ble rfl) s_W5_spk_p_220) (fg_km2_d2 hn hn0_8 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_220) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_223) (fg_km2_d2 hn hn1_8 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_220)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_233 rfl (le_of_ble rfl) s_W5_spk_p_221) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_222) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_221) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_221)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_233 rfl (le_of_ble rfl) s_W5_spk_p_221) (fg_km2_d2 hn hn0_10 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_225) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_221) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_221)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_230 rfl (le_of_ble rfl) s_W5_spk_p_220) (fg_km2_d2 hn hn0_10 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_220) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_221) (fg_km2_d2 hn hn1_10 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_220)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_227 rfl (le_of_ble rfl) s_W5_spk_p_222) (fg_km2_d2 hn hn0_11 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_225) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_222) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_222)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_230 rfl (le_of_ble rfl) s_W5_spk_p_220) (fg_km2_d2 hn hn0_11 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_220) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_222) (fg_km2_d2 hn hn1_11 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_220)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_230 rfl (le_of_ble rfl) s_W5_spk_p_220) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_220) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_225) (fg_km2_d2 hn hn1_13 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_220)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_W5_spk_p_241 : FcLB (evalCNF [[6, 8], [6, 14], [8, 10], [11, 13], [10, 11, 12], [12, 13, 14]]) 9 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_240

theorem s_W5_spk_p_242 : FcLB (evalCNF [[6, 14], [10, 12], [12, 14]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_243 : FcLB (evalCNF [[6, 8], [8, 10], [10, 12]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_244 : FcLB (evalCNF [[6, 8], [6, 14], [12, 14]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_245 : FcLB (evalCNF [[8, 10], [10, 12], [12, 14]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_246 : FcLB (evalCNF [[6, 8], [6, 14], [8, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_247 : FcLB (evalCNF [[10, 12]]) 1 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_92

theorem s_W5_spk_p_248 : FcLB (evalCNF [[8], [10, 12]]) 2 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_247

theorem s_W5_spk_p_249 : FcLB (evalCNF [[8], [14], [10, 12]]) 3 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_248

end FcKernel.Certs
