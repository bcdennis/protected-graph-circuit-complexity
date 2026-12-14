import FcKernel.CertHelpers

namespace FcKernel.Certs

theorem s_Grid3x3_rim_p_0 : FcLB (evalCNF [[0, 9], [14, 18], [9, 13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_1 : FcLB (evalCNF [[13, 16], [14, 18], [9, 13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_2 : FcLB (evalCNF [[9]]) 0 :=
  cnf_triv [[9]]

theorem s_Grid3x3_rim_p_3 : FcLB (evalCNF [[0, 9]]) 1 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_2

theorem s_Grid3x3_rim_p_4 : FcLB (evalCNF [[14], [0, 9]]) 2 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_3

theorem s_Grid3x3_rim_p_5 : FcLB (evalCNF [[0, 9], [14, 18]]) 3 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_4

theorem s_Grid3x3_rim_p_6 : FcLB (evalCNF [[13], [0, 9], [14, 18]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_5

theorem s_Grid3x3_rim_p_7 : FcLB (evalCNF [[16]]) 0 :=
  cnf_triv [[16]]

theorem s_Grid3x3_rim_p_8 : FcLB (evalCNF [[13, 16]]) 1 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_7

theorem s_Grid3x3_rim_p_9 : FcLB (evalCNF [[14], [13, 16]]) 2 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_8

theorem s_Grid3x3_rim_p_10 : FcLB (evalCNF [[13, 16], [14, 18]]) 3 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_9

theorem s_Grid3x3_rim_p_11 : FcLB (evalCNF [[9], [13, 16], [14, 18]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_10

theorem s_Grid3x3_rim_p_12 : FcLB (evalCNF [[14]]) 0 :=
  cnf_triv [[14]]

theorem s_Grid3x3_rim_p_13 : FcLB (evalCNF [[14, 18]]) 1 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_12

theorem s_Grid3x3_rim_p_14 : FcLB (evalCNF [[9], [14, 18]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_13

theorem s_Grid3x3_rim_p_15 : FcLB (evalCNF [[9], [13], [14, 18]]) 3 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_14

theorem s_Grid3x3_rim_p_16 : FcLB (evalCNF [[0, 9], [13, 16], [14, 18], [9, 13, 14]]) 7 :=
  cnf_f1_pair_cc (v1 := 16) (v2 := 0) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_rim_p_0 s_Grid3x3_rim_p_1 s_Grid3x3_rim_p_6 s_Grid3x3_rim_p_11 s_Grid3x3_rim_p_15

theorem s_Grid3x3_rim_p_17 : FcLB (evalCNF [[0, 9], [14, 18], [9, 13, 14], [13, 15, 16]]) 8 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_16

theorem s_Grid3x3_rim_p_18 : FcLB (evalCNF [[0, 9], [14, 18], [15, 17], [9, 13, 14], [13, 15, 16]]) 9 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_17

theorem s_Grid3x3_rim_p_19 : FcLB (evalCNF [[13, 16], [14, 18], [16, 18]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_20 : FcLB (evalCNF [[9], [13, 16], [14, 18], [16, 18]]) 5 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_19

theorem s_Grid3x3_rim_p_21 : FcLB (evalCNF [[13, 16], [14, 18], [16, 18], [9, 13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_22 : FcLB (evalCNF [[0, 9], [13, 16], [14, 18], [16, 18], [9, 13, 14]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_20 s_Grid3x3_rim_p_21

theorem s_Grid3x3_rim_p_23 : FcLB (evalCNF [[0, 9], [13, 16], [9, 13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_24 : FcLB (evalCNF [[13, 16], [14, 18], [9, 13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_25 : FcLB (evalCNF [[13], [0, 9]]) 2 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_3

theorem s_Grid3x3_rim_p_26 : FcLB (evalCNF [[0, 9], [13, 16]]) 3 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_25

theorem s_Grid3x3_rim_p_27 : FcLB (evalCNF [[14], [0, 9], [13, 16]]) 4 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_26

theorem s_Grid3x3_rim_p_28 : FcLB (evalCNF [[18]]) 0 :=
  cnf_triv [[18]]

theorem s_Grid3x3_rim_p_29 : FcLB (evalCNF [[14, 18]]) 1 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_28

theorem s_Grid3x3_rim_p_30 : FcLB (evalCNF [[13], [14, 18]]) 2 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_29

theorem s_Grid3x3_rim_p_31 : FcLB (evalCNF [[13, 16], [14, 18]]) 3 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_30

theorem s_Grid3x3_rim_p_32 : FcLB (evalCNF [[9], [13, 16], [14, 18]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_31

theorem s_Grid3x3_rim_p_33 : FcLB (evalCNF [[13]]) 0 :=
  cnf_triv [[13]]

theorem s_Grid3x3_rim_p_34 : FcLB (evalCNF [[13, 16]]) 1 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_33

theorem s_Grid3x3_rim_p_35 : FcLB (evalCNF [[9], [13, 16]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_34

theorem s_Grid3x3_rim_p_36 : FcLB (evalCNF [[9], [14], [13, 16]]) 3 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_35

theorem s_Grid3x3_rim_p_37 : FcLB (evalCNF [[0, 9], [13, 16], [14, 18], [9, 13, 14]]) 7 :=
  cnf_f1_pair_cc (v1 := 18) (v2 := 0) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_rim_p_23 s_Grid3x3_rim_p_24 s_Grid3x3_rim_p_27 s_Grid3x3_rim_p_32 s_Grid3x3_rim_p_36

theorem s_Grid3x3_rim_p_38 : FcLB (evalCNF [[0, 9], [13, 16], [14, 18], [9, 13, 14], [16, 18, 19]]) 9 :=
  cnf_split2 (v := 19) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_22 s_Grid3x3_rim_p_37

theorem s_Grid3x3_rim_p_39 : FcLB (evalCNF [[0, 9], [14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_38

theorem s_Grid3x3_rim_p_40 : FcLB (evalCNF [[14, 18], [15, 17], [17, 19], [18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_41 : FcLB (evalCNF [[13, 14], [13, 15], [14, 18], [15, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_42 : FcLB (evalCNF [[13, 14], [13, 15], [14, 18], [18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_43 : FcLB (evalCNF [[13, 14], [13, 15], [15, 17], [17, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_44 : FcLB (evalCNF [[13, 15], [15, 17], [17, 19], [18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_45 : FcLB (evalCNF [[13, 14], [14, 18], [17, 19], [18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_46 : FcLB (evalCNF [[13, 14], [14, 18]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Grid3x3_rim_p_47 : FcLB (evalCNF [[19], [13, 14], [14, 18]]) 3 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_46

theorem s_Grid3x3_rim_p_48 : FcLB (evalCNF [[15], [19], [13, 14], [14, 18]]) 4 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_47

theorem s_Grid3x3_rim_p_49 : FcLB (evalCNF [[17, 19], [18, 19]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Grid3x3_rim_p_50 : FcLB (evalCNF [[14], [17, 19], [18, 19]]) 3 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_49

theorem s_Grid3x3_rim_p_51 : FcLB (evalCNF [[14], [15], [17, 19], [18, 19]]) 4 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_50

theorem s_Grid3x3_rim_p_52 : FcLB (evalCNF [[13, 14], [13, 15]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Grid3x3_rim_p_53 : FcLB (evalCNF [[17], [13, 14], [13, 15]]) 3 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_52

theorem s_Grid3x3_rim_p_54 : FcLB (evalCNF [[17], [18], [13, 14], [13, 15]]) 4 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_53

theorem s_Grid3x3_rim_p_55 : FcLB (evalCNF [[15, 17], [17, 19]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Grid3x3_rim_p_56 : FcLB (evalCNF [[13], [15, 17], [17, 19]]) 3 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_55

theorem s_Grid3x3_rim_p_57 : FcLB (evalCNF [[13], [18], [15, 17], [17, 19]]) 4 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_56

theorem s_Grid3x3_rim_p_58 : FcLB (evalCNF [[13, 15], [15, 17]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Grid3x3_rim_p_59 : FcLB (evalCNF [[19], [13, 15], [15, 17]]) 3 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_58

theorem s_Grid3x3_rim_p_60 : FcLB (evalCNF [[14], [19], [13, 15], [15, 17]]) 4 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_59

theorem s_Grid3x3_rim_p_61 : FcLB (evalCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]]) 8 :=
  have hn : isNormCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] = true := rfl
  have hr0_13 : restrictCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 13 false = [[14], [15], [17, 19], [18, 19]] := rfl
  have hn0_13 : isNormCNF [[14], [15], [17, 19], [18, 19]] = true := rfl
  have hr1_13 : restrictCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 13 true = [[14, 18], [15, 17], [17, 19], [18, 19]] := rfl
  have hr0_14 : restrictCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 14 false = [[13], [18], [15, 17], [17, 19]] := rfl
  have hn0_14 : isNormCNF [[13], [18], [15, 17], [17, 19]] = true := rfl
  have hr1_14 : restrictCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 14 true = [[13, 15], [15, 17], [17, 19], [18, 19]] := rfl
  have hn1_14 : isNormCNF [[13, 15], [15, 17], [17, 19], [18, 19]] = true := rfl
  have hr0_15 : restrictCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 15 false = [[13], [17], [14, 18], [18, 19]] := rfl
  have hn0_15 : isNormCNF [[13], [17], [14, 18], [18, 19]] = true := rfl
  have hr1_15 : restrictCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 15 true = [[13, 14], [14, 18], [17, 19], [18, 19]] := rfl
  have hn1_15 : isNormCNF [[13, 14], [14, 18], [17, 19], [18, 19]] = true := rfl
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
  cnf_first_gate (vs := [13, 14, 15, 17, 18, 19]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_51 rfl (le_of_ble rfl) s_Grid3x3_rim_p_40) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_44) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_40) (fg_km1_d2 hn hn1_14 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_40)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_13 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_51 rfl (le_of_ble rfl) s_Grid3x3_rim_p_40) (fg_km2_d2 hn hn0_13 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_45) (fg_km1_d2 hn hn0_15 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_40) (fg_km1_d2 hn hn1_15 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_40)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_13 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_51 rfl (le_of_ble rfl) s_Grid3x3_rim_p_40) (fg_km2_d2 hn hn0_13 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_42) (fg_km1_d2 hn hn0_17 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_40) (fg_km1_d2 hn hn1_17 hr1_13 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_40)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_13 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_51 rfl (le_of_ble rfl) s_Grid3x3_rim_p_40) (fg_km2_d2 hn hn0_13 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_43) (fg_km1_d2 hn hn0_18 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_40) (fg_km1_d2 hn hn1_18 hr1_13 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_40)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_19 hr0_13 hr1_13 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_51 rfl (le_of_ble rfl) s_Grid3x3_rim_p_40) (fg_km2_d2 hn hn0_13 hr0_13 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_41) (fg_km1_d2 hn hn0_19 hr1_13 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_40) (fg_km1_d2 hn hn1_19 hr1_13 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_40)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_14 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_57 rfl (le_of_ble rfl) s_Grid3x3_rim_p_44) (fg_km2_d2 hn hn0_14 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_45) (fg_km1_d2 hn hn0_15 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_44) (fg_km1_d2 hn hn1_15 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_44)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_14 hr0_14 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_48 rfl (le_of_ble rfl) s_Grid3x3_rim_p_42) (fg_km2_d2 hn hn0_14 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_42) (fg_km1_d2 hn hn0_17 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_44) (fg_km2_d2 hn hn1_14 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_42)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_14 hr0_14 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_60 rfl (le_of_ble rfl) s_Grid3x3_rim_p_43) (fg_km2_d2 hn hn0_14 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_43) (fg_km1_d2 hn hn0_18 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_44) (fg_km2_d2 hn hn1_14 hr1_14 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_43)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_14 hr0_14 hr0_19 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_54 rfl (le_of_ble rfl) s_Grid3x3_rim_p_41) (fg_km2_d2 hn hn0_14 hr0_14 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_41) (fg_km1_d2 hn hn0_19 hr1_14 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_44) (fg_km2_d2 hn hn1_14 hr1_14 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_41)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_15 hr0_15 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_48 rfl (le_of_ble rfl) s_Grid3x3_rim_p_42) (fg_km2_d2 hn hn0_15 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_42) (fg_km1_d2 hn hn0_17 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_45) (fg_km2_d2 hn hn1_15 hr1_15 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_42)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_15 hr0_15 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_60 rfl (le_of_ble rfl) s_Grid3x3_rim_p_43) (fg_km2_d2 hn hn0_15 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_43) (fg_km1_d2 hn hn0_18 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_45) (fg_km2_d2 hn hn1_15 hr1_15 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_43)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_15 hr0_15 hr0_19 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_54 rfl (le_of_ble rfl) s_Grid3x3_rim_p_41) (fg_km2_d2 hn hn0_15 hr0_15 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_41) (fg_km1_d2 hn hn0_19 hr1_15 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_45) (fg_km2_d2 hn hn1_15 hr1_15 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_41)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_17 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_48 rfl (le_of_ble rfl) s_Grid3x3_rim_p_42) (fg_km2_d2 hn hn0_17 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_43) (fg_km1_d2 hn hn0_18 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_42) (fg_km1_d2 hn hn1_18 hr1_17 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_42)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_17 hr0_17 hr0_19 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_54 rfl (le_of_ble rfl) s_Grid3x3_rim_p_41) (fg_km2_d2 hn hn0_17 hr0_17 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_41) (fg_km1_d2 hn hn0_19 hr1_17 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_42) (fg_km2_d2 hn hn1_17 hr1_17 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_41)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_18 hr0_18 hr0_19 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_54 rfl (le_of_ble rfl) s_Grid3x3_rim_p_41) (fg_km2_d2 hn hn0_18 hr0_18 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_41) (fg_km1_d2 hn hn0_19 hr1_18 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_43) (fg_km2_d2 hn hn1_18 hr1_18 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_41)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_Grid3x3_rim_p_62 : FcLB (evalCNF [[13, 14], [14, 18], [15, 17], [17, 19], [13, 15, 16], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_61

theorem s_Grid3x3_rim_p_63 : FcLB (evalCNF [[0], [13, 14], [14, 18], [15, 17], [17, 19], [13, 15, 16], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_62

theorem s_Grid3x3_rim_p_64 : FcLB (evalCNF [[0, 9], [9, 14], [14, 18]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_65 : FcLB (evalCNF [[19], [0, 9], [9, 14], [14, 18]]) 5 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_64

theorem s_Grid3x3_rim_p_66 : FcLB (evalCNF [[0, 9], [9, 14], [14, 18], [18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_67 : FcLB (evalCNF [[0, 9], [9, 14], [14, 18], [17, 19], [18, 19]]) 7 :=
  cnf_split2 (v := 17) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_65 s_Grid3x3_rim_p_66

theorem s_Grid3x3_rim_p_68 : FcLB (evalCNF [[0, 9], [9, 14], [14, 18], [17, 19], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_67

theorem s_Grid3x3_rim_p_69 : FcLB (evalCNF [[0, 9], [14, 18], [17, 19], [9, 13, 14], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_68

theorem s_Grid3x3_rim_p_70 : FcLB (evalCNF [[15, 17], [16, 19], [17, 19], [13, 15, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_71 : FcLB (evalCNF [[15, 16], [15, 17], [17, 19]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_72 : FcLB (evalCNF [[15, 17], [17, 19], [13, 15, 16]]) 5 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_71

theorem s_Grid3x3_rim_p_73 : FcLB (evalCNF [[15, 17], [17, 19], [13, 15, 16], [16, 18, 19]]) 7 :=
  cnf_split2 (v := 18) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_70 s_Grid3x3_rim_p_72

theorem s_Grid3x3_rim_p_74 : FcLB (evalCNF [[0], [15, 17], [17, 19], [13, 15, 16], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_73

theorem s_Grid3x3_rim_p_75 : FcLB (evalCNF [[0, 9], [15, 17], [17, 19], [13, 15, 16], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_74

theorem s_Grid3x3_rim_p_76 : FcLB (evalCNF [[13, 15], [15, 17], [17, 19]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_77 : FcLB (evalCNF [[9], [13, 15], [15, 17], [17, 19]]) 5 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_76

theorem s_Grid3x3_rim_p_78 : FcLB (evalCNF [[9, 13], [13, 15], [15, 17], [17, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_79 : FcLB (evalCNF [[0, 9], [9, 13], [13, 15], [15, 17], [17, 19]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_77 s_Grid3x3_rim_p_78

theorem s_Grid3x3_rim_p_80 : FcLB (evalCNF [[0, 9], [13, 15], [15, 17], [17, 19], [9, 13, 14]]) 8 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_79

theorem s_Grid3x3_rim_p_81 : FcLB (evalCNF [[0, 9], [15, 17], [17, 19], [9, 13, 14], [13, 15, 16]]) 9 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_80

theorem s_Grid3x3_rim_p_82 : FcLB (evalCNF [[15, 16], [15, 17], [17, 19]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_83 : FcLB (evalCNF [[18], [15, 16], [15, 17], [17, 19]]) 5 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_82

theorem s_Grid3x3_rim_p_84 : FcLB (evalCNF [[15, 16], [15, 17], [17, 19], [16, 18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_85 : FcLB (evalCNF [[14, 18], [15, 16], [15, 17], [17, 19], [16, 18, 19]]) 7 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_83 s_Grid3x3_rim_p_84

theorem s_Grid3x3_rim_p_86 : FcLB (evalCNF [[9], [14, 18], [15, 16], [15, 17], [17, 19], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_85

theorem s_Grid3x3_rim_p_87 : FcLB (evalCNF [[9, 14], [14, 18], [15, 16], [15, 17], [17, 19], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_85

theorem s_Grid3x3_rim_p_88 : FcLB (evalCNF [[0, 9], [9, 14], [14, 18], [15, 16], [15, 17], [17, 19], [16, 18, 19]]) 10 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_86 s_Grid3x3_rim_p_87

theorem s_Grid3x3_rim_p_89 : FcLB (evalCNF [[14, 18], [15, 17], [17, 19], [9, 13, 14], [13, 15, 16], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_62

theorem s_Grid3x3_rim_p_90 : FcLB (evalCNF [[13, 14], [14, 18], [16, 18], [13, 15, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_91 : FcLB (evalCNF [[13, 16], [14, 18], [16, 18]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_92 : FcLB (evalCNF [[14, 18], [16, 18], [13, 15, 16]]) 5 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_91

theorem s_Grid3x3_rim_p_93 : FcLB (evalCNF [[14, 18], [16, 18], [9, 13, 14], [13, 15, 16]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_90 s_Grid3x3_rim_p_92

theorem s_Grid3x3_rim_p_94 : FcLB (evalCNF [[0, 9], [14, 18], [16, 18], [9, 13, 14], [13, 15, 16]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_93

theorem s_Grid3x3_rim_p_95 : FcLB (evalCNF [[17], [0, 9], [14, 18], [16, 18], [9, 13, 14], [13, 15, 16]]) 9 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_94

theorem s_Grid3x3_rim_p_96 : FcLB (evalCNF [[0, 9], [9, 13], [13, 15]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_97 : FcLB (evalCNF [[17], [0, 9], [9, 13], [13, 15]]) 5 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_96

theorem s_Grid3x3_rim_p_98 : FcLB (evalCNF [[0, 9], [9, 13], [13, 15], [15, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_99 : FcLB (evalCNF [[0, 9], [9, 13], [13, 15], [15, 17], [17, 19]]) 7 :=
  cnf_split2 (v := 19) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_97 s_Grid3x3_rim_p_98

theorem s_Grid3x3_rim_p_100 : FcLB (evalCNF [[0, 9], [9, 13], [15, 17], [17, 19], [13, 15, 16]]) 8 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_99

theorem s_Grid3x3_rim_p_101 : FcLB (evalCNF [[18], [0, 9], [9, 13], [15, 17], [17, 19], [13, 15, 16]]) 9 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_100

theorem s_Grid3x3_rim_p_102 : FcLB (evalCNF [[17], [0, 9], [13, 16], [14, 18], [9, 13, 14], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_38

theorem s_Grid3x3_rim_p_103 : FcLB (evalCNF [[14, 18], [15, 17], [17, 19], [18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_104 : FcLB (evalCNF [[13, 14], [13, 15], [14, 18], [18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_105 : FcLB (evalCNF [[13, 14], [13, 15], [14, 18], [15, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_106 : FcLB (evalCNF [[13, 15], [15, 17], [17, 19], [18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_107 : FcLB (evalCNF [[17, 19], [18, 19]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Grid3x3_rim_p_108 : FcLB (evalCNF [[15], [17, 19], [18, 19]]) 3 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_107

theorem s_Grid3x3_rim_p_109 : FcLB (evalCNF [[14], [15], [17, 19], [18, 19]]) 4 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_108

theorem s_Grid3x3_rim_p_110 : FcLB (evalCNF [[14, 18], [18, 19]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Grid3x3_rim_p_111 : FcLB (evalCNF [[13], [14, 18], [18, 19]]) 3 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_110

theorem s_Grid3x3_rim_p_112 : FcLB (evalCNF [[13], [17], [14, 18], [18, 19]]) 4 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_111

theorem s_Grid3x3_rim_p_113 : FcLB (evalCNF [[13, 14], [13, 15]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Grid3x3_rim_p_114 : FcLB (evalCNF [[18], [13, 14], [13, 15]]) 3 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_113

theorem s_Grid3x3_rim_p_115 : FcLB (evalCNF [[17], [18], [13, 14], [13, 15]]) 4 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_114

theorem s_Grid3x3_rim_p_116 : FcLB (evalCNF [[13, 14], [14, 18]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Grid3x3_rim_p_117 : FcLB (evalCNF [[15], [13, 14], [14, 18]]) 3 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_116

theorem s_Grid3x3_rim_p_118 : FcLB (evalCNF [[15], [19], [13, 14], [14, 18]]) 4 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_117

theorem s_Grid3x3_rim_p_119 : FcLB (evalCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]]) 8 :=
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
  have hn1_15 : isNormCNF [[13, 14], [14, 18], [17, 19], [18, 19]] = true := rfl
  have hr0_17 : restrictCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 17 false = [[15], [19], [13, 14], [14, 18]] := rfl
  have hn0_17 : isNormCNF [[15], [19], [13, 14], [14, 18]] = true := rfl
  have hr1_17 : restrictCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 17 true = [[13, 14], [13, 15], [14, 18], [18, 19]] := rfl
  have hn1_17 : isNormCNF [[13, 14], [13, 15], [14, 18], [18, 19]] = true := rfl
  have hr0_18 : restrictCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 18 false = [[14], [19], [13, 15], [15, 17]] := rfl
  have hn0_18 : isNormCNF [[14], [19], [13, 15], [15, 17]] = true := rfl
  have hr1_18 : restrictCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 18 true = [[13, 14], [13, 15], [15, 17], [17, 19]] := rfl
  have hr0_19 : restrictCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 19 false = [[17], [18], [13, 14], [13, 15]] := rfl
  have hn0_19 : isNormCNF [[17], [18], [13, 14], [13, 15]] = true := rfl
  have hr1_19 : restrictCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 19 true = [[13, 14], [13, 15], [14, 18], [15, 17]] := rfl
  have hn1_19 : isNormCNF [[13, 14], [13, 15], [14, 18], [15, 17]] = true := rfl
  cnf_first_gate (vs := [13, 14, 15, 17, 18, 19]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_109 rfl (le_of_ble rfl) s_Grid3x3_rim_p_103) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_106) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_103) (fg_km1_d2 hn hn1_14 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_103)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_112 rfl (le_of_ble rfl) s_Grid3x3_rim_p_45) (fg_km2_d2 hn hn0_13 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_45) (fg_km1_d2 hn hn0_15 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_103) (fg_km2_d2 hn hn1_13 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_45)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_13 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_109 rfl (le_of_ble rfl) s_Grid3x3_rim_p_103) (fg_km2_d2 hn hn0_13 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_104) (fg_km1_d2 hn hn0_17 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_103) (fg_km1_d2 hn hn1_17 hr1_13 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_103)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_60 rfl (le_of_ble rfl) s_Grid3x3_rim_p_43) (fg_km2_d2 hn hn0_13 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_43) (fg_km1_d2 hn hn0_18 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_103) (fg_km2_d2 hn hn1_13 hr1_13 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_43)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_19 hr0_13 hr1_13 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_109 rfl (le_of_ble rfl) s_Grid3x3_rim_p_103) (fg_km2_d2 hn hn0_13 hr0_13 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_105) (fg_km1_d2 hn hn0_19 hr1_13 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_103) (fg_km1_d2 hn hn1_19 hr1_13 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_103)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_14 hr0_14 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_112 rfl (le_of_ble rfl) s_Grid3x3_rim_p_45) (fg_km2_d2 hn hn0_14 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_45) (fg_km1_d2 hn hn0_15 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_106) (fg_km2_d2 hn hn1_14 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_45)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_14 hr0_14 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_118 rfl (le_of_ble rfl) s_Grid3x3_rim_p_104) (fg_km2_d2 hn hn0_14 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_104) (fg_km1_d2 hn hn0_17 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_106) (fg_km2_d2 hn hn1_14 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_104)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_14 hr0_14 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_60 rfl (le_of_ble rfl) s_Grid3x3_rim_p_43) (fg_km2_d2 hn hn0_14 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_43) (fg_km1_d2 hn hn0_18 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_106) (fg_km2_d2 hn hn1_14 hr1_14 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_43)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_14 hr0_14 hr0_19 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_115 rfl (le_of_ble rfl) s_Grid3x3_rim_p_105) (fg_km2_d2 hn hn0_14 hr0_14 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_105) (fg_km1_d2 hn hn0_19 hr1_14 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_106) (fg_km2_d2 hn hn1_14 hr1_14 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_105)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_15 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_112 rfl (le_of_ble rfl) s_Grid3x3_rim_p_45) (fg_km2_d2 hn hn0_15 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_104) (fg_km1_d2 hn hn0_17 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_45) (fg_km1_d2 hn hn1_17 hr1_15 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_45)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_15 hr0_15 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_60 rfl (le_of_ble rfl) s_Grid3x3_rim_p_43) (fg_km2_d2 hn hn0_15 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_43) (fg_km1_d2 hn hn0_18 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_45) (fg_km2_d2 hn hn1_15 hr1_15 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_43)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_19 hr0_15 hr1_15 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_112 rfl (le_of_ble rfl) s_Grid3x3_rim_p_45) (fg_km2_d2 hn hn0_15 hr0_15 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_105) (fg_km1_d2 hn hn0_19 hr1_15 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_45) (fg_km1_d2 hn hn1_19 hr1_15 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_45)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_17 hr0_17 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_60 rfl (le_of_ble rfl) s_Grid3x3_rim_p_43) (fg_km2_d2 hn hn0_17 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_43) (fg_km1_d2 hn hn0_18 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_104) (fg_km2_d2 hn hn1_17 hr1_17 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_43)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_19 hr0_17 hr1_17 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_118 rfl (le_of_ble rfl) s_Grid3x3_rim_p_104) (fg_km2_d2 hn hn0_17 hr0_17 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_105) (fg_km1_d2 hn hn0_19 hr1_17 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_104) (fg_km1_d2 hn hn1_19 hr1_17 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_104)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_19 hr0_18 hr1_18 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_60 rfl (le_of_ble rfl) s_Grid3x3_rim_p_43) (fg_km2_d2 hn hn0_18 hr0_18 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_105) (fg_km1_d2 hn hn0_19 hr1_18 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_43) (fg_km1_d2 hn hn1_19 hr1_18 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_43)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_Grid3x3_rim_p_120 : FcLB (evalCNF [[13, 15], [14, 18], [15, 17], [17, 19], [18, 19], [9, 13, 14]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_119

theorem s_Grid3x3_rim_p_121 : FcLB (evalCNF [[0, 9], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19], [9, 13, 14]]) 10 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_120

theorem s_Grid3x3_rim_p_122 : FcLB (evalCNF [[14, 18], [15, 17], [17, 19], [13, 15, 16], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_73

theorem s_Grid3x3_rim_p_123 : FcLB (evalCNF [[9], [14, 18], [15, 17], [17, 19], [13, 15, 16], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_122

set_option maxHeartbeats 4000000 in
theorem s_Grid3x3_rim_p_124 : FcLB (evalCNF [[0, 9], [14, 18], [15, 17], [17, 19], [9, 13, 14], [13, 15, 16], [16, 18, 19]]) 12 :=
  have hn : isNormCNF [[0, 9], [14, 18], [15, 17], [17, 19], [9, 13, 14], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr0_0 : restrictCNF [[0, 9], [14, 18], [15, 17], [17, 19], [9, 13, 14], [13, 15, 16], [16, 18, 19]] 0 false = [[9], [14, 18], [15, 17], [17, 19], [13, 15, 16], [16, 18, 19]] := rfl
  have hn0_0 : isNormCNF [[9], [14, 18], [15, 17], [17, 19], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr1_0 : restrictCNF [[0, 9], [14, 18], [15, 17], [17, 19], [9, 13, 14], [13, 15, 16], [16, 18, 19]] 0 true = [[14, 18], [15, 17], [17, 19], [9, 13, 14], [13, 15, 16], [16, 18, 19]] := rfl
  have hn1_0 : isNormCNF [[14, 18], [15, 17], [17, 19], [9, 13, 14], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr0_9 : restrictCNF [[0, 9], [14, 18], [15, 17], [17, 19], [9, 13, 14], [13, 15, 16], [16, 18, 19]] 9 false = [[0], [13, 14], [14, 18], [15, 17], [17, 19], [13, 15, 16], [16, 18, 19]] := rfl
  have hr1_9 : restrictCNF [[0, 9], [14, 18], [15, 17], [17, 19], [9, 13, 14], [13, 15, 16], [16, 18, 19]] 9 true = [[14, 18], [15, 17], [17, 19], [13, 15, 16], [16, 18, 19]] := rfl
  have hn1_9 : isNormCNF [[14, 18], [15, 17], [17, 19], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr0_13 : restrictCNF [[0, 9], [14, 18], [15, 17], [17, 19], [9, 13, 14], [13, 15, 16], [16, 18, 19]] 13 false = [[0, 9], [9, 14], [14, 18], [15, 16], [15, 17], [17, 19], [16, 18, 19]] := rfl
  have hn0_13 : isNormCNF [[0, 9], [9, 14], [14, 18], [15, 16], [15, 17], [17, 19], [16, 18, 19]] = true := rfl
  have hr1_13 : restrictCNF [[0, 9], [14, 18], [15, 17], [17, 19], [9, 13, 14], [13, 15, 16], [16, 18, 19]] 13 true = [[0, 9], [14, 18], [15, 17], [17, 19], [16, 18, 19]] := rfl
  have hn1_13 : isNormCNF [[0, 9], [14, 18], [15, 17], [17, 19], [16, 18, 19]] = true := rfl
  have hr0_14 : restrictCNF [[0, 9], [14, 18], [15, 17], [17, 19], [9, 13, 14], [13, 15, 16], [16, 18, 19]] 14 false = [[18], [0, 9], [9, 13], [15, 17], [17, 19], [13, 15, 16]] := rfl
  have hn0_14 : isNormCNF [[18], [0, 9], [9, 13], [15, 17], [17, 19], [13, 15, 16]] = true := rfl
  have hr1_14 : restrictCNF [[0, 9], [14, 18], [15, 17], [17, 19], [9, 13, 14], [13, 15, 16], [16, 18, 19]] 14 true = [[0, 9], [15, 17], [17, 19], [13, 15, 16], [16, 18, 19]] := rfl
  have hn1_14 : isNormCNF [[0, 9], [15, 17], [17, 19], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr0_15 : restrictCNF [[0, 9], [14, 18], [15, 17], [17, 19], [9, 13, 14], [13, 15, 16], [16, 18, 19]] 15 false = [[17], [0, 9], [13, 16], [14, 18], [9, 13, 14], [16, 18, 19]] := rfl
  have hn0_15 : isNormCNF [[17], [0, 9], [13, 16], [14, 18], [9, 13, 14], [16, 18, 19]] = true := rfl
  have hr1_15 : restrictCNF [[0, 9], [14, 18], [15, 17], [17, 19], [9, 13, 14], [13, 15, 16], [16, 18, 19]] 15 true = [[0, 9], [14, 18], [17, 19], [9, 13, 14], [16, 18, 19]] := rfl
  have hn1_15 : isNormCNF [[0, 9], [14, 18], [17, 19], [9, 13, 14], [16, 18, 19]] = true := rfl
  have hr0_16 : restrictCNF [[0, 9], [14, 18], [15, 17], [17, 19], [9, 13, 14], [13, 15, 16], [16, 18, 19]] 16 false = [[0, 9], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19], [9, 13, 14]] := rfl
  have hn0_16 : isNormCNF [[0, 9], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19], [9, 13, 14]] = true := rfl
  have hr1_16 : restrictCNF [[0, 9], [14, 18], [15, 17], [17, 19], [9, 13, 14], [13, 15, 16], [16, 18, 19]] 16 true = [[0, 9], [14, 18], [15, 17], [17, 19], [9, 13, 14]] := rfl
  have hn1_16 : isNormCNF [[0, 9], [14, 18], [15, 17], [17, 19], [9, 13, 14]] = true := rfl
  have hr0_17 : restrictCNF [[0, 9], [14, 18], [15, 17], [17, 19], [9, 13, 14], [13, 15, 16], [16, 18, 19]] 17 false = [[15], [19], [0, 9], [14, 18], [9, 13, 14]] := rfl
  have hn0_17 : isNormCNF [[15], [19], [0, 9], [14, 18], [9, 13, 14]] = true := rfl
  have hr1_17 : restrictCNF [[0, 9], [14, 18], [15, 17], [17, 19], [9, 13, 14], [13, 15, 16], [16, 18, 19]] 17 true = [[0, 9], [14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]] := rfl
  have hn1_17 : isNormCNF [[0, 9], [14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr0_18 : restrictCNF [[0, 9], [14, 18], [15, 17], [17, 19], [9, 13, 14], [13, 15, 16], [16, 18, 19]] 18 false = [[14], [0, 9], [15, 17], [16, 19], [17, 19], [13, 15, 16]] := rfl
  have hn0_18 : isNormCNF [[14], [0, 9], [15, 17], [16, 19], [17, 19], [13, 15, 16]] = true := rfl
  have hr1_18 : restrictCNF [[0, 9], [14, 18], [15, 17], [17, 19], [9, 13, 14], [13, 15, 16], [16, 18, 19]] 18 true = [[0, 9], [15, 17], [17, 19], [9, 13, 14], [13, 15, 16]] := rfl
  have hn1_18 : isNormCNF [[0, 9], [15, 17], [17, 19], [9, 13, 14], [13, 15, 16]] = true := rfl
  have hr0_19 : restrictCNF [[0, 9], [14, 18], [15, 17], [17, 19], [9, 13, 14], [13, 15, 16], [16, 18, 19]] 19 false = [[17], [0, 9], [14, 18], [16, 18], [9, 13, 14], [13, 15, 16]] := rfl
  have hn0_19 : isNormCNF [[17], [0, 9], [14, 18], [16, 18], [9, 13, 14], [13, 15, 16]] = true := rfl
  have hr1_19 : restrictCNF [[0, 9], [14, 18], [15, 17], [17, 19], [9, 13, 14], [13, 15, 16], [16, 18, 19]] 19 true = [[0, 9], [14, 18], [15, 17], [9, 13, 14], [13, 15, 16]] := rfl
  have hn1_19 : isNormCNF [[0, 9], [14, 18], [15, 17], [9, 13, 14], [13, 15, 16]] = true := rfl
  cnf_first_gate (vs := [0, 9, 13, 14, 15, 16, 17, 18, 19]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_63) (fg_km4 hn hn0_0 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_63) (fg_km2_d2 hn hn1_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_63) (fg_km1_d1 hn hr1_0 rfl (le_of_ble rfl) s_Grid3x3_rim_p_89)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_88) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_123) (fg_km2_d2 hn hn1_0 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_88) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_89)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_123) (fg_km1_d2 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_123) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_89) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_89)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_0 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_123) (fg_km1_d2 hn hn1_15 hr0_0 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_123) (fg_km1_d2 hn hn0_15 hr1_0 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_89) (fg_km1_d2 hn hn1_15 hr1_0 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_89)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_0 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_123) (fg_km1_d2 hn hn1_16 hr0_0 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_123) (fg_km1_d2 hn hn0_16 hr1_0 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_89) (fg_km1_d2 hn hn1_16 hr1_0 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_89)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_0 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_123) (fg_km1_d2 hn hn1_17 hr0_0 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_123) (fg_km1_d2 hn hn0_17 hr1_0 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_89) (fg_km1_d2 hn hn1_17 hr1_0 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_89)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_0 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_123) (fg_km1_d2 hn hn1_18 hr0_0 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_123) (fg_km1_d2 hn hn0_18 hr1_0 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_89) (fg_km1_d2 hn hn1_18 hr1_0 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_89)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_0 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_123) (fg_km1_d2 hn hn1_19 hr0_0 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_123) (fg_km1_d2 hn hn0_19 hr1_0 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_89) (fg_km1_d2 hn hn1_19 hr1_0 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_89)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_63) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_63) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_88) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_63)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_63) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_63) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_101) (fg_km2_d2 hn hn1_9 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_75)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_9 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_63) (fg_km1_d2 hn hn1_15 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_63) (fg_km2_d2 hn hn1_9 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_102) (fg_km2_d2 hn hn1_9 hr1_9 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_69)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_63) (fg_km1_d2 hn hn1_16 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_63) (fg_km2_d2 hn hn1_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_121) (fg_km3 hn hn1_16 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_63)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_63) (fg_km1_d2 hn hn1_17 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_63) (fg_km3 hn hn0_17 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_63) (fg_km2_d2 hn hn1_9 hr1_9 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_39)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_9 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_63) (fg_km1_d2 hn hn1_18 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_63) (fg_km3 hn hn0_18 hr0_9 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_63) (fg_km2_d2 hn hn1_9 hr1_9 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_81)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_9 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_63) (fg_km1_d2 hn hn1_19 hr0_9 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_63) (fg_km2_d2 hn hn1_9 hr1_9 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_95) (fg_km2_d2 hn hn1_9 hr1_9 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_18)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_88) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_88) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_101) (fg_km2_d2 hn hn1_13 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_75)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_13 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_88) (fg_km1_d2 hn hn1_15 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_88) (fg_km2_d2 hn hn1_13 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_102) (fg_km2_d2 hn hn1_13 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_69)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_13 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_88) (fg_km1_d2 hn hn1_16 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_88) (fg_km2_d2 hn hn1_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_121) (fg_km3 hn hn1_16 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_88)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_88) (fg_km1_d2 hn hn1_17 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_88) (fg_km3 hn hn0_17 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_88) (fg_km2_d2 hn hn1_13 hr1_13 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_39)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_13 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_88) (fg_km1_d2 hn hn1_18 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_88) (fg_km3 hn hn0_18 hr0_13 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_88) (fg_km2_d2 hn hn1_13 hr1_13 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_81)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_13 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_88) (fg_km1_d2 hn hn1_19 hr0_13 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_88) (fg_km2_d2 hn hn1_13 hr1_13 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_95) (fg_km2_d2 hn hn1_13 hr1_13 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_18)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_102) (fg_km2_d2 hn hn0_14 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_69) (fg_km2_d2 hn hn1_14 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_102) (fg_km2_d2 hn hn1_14 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_69)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_121) (fg_km1_d2 hn hn1_16 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_101) (fg_km2_d2 hn hn1_14 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_121) (fg_km1_d2 hn hn1_16 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_75)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_101) (fg_km2_d2 hn hn0_14 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_39) (fg_km1_d2 hn hn0_17 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_75) (fg_km2_d2 hn hn1_14 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_39)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_14 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_101) (fg_km1_d2 hn hn1_18 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_101) (fg_km1_d2 hn hn0_18 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_75) (fg_km1_d2 hn hn1_18 hr1_14 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_75)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_95) (fg_km2_d2 hn hn0_14 hr0_14 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_18) (fg_km2_d2 hn hn1_14 hr1_14 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_95) (fg_km2_d2 hn hn1_14 hr1_14 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_18)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_102) (fg_km1_d2 hn hn1_16 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_102) (fg_km1_d2 hn hn0_16 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_69) (fg_km1_d2 hn hn1_16 hr1_15 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_69)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_15 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_102) (fg_km1_d2 hn hn1_17 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_102) (fg_km1_d2 hn hn0_17 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_69) (fg_km1_d2 hn hn1_17 hr1_15 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_69)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_15 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_102) (fg_km1_d2 hn hn1_18 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_102) (fg_km1_d2 hn hn0_18 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_69) (fg_km1_d2 hn hn1_18 hr1_15 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_69)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_95) (fg_km2_d2 hn hn0_15 hr0_15 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_18) (fg_km2_d2 hn hn1_15 hr1_15 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_95) (fg_km2_d2 hn hn1_15 hr1_15 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_18)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d1 hn hr0_16 rfl (le_of_ble rfl) s_Grid3x3_rim_p_121) (fg_km2_d2 hn hn0_16 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_39) (fg_km4 hn hn1_16 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_39) (fg_km2_d2 hn hn1_16 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_39)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_16 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_121) (fg_km1_d2 hn hn1_18 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_121) (fg_km3 hn hn0_18 hr0_16 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_121) (fg_km2_d2 hn hn1_16 hr1_16 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_81)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_16 hr0_16 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_95) (fg_km2_d2 hn hn0_16 hr0_16 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_18) (fg_km2_d2 hn hn1_16 hr1_16 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_95) (fg_km2_d2 hn hn1_16 hr1_16 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_18)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km3 hn hn0_18 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_39) (fg_km2_d2 hn hn0_17 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_81) (fg_km1_d2 hn hn0_18 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_39) (fg_km1_d2 hn hn1_18 hr1_17 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_39)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_17 hr0_17 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_95) (fg_km2_d2 hn hn0_17 hr0_17 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_18) (fg_km2_d2 hn hn1_17 hr1_17 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_95) (fg_km2_d2 hn hn1_17 hr1_17 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_18)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_18 hr0_18 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_95) (fg_km2_d2 hn hn0_18 hr0_18 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_18) (fg_km2_d2 hn hn1_18 hr1_18 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_95) (fg_km2_d2 hn hn1_18 hr1_18 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_18)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_Grid3x3_rim_p_125 : FcLB (evalCNF [[0, 9], [15, 17], [17, 19], [6, 14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]]) 13 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_124

theorem s_Grid3x3_rim_p_126 : FcLB (evalCNF [[6, 18], [13, 16], [16, 18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_127 : FcLB (evalCNF [[6, 18], [17, 19], [16, 18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_128 : FcLB (evalCNF [[18], [13, 16]]) 2 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_8

theorem s_Grid3x3_rim_p_129 : FcLB (evalCNF [[6, 18], [13, 16]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_128

theorem s_Grid3x3_rim_p_130 : FcLB (evalCNF [[19], [6, 18], [13, 16]]) 4 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_129

theorem s_Grid3x3_rim_p_131 : FcLB (evalCNF [[17]]) 0 :=
  cnf_triv [[17]]

theorem s_Grid3x3_rim_p_132 : FcLB (evalCNF [[17, 19]]) 1 :=
  cnf_pin1 (v := 19) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_131

theorem s_Grid3x3_rim_p_133 : FcLB (evalCNF [[18], [17, 19]]) 2 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_132

theorem s_Grid3x3_rim_p_134 : FcLB (evalCNF [[6, 18], [17, 19]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_133

theorem s_Grid3x3_rim_p_135 : FcLB (evalCNF [[16], [6, 18], [17, 19]]) 4 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_134

theorem s_Grid3x3_rim_p_136 : FcLB (evalCNF [[6, 18]]) 1 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_28

theorem s_Grid3x3_rim_p_137 : FcLB (evalCNF [[16], [6, 18]]) 2 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_136

theorem s_Grid3x3_rim_p_138 : FcLB (evalCNF [[16], [19], [6, 18]]) 3 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_137

theorem s_Grid3x3_rim_p_139 : FcLB (evalCNF [[6, 18], [13, 16], [17, 19], [16, 18, 19]]) 7 :=
  cnf_f1_pair_cc (v1 := 17) (v2 := 13) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_rim_p_126 s_Grid3x3_rim_p_127 s_Grid3x3_rim_p_130 s_Grid3x3_rim_p_135 s_Grid3x3_rim_p_138

theorem s_Grid3x3_rim_p_140 : FcLB (evalCNF [[9], [6, 18], [13, 16], [17, 19], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_139

theorem s_Grid3x3_rim_p_141 : FcLB (evalCNF [[6, 18], [9, 13], [13, 16], [17, 19], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_139

theorem s_Grid3x3_rim_p_142 : FcLB (evalCNF [[0, 9], [6, 18], [9, 13], [13, 16], [17, 19], [16, 18, 19]]) 10 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_140 s_Grid3x3_rim_p_141

theorem s_Grid3x3_rim_p_143 : FcLB (evalCNF [[0, 9], [6, 18], [9, 13], [17, 19], [13, 15, 16], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_142

theorem s_Grid3x3_rim_p_144 : FcLB (evalCNF [[14, 18], [17, 19], [16, 18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_145 : FcLB (evalCNF [[15, 16], [17, 19], [16, 18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_146 : FcLB (evalCNF [[19], [14, 18]]) 2 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_29

theorem s_Grid3x3_rim_p_147 : FcLB (evalCNF [[14, 18], [17, 19]]) 3 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_146

theorem s_Grid3x3_rim_p_148 : FcLB (evalCNF [[16], [14, 18], [17, 19]]) 4 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_147

theorem s_Grid3x3_rim_p_149 : FcLB (evalCNF [[15]]) 0 :=
  cnf_triv [[15]]

theorem s_Grid3x3_rim_p_150 : FcLB (evalCNF [[15, 16]]) 1 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_149

theorem s_Grid3x3_rim_p_151 : FcLB (evalCNF [[19], [15, 16]]) 2 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_150

theorem s_Grid3x3_rim_p_152 : FcLB (evalCNF [[15, 16], [17, 19]]) 3 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_151

theorem s_Grid3x3_rim_p_153 : FcLB (evalCNF [[18], [15, 16], [17, 19]]) 4 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_152

theorem s_Grid3x3_rim_p_154 : FcLB (evalCNF [[19]]) 0 :=
  cnf_triv [[19]]

theorem s_Grid3x3_rim_p_155 : FcLB (evalCNF [[17, 19]]) 1 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_154

theorem s_Grid3x3_rim_p_156 : FcLB (evalCNF [[18], [17, 19]]) 2 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_155

theorem s_Grid3x3_rim_p_157 : FcLB (evalCNF [[16], [18], [17, 19]]) 3 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_156

theorem s_Grid3x3_rim_p_158 : FcLB (evalCNF [[14, 18], [15, 16], [17, 19], [16, 18, 19]]) 7 :=
  cnf_f1_pair_cc (v1 := 15) (v2 := 14) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_rim_p_144 s_Grid3x3_rim_p_145 s_Grid3x3_rim_p_148 s_Grid3x3_rim_p_153 s_Grid3x3_rim_p_157

theorem s_Grid3x3_rim_p_159 : FcLB (evalCNF [[9], [14, 18], [15, 16], [17, 19], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_158

theorem s_Grid3x3_rim_p_160 : FcLB (evalCNF [[9, 14], [14, 18], [15, 16], [17, 19], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_158

theorem s_Grid3x3_rim_p_161 : FcLB (evalCNF [[0, 9], [9, 14], [14, 18], [15, 16], [17, 19], [16, 18, 19]]) 10 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_159 s_Grid3x3_rim_p_160

theorem s_Grid3x3_rim_p_162 : FcLB (evalCNF [[0, 9], [9, 14], [15, 16], [17, 19], [6, 14, 18], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_161

theorem s_Grid3x3_rim_p_163 : FcLB (evalCNF [[0, 9], [14, 18], [9, 13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_164 : FcLB (evalCNF [[0, 9], [13, 15], [9, 13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_165 : FcLB (evalCNF [[0, 9], [14, 18]]) 3 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_14

theorem s_Grid3x3_rim_p_166 : FcLB (evalCNF [[13], [0, 9], [14, 18]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_165

theorem s_Grid3x3_rim_p_167 : FcLB (evalCNF [[13, 15]]) 1 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_149

theorem s_Grid3x3_rim_p_168 : FcLB (evalCNF [[9], [13, 15]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_167

theorem s_Grid3x3_rim_p_169 : FcLB (evalCNF [[0, 9], [13, 15]]) 3 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_168

theorem s_Grid3x3_rim_p_170 : FcLB (evalCNF [[14], [0, 9], [13, 15]]) 4 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_169

theorem s_Grid3x3_rim_p_171 : FcLB (evalCNF [[13], [14], [0, 9]]) 3 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_4

theorem s_Grid3x3_rim_p_172 : FcLB (evalCNF [[0, 9], [13, 15], [14, 18], [9, 13, 14]]) 7 :=
  cnf_f1_pair_cc (v1 := 15) (v2 := 18) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_rim_p_163 s_Grid3x3_rim_p_164 s_Grid3x3_rim_p_166 s_Grid3x3_rim_p_170 s_Grid3x3_rim_p_171

theorem s_Grid3x3_rim_p_173 : FcLB (evalCNF [[19], [0, 9], [13, 15], [14, 18], [9, 13, 14]]) 8 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_172

theorem s_Grid3x3_rim_p_174 : FcLB (evalCNF [[0, 9], [13, 15], [14, 18], [18, 19], [9, 13, 14]]) 8 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_172

theorem s_Grid3x3_rim_p_175 : FcLB (evalCNF [[0, 9], [13, 15], [14, 18], [17, 19], [18, 19], [9, 13, 14]]) 10 :=
  cnf_split2 (v := 17) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_173 s_Grid3x3_rim_p_174

theorem s_Grid3x3_rim_p_176 : FcLB (evalCNF [[0, 9], [13, 15], [17, 19], [18, 19], [6, 14, 18], [9, 13, 14]]) 11 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_175

theorem s_Grid3x3_rim_p_177 : FcLB (evalCNF [[0, 9], [13, 16], [9, 13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_178 : FcLB (evalCNF [[0, 9], [6, 14], [9, 13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_179 : FcLB (evalCNF [[0, 9], [13, 16]]) 3 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_35

theorem s_Grid3x3_rim_p_180 : FcLB (evalCNF [[14], [0, 9], [13, 16]]) 4 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_179

theorem s_Grid3x3_rim_p_181 : FcLB (evalCNF [[6]]) 0 :=
  cnf_triv [[6]]

theorem s_Grid3x3_rim_p_182 : FcLB (evalCNF [[6, 14]]) 1 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_181

theorem s_Grid3x3_rim_p_183 : FcLB (evalCNF [[9], [6, 14]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_182

theorem s_Grid3x3_rim_p_184 : FcLB (evalCNF [[0, 9], [6, 14]]) 3 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_183

theorem s_Grid3x3_rim_p_185 : FcLB (evalCNF [[13], [0, 9], [6, 14]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_184

theorem s_Grid3x3_rim_p_186 : FcLB (evalCNF [[13], [14], [0, 9]]) 3 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_25

theorem s_Grid3x3_rim_p_187 : FcLB (evalCNF [[0, 9], [6, 14], [13, 16], [9, 13, 14]]) 7 :=
  cnf_f1_pair_cc (v1 := 6) (v2 := 16) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_rim_p_177 s_Grid3x3_rim_p_178 s_Grid3x3_rim_p_180 s_Grid3x3_rim_p_185 s_Grid3x3_rim_p_186

theorem s_Grid3x3_rim_p_188 : FcLB (evalCNF [[19], [0, 9], [6, 14], [13, 16], [9, 13, 14]]) 8 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_187

theorem s_Grid3x3_rim_p_189 : FcLB (evalCNF [[0, 9], [6, 14], [13, 16], [16, 19], [9, 13, 14]]) 8 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_187

theorem s_Grid3x3_rim_p_190 : FcLB (evalCNF [[0, 9], [6, 14], [13, 16], [16, 19], [17, 19], [9, 13, 14]]) 10 :=
  cnf_split2 (v := 17) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_188 s_Grid3x3_rim_p_189

theorem s_Grid3x3_rim_p_191 : FcLB (evalCNF [[0, 9], [6, 14], [16, 19], [17, 19], [9, 13, 14], [13, 15, 16]]) 11 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_190

theorem s_Grid3x3_rim_p_192 : FcLB (evalCNF [[13, 15]]) 1 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_33

theorem s_Grid3x3_rim_p_193 : FcLB (evalCNF [[9], [13, 15]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_192

theorem s_Grid3x3_rim_p_194 : FcLB (evalCNF [[0, 9], [13, 15]]) 3 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_193

theorem s_Grid3x3_rim_p_195 : FcLB (evalCNF [[14], [0, 9], [13, 15]]) 4 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_194

theorem s_Grid3x3_rim_p_196 : FcLB (evalCNF [[0, 9], [6, 14], [13, 15], [9, 13, 14]]) 7 :=
  cnf_f1_pair_cc (v1 := 6) (v2 := 15) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_rim_p_164 s_Grid3x3_rim_p_178 s_Grid3x3_rim_p_195 s_Grid3x3_rim_p_185 s_Grid3x3_rim_p_186

theorem s_Grid3x3_rim_p_197 : FcLB (evalCNF [[0, 9], [13, 15], [6, 14, 18], [9, 13, 14]]) 8 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_196

theorem s_Grid3x3_rim_p_198 : FcLB (evalCNF [[0, 9], [6, 14, 18], [9, 13, 14], [13, 15, 16]]) 9 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_197

theorem s_Grid3x3_rim_p_199 : FcLB (evalCNF [[13, 14], [16, 18], [13, 15, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_200 : FcLB (evalCNF [[13, 14], [16, 18], [6, 14, 18], [13, 15, 16]]) 7 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_90 s_Grid3x3_rim_p_199

theorem s_Grid3x3_rim_p_201 : FcLB (evalCNF [[16, 18], [6, 14, 18], [9, 13, 14], [13, 15, 16]]) 8 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_200

theorem s_Grid3x3_rim_p_202 : FcLB (evalCNF [[0, 9], [16, 18], [6, 14, 18], [9, 13, 14], [13, 15, 16]]) 9 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_201

theorem s_Grid3x3_rim_p_203 : FcLB (evalCNF [[17], [0, 9], [16, 18], [6, 14, 18], [9, 13, 14], [13, 15, 16]]) 10 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_202

theorem s_Grid3x3_rim_p_204 : FcLB (evalCNF [[14, 18], [17, 19], [18, 19]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_205 : FcLB (evalCNF [[9], [14, 18], [17, 19], [18, 19]]) 5 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_204

theorem s_Grid3x3_rim_p_206 : FcLB (evalCNF [[9, 14], [14, 18], [17, 19], [18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_207 : FcLB (evalCNF [[0, 9], [9, 14], [14, 18], [17, 19], [18, 19]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_205 s_Grid3x3_rim_p_206

theorem s_Grid3x3_rim_p_208 : FcLB (evalCNF [[0, 9], [14, 18], [17, 19], [18, 19], [9, 13, 14]]) 8 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_207

theorem s_Grid3x3_rim_p_209 : FcLB (evalCNF [[0, 9], [14, 18], [17, 19], [9, 13, 14], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_208

theorem s_Grid3x3_rim_p_210 : FcLB (evalCNF [[0, 9], [17, 19], [6, 14, 18], [9, 13, 14], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_209

theorem s_Grid3x3_rim_p_211 : FcLB (evalCNF [[9], [13, 16], [14, 18], [16, 18]]) 5 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_91

theorem s_Grid3x3_rim_p_212 : FcLB (evalCNF [[13, 16], [14, 18], [16, 18], [9, 13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_213 : FcLB (evalCNF [[0, 9], [13, 16], [14, 18], [16, 18], [9, 13, 14]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_211 s_Grid3x3_rim_p_212

theorem s_Grid3x3_rim_p_214 : FcLB (evalCNF [[0, 9], [13, 16], [14, 18], [9, 13, 14], [16, 18, 19]]) 9 :=
  cnf_split2 (v := 19) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_213 s_Grid3x3_rim_p_16

theorem s_Grid3x3_rim_p_215 : FcLB (evalCNF [[0, 9], [13, 16], [6, 14, 18], [9, 13, 14], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_214

theorem s_Grid3x3_rim_p_216 : FcLB (evalCNF [[0, 9], [6, 14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_215

theorem s_Grid3x3_rim_p_217 : FcLB (evalCNF [[0, 9], [9, 13], [13, 16]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_218 : FcLB (evalCNF [[19], [0, 9], [9, 13], [13, 16]]) 5 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_217

theorem s_Grid3x3_rim_p_219 : FcLB (evalCNF [[0, 9], [9, 13], [13, 16], [16, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_220 : FcLB (evalCNF [[0, 9], [9, 13], [13, 16], [16, 19], [17, 19]]) 7 :=
  cnf_split2 (v := 17) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_218 s_Grid3x3_rim_p_219

theorem s_Grid3x3_rim_p_221 : FcLB (evalCNF [[0, 9], [9, 13], [13, 16], [17, 19], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_220

theorem s_Grid3x3_rim_p_222 : FcLB (evalCNF [[0, 9], [13, 16], [17, 19], [9, 13, 14], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_221

theorem s_Grid3x3_rim_p_223 : FcLB (evalCNF [[0, 9], [17, 19], [9, 13, 14], [13, 15, 16], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_222

theorem s_Grid3x3_rim_p_224 : FcLB (evalCNF [[13, 14], [13, 16], [14, 18]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_225 : FcLB (evalCNF [[19], [13, 14], [13, 16], [14, 18]]) 5 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_224

theorem s_Grid3x3_rim_p_226 : FcLB (evalCNF [[13, 14], [13, 16], [14, 18], [16, 18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_227 : FcLB (evalCNF [[13, 14], [13, 16], [14, 18], [17, 19], [16, 18, 19]]) 7 :=
  cnf_split2 (v := 17) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_225 s_Grid3x3_rim_p_226

theorem s_Grid3x3_rim_p_228 : FcLB (evalCNF [[14, 18], [17, 19], [16, 18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_229 : FcLB (evalCNF [[13, 16], [14, 18], [16, 18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_230 : FcLB (evalCNF [[14, 18], [17, 19]]) 3 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_156

theorem s_Grid3x3_rim_p_231 : FcLB (evalCNF [[16], [14, 18], [17, 19]]) 4 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_230

theorem s_Grid3x3_rim_p_232 : FcLB (evalCNF [[18], [13, 16]]) 2 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_34

theorem s_Grid3x3_rim_p_233 : FcLB (evalCNF [[13, 16], [14, 18]]) 3 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_232

theorem s_Grid3x3_rim_p_234 : FcLB (evalCNF [[19], [13, 16], [14, 18]]) 4 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_233

theorem s_Grid3x3_rim_p_235 : FcLB (evalCNF [[16], [19], [14, 18]]) 3 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_146

theorem s_Grid3x3_rim_p_236 : FcLB (evalCNF [[13, 16], [14, 18], [17, 19], [16, 18, 19]]) 7 :=
  cnf_f1_pair_cc (v1 := 13) (v2 := 17) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_rim_p_228 s_Grid3x3_rim_p_229 s_Grid3x3_rim_p_231 s_Grid3x3_rim_p_234 s_Grid3x3_rim_p_235

theorem s_Grid3x3_rim_p_237 : FcLB (evalCNF [[13, 16], [14, 18], [17, 19], [9, 13, 14], [16, 18, 19]]) 9 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_227 s_Grid3x3_rim_p_236

theorem s_Grid3x3_rim_p_238 : FcLB (evalCNF [[13, 16], [17, 19], [6, 14, 18], [9, 13, 14], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_237

theorem s_Grid3x3_rim_p_239 : FcLB (evalCNF [[17, 19], [6, 14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_238

theorem s_Grid3x3_rim_p_240 : FcLB (evalCNF [[13, 14], [14, 18], [16, 18], [13, 15, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_241 : FcLB (evalCNF [[13, 14], [16, 18], [13, 15, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_242 : FcLB (evalCNF [[13, 14], [16, 18], [6, 14, 18], [13, 15, 16]]) 7 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_240 s_Grid3x3_rim_p_241

theorem s_Grid3x3_rim_p_243 : FcLB (evalCNF [[13, 14], [6, 14, 18], [13, 15, 16], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 19) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_242

theorem s_Grid3x3_rim_p_244 : FcLB (evalCNF [[13, 14], [17, 19], [6, 14, 18], [13, 15, 16], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_243

theorem s_Grid3x3_rim_p_245 : FcLB (evalCNF [[0], [13, 14], [17, 19], [6, 14, 18], [13, 15, 16], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_244

theorem s_Grid3x3_rim_p_246 : FcLB (evalCNF [[13, 16], [17, 19], [16, 18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_247 : FcLB (evalCNF [[6, 18], [17, 19], [16, 18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_248 : FcLB (evalCNF [[19], [13, 16]]) 2 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_8

theorem s_Grid3x3_rim_p_249 : FcLB (evalCNF [[13, 16], [17, 19]]) 3 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_248

end FcKernel.Certs
