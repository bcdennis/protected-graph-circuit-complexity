import FcKernel.CertHelpers

namespace FcKernel.Certs

theorem s_M8_rim_p_0 : FcLB (evalCNF [[8, 16], [12, 13], [12, 16]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_1 : FcLB (evalCNF [[14], [8, 16], [12, 13], [12, 16]]) 5 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_0

theorem s_M8_rim_p_2 : FcLB (evalCNF [[8, 16], [12, 13], [12, 16], [13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_3 : FcLB (evalCNF [[8, 16], [12, 13], [12, 16], [13, 14], [14, 15]]) 7 :=
  cnf_split2 (v := 15) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_1 s_M8_rim_p_2

theorem s_M8_rim_p_4 : FcLB (evalCNF [[8, 16], [10, 15], [12, 13], [12, 16], [13, 14], [14, 15]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3

theorem s_M8_rim_p_5 : FcLB (evalCNF [[8, 9], [8, 16], [12, 16]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_6 : FcLB (evalCNF [[10], [8, 9], [8, 16], [12, 16]]) 5 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_5

theorem s_M8_rim_p_7 : FcLB (evalCNF [[8, 9], [8, 16], [9, 10], [12, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_8 : FcLB (evalCNF [[8, 9], [8, 16], [9, 10], [10, 15], [12, 16]]) 7 :=
  cnf_split2 (v := 15) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_6 s_M8_rim_p_7

theorem s_M8_rim_p_9 : FcLB (evalCNF [[8, 9], [8, 16], [9, 10], [10, 15], [12, 16], [14, 15]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_8

theorem s_M8_rim_p_10 : FcLB (evalCNF [[12, 13], [12, 16], [13, 14]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_11 : FcLB (evalCNF [[8], [12, 13], [12, 16], [13, 14]]) 5 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_10

theorem s_M8_rim_p_12 : FcLB (evalCNF [[8, 16], [12, 13], [12, 16], [13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_13 : FcLB (evalCNF [[8, 9], [8, 16], [12, 13], [12, 16], [13, 14]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_11 s_M8_rim_p_12

theorem s_M8_rim_p_14 : FcLB (evalCNF [[8, 9], [8, 16], [9, 10], [12, 13], [12, 16], [13, 14]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_13

theorem s_M8_rim_p_15 : FcLB (evalCNF [[12, 13], [12, 16], [13, 14]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_16 : FcLB (evalCNF [[15], [12, 13], [12, 16], [13, 14]]) 5 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_15

theorem s_M8_rim_p_17 : FcLB (evalCNF [[12, 13], [12, 16], [13, 14], [14, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_18 : FcLB (evalCNF [[10, 15], [12, 13], [12, 16], [13, 14], [14, 15]]) 7 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_16 s_M8_rim_p_17

theorem s_M8_rim_p_19 : FcLB (evalCNF [[9, 10], [10, 15], [12, 13], [12, 16], [13, 14], [14, 15]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_18

theorem s_M8_rim_p_20 : FcLB (evalCNF [[12, 13], [13, 14], [14, 15]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_21 : FcLB (evalCNF [[10], [12, 13], [13, 14], [14, 15]]) 5 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_20

theorem s_M8_rim_p_22 : FcLB (evalCNF [[10, 15], [12, 13], [13, 14], [14, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_23 : FcLB (evalCNF [[9, 10], [10, 15], [12, 13], [13, 14], [14, 15]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_21 s_M8_rim_p_22

theorem s_M8_rim_p_24 : FcLB (evalCNF [[8, 9], [9, 10], [10, 15], [12, 13], [13, 14], [14, 15]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_23

theorem s_M8_rim_p_25 : FcLB (evalCNF [[12, 13], [13, 14], [14, 15]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_26 : FcLB (evalCNF [[16], [12, 13], [13, 14], [14, 15]]) 5 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_25

theorem s_M8_rim_p_27 : FcLB (evalCNF [[12, 13], [12, 16], [13, 14], [14, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_28 : FcLB (evalCNF [[8, 16], [12, 13], [12, 16], [13, 14], [14, 15]]) 7 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_26 s_M8_rim_p_27

theorem s_M8_rim_p_29 : FcLB (evalCNF [[8, 9], [8, 16], [12, 13], [12, 16], [13, 14], [14, 15]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_28

theorem s_M8_rim_p_30 : FcLB (evalCNF [[10, 15], [13, 14], [14, 15]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_31 : FcLB (evalCNF [[9], [10, 15], [13, 14], [14, 15]]) 5 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_30

theorem s_M8_rim_p_32 : FcLB (evalCNF [[9, 10], [10, 15], [13, 14], [14, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_33 : FcLB (evalCNF [[8, 9], [9, 10], [10, 15], [13, 14], [14, 15]]) 7 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_31 s_M8_rim_p_32

theorem s_M8_rim_p_34 : FcLB (evalCNF [[8, 9], [8, 16], [9, 10], [10, 15], [13, 14], [14, 15]]) 8 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_33

theorem s_M8_rim_p_35 : FcLB (evalCNF [[8, 16], [12, 13], [12, 16]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_36 : FcLB (evalCNF [[9], [8, 16], [12, 13], [12, 16]]) 5 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_35

theorem s_M8_rim_p_37 : FcLB (evalCNF [[8, 9], [8, 16], [12, 13], [12, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_38 : FcLB (evalCNF [[8, 9], [8, 16], [9, 10], [12, 13], [12, 16]]) 7 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_36 s_M8_rim_p_37

theorem s_M8_rim_p_39 : FcLB (evalCNF [[8, 9], [8, 16], [9, 10], [10, 15], [12, 13], [12, 16]]) 8 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_38

theorem s_M8_rim_p_40 : FcLB (evalCNF [[8], [12, 13], [12, 16], [13, 14], [14, 15]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_27

theorem s_M8_rim_p_41 : FcLB (evalCNF [[8], [10], [12, 13], [12, 16], [13, 14], [14, 15]]) 7 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_40

theorem s_M8_rim_p_42 : FcLB (evalCNF [[9], [8, 16], [12, 13], [12, 16], [13, 14]]) 6 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2

theorem s_M8_rim_p_43 : FcLB (evalCNF [[9], [15], [8, 16], [12, 13], [12, 16], [13, 14]]) 7 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_42

theorem s_M8_rim_p_44 : FcLB (evalCNF [[8, 9], [9, 10], [10, 15], [14, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_45 : FcLB (evalCNF [[13], [8, 9], [9, 10], [10, 15], [14, 15]]) 6 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_44

theorem s_M8_rim_p_46 : FcLB (evalCNF [[13], [16], [8, 9], [9, 10], [10, 15], [14, 15]]) 7 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_45

theorem s_M8_rim_p_47 : FcLB (evalCNF [[8], [9, 10], [10, 15], [13, 14], [14, 15]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_32

theorem s_M8_rim_p_48 : FcLB (evalCNF [[8], [12], [9, 10], [10, 15], [13, 14], [14, 15]]) 7 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_47

theorem s_M8_rim_p_49 : FcLB (evalCNF [[9], [10, 15], [12, 13], [13, 14], [14, 15]]) 6 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_22

theorem s_M8_rim_p_50 : FcLB (evalCNF [[9], [16], [10, 15], [12, 13], [13, 14], [14, 15]]) 7 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_49

theorem s_M8_rim_p_51 : FcLB (evalCNF [[8, 9], [8, 16], [9, 10], [10, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_52 : FcLB (evalCNF [[12], [8, 9], [8, 16], [9, 10], [10, 15]]) 6 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_51

theorem s_M8_rim_p_53 : FcLB (evalCNF [[12], [14], [8, 9], [8, 16], [9, 10], [10, 15]]) 7 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_52

theorem s_M8_rim_p_54 : FcLB (evalCNF [[10], [8, 9], [8, 16], [12, 13], [12, 16]]) 6 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_37

theorem s_M8_rim_p_55 : FcLB (evalCNF [[10], [14], [8, 9], [8, 16], [12, 13], [12, 16]]) 7 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_54

theorem s_M8_rim_p_56 : FcLB (evalCNF [[8, 9], [8, 16], [9, 10], [10, 15], [12, 13], [12, 16], [13, 14], [14, 15]]) 11 :=
  have hn : isNormCNF [[8, 9], [8, 16], [9, 10], [10, 15], [12, 13], [12, 16], [13, 14], [14, 15]] = true := rfl
  have hr0_8 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 15], [12, 13], [12, 16], [13, 14], [14, 15]] 8 false = [[9], [16], [10, 15], [12, 13], [13, 14], [14, 15]] := rfl
  have hn0_8 : isNormCNF [[9], [16], [10, 15], [12, 13], [13, 14], [14, 15]] = true := rfl
  have hr1_8 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 15], [12, 13], [12, 16], [13, 14], [14, 15]] 8 true = [[9, 10], [10, 15], [12, 13], [12, 16], [13, 14], [14, 15]] := rfl
  have hn1_8 : isNormCNF [[9, 10], [10, 15], [12, 13], [12, 16], [13, 14], [14, 15]] = true := rfl
  have hr0_9 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 15], [12, 13], [12, 16], [13, 14], [14, 15]] 9 false = [[8], [10], [12, 13], [12, 16], [13, 14], [14, 15]] := rfl
  have hn0_9 : isNormCNF [[8], [10], [12, 13], [12, 16], [13, 14], [14, 15]] = true := rfl
  have hr1_9 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 15], [12, 13], [12, 16], [13, 14], [14, 15]] 9 true = [[8, 16], [10, 15], [12, 13], [12, 16], [13, 14], [14, 15]] := rfl
  have hr0_10 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 15], [12, 13], [12, 16], [13, 14], [14, 15]] 10 false = [[9], [15], [8, 16], [12, 13], [12, 16], [13, 14]] := rfl
  have hn0_10 : isNormCNF [[9], [15], [8, 16], [12, 13], [12, 16], [13, 14]] = true := rfl
  have hr1_10 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 15], [12, 13], [12, 16], [13, 14], [14, 15]] 10 true = [[8, 9], [8, 16], [12, 13], [12, 16], [13, 14], [14, 15]] := rfl
  have hn1_10 : isNormCNF [[8, 9], [8, 16], [12, 13], [12, 16], [13, 14], [14, 15]] = true := rfl
  have hr0_12 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 15], [12, 13], [12, 16], [13, 14], [14, 15]] 12 false = [[13], [16], [8, 9], [9, 10], [10, 15], [14, 15]] := rfl
  have hn0_12 : isNormCNF [[13], [16], [8, 9], [9, 10], [10, 15], [14, 15]] = true := rfl
  have hr1_12 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 15], [12, 13], [12, 16], [13, 14], [14, 15]] 12 true = [[8, 9], [8, 16], [9, 10], [10, 15], [13, 14], [14, 15]] := rfl
  have hn1_12 : isNormCNF [[8, 9], [8, 16], [9, 10], [10, 15], [13, 14], [14, 15]] = true := rfl
  have hr0_13 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 15], [12, 13], [12, 16], [13, 14], [14, 15]] 13 false = [[12], [14], [8, 9], [8, 16], [9, 10], [10, 15]] := rfl
  have hn0_13 : isNormCNF [[12], [14], [8, 9], [8, 16], [9, 10], [10, 15]] = true := rfl
  have hr1_13 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 15], [12, 13], [12, 16], [13, 14], [14, 15]] 13 true = [[8, 9], [8, 16], [9, 10], [10, 15], [12, 16], [14, 15]] := rfl
  have hn1_13 : isNormCNF [[8, 9], [8, 16], [9, 10], [10, 15], [12, 16], [14, 15]] = true := rfl
  have hr0_14 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 15], [12, 13], [12, 16], [13, 14], [14, 15]] 14 false = [[13], [15], [8, 9], [8, 16], [9, 10], [12, 16]] := rfl
  have hn0_14 : isNormCNF [[13], [15], [8, 9], [8, 16], [9, 10], [12, 16]] = true := rfl
  have hr1_14 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 15], [12, 13], [12, 16], [13, 14], [14, 15]] 14 true = [[8, 9], [8, 16], [9, 10], [10, 15], [12, 13], [12, 16]] := rfl
  have hn1_14 : isNormCNF [[8, 9], [8, 16], [9, 10], [10, 15], [12, 13], [12, 16]] = true := rfl
  have hr0_15 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 15], [12, 13], [12, 16], [13, 14], [14, 15]] 15 false = [[10], [14], [8, 9], [8, 16], [12, 13], [12, 16]] := rfl
  have hn0_15 : isNormCNF [[10], [14], [8, 9], [8, 16], [12, 13], [12, 16]] = true := rfl
  have hr1_15 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 15], [12, 13], [12, 16], [13, 14], [14, 15]] 15 true = [[8, 9], [8, 16], [9, 10], [12, 13], [12, 16], [13, 14]] := rfl
  have hn1_15 : isNormCNF [[8, 9], [8, 16], [9, 10], [12, 13], [12, 16], [13, 14]] = true := rfl
  have hr0_16 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 15], [12, 13], [12, 16], [13, 14], [14, 15]] 16 false = [[8], [12], [9, 10], [10, 15], [13, 14], [14, 15]] := rfl
  have hn0_16 : isNormCNF [[8], [12], [9, 10], [10, 15], [13, 14], [14, 15]] = true := rfl
  have hr1_16 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 15], [12, 13], [12, 16], [13, 14], [14, 15]] 16 true = [[8, 9], [9, 10], [10, 15], [12, 13], [13, 14], [14, 15]] := rfl
  have hn1_16 : isNormCNF [[8, 9], [9, 10], [10, 15], [12, 13], [13, 14], [14, 15]] = true := rfl
  cnf_first_gate (vs := [8, 9, 10, 12, 13, 14, 15, 16]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_41 rfl (le_of_ble rfl) s_M8_rim_p_4) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_4) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_19) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_4)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_50 rfl (le_of_ble rfl) s_M8_rim_p_19) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_29) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_19) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_19)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_50 rfl (le_of_ble rfl) s_M8_rim_p_19) (fg_km2_d2 hn hn0_8 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_34) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_19) (fg_km1_d2 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_19)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_50 rfl (le_of_ble rfl) s_M8_rim_p_19) (fg_km2_d2 hn hn0_8 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_9) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_19) (fg_km1_d2 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_19)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_50 rfl (le_of_ble rfl) s_M8_rim_p_19) (fg_km2_d2 hn hn0_8 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_39) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_19) (fg_km1_d2 hn hn1_14 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_19)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_55 rfl (le_of_ble rfl) s_M8_rim_p_14) (fg_km2_d2 hn hn0_8 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_14) (fg_km1_d2 hn hn0_15 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_19) (fg_km2_d2 hn hn1_8 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_14)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_8 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_50 rfl (le_of_ble rfl) s_M8_rim_p_19) (fg_km2_d2 hn hn0_8 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_24) (fg_km1_d2 hn hn0_16 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_19) (fg_km1_d2 hn hn1_16 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_19)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_41 rfl (le_of_ble rfl) s_M8_rim_p_4) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_29) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_4) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_4)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_41 rfl (le_of_ble rfl) s_M8_rim_p_4) (fg_km2_d2 hn hn0_9 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_34) (fg_km1_d2 hn hn0_12 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4) (fg_km1_d2 hn hn1_12 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_41 rfl (le_of_ble rfl) s_M8_rim_p_4) (fg_km2_d2 hn hn0_9 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_9) (fg_km1_d2 hn hn0_13 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_4) (fg_km1_d2 hn hn1_13 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_4)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_41 rfl (le_of_ble rfl) s_M8_rim_p_4) (fg_km2_d2 hn hn0_9 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_39) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4) (fg_km1_d2 hn hn1_14 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_9 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_41 rfl (le_of_ble rfl) s_M8_rim_p_4) (fg_km2_d2 hn hn0_9 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_14) (fg_km1_d2 hn hn0_15 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4) (fg_km1_d2 hn hn1_15 hr1_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_41 rfl (le_of_ble rfl) s_M8_rim_p_4) (fg_km2_d2 hn hn0_9 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_24) (fg_km1_d2 hn hn0_16 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4) (fg_km1_d2 hn hn1_16 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_43 rfl (le_of_ble rfl) s_M8_rim_p_29) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_34) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_29) (fg_km1_d2 hn hn1_12 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_29)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_53 rfl (le_of_ble rfl) s_M8_rim_p_9) (fg_km2_d2 hn hn0_10 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_9) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_29) (fg_km2_d2 hn hn1_10 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_9)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_43 rfl (le_of_ble rfl) s_M8_rim_p_29) (fg_km2_d2 hn hn0_10 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_39) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_29) (fg_km1_d2 hn hn1_14 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_29)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_55 rfl (le_of_ble rfl) s_M8_rim_p_14) (fg_km2_d2 hn hn0_10 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_14) (fg_km1_d2 hn hn0_15 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_29) (fg_km2_d2 hn hn1_10 hr1_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_14)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_48 rfl (le_of_ble rfl) s_M8_rim_p_24) (fg_km2_d2 hn hn0_10 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_24) (fg_km1_d2 hn hn0_16 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_29) (fg_km2_d2 hn hn1_10 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_24)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_53 rfl (le_of_ble rfl) s_M8_rim_p_9) (fg_km2_d2 hn hn0_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_9) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_34) (fg_km2_d2 hn hn1_12 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_9)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_46 rfl (le_of_ble rfl) s_M8_rim_p_34) (fg_km2_d2 hn hn0_12 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_39) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_34) (fg_km1_d2 hn hn1_14 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_34)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_55 rfl (le_of_ble rfl) s_M8_rim_p_14) (fg_km2_d2 hn hn0_12 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_14) (fg_km1_d2 hn hn0_15 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_34) (fg_km2_d2 hn hn1_12 hr1_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_14)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_48 rfl (le_of_ble rfl) s_M8_rim_p_24) (fg_km2_d2 hn hn0_12 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_24) (fg_km1_d2 hn hn0_16 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_34) (fg_km2_d2 hn hn1_12 hr1_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_24)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_53 rfl (le_of_ble rfl) s_M8_rim_p_9) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_39) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_9) (fg_km1_d2 hn hn1_14 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_9)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_55 rfl (le_of_ble rfl) s_M8_rim_p_14) (fg_km2_d2 hn hn0_13 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_14) (fg_km1_d2 hn hn0_15 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_9) (fg_km2_d2 hn hn1_13 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_14)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_53 rfl (le_of_ble rfl) s_M8_rim_p_9) (fg_km2_d2 hn hn0_13 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_24) (fg_km1_d2 hn hn0_16 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_9) (fg_km1_d2 hn hn1_16 hr1_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_9)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_14 hr0_14 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_55 rfl (le_of_ble rfl) s_M8_rim_p_14) (fg_km2_d2 hn hn0_14 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_14) (fg_km1_d2 hn hn0_15 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_39) (fg_km2_d2 hn hn1_14 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_14)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_14 hr0_14 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_48 rfl (le_of_ble rfl) s_M8_rim_p_24) (fg_km2_d2 hn hn0_14 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_24) (fg_km1_d2 hn hn0_16 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_39) (fg_km2_d2 hn hn1_14 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_24)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_15 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_55 rfl (le_of_ble rfl) s_M8_rim_p_14) (fg_km2_d2 hn hn0_15 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_24) (fg_km1_d2 hn hn0_16 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_14) (fg_km1_d2 hn hn1_16 hr1_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_14)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rim_p_57 : FcLB (evalCNF [[8, 16], [9, 10], [10, 15], [12, 16], [13, 14], [14, 15], [8, 9, 17], [12, 13, 17]]) 12 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_56

theorem s_M8_rim_p_58 : FcLB (evalCNF [[8, 16], [10, 15], [12, 16], [14, 15], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]]) 13 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_57

theorem s_M8_rim_p_59 : FcLB (evalCNF [[10, 15], [13, 18], [9, 10, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_60 : FcLB (evalCNF [[9, 17], [13, 18], [9, 10, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_61 : FcLB (evalCNF [[10]]) 0 :=
  cnf_triv [[10]]

theorem s_M8_rim_p_62 : FcLB (evalCNF [[10, 15]]) 1 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_61

theorem s_M8_rim_p_63 : FcLB (evalCNF [[18], [10, 15]]) 2 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_62

theorem s_M8_rim_p_64 : FcLB (evalCNF [[10, 15], [13, 18]]) 3 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_63

theorem s_M8_rim_p_65 : FcLB (evalCNF [[9], [10, 15], [13, 18]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_64

theorem s_M8_rim_p_66 : FcLB (evalCNF [[17]]) 0 :=
  cnf_triv [[17]]

theorem s_M8_rim_p_67 : FcLB (evalCNF [[9, 17]]) 1 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_66

theorem s_M8_rim_p_68 : FcLB (evalCNF [[18], [9, 17]]) 2 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_67

theorem s_M8_rim_p_69 : FcLB (evalCNF [[9, 17], [13, 18]]) 3 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_68

theorem s_M8_rim_p_70 : FcLB (evalCNF [[10], [9, 17], [13, 18]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_69

theorem s_M8_rim_p_71 : FcLB (evalCNF [[18]]) 0 :=
  cnf_triv [[18]]

theorem s_M8_rim_p_72 : FcLB (evalCNF [[13, 18]]) 1 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_71

theorem s_M8_rim_p_73 : FcLB (evalCNF [[10], [13, 18]]) 2 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_72

theorem s_M8_rim_p_74 : FcLB (evalCNF [[9], [10], [13, 18]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_73

theorem s_M8_rim_p_75 : FcLB (evalCNF [[9, 17], [10, 15], [13, 18], [9, 10, 18]]) 7 :=
  cnf_f1_pair_cc (v1 := 17) (v2 := 15) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_59 s_M8_rim_p_60 s_M8_rim_p_65 s_M8_rim_p_70 s_M8_rim_p_74

theorem s_M8_rim_p_76 : FcLB (evalCNF [[10, 15], [13, 18], [8, 9, 17], [9, 10, 18]]) 8 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_75

theorem s_M8_rim_p_77 : FcLB (evalCNF [[8, 16], [10, 15], [13, 18], [8, 9, 17], [9, 10, 18]]) 9 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_76

theorem s_M8_rim_p_78 : FcLB (evalCNF [[9, 17], [13, 17], [13, 18]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_79 : FcLB (evalCNF [[10], [9, 17], [13, 17], [13, 18]]) 5 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_78

theorem s_M8_rim_p_80 : FcLB (evalCNF [[9, 17], [13, 17], [13, 18], [9, 10, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_81 : FcLB (evalCNF [[9, 17], [10, 15], [13, 17], [13, 18], [9, 10, 18]]) 7 :=
  cnf_split2 (v := 15) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_79 s_M8_rim_p_80

theorem s_M8_rim_p_82 : FcLB (evalCNF [[9, 17], [10, 15], [9, 10, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_83 : FcLB (evalCNF [[9, 17], [13, 18], [9, 10, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_84 : FcLB (evalCNF [[9], [10, 15]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_62

theorem s_M8_rim_p_85 : FcLB (evalCNF [[9, 17], [10, 15]]) 3 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_84

theorem s_M8_rim_p_86 : FcLB (evalCNF [[18], [9, 17], [10, 15]]) 4 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_85

theorem s_M8_rim_p_87 : FcLB (evalCNF [[13]]) 0 :=
  cnf_triv [[13]]

theorem s_M8_rim_p_88 : FcLB (evalCNF [[13, 18]]) 1 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_87

theorem s_M8_rim_p_89 : FcLB (evalCNF [[9], [13, 18]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_88

theorem s_M8_rim_p_90 : FcLB (evalCNF [[9, 17], [13, 18]]) 3 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_89

theorem s_M8_rim_p_91 : FcLB (evalCNF [[10], [9, 17], [13, 18]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_90

theorem s_M8_rim_p_92 : FcLB (evalCNF [[9]]) 0 :=
  cnf_triv [[9]]

theorem s_M8_rim_p_93 : FcLB (evalCNF [[9, 17]]) 1 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_92

theorem s_M8_rim_p_94 : FcLB (evalCNF [[10], [9, 17]]) 2 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_93

theorem s_M8_rim_p_95 : FcLB (evalCNF [[10], [18], [9, 17]]) 3 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_94

theorem s_M8_rim_p_96 : FcLB (evalCNF [[9, 17], [10, 15], [13, 18], [9, 10, 18]]) 7 :=
  cnf_f1_pair_cc (v1 := 13) (v2 := 15) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_82 s_M8_rim_p_83 s_M8_rim_p_86 s_M8_rim_p_91 s_M8_rim_p_95

theorem s_M8_rim_p_97 : FcLB (evalCNF [[9, 17], [10, 15], [13, 18], [9, 10, 18], [12, 13, 17]]) 9 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_81 s_M8_rim_p_96

theorem s_M8_rim_p_98 : FcLB (evalCNF [[10, 15], [13, 18], [8, 9, 17], [9, 10, 18], [12, 13, 17]]) 10 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_97

theorem s_M8_rim_p_99 : FcLB (evalCNF [[8, 16], [12, 13], [12, 16], [13, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_100 : FcLB (evalCNF [[8, 9], [8, 16], [9, 18], [13, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_101 : FcLB (evalCNF [[8, 9], [9, 18], [12, 13], [13, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_102 : FcLB (evalCNF [[8, 9], [8, 16], [9, 18], [12, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_103 : FcLB (evalCNF [[8, 9], [8, 16], [12, 13], [12, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_104 : FcLB (evalCNF [[9, 18], [12, 13], [12, 16], [13, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_105 : FcLB (evalCNF [[9, 18], [13, 18]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_M8_rim_p_106 : FcLB (evalCNF [[12], [9, 18], [13, 18]]) 3 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_105

theorem s_M8_rim_p_107 : FcLB (evalCNF [[8], [12], [9, 18], [13, 18]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_106

theorem s_M8_rim_p_108 : FcLB (evalCNF [[12, 13], [12, 16]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_M8_rim_p_109 : FcLB (evalCNF [[18], [12, 13], [12, 16]]) 3 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_108

theorem s_M8_rim_p_110 : FcLB (evalCNF [[8], [18], [12, 13], [12, 16]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_109

theorem s_M8_rim_p_111 : FcLB (evalCNF [[8, 9], [9, 18]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_M8_rim_p_112 : FcLB (evalCNF [[16], [8, 9], [9, 18]]) 3 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_111

theorem s_M8_rim_p_113 : FcLB (evalCNF [[13], [16], [8, 9], [9, 18]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_112

theorem s_M8_rim_p_114 : FcLB (evalCNF [[8, 16], [12, 16]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_M8_rim_p_115 : FcLB (evalCNF [[9], [8, 16], [12, 16]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_114

theorem s_M8_rim_p_116 : FcLB (evalCNF [[9], [13], [8, 16], [12, 16]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_115

theorem s_M8_rim_p_117 : FcLB (evalCNF [[8, 9], [8, 16]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_M8_rim_p_118 : FcLB (evalCNF [[12], [8, 9], [8, 16]]) 3 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_117

theorem s_M8_rim_p_119 : FcLB (evalCNF [[12], [18], [8, 9], [8, 16]]) 4 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_118

theorem s_M8_rim_p_120 : FcLB (evalCNF [[8, 9], [8, 16], [9, 18], [12, 13], [12, 16], [13, 18]]) 8 :=
  have hn : isNormCNF [[8, 9], [8, 16], [9, 18], [12, 13], [12, 16], [13, 18]] = true := rfl
  have hr0_8 : restrictCNF [[8, 9], [8, 16], [9, 18], [12, 13], [12, 16], [13, 18]] 8 false = [[9], [16], [12, 13], [13, 18]] := rfl
  have hn0_8 : isNormCNF [[9], [16], [12, 13], [13, 18]] = true := rfl
  have hr1_8 : restrictCNF [[8, 9], [8, 16], [9, 18], [12, 13], [12, 16], [13, 18]] 8 true = [[9, 18], [12, 13], [12, 16], [13, 18]] := rfl
  have hn1_8 : isNormCNF [[9, 18], [12, 13], [12, 16], [13, 18]] = true := rfl
  have hr0_9 : restrictCNF [[8, 9], [8, 16], [9, 18], [12, 13], [12, 16], [13, 18]] 9 false = [[8], [18], [12, 13], [12, 16]] := rfl
  have hn0_9 : isNormCNF [[8], [18], [12, 13], [12, 16]] = true := rfl
  have hr1_9 : restrictCNF [[8, 9], [8, 16], [9, 18], [12, 13], [12, 16], [13, 18]] 9 true = [[8, 16], [12, 13], [12, 16], [13, 18]] := rfl
  have hr0_12 : restrictCNF [[8, 9], [8, 16], [9, 18], [12, 13], [12, 16], [13, 18]] 12 false = [[13], [16], [8, 9], [9, 18]] := rfl
  have hn0_12 : isNormCNF [[13], [16], [8, 9], [9, 18]] = true := rfl
  have hr1_12 : restrictCNF [[8, 9], [8, 16], [9, 18], [12, 13], [12, 16], [13, 18]] 12 true = [[8, 9], [8, 16], [9, 18], [13, 18]] := rfl
  have hn1_12 : isNormCNF [[8, 9], [8, 16], [9, 18], [13, 18]] = true := rfl
  have hr0_13 : restrictCNF [[8, 9], [8, 16], [9, 18], [12, 13], [12, 16], [13, 18]] 13 false = [[12], [18], [8, 9], [8, 16]] := rfl
  have hn0_13 : isNormCNF [[12], [18], [8, 9], [8, 16]] = true := rfl
  have hr1_13 : restrictCNF [[8, 9], [8, 16], [9, 18], [12, 13], [12, 16], [13, 18]] 13 true = [[8, 9], [8, 16], [9, 18], [12, 16]] := rfl
  have hn1_13 : isNormCNF [[8, 9], [8, 16], [9, 18], [12, 16]] = true := rfl
  have hr0_16 : restrictCNF [[8, 9], [8, 16], [9, 18], [12, 13], [12, 16], [13, 18]] 16 false = [[8], [12], [9, 18], [13, 18]] := rfl
  have hn0_16 : isNormCNF [[8], [12], [9, 18], [13, 18]] = true := rfl
  have hr1_16 : restrictCNF [[8, 9], [8, 16], [9, 18], [12, 13], [12, 16], [13, 18]] 16 true = [[8, 9], [9, 18], [12, 13], [13, 18]] := rfl
  have hn1_16 : isNormCNF [[8, 9], [9, 18], [12, 13], [13, 18]] = true := rfl
  have hr0_18 : restrictCNF [[8, 9], [8, 16], [9, 18], [12, 13], [12, 16], [13, 18]] 18 false = [[9], [13], [8, 16], [12, 16]] := rfl
  have hn0_18 : isNormCNF [[9], [13], [8, 16], [12, 16]] = true := rfl
  have hr1_18 : restrictCNF [[8, 9], [8, 16], [9, 18], [12, 13], [12, 16], [13, 18]] 18 true = [[8, 9], [8, 16], [12, 13], [12, 16]] := rfl
  have hn1_18 : isNormCNF [[8, 9], [8, 16], [12, 13], [12, 16]] = true := rfl
  cnf_first_gate (vs := [8, 9, 12, 13, 16, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_110 rfl (le_of_ble rfl) s_M8_rim_p_99) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_99) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_104) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_99)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_113 rfl (le_of_ble rfl) s_M8_rim_p_100) (fg_km2_d2 hn hn0_8 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_100) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_104) (fg_km2_d2 hn hn1_8 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_100)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_119 rfl (le_of_ble rfl) s_M8_rim_p_102) (fg_km2_d2 hn hn0_8 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_102) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_104) (fg_km2_d2 hn hn1_8 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_102)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_107 rfl (le_of_ble rfl) s_M8_rim_p_101) (fg_km2_d2 hn hn0_8 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_101) (fg_km1_d2 hn hn0_16 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_104) (fg_km2_d2 hn hn1_8 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_101)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_116 rfl (le_of_ble rfl) s_M8_rim_p_103) (fg_km2_d2 hn hn0_8 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_103) (fg_km1_d2 hn hn0_18 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_104) (fg_km2_d2 hn hn1_8 hr1_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_103)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_110 rfl (le_of_ble rfl) s_M8_rim_p_99) (fg_km2_d2 hn hn0_9 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_100) (fg_km1_d2 hn hn0_12 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_99) (fg_km1_d2 hn hn1_12 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_99)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_110 rfl (le_of_ble rfl) s_M8_rim_p_99) (fg_km2_d2 hn hn0_9 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_102) (fg_km1_d2 hn hn0_13 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_99) (fg_km1_d2 hn hn1_13 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_99)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_110 rfl (le_of_ble rfl) s_M8_rim_p_99) (fg_km2_d2 hn hn0_9 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_101) (fg_km1_d2 hn hn0_16 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_99) (fg_km1_d2 hn hn1_16 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_99)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_9 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_110 rfl (le_of_ble rfl) s_M8_rim_p_99) (fg_km2_d2 hn hn0_9 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_103) (fg_km1_d2 hn hn0_18 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_99) (fg_km1_d2 hn hn1_18 hr1_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_99)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_113 rfl (le_of_ble rfl) s_M8_rim_p_100) (fg_km2_d2 hn hn0_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_102) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_100) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_100)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_113 rfl (le_of_ble rfl) s_M8_rim_p_100) (fg_km2_d2 hn hn0_12 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_101) (fg_km1_d2 hn hn0_16 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_100) (fg_km1_d2 hn hn1_16 hr1_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_100)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_12 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_113 rfl (le_of_ble rfl) s_M8_rim_p_100) (fg_km2_d2 hn hn0_12 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_103) (fg_km1_d2 hn hn0_18 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_100) (fg_km1_d2 hn hn1_18 hr1_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_100)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_107 rfl (le_of_ble rfl) s_M8_rim_p_101) (fg_km2_d2 hn hn0_13 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_101) (fg_km1_d2 hn hn0_16 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_102) (fg_km2_d2 hn hn1_13 hr1_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_101)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_13 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_119 rfl (le_of_ble rfl) s_M8_rim_p_102) (fg_km2_d2 hn hn0_13 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_103) (fg_km1_d2 hn hn0_18 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_102) (fg_km1_d2 hn hn1_18 hr1_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_102)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_16 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_107 rfl (le_of_ble rfl) s_M8_rim_p_101) (fg_km2_d2 hn hn0_16 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_103) (fg_km1_d2 hn hn0_18 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_101) (fg_km1_d2 hn hn1_18 hr1_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_101)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_M8_rim_p_121 : FcLB (evalCNF [[8, 16], [9, 18], [12, 16], [13, 18], [8, 9, 17], [12, 13, 17]]) 9 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_120

theorem s_M8_rim_p_122 : FcLB (evalCNF [[15], [8, 16], [9, 18], [12, 16], [13, 18], [8, 9, 17], [12, 13, 17]]) 10 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_121

theorem s_M8_rim_p_123 : FcLB (evalCNF [[10, 15], [10, 18], [13, 18]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_124 : FcLB (evalCNF [[12], [10, 15], [10, 18], [13, 18]]) 5 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_123

theorem s_M8_rim_p_125 : FcLB (evalCNF [[10, 15], [10, 18], [12, 13], [13, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_126 : FcLB (evalCNF [[10, 15], [10, 18], [12, 13], [12, 16], [13, 18]]) 7 :=
  cnf_split2 (v := 16) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_124 s_M8_rim_p_125

theorem s_M8_rim_p_127 : FcLB (evalCNF [[10, 15], [10, 18], [12, 16], [13, 18], [12, 13, 17]]) 8 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_126

theorem s_M8_rim_p_128 : FcLB (evalCNF [[10, 15], [12, 16], [13, 18], [9, 10, 18], [12, 13, 17]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_127

theorem s_M8_rim_p_129 : FcLB (evalCNF [[8, 16], [12, 16], [12, 17], [8, 9, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_130 : FcLB (evalCNF [[8, 16], [8, 17], [12, 16]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_131 : FcLB (evalCNF [[8, 16], [12, 16], [8, 9, 17]]) 5 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_130

theorem s_M8_rim_p_132 : FcLB (evalCNF [[8, 16], [12, 16], [8, 9, 17], [12, 13, 17]]) 7 :=
  cnf_split2 (v := 13) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_129 s_M8_rim_p_131

theorem s_M8_rim_p_133 : FcLB (evalCNF [[15], [8, 16], [12, 16], [8, 9, 17], [12, 13, 17]]) 8 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_132

theorem s_M8_rim_p_134 : FcLB (evalCNF [[8, 16], [10, 15], [12, 16], [8, 9, 17], [12, 13, 17]]) 9 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_133

theorem s_M8_rim_p_135 : FcLB (evalCNF [[8, 9], [8, 16], [10, 15], [12, 16], [9, 10, 18]]) 8 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_8

theorem s_M8_rim_p_136 : FcLB (evalCNF [[8, 16], [10, 15], [12, 16], [8, 9, 17], [9, 10, 18]]) 9 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_135

theorem s_M8_rim_p_137 : FcLB (evalCNF [[8, 16], [8, 17], [12, 16]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_138 : FcLB (evalCNF [[13], [8, 16], [8, 17], [12, 16]]) 5 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_137

theorem s_M8_rim_p_139 : FcLB (evalCNF [[8, 16], [8, 17], [12, 16], [12, 13, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_140 : FcLB (evalCNF [[8, 16], [8, 17], [12, 16], [13, 18], [12, 13, 17]]) 7 :=
  cnf_split2 (v := 18) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_138 s_M8_rim_p_139

theorem s_M8_rim_p_141 : FcLB (evalCNF [[10], [8, 16], [8, 17], [12, 16], [13, 18], [12, 13, 17]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_140

theorem s_M8_rim_p_142 : FcLB (evalCNF [[8, 16], [8, 17], [10, 18], [12, 16], [13, 18], [12, 13, 17]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_140

theorem s_M8_rim_p_143 : FcLB (evalCNF [[8, 16], [8, 17], [10, 15], [10, 18], [12, 16], [13, 18], [12, 13, 17]]) 10 :=
  cnf_split2 (v := 15) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_141 s_M8_rim_p_142

theorem s_M8_rim_p_144 : FcLB (evalCNF [[8, 16], [12, 16], [13, 18], [8, 9, 17], [9, 10, 18], [12, 13, 17]]) 10 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_121

theorem s_M8_rim_p_145 : FcLB (evalCNF [[9, 18], [13, 17], [13, 18], [8, 9, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_146 : FcLB (evalCNF [[9, 17], [13, 17], [13, 18]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_147 : FcLB (evalCNF [[13, 17], [13, 18], [8, 9, 17]]) 5 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_146

theorem s_M8_rim_p_148 : FcLB (evalCNF [[13, 17], [13, 18], [8, 9, 17], [9, 10, 18]]) 7 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_145 s_M8_rim_p_147

theorem s_M8_rim_p_149 : FcLB (evalCNF [[10, 15], [13, 17], [13, 18], [8, 9, 17], [9, 10, 18]]) 8 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_148

theorem s_M8_rim_p_150 : FcLB (evalCNF [[16], [10, 15], [13, 17], [13, 18], [8, 9, 17], [9, 10, 18]]) 9 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_149

theorem s_M8_rim_p_151 : FcLB (evalCNF [[8, 9], [9, 10], [10, 15]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_152 : FcLB (evalCNF [[16], [8, 9], [9, 10], [10, 15]]) 5 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_151

theorem s_M8_rim_p_153 : FcLB (evalCNF [[8, 9], [8, 16], [9, 10], [10, 15], [12, 16]]) 7 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_152 s_M8_rim_p_51

theorem s_M8_rim_p_154 : FcLB (evalCNF [[8, 16], [9, 10], [10, 15], [12, 16], [8, 9, 17]]) 8 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_153

theorem s_M8_rim_p_155 : FcLB (evalCNF [[13], [8, 16], [9, 10], [10, 15], [12, 16], [8, 9, 17]]) 9 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_154

theorem s_M8_rim_p_156 : FcLB (evalCNF [[16], [9, 17], [10, 15], [13, 18], [9, 10, 18], [12, 13, 17]]) 10 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_97

theorem s_M8_rim_p_157 : FcLB (evalCNF [[8, 16], [12, 13], [12, 16], [13, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_158 : FcLB (evalCNF [[8, 9], [9, 18], [12, 13], [13, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_159 : FcLB (evalCNF [[8, 9], [8, 16], [9, 18], [13, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_160 : FcLB (evalCNF [[12, 13], [12, 16]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_M8_rim_p_161 : FcLB (evalCNF [[8], [12, 13], [12, 16]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_160

theorem s_M8_rim_p_162 : FcLB (evalCNF [[8], [18], [12, 13], [12, 16]]) 4 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_161

theorem s_M8_rim_p_163 : FcLB (evalCNF [[12, 13], [13, 18]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_M8_rim_p_164 : FcLB (evalCNF [[9], [12, 13], [13, 18]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_163

theorem s_M8_rim_p_165 : FcLB (evalCNF [[9], [16], [12, 13], [13, 18]]) 4 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_164

theorem s_M8_rim_p_166 : FcLB (evalCNF [[8, 9], [9, 18]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_M8_rim_p_167 : FcLB (evalCNF [[13], [8, 9], [9, 18]]) 3 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_166

theorem s_M8_rim_p_168 : FcLB (evalCNF [[13], [16], [8, 9], [9, 18]]) 4 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_167

theorem s_M8_rim_p_169 : FcLB (evalCNF [[9, 18], [13, 18]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_M8_rim_p_170 : FcLB (evalCNF [[8], [9, 18], [13, 18]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_169

theorem s_M8_rim_p_171 : FcLB (evalCNF [[8], [12], [9, 18], [13, 18]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_170

theorem s_M8_rim_p_172 : FcLB (evalCNF [[8, 9], [8, 16], [9, 18], [12, 13], [12, 16], [13, 18]]) 8 :=
  have hn : isNormCNF [[8, 9], [8, 16], [9, 18], [12, 13], [12, 16], [13, 18]] = true := rfl
  have hr0_8 : restrictCNF [[8, 9], [8, 16], [9, 18], [12, 13], [12, 16], [13, 18]] 8 false = [[9], [16], [12, 13], [13, 18]] := rfl
  have hn0_8 : isNormCNF [[9], [16], [12, 13], [13, 18]] = true := rfl
  have hr1_8 : restrictCNF [[8, 9], [8, 16], [9, 18], [12, 13], [12, 16], [13, 18]] 8 true = [[9, 18], [12, 13], [12, 16], [13, 18]] := rfl
  have hn1_8 : isNormCNF [[9, 18], [12, 13], [12, 16], [13, 18]] = true := rfl
  have hr0_9 : restrictCNF [[8, 9], [8, 16], [9, 18], [12, 13], [12, 16], [13, 18]] 9 false = [[8], [18], [12, 13], [12, 16]] := rfl
  have hn0_9 : isNormCNF [[8], [18], [12, 13], [12, 16]] = true := rfl
  have hr1_9 : restrictCNF [[8, 9], [8, 16], [9, 18], [12, 13], [12, 16], [13, 18]] 9 true = [[8, 16], [12, 13], [12, 16], [13, 18]] := rfl
  have hn1_9 : isNormCNF [[8, 16], [12, 13], [12, 16], [13, 18]] = true := rfl
  have hr0_12 : restrictCNF [[8, 9], [8, 16], [9, 18], [12, 13], [12, 16], [13, 18]] 12 false = [[13], [16], [8, 9], [9, 18]] := rfl
  have hn0_12 : isNormCNF [[13], [16], [8, 9], [9, 18]] = true := rfl
  have hr1_12 : restrictCNF [[8, 9], [8, 16], [9, 18], [12, 13], [12, 16], [13, 18]] 12 true = [[8, 9], [8, 16], [9, 18], [13, 18]] := rfl
  have hn1_12 : isNormCNF [[8, 9], [8, 16], [9, 18], [13, 18]] = true := rfl
  have hr0_13 : restrictCNF [[8, 9], [8, 16], [9, 18], [12, 13], [12, 16], [13, 18]] 13 false = [[12], [18], [8, 9], [8, 16]] := rfl
  have hn0_13 : isNormCNF [[12], [18], [8, 9], [8, 16]] = true := rfl
  have hr1_13 : restrictCNF [[8, 9], [8, 16], [9, 18], [12, 13], [12, 16], [13, 18]] 13 true = [[8, 9], [8, 16], [9, 18], [12, 16]] := rfl
  have hr0_16 : restrictCNF [[8, 9], [8, 16], [9, 18], [12, 13], [12, 16], [13, 18]] 16 false = [[8], [12], [9, 18], [13, 18]] := rfl
  have hn0_16 : isNormCNF [[8], [12], [9, 18], [13, 18]] = true := rfl
  have hr1_16 : restrictCNF [[8, 9], [8, 16], [9, 18], [12, 13], [12, 16], [13, 18]] 16 true = [[8, 9], [9, 18], [12, 13], [13, 18]] := rfl
  have hn1_16 : isNormCNF [[8, 9], [9, 18], [12, 13], [13, 18]] = true := rfl
  have hr0_18 : restrictCNF [[8, 9], [8, 16], [9, 18], [12, 13], [12, 16], [13, 18]] 18 false = [[9], [13], [8, 16], [12, 16]] := rfl
  have hn0_18 : isNormCNF [[9], [13], [8, 16], [12, 16]] = true := rfl
  have hr1_18 : restrictCNF [[8, 9], [8, 16], [9, 18], [12, 13], [12, 16], [13, 18]] 18 true = [[8, 9], [8, 16], [12, 13], [12, 16]] := rfl
  have hn1_18 : isNormCNF [[8, 9], [8, 16], [12, 13], [12, 16]] = true := rfl
  cnf_first_gate (vs := [8, 9, 12, 13, 16, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_165 rfl (le_of_ble rfl) s_M8_rim_p_104) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_157) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_104) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_104)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_165 rfl (le_of_ble rfl) s_M8_rim_p_104) (fg_km2_d2 hn hn0_8 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_159) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_104) (fg_km1_d2 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_104)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_119 rfl (le_of_ble rfl) s_M8_rim_p_102) (fg_km2_d2 hn hn0_8 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_102) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_104) (fg_km2_d2 hn hn1_8 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_102)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_8 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_165 rfl (le_of_ble rfl) s_M8_rim_p_104) (fg_km2_d2 hn hn0_8 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_158) (fg_km1_d2 hn hn0_16 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_104) (fg_km1_d2 hn hn1_16 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_104)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_8 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_165 rfl (le_of_ble rfl) s_M8_rim_p_104) (fg_km2_d2 hn hn0_8 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_37) (fg_km1_d2 hn hn0_18 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_104) (fg_km1_d2 hn hn1_18 hr1_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_104)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_162 rfl (le_of_ble rfl) s_M8_rim_p_157) (fg_km2_d2 hn hn0_9 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_159) (fg_km1_d2 hn hn0_12 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_157) (fg_km1_d2 hn hn1_12 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_157)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_119 rfl (le_of_ble rfl) s_M8_rim_p_102) (fg_km2_d2 hn hn0_9 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_102) (fg_km1_d2 hn hn0_13 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_157) (fg_km2_d2 hn hn1_9 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_102)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_162 rfl (le_of_ble rfl) s_M8_rim_p_157) (fg_km2_d2 hn hn0_9 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_158) (fg_km1_d2 hn hn0_16 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_157) (fg_km1_d2 hn hn1_16 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_157)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_9 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_162 rfl (le_of_ble rfl) s_M8_rim_p_157) (fg_km2_d2 hn hn0_9 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_37) (fg_km1_d2 hn hn0_18 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_157) (fg_km1_d2 hn hn1_18 hr1_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_157)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_119 rfl (le_of_ble rfl) s_M8_rim_p_102) (fg_km2_d2 hn hn0_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_102) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_159) (fg_km2_d2 hn hn1_12 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_102)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_171 rfl (le_of_ble rfl) s_M8_rim_p_158) (fg_km2_d2 hn hn0_12 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_158) (fg_km1_d2 hn hn0_16 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_159) (fg_km2_d2 hn hn1_12 hr1_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_158)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_12 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_168 rfl (le_of_ble rfl) s_M8_rim_p_159) (fg_km2_d2 hn hn0_12 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_37) (fg_km1_d2 hn hn0_18 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_159) (fg_km1_d2 hn hn1_18 hr1_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_159)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_119 rfl (le_of_ble rfl) s_M8_rim_p_102) (fg_km2_d2 hn hn0_13 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_158) (fg_km1_d2 hn hn0_16 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_102) (fg_km1_d2 hn hn1_16 hr1_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_102)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_13 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_119 rfl (le_of_ble rfl) s_M8_rim_p_102) (fg_km2_d2 hn hn0_13 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_37) (fg_km1_d2 hn hn0_18 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_102) (fg_km1_d2 hn hn1_18 hr1_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_102)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_16 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_171 rfl (le_of_ble rfl) s_M8_rim_p_158) (fg_km2_d2 hn hn0_16 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_37) (fg_km1_d2 hn hn0_18 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_158) (fg_km1_d2 hn hn1_18 hr1_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_158)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_M8_rim_p_173 : FcLB (evalCNF [[8, 9], [8, 16], [12, 13], [12, 16], [13, 18], [9, 10, 18]]) 9 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_172

theorem s_M8_rim_p_174 : FcLB (evalCNF [[8, 9], [8, 16], [10, 15], [12, 13], [12, 16], [13, 18], [9, 10, 18]]) 10 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_173

theorem s_M8_rim_p_175 : FcLB (evalCNF [[8, 16], [12, 16], [13, 18], [8, 9, 17], [12, 13, 17]]) 8 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_132

theorem s_M8_rim_p_176 : FcLB (evalCNF [[10], [8, 16], [12, 16], [13, 18], [8, 9, 17], [12, 13, 17]]) 9 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_175

set_option maxHeartbeats 4000000 in
theorem s_M8_rim_p_177 : FcLB (evalCNF [[8, 16], [10, 15], [12, 16], [13, 18], [8, 9, 17], [9, 10, 18], [12, 13, 17]]) 12 :=
  have hn : isNormCNF [[8, 16], [10, 15], [12, 16], [13, 18], [8, 9, 17], [9, 10, 18], [12, 13, 17]] = true := rfl
  have hr0_8 : restrictCNF [[8, 16], [10, 15], [12, 16], [13, 18], [8, 9, 17], [9, 10, 18], [12, 13, 17]] 8 false = [[16], [9, 17], [10, 15], [13, 18], [9, 10, 18], [12, 13, 17]] := rfl
  have hn0_8 : isNormCNF [[16], [9, 17], [10, 15], [13, 18], [9, 10, 18], [12, 13, 17]] = true := rfl
  have hr1_8 : restrictCNF [[8, 16], [10, 15], [12, 16], [13, 18], [8, 9, 17], [9, 10, 18], [12, 13, 17]] 8 true = [[10, 15], [12, 16], [13, 18], [9, 10, 18], [12, 13, 17]] := rfl
  have hn1_8 : isNormCNF [[10, 15], [12, 16], [13, 18], [9, 10, 18], [12, 13, 17]] = true := rfl
  have hr0_9 : restrictCNF [[8, 16], [10, 15], [12, 16], [13, 18], [8, 9, 17], [9, 10, 18], [12, 13, 17]] 9 false = [[8, 16], [8, 17], [10, 15], [10, 18], [12, 16], [13, 18], [12, 13, 17]] := rfl
  have hn0_9 : isNormCNF [[8, 16], [8, 17], [10, 15], [10, 18], [12, 16], [13, 18], [12, 13, 17]] = true := rfl
  have hr1_9 : restrictCNF [[8, 16], [10, 15], [12, 16], [13, 18], [8, 9, 17], [9, 10, 18], [12, 13, 17]] 9 true = [[8, 16], [10, 15], [12, 16], [13, 18], [12, 13, 17]] := rfl
  have hn1_9 : isNormCNF [[8, 16], [10, 15], [12, 16], [13, 18], [12, 13, 17]] = true := rfl
  have hr0_10 : restrictCNF [[8, 16], [10, 15], [12, 16], [13, 18], [8, 9, 17], [9, 10, 18], [12, 13, 17]] 10 false = [[15], [8, 16], [9, 18], [12, 16], [13, 18], [8, 9, 17], [12, 13, 17]] := rfl
  have hr1_10 : restrictCNF [[8, 16], [10, 15], [12, 16], [13, 18], [8, 9, 17], [9, 10, 18], [12, 13, 17]] 10 true = [[8, 16], [12, 16], [13, 18], [8, 9, 17], [12, 13, 17]] := rfl
  have hn1_10 : isNormCNF [[8, 16], [12, 16], [13, 18], [8, 9, 17], [12, 13, 17]] = true := rfl
  have hr0_12 : restrictCNF [[8, 16], [10, 15], [12, 16], [13, 18], [8, 9, 17], [9, 10, 18], [12, 13, 17]] 12 false = [[16], [10, 15], [13, 17], [13, 18], [8, 9, 17], [9, 10, 18]] := rfl
  have hn0_12 : isNormCNF [[16], [10, 15], [13, 17], [13, 18], [8, 9, 17], [9, 10, 18]] = true := rfl
  have hr1_12 : restrictCNF [[8, 16], [10, 15], [12, 16], [13, 18], [8, 9, 17], [9, 10, 18], [12, 13, 17]] 12 true = [[8, 16], [10, 15], [13, 18], [8, 9, 17], [9, 10, 18]] := rfl
  have hn1_12 : isNormCNF [[8, 16], [10, 15], [13, 18], [8, 9, 17], [9, 10, 18]] = true := rfl
  have hr0_13 : restrictCNF [[8, 16], [10, 15], [12, 16], [13, 18], [8, 9, 17], [9, 10, 18], [12, 13, 17]] 13 false = [[18], [8, 16], [10, 15], [12, 16], [12, 17], [8, 9, 17]] := rfl
  have hn0_13 : isNormCNF [[18], [8, 16], [10, 15], [12, 16], [12, 17], [8, 9, 17]] = true := rfl
  have hr1_13 : restrictCNF [[8, 16], [10, 15], [12, 16], [13, 18], [8, 9, 17], [9, 10, 18], [12, 13, 17]] 13 true = [[8, 16], [10, 15], [12, 16], [8, 9, 17], [9, 10, 18]] := rfl
  have hn1_13 : isNormCNF [[8, 16], [10, 15], [12, 16], [8, 9, 17], [9, 10, 18]] = true := rfl
  have hr0_15 : restrictCNF [[8, 16], [10, 15], [12, 16], [13, 18], [8, 9, 17], [9, 10, 18], [12, 13, 17]] 15 false = [[10], [8, 16], [12, 16], [13, 18], [8, 9, 17], [12, 13, 17]] := rfl
  have hn0_15 : isNormCNF [[10], [8, 16], [12, 16], [13, 18], [8, 9, 17], [12, 13, 17]] = true := rfl
  have hr1_15 : restrictCNF [[8, 16], [10, 15], [12, 16], [13, 18], [8, 9, 17], [9, 10, 18], [12, 13, 17]] 15 true = [[8, 16], [12, 16], [13, 18], [8, 9, 17], [9, 10, 18], [12, 13, 17]] := rfl
  have hn1_15 : isNormCNF [[8, 16], [12, 16], [13, 18], [8, 9, 17], [9, 10, 18], [12, 13, 17]] = true := rfl
  have hr0_16 : restrictCNF [[8, 16], [10, 15], [12, 16], [13, 18], [8, 9, 17], [9, 10, 18], [12, 13, 17]] 16 false = [[8], [12], [10, 15], [13, 18], [9, 10, 18]] := rfl
  have hn0_16 : isNormCNF [[8], [12], [10, 15], [13, 18], [9, 10, 18]] = true := rfl
  have hr1_16 : restrictCNF [[8, 16], [10, 15], [12, 16], [13, 18], [8, 9, 17], [9, 10, 18], [12, 13, 17]] 16 true = [[10, 15], [13, 18], [8, 9, 17], [9, 10, 18], [12, 13, 17]] := rfl
  have hn1_16 : isNormCNF [[10, 15], [13, 18], [8, 9, 17], [9, 10, 18], [12, 13, 17]] = true := rfl
  have hr0_17 : restrictCNF [[8, 16], [10, 15], [12, 16], [13, 18], [8, 9, 17], [9, 10, 18], [12, 13, 17]] 17 false = [[8, 9], [8, 16], [10, 15], [12, 13], [12, 16], [13, 18], [9, 10, 18]] := rfl
  have hn0_17 : isNormCNF [[8, 9], [8, 16], [10, 15], [12, 13], [12, 16], [13, 18], [9, 10, 18]] = true := rfl
  have hr1_17 : restrictCNF [[8, 16], [10, 15], [12, 16], [13, 18], [8, 9, 17], [9, 10, 18], [12, 13, 17]] 17 true = [[8, 16], [10, 15], [12, 16], [13, 18], [9, 10, 18]] := rfl
  have hn1_17 : isNormCNF [[8, 16], [10, 15], [12, 16], [13, 18], [9, 10, 18]] = true := rfl
  have hr0_18 : restrictCNF [[8, 16], [10, 15], [12, 16], [13, 18], [8, 9, 17], [9, 10, 18], [12, 13, 17]] 18 false = [[13], [8, 16], [9, 10], [10, 15], [12, 16], [8, 9, 17]] := rfl
  have hn0_18 : isNormCNF [[13], [8, 16], [9, 10], [10, 15], [12, 16], [8, 9, 17]] = true := rfl
  have hr1_18 : restrictCNF [[8, 16], [10, 15], [12, 16], [13, 18], [8, 9, 17], [9, 10, 18], [12, 13, 17]] 18 true = [[8, 16], [10, 15], [12, 16], [8, 9, 17], [12, 13, 17]] := rfl
  have hn1_18 : isNormCNF [[8, 16], [10, 15], [12, 16], [8, 9, 17], [12, 13, 17]] = true := rfl
  cnf_first_gate (vs := [8, 9, 10, 12, 13, 15, 16, 17, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_143) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_156) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_143) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_128)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_122) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_156) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_122) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_128)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_150) (fg_km2_d2 hn hn0_8 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_77) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_150) (fg_km2_d2 hn hn1_8 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_77)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_156) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_156) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_128) (fg_km1_d2 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_128)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_176) (fg_km2_d2 hn hn0_8 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_144) (fg_km2_d2 hn hn1_8 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_176) (fg_km2_d2 hn hn1_8 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_144)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_156) (fg_km1_d2 hn hn1_16 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_156) (fg_km1_d2 hn hn0_16 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_128) (fg_km1_d2 hn hn1_16 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_128)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_156) (fg_km1_d2 hn hn1_17 hr0_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_156) (fg_km1_d2 hn hn0_17 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_128) (fg_km1_d2 hn hn1_17 hr1_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_128)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_156) (fg_km1_d2 hn hn1_18 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_156) (fg_km1_d2 hn hn0_18 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_128) (fg_km1_d2 hn hn1_18 hr1_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_128)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_122) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_143) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_122) (fg_km4 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_122)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_143) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_143) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_150) (fg_km2_d2 hn hn1_9 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_77)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_143) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_143) (fg_km3 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_143) (fg_km2_d2 hn hn1_9 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_136)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_143) (fg_km1_d2 hn hn1_15 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_143) (fg_km2_d2 hn hn1_9 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_176) (fg_km2_d2 hn hn1_9 hr1_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_144)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_143) (fg_km1_d2 hn hn1_16 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_143) (fg_km3 hn hn0_16 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_143) (fg_km2_d2 hn hn1_9 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_98)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_143) (fg_km1_d2 hn hn1_17 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_143) (fg_km2_d2 hn hn1_9 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_174) (fg_km3 hn hn1_17 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_143)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_143) (fg_km1_d2 hn hn1_18 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_143) (fg_km2_d2 hn hn1_9 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_155) (fg_km2_d2 hn hn1_9 hr1_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_134)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_122) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_122) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_150) (fg_km2_d2 hn hn1_10 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_77)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_122) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_122) (fg_km3 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_122) (fg_km2_d2 hn hn1_10 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_136)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_122) (fg_km1_d2 hn hn1_15 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_122) (fg_km3 hn hn0_15 hr0_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_122) (fg_km2_d1 hn hr1_15 rfl (le_of_ble rfl) s_M8_rim_p_144)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_122) (fg_km1_d2 hn hn1_16 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_122) (fg_km3 hn hn0_16 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_122) (fg_km2_d2 hn hn1_10 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_98)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_122) (fg_km1_d2 hn hn1_17 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_122) (fg_km2_d2 hn hn1_10 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_174) (fg_km3 hn hn1_17 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_122)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_122) (fg_km1_d2 hn hn1_18 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_122) (fg_km2_d2 hn hn1_10 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_155) (fg_km2_d2 hn hn1_10 hr1_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_134)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_150) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_150) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_77) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_77)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_176) (fg_km2_d2 hn hn0_12 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_144) (fg_km2_d2 hn hn1_12 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_176) (fg_km2_d2 hn hn1_12 hr1_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_144)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_150) (fg_km1_d2 hn hn1_16 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_150) (fg_km1_d2 hn hn0_16 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_77) (fg_km1_d2 hn hn1_16 hr1_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_77)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_150) (fg_km1_d2 hn hn1_17 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_150) (fg_km1_d2 hn hn0_17 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_77) (fg_km1_d2 hn hn1_17 hr1_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_77)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_150) (fg_km1_d2 hn hn1_18 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_150) (fg_km1_d2 hn hn0_18 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_77) (fg_km1_d2 hn hn1_18 hr1_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_77)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_176) (fg_km2_d2 hn hn0_13 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_144) (fg_km2_d2 hn hn1_13 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_176) (fg_km2_d2 hn hn1_13 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_144)) (forall_mem_cons (forall_bool2 (fg_km4 hn hn0_13 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_98) (fg_km2_d2 hn hn0_13 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_98) (fg_km1_d2 hn hn0_16 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_136) (fg_km2_d2 hn hn1_13 hr1_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_98)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_174) (fg_km4 hn hn0_13 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_174) (fg_km2_d2 hn hn1_13 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_174) (fg_km1_d2 hn hn1_17 hr1_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_136)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_155) (fg_km2_d2 hn hn0_13 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_134) (fg_km2_d2 hn hn1_13 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_155) (fg_km2_d2 hn hn1_13 hr1_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_134)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_176) (fg_km1_d2 hn hn1_16 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_176) (fg_km1_d2 hn hn0_16 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_144) (fg_km1_d2 hn hn1_16 hr1_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_144)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_176) (fg_km1_d2 hn hn1_17 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_176) (fg_km1_d2 hn hn0_17 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_144) (fg_km1_d2 hn hn1_17 hr1_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_144)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_176) (fg_km1_d2 hn hn1_18 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_176) (fg_km1_d2 hn hn0_18 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_144) (fg_km1_d2 hn hn1_18 hr1_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_144)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d1 hn hr0_17 rfl (le_of_ble rfl) s_M8_rim_p_174) (fg_km3 hn hn1_17 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_98) (fg_km1_d2 hn hn0_17 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_98) (fg_km1_d2 hn hn1_17 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_98)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_16 hr0_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_155) (fg_km2_d2 hn hn0_16 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_134) (fg_km1_d2 hn hn0_18 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_98) (fg_km1_d2 hn hn1_18 hr1_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_98)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_174) (fg_km1_d2 hn hn1_18 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_174) (fg_km2_d2 hn hn1_17 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_155) (fg_km2_d2 hn hn1_17 hr1_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_134)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rim_p_178 : FcLB (evalCNF [[8, 16], [10, 15], [12, 16], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]]) 13 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_177

theorem s_M8_rim_p_179 : FcLB (evalCNF [[8, 16], [10, 15], [12, 16], [0, 14, 15], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]]) 15 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_58 s_M8_rim_p_178

theorem s_M8_rim_p_180 : FcLB (evalCNF [[9, 17], [12, 16], [12, 13, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_181 : FcLB (evalCNF [[9, 17], [13, 18], [12, 13, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_182 : FcLB (evalCNF [[12]]) 0 :=
  cnf_triv [[12]]

theorem s_M8_rim_p_183 : FcLB (evalCNF [[12, 16]]) 1 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_182

theorem s_M8_rim_p_184 : FcLB (evalCNF [[17], [12, 16]]) 2 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_183

theorem s_M8_rim_p_185 : FcLB (evalCNF [[9, 17], [12, 16]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_184

theorem s_M8_rim_p_186 : FcLB (evalCNF [[13], [9, 17], [12, 16]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_185

theorem s_M8_rim_p_187 : FcLB (evalCNF [[17], [13, 18]]) 2 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_72

theorem s_M8_rim_p_188 : FcLB (evalCNF [[9, 17], [13, 18]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_187

theorem s_M8_rim_p_189 : FcLB (evalCNF [[12], [9, 17], [13, 18]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_188

theorem s_M8_rim_p_190 : FcLB (evalCNF [[12], [9, 17]]) 2 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_67

theorem s_M8_rim_p_191 : FcLB (evalCNF [[12], [13], [9, 17]]) 3 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_190

theorem s_M8_rim_p_192 : FcLB (evalCNF [[9, 17], [12, 16], [13, 18], [12, 13, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 18) (v2 := 16) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_180 s_M8_rim_p_181 s_M8_rim_p_186 s_M8_rim_p_189 s_M8_rim_p_191

theorem s_M8_rim_p_193 : FcLB (evalCNF [[9, 17], [12, 16], [12, 13, 17], [13, 14, 18]]) 8 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_192

theorem s_M8_rim_p_194 : FcLB (evalCNF [[9, 17], [12, 16], [14, 15], [12, 13, 17], [13, 14, 18]]) 9 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_193

theorem s_M8_rim_p_195 : FcLB (evalCNF [[9, 17], [9, 18], [13, 18]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_196 : FcLB (evalCNF [[12], [9, 17], [9, 18], [13, 18]]) 5 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_195

theorem s_M8_rim_p_197 : FcLB (evalCNF [[9, 17], [9, 18], [13, 18], [12, 13, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_198 : FcLB (evalCNF [[9, 17], [9, 18], [12, 16], [13, 18], [12, 13, 17]]) 7 :=
  cnf_split2 (v := 16) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_196 s_M8_rim_p_197

theorem s_M8_rim_p_199 : FcLB (evalCNF [[12, 16], [13, 18], [12, 13, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_200 : FcLB (evalCNF [[9, 17], [13, 18], [12, 13, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_201 : FcLB (evalCNF [[13], [12, 16]]) 2 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_183

theorem s_M8_rim_p_202 : FcLB (evalCNF [[12, 16], [13, 18]]) 3 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_201

theorem s_M8_rim_p_203 : FcLB (evalCNF [[17], [12, 16], [13, 18]]) 4 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_202

theorem s_M8_rim_p_204 : FcLB (evalCNF [[13], [9, 17]]) 2 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_93

theorem s_M8_rim_p_205 : FcLB (evalCNF [[9, 17], [13, 18]]) 3 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_204

theorem s_M8_rim_p_206 : FcLB (evalCNF [[12], [9, 17], [13, 18]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_205

theorem s_M8_rim_p_207 : FcLB (evalCNF [[12], [13, 18]]) 2 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_88

theorem s_M8_rim_p_208 : FcLB (evalCNF [[12], [17], [13, 18]]) 3 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_207

theorem s_M8_rim_p_209 : FcLB (evalCNF [[9, 17], [12, 16], [13, 18], [12, 13, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 9) (v2 := 16) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_199 s_M8_rim_p_200 s_M8_rim_p_203 s_M8_rim_p_206 s_M8_rim_p_208

theorem s_M8_rim_p_210 : FcLB (evalCNF [[9, 17], [12, 16], [13, 18], [9, 10, 18], [12, 13, 17]]) 9 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_198 s_M8_rim_p_209

theorem s_M8_rim_p_211 : FcLB (evalCNF [[9, 17], [12, 16], [9, 10, 18], [12, 13, 17], [13, 14, 18]]) 10 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_210

theorem s_M8_rim_p_212 : FcLB (evalCNF [[9, 10], [9, 17], [10, 15], [14, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_213 : FcLB (evalCNF [[9, 17], [13, 14], [13, 17], [14, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_214 : FcLB (evalCNF [[9, 10], [9, 17], [13, 14], [13, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_215 : FcLB (evalCNF [[10, 15], [13, 14], [13, 17], [14, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_216 : FcLB (evalCNF [[9, 10], [9, 17], [10, 15], [13, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_217 : FcLB (evalCNF [[9, 17], [13, 17]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_M8_rim_p_218 : FcLB (evalCNF [[10], [9, 17], [13, 17]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_217

theorem s_M8_rim_p_219 : FcLB (evalCNF [[10], [14], [9, 17], [13, 17]]) 4 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_218

theorem s_M8_rim_p_220 : FcLB (evalCNF [[9, 10], [10, 15]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_M8_rim_p_221 : FcLB (evalCNF [[17], [9, 10], [10, 15]]) 3 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_220

theorem s_M8_rim_p_222 : FcLB (evalCNF [[14], [17], [9, 10], [10, 15]]) 4 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_221

theorem s_M8_rim_p_223 : FcLB (evalCNF [[13, 14], [13, 17]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_M8_rim_p_224 : FcLB (evalCNF [[15], [13, 14], [13, 17]]) 3 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_223

theorem s_M8_rim_p_225 : FcLB (evalCNF [[9], [15], [13, 14], [13, 17]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_224

theorem s_M8_rim_p_226 : FcLB (evalCNF [[10, 15], [14, 15]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_M8_rim_p_227 : FcLB (evalCNF [[13], [10, 15], [14, 15]]) 3 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_226

theorem s_M8_rim_p_228 : FcLB (evalCNF [[9], [13], [10, 15], [14, 15]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_227

theorem s_M8_rim_p_229 : FcLB (evalCNF [[13, 14], [14, 15]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_M8_rim_p_230 : FcLB (evalCNF [[10], [13, 14], [14, 15]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_229

theorem s_M8_rim_p_231 : FcLB (evalCNF [[10], [17], [13, 14], [14, 15]]) 4 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_230

theorem s_M8_rim_p_232 : FcLB (evalCNF [[9, 10], [9, 17], [10, 15], [13, 14], [13, 17], [14, 15]]) 8 :=
  have hn : isNormCNF [[9, 10], [9, 17], [10, 15], [13, 14], [13, 17], [14, 15]] = true := rfl
  have hr0_9 : restrictCNF [[9, 10], [9, 17], [10, 15], [13, 14], [13, 17], [14, 15]] 9 false = [[10], [17], [13, 14], [14, 15]] := rfl
  have hn0_9 : isNormCNF [[10], [17], [13, 14], [14, 15]] = true := rfl
  have hr1_9 : restrictCNF [[9, 10], [9, 17], [10, 15], [13, 14], [13, 17], [14, 15]] 9 true = [[10, 15], [13, 14], [13, 17], [14, 15]] := rfl
  have hn1_9 : isNormCNF [[10, 15], [13, 14], [13, 17], [14, 15]] = true := rfl
  have hr0_10 : restrictCNF [[9, 10], [9, 17], [10, 15], [13, 14], [13, 17], [14, 15]] 10 false = [[9], [15], [13, 14], [13, 17]] := rfl
  have hn0_10 : isNormCNF [[9], [15], [13, 14], [13, 17]] = true := rfl
  have hr1_10 : restrictCNF [[9, 10], [9, 17], [10, 15], [13, 14], [13, 17], [14, 15]] 10 true = [[9, 17], [13, 14], [13, 17], [14, 15]] := rfl
  have hn1_10 : isNormCNF [[9, 17], [13, 14], [13, 17], [14, 15]] = true := rfl
  have hr0_13 : restrictCNF [[9, 10], [9, 17], [10, 15], [13, 14], [13, 17], [14, 15]] 13 false = [[14], [17], [9, 10], [10, 15]] := rfl
  have hn0_13 : isNormCNF [[14], [17], [9, 10], [10, 15]] = true := rfl
  have hr1_13 : restrictCNF [[9, 10], [9, 17], [10, 15], [13, 14], [13, 17], [14, 15]] 13 true = [[9, 10], [9, 17], [10, 15], [14, 15]] := rfl
  have hr0_14 : restrictCNF [[9, 10], [9, 17], [10, 15], [13, 14], [13, 17], [14, 15]] 14 false = [[13], [15], [9, 10], [9, 17]] := rfl
  have hn0_14 : isNormCNF [[13], [15], [9, 10], [9, 17]] = true := rfl
  have hr1_14 : restrictCNF [[9, 10], [9, 17], [10, 15], [13, 14], [13, 17], [14, 15]] 14 true = [[9, 10], [9, 17], [10, 15], [13, 17]] := rfl
  have hn1_14 : isNormCNF [[9, 10], [9, 17], [10, 15], [13, 17]] = true := rfl
  have hr0_15 : restrictCNF [[9, 10], [9, 17], [10, 15], [13, 14], [13, 17], [14, 15]] 15 false = [[10], [14], [9, 17], [13, 17]] := rfl
  have hn0_15 : isNormCNF [[10], [14], [9, 17], [13, 17]] = true := rfl
  have hr1_15 : restrictCNF [[9, 10], [9, 17], [10, 15], [13, 14], [13, 17], [14, 15]] 15 true = [[9, 10], [9, 17], [13, 14], [13, 17]] := rfl
  have hn1_15 : isNormCNF [[9, 10], [9, 17], [13, 14], [13, 17]] = true := rfl
  have hr0_17 : restrictCNF [[9, 10], [9, 17], [10, 15], [13, 14], [13, 17], [14, 15]] 17 false = [[9], [13], [10, 15], [14, 15]] := rfl
  have hn0_17 : isNormCNF [[9], [13], [10, 15], [14, 15]] = true := rfl
  have hr1_17 : restrictCNF [[9, 10], [9, 17], [10, 15], [13, 14], [13, 17], [14, 15]] 17 true = [[9, 10], [10, 15], [13, 14], [14, 15]] := rfl
  have hn1_17 : isNormCNF [[9, 10], [10, 15], [13, 14], [14, 15]] = true := rfl
  cnf_first_gate (vs := [9, 10, 13, 14, 15, 17]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_225 rfl (le_of_ble rfl) s_M8_rim_p_213) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_213) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_215) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_213)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_222 rfl (le_of_ble rfl) s_M8_rim_p_212) (fg_km2_d2 hn hn0_9 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_212) (fg_km1_d2 hn hn0_13 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_215) (fg_km2_d2 hn hn1_9 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_212)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_231 rfl (le_of_ble rfl) s_M8_rim_p_215) (fg_km2_d2 hn hn0_9 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_216) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_215) (fg_km1_d2 hn hn1_14 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_215)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_219 rfl (le_of_ble rfl) s_M8_rim_p_214) (fg_km2_d2 hn hn0_9 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_214) (fg_km1_d2 hn hn0_15 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_215) (fg_km2_d2 hn hn1_9 hr1_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_214)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_9 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_231 rfl (le_of_ble rfl) s_M8_rim_p_215) (fg_km2_d2 hn hn0_9 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_32) (fg_km1_d2 hn hn0_17 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_215) (fg_km1_d2 hn hn1_17 hr1_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_215)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_222 rfl (le_of_ble rfl) s_M8_rim_p_212) (fg_km2_d2 hn hn0_10 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_212) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_213) (fg_km2_d2 hn hn1_10 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_212)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_225 rfl (le_of_ble rfl) s_M8_rim_p_213) (fg_km2_d2 hn hn0_10 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_216) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_213) (fg_km1_d2 hn hn1_14 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_213)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_10 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_225 rfl (le_of_ble rfl) s_M8_rim_p_213) (fg_km2_d2 hn hn0_10 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_214) (fg_km1_d2 hn hn0_15 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_213) (fg_km1_d2 hn hn1_15 hr1_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_213)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_10 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_225 rfl (le_of_ble rfl) s_M8_rim_p_213) (fg_km2_d2 hn hn0_10 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_32) (fg_km1_d2 hn hn0_17 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_213) (fg_km1_d2 hn hn1_17 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_213)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_222 rfl (le_of_ble rfl) s_M8_rim_p_212) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_216) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_212) (fg_km1_d2 hn hn1_14 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_212)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_13 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_222 rfl (le_of_ble rfl) s_M8_rim_p_212) (fg_km2_d2 hn hn0_13 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_214) (fg_km1_d2 hn hn0_15 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_212) (fg_km1_d2 hn hn1_15 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_212)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_13 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_222 rfl (le_of_ble rfl) s_M8_rim_p_212) (fg_km2_d2 hn hn0_13 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_32) (fg_km1_d2 hn hn0_17 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_212) (fg_km1_d2 hn hn1_17 hr1_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_212)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_14 hr0_14 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_219 rfl (le_of_ble rfl) s_M8_rim_p_214) (fg_km2_d2 hn hn0_14 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_214) (fg_km1_d2 hn hn0_15 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_216) (fg_km2_d2 hn hn1_14 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_214)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_14 hr0_14 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_228 rfl (le_of_ble rfl) s_M8_rim_p_32) (fg_km2_d2 hn hn0_14 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_32) (fg_km1_d2 hn hn0_17 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_216) (fg_km2_d2 hn hn1_14 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_32)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_15 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_219 rfl (le_of_ble rfl) s_M8_rim_p_214) (fg_km2_d2 hn hn0_15 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_32) (fg_km1_d2 hn hn0_17 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_214) (fg_km1_d2 hn hn1_17 hr1_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_214)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_M8_rim_p_233 : FcLB (evalCNF [[9, 17], [10, 15], [13, 17], [14, 15], [9, 10, 18], [13, 14, 18]]) 9 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_232

theorem s_M8_rim_p_234 : FcLB (evalCNF [[16], [9, 17], [10, 15], [13, 17], [14, 15], [9, 10, 18], [13, 14, 18]]) 10 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_233

theorem s_M8_rim_p_235 : FcLB (evalCNF [[9, 17], [12, 16], [12, 17]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_236 : FcLB (evalCNF [[10], [9, 17], [12, 16], [12, 17]]) 5 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_235

theorem s_M8_rim_p_237 : FcLB (evalCNF [[9, 10], [9, 17], [12, 16], [12, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_238 : FcLB (evalCNF [[9, 10], [9, 17], [10, 15], [12, 16], [12, 17]]) 7 :=
  cnf_split2 (v := 15) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_236 s_M8_rim_p_237

theorem s_M8_rim_p_239 : FcLB (evalCNF [[9, 17], [10, 15], [12, 16], [12, 17], [9, 10, 18]]) 8 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_238

theorem s_M8_rim_p_240 : FcLB (evalCNF [[9, 17], [10, 15], [12, 16], [9, 10, 18], [12, 13, 17]]) 9 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_239

theorem s_M8_rim_p_241 : FcLB (evalCNF [[10, 15], [10, 18], [14, 15], [13, 14, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_242 : FcLB (evalCNF [[10, 15], [14, 15], [14, 18]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_243 : FcLB (evalCNF [[10, 15], [14, 15], [13, 14, 18]]) 5 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_242

theorem s_M8_rim_p_244 : FcLB (evalCNF [[10, 15], [14, 15], [9, 10, 18], [13, 14, 18]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_241 s_M8_rim_p_243

theorem s_M8_rim_p_245 : FcLB (evalCNF [[16], [10, 15], [14, 15], [9, 10, 18], [13, 14, 18]]) 8 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_244

theorem s_M8_rim_p_246 : FcLB (evalCNF [[10, 15], [12, 16], [14, 15], [9, 10, 18], [13, 14, 18]]) 9 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_245

theorem s_M8_rim_p_247 : FcLB (evalCNF [[10, 15], [13, 14], [14, 15]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_248 : FcLB (evalCNF [[12], [10, 15], [13, 14], [14, 15]]) 5 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_247

theorem s_M8_rim_p_249 : FcLB (evalCNF [[10, 15], [12, 13], [13, 14], [14, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

end FcKernel.Certs
