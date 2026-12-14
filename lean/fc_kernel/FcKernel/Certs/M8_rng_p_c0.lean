import FcKernel.CertHelpers

namespace FcKernel.Certs

theorem s_M8_rng_p_0 : FcLB (evalCNF [[8, 15], [10, 18], [15, 18]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1 : FcLB (evalCNF [[17], [8, 15], [10, 18], [15, 18]]) 5 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_0

theorem s_M8_rng_p_2 : FcLB (evalCNF [[8, 15], [10, 17], [10, 18], [15, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_3 : FcLB (evalCNF [[8, 15], [10, 17], [10, 18], [13, 17], [15, 18]]) 7 :=
  cnf_split2 (v := 13) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_1 s_M8_rng_p_2

theorem s_M8_rng_p_4 : FcLB (evalCNF [[8, 15], [8, 16], [13, 16]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_5 : FcLB (evalCNF [[17], [8, 15], [8, 16], [13, 16]]) 5 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_4

theorem s_M8_rng_p_6 : FcLB (evalCNF [[8, 15], [8, 16], [13, 16], [13, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_7 : FcLB (evalCNF [[8, 15], [8, 16], [10, 17], [13, 16], [13, 17]]) 7 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_5 s_M8_rng_p_6

theorem s_M8_rng_p_8 : FcLB (evalCNF [[10, 17], [13, 16], [13, 17]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_9 : FcLB (evalCNF [[18], [10, 17], [13, 16], [13, 17]]) 5 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_8

theorem s_M8_rng_p_10 : FcLB (evalCNF [[10, 17], [10, 18], [13, 16], [13, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_11 : FcLB (evalCNF [[10, 17], [10, 18], [13, 16], [13, 17], [15, 18]]) 7 :=
  cnf_split2 (v := 15) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_9 s_M8_rng_p_10

theorem s_M8_rng_p_12 : FcLB (evalCNF [[8, 15], [8, 16], [15, 18]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_13 : FcLB (evalCNF [[10], [8, 15], [8, 16], [15, 18]]) 5 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_12

theorem s_M8_rng_p_14 : FcLB (evalCNF [[8, 15], [8, 16], [10, 18], [15, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_15 : FcLB (evalCNF [[8, 15], [8, 16], [10, 17], [10, 18], [15, 18]]) 7 :=
  cnf_split2 (v := 17) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_13 s_M8_rng_p_14

theorem s_M8_rng_p_16 : FcLB (evalCNF [[8, 16], [13, 16], [13, 17]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_17 : FcLB (evalCNF [[10], [8, 16], [13, 16], [13, 17]]) 5 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_16

theorem s_M8_rng_p_18 : FcLB (evalCNF [[8, 16], [10, 17], [13, 16], [13, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_19 : FcLB (evalCNF [[8, 16], [10, 17], [10, 18], [13, 16], [13, 17]]) 7 :=
  cnf_split2 (v := 18) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_17 s_M8_rng_p_18

theorem s_M8_rng_p_20 : FcLB (evalCNF [[8, 16], [13, 16], [13, 17]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_21 : FcLB (evalCNF [[15], [8, 16], [13, 16], [13, 17]]) 5 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_20

theorem s_M8_rng_p_22 : FcLB (evalCNF [[8, 15], [8, 16], [13, 16], [13, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_23 : FcLB (evalCNF [[8, 15], [8, 16], [13, 16], [13, 17], [15, 18]]) 7 :=
  cnf_split2 (v := 18) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_21 s_M8_rng_p_22

theorem s_M8_rng_p_24 : FcLB (evalCNF [[8, 15], [10, 18], [15, 18]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_25 : FcLB (evalCNF [[16], [8, 15], [10, 18], [15, 18]]) 5 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_24

theorem s_M8_rng_p_26 : FcLB (evalCNF [[8, 15], [8, 16], [10, 18], [15, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_27 : FcLB (evalCNF [[8, 15], [8, 16], [10, 18], [13, 16], [15, 18]]) 7 :=
  cnf_split2 (v := 13) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_25 s_M8_rng_p_26

theorem s_M8_rng_p_28 : FcLB (evalCNF [[18], [8, 15], [8, 16], [13, 16]]) 5 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_4

theorem s_M8_rng_p_29 : FcLB (evalCNF [[17], [18], [8, 15], [8, 16], [13, 16]]) 6 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_28

theorem s_M8_rng_p_30 : FcLB (evalCNF [[10], [8, 16], [13, 16], [13, 17]]) 5 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_20

theorem s_M8_rng_p_31 : FcLB (evalCNF [[10], [15], [8, 16], [13, 16], [13, 17]]) 6 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_30

theorem s_M8_rng_p_32 : FcLB (evalCNF [[10, 17], [10, 18], [13, 17]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_33 : FcLB (evalCNF [[16], [10, 17], [10, 18], [13, 17]]) 5 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_32

theorem s_M8_rng_p_34 : FcLB (evalCNF [[15], [16], [10, 17], [10, 18], [13, 17]]) 6 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_33

theorem s_M8_rng_p_35 : FcLB (evalCNF [[16], [17], [8, 15], [10, 18], [15, 18]]) 6 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_25

theorem s_M8_rng_p_36 : FcLB (evalCNF [[8], [18], [10, 17], [13, 16], [13, 17]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_9

theorem s_M8_rng_p_37 : FcLB (evalCNF [[10, 17], [10, 18], [15, 18]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_38 : FcLB (evalCNF [[13], [10, 17], [10, 18], [15, 18]]) 5 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_37

theorem s_M8_rng_p_39 : FcLB (evalCNF [[8], [13], [10, 17], [10, 18], [15, 18]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_38

theorem s_M8_rng_p_40 : FcLB (evalCNF [[8, 15], [8, 16], [10, 17], [10, 18], [13, 16], [13, 17], [15, 18]]) 10 :=
  have hn : isNormCNF [[8, 15], [8, 16], [10, 17], [10, 18], [13, 16], [13, 17], [15, 18]] = true := rfl
  have hr0_8 : restrictCNF [[8, 15], [8, 16], [10, 17], [10, 18], [13, 16], [13, 17], [15, 18]] 8 false = [[15], [16], [10, 17], [10, 18], [13, 17]] := rfl
  have hn0_8 : isNormCNF [[15], [16], [10, 17], [10, 18], [13, 17]] = true := rfl
  have hr1_8 : restrictCNF [[8, 15], [8, 16], [10, 17], [10, 18], [13, 16], [13, 17], [15, 18]] 8 true = [[10, 17], [10, 18], [13, 16], [13, 17], [15, 18]] := rfl
  have hn1_8 : isNormCNF [[10, 17], [10, 18], [13, 16], [13, 17], [15, 18]] = true := rfl
  have hr0_10 : restrictCNF [[8, 15], [8, 16], [10, 17], [10, 18], [13, 16], [13, 17], [15, 18]] 10 false = [[17], [18], [8, 15], [8, 16], [13, 16]] := rfl
  have hn0_10 : isNormCNF [[17], [18], [8, 15], [8, 16], [13, 16]] = true := rfl
  have hr1_10 : restrictCNF [[8, 15], [8, 16], [10, 17], [10, 18], [13, 16], [13, 17], [15, 18]] 10 true = [[8, 15], [8, 16], [13, 16], [13, 17], [15, 18]] := rfl
  have hn1_10 : isNormCNF [[8, 15], [8, 16], [13, 16], [13, 17], [15, 18]] = true := rfl
  have hr0_13 : restrictCNF [[8, 15], [8, 16], [10, 17], [10, 18], [13, 16], [13, 17], [15, 18]] 13 false = [[16], [17], [8, 15], [10, 18], [15, 18]] := rfl
  have hn0_13 : isNormCNF [[16], [17], [8, 15], [10, 18], [15, 18]] = true := rfl
  have hr1_13 : restrictCNF [[8, 15], [8, 16], [10, 17], [10, 18], [13, 16], [13, 17], [15, 18]] 13 true = [[8, 15], [8, 16], [10, 17], [10, 18], [15, 18]] := rfl
  have hr0_15 : restrictCNF [[8, 15], [8, 16], [10, 17], [10, 18], [13, 16], [13, 17], [15, 18]] 15 false = [[8], [18], [10, 17], [13, 16], [13, 17]] := rfl
  have hn0_15 : isNormCNF [[8], [18], [10, 17], [13, 16], [13, 17]] = true := rfl
  have hr1_15 : restrictCNF [[8, 15], [8, 16], [10, 17], [10, 18], [13, 16], [13, 17], [15, 18]] 15 true = [[8, 16], [10, 17], [10, 18], [13, 16], [13, 17]] := rfl
  have hn1_15 : isNormCNF [[8, 16], [10, 17], [10, 18], [13, 16], [13, 17]] = true := rfl
  have hr0_16 : restrictCNF [[8, 15], [8, 16], [10, 17], [10, 18], [13, 16], [13, 17], [15, 18]] 16 false = [[8], [13], [10, 17], [10, 18], [15, 18]] := rfl
  have hn0_16 : isNormCNF [[8], [13], [10, 17], [10, 18], [15, 18]] = true := rfl
  have hr1_16 : restrictCNF [[8, 15], [8, 16], [10, 17], [10, 18], [13, 16], [13, 17], [15, 18]] 16 true = [[8, 15], [10, 17], [10, 18], [13, 17], [15, 18]] := rfl
  have hn1_16 : isNormCNF [[8, 15], [10, 17], [10, 18], [13, 17], [15, 18]] = true := rfl
  have hr0_17 : restrictCNF [[8, 15], [8, 16], [10, 17], [10, 18], [13, 16], [13, 17], [15, 18]] 17 false = [[10], [13], [8, 15], [8, 16], [15, 18]] := rfl
  have hn0_17 : isNormCNF [[10], [13], [8, 15], [8, 16], [15, 18]] = true := rfl
  have hr1_17 : restrictCNF [[8, 15], [8, 16], [10, 17], [10, 18], [13, 16], [13, 17], [15, 18]] 17 true = [[8, 15], [8, 16], [10, 18], [13, 16], [15, 18]] := rfl
  have hn1_17 : isNormCNF [[8, 15], [8, 16], [10, 18], [13, 16], [15, 18]] = true := rfl
  have hr0_18 : restrictCNF [[8, 15], [8, 16], [10, 17], [10, 18], [13, 16], [13, 17], [15, 18]] 18 false = [[10], [15], [8, 16], [13, 16], [13, 17]] := rfl
  have hn0_18 : isNormCNF [[10], [15], [8, 16], [13, 16], [13, 17]] = true := rfl
  have hr1_18 : restrictCNF [[8, 15], [8, 16], [10, 17], [10, 18], [13, 16], [13, 17], [15, 18]] 18 true = [[8, 15], [8, 16], [10, 17], [13, 16], [13, 17]] := rfl
  have hn1_18 : isNormCNF [[8, 15], [8, 16], [10, 17], [13, 16], [13, 17]] = true := rfl
  cnf_first_gate (vs := [8, 10, 13, 15, 16, 17, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_34 rfl (le_of_ble rfl) s_M8_rng_p_11) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_23) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_11) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_11)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_35 rfl (le_of_ble rfl) s_M8_rng_p_15) (fg_km2_d2 hn hn0_8 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_15) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_11) (fg_km2_d2 hn hn1_8 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_15)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_8 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_34 rfl (le_of_ble rfl) s_M8_rng_p_11) (fg_km2_d2 hn hn0_8 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_19) (fg_km1_d2 hn hn0_15 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_11) (fg_km1_d2 hn hn1_15 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_11)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_8 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_34 rfl (le_of_ble rfl) s_M8_rng_p_11) (fg_km2_d2 hn hn0_8 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_3) (fg_km1_d2 hn hn0_16 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_11) (fg_km1_d2 hn hn1_16 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_11)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_8 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_34 rfl (le_of_ble rfl) s_M8_rng_p_11) (fg_km2_d2 hn hn0_8 hr0_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_27) (fg_km1_d2 hn hn0_17 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_11) (fg_km1_d2 hn hn1_17 hr1_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_11)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_31 rfl (le_of_ble rfl) s_M8_rng_p_7) (fg_km2_d2 hn hn0_8 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_7) (fg_km1_d2 hn hn0_18 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_11) (fg_km2_d2 hn hn1_8 hr1_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_7)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_35 rfl (le_of_ble rfl) s_M8_rng_p_15) (fg_km2_d2 hn hn0_10 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_15) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_23) (fg_km2_d2 hn hn1_10 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_15)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_10 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_29 rfl (le_of_ble rfl) s_M8_rng_p_23) (fg_km2_d2 hn hn0_10 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_19) (fg_km1_d2 hn hn0_15 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_23) (fg_km1_d2 hn hn1_15 hr1_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_23)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_39 rfl (le_of_ble rfl) s_M8_rng_p_3) (fg_km2_d2 hn hn0_10 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_3) (fg_km1_d2 hn hn0_16 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_23) (fg_km2_d2 hn hn1_10 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_3)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_10 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_29 rfl (le_of_ble rfl) s_M8_rng_p_23) (fg_km2_d2 hn hn0_10 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_27) (fg_km1_d2 hn hn0_17 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_23) (fg_km1_d2 hn hn1_17 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_23)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_31 rfl (le_of_ble rfl) s_M8_rng_p_7) (fg_km2_d2 hn hn0_10 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_7) (fg_km1_d2 hn hn0_18 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_23) (fg_km2_d2 hn hn1_10 hr1_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_7)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_13 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_35 rfl (le_of_ble rfl) s_M8_rng_p_15) (fg_km2_d2 hn hn0_13 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_19) (fg_km1_d2 hn hn0_15 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_15) (fg_km1_d2 hn hn1_15 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_15)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_35 rfl (le_of_ble rfl) s_M8_rng_p_15) (fg_km2_d2 hn hn0_13 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_3) (fg_km1_d2 hn hn0_16 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_15) (fg_km1_d2 hn hn1_16 hr1_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_15)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_13 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_35 rfl (le_of_ble rfl) s_M8_rng_p_15) (fg_km2_d2 hn hn0_13 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_27) (fg_km1_d2 hn hn0_17 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_15) (fg_km1_d2 hn hn1_17 hr1_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_15)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_13 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_35 rfl (le_of_ble rfl) s_M8_rng_p_15) (fg_km2_d2 hn hn0_13 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_7) (fg_km1_d2 hn hn0_18 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_15) (fg_km1_d2 hn hn1_18 hr1_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_15)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_15 hr0_15 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_39 rfl (le_of_ble rfl) s_M8_rng_p_3) (fg_km2_d2 hn hn0_15 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_3) (fg_km1_d2 hn hn0_16 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_19) (fg_km2_d2 hn hn1_15 hr1_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_3)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_15 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_36 rfl (le_of_ble rfl) s_M8_rng_p_19) (fg_km2_d2 hn hn0_15 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_27) (fg_km1_d2 hn hn0_17 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_19) (fg_km1_d2 hn hn1_17 hr1_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_19)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_15 hr0_15 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_31 rfl (le_of_ble rfl) s_M8_rng_p_7) (fg_km2_d2 hn hn0_15 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_7) (fg_km1_d2 hn hn0_18 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_19) (fg_km2_d2 hn hn1_15 hr1_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_7)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_16 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_39 rfl (le_of_ble rfl) s_M8_rng_p_3) (fg_km2_d2 hn hn0_16 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_27) (fg_km1_d2 hn hn0_17 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_3) (fg_km1_d2 hn hn1_17 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_3)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_16 hr0_16 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_31 rfl (le_of_ble rfl) s_M8_rng_p_7) (fg_km2_d2 hn hn0_16 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_7) (fg_km1_d2 hn hn0_18 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_3) (fg_km2_d2 hn hn1_16 hr1_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_7)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_17 hr0_17 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_31 rfl (le_of_ble rfl) s_M8_rng_p_7) (fg_km2_d2 hn hn0_17 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_7) (fg_km1_d2 hn hn0_18 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_27) (fg_km2_d2 hn hn1_17 hr1_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_7)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rng_p_41 : FcLB (evalCNF [[8, 15], [8, 16], [10, 17], [10, 18], [13, 16], [13, 14, 17], [14, 15, 18]]) 11 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_40

theorem s_M8_rng_p_42 : FcLB (evalCNF [[8, 15], [10, 18], [13, 16], [8, 9, 16], [9, 10, 17], [13, 14, 17], [14, 15, 18]]) 12 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_41

theorem s_M8_rng_p_43 : FcLB (evalCNF [[8, 9], [8, 15], [14, 17], [14, 15, 18]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_44 : FcLB (evalCNF [[10, 17], [10, 18], [14, 17], [14, 15, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_45 : FcLB (evalCNF [[10, 18], [14, 17], [14, 15, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_46 : FcLB (evalCNF [[10, 18], [14, 17], [9, 10, 17], [14, 15, 18]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_44 s_M8_rng_p_45

theorem s_M8_rng_p_47 : FcLB (evalCNF [[8, 9], [8, 15], [10, 18], [14, 15, 18]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_48 : FcLB (evalCNF [[8, 9], [8, 15], [14, 17], [9, 10, 17]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_49 : FcLB (evalCNF [[8, 15], [14, 17], [14, 15, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_50 : FcLB (evalCNF [[8, 15], [10, 18], [14, 15, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_51 : FcLB (evalCNF [[14]]) 0 :=
  cnf_triv [[14]]

theorem s_M8_rng_p_52 : FcLB (evalCNF [[14, 17]]) 1 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_51

theorem s_M8_rng_p_53 : FcLB (evalCNF [[15], [14, 17]]) 2 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_52

theorem s_M8_rng_p_54 : FcLB (evalCNF [[8, 15], [14, 17]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_53

theorem s_M8_rng_p_55 : FcLB (evalCNF [[18], [8, 15], [14, 17]]) 4 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_54

theorem s_M8_rng_p_56 : FcLB (evalCNF [[10]]) 0 :=
  cnf_triv [[10]]

theorem s_M8_rng_p_57 : FcLB (evalCNF [[10, 18]]) 1 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_56

theorem s_M8_rng_p_58 : FcLB (evalCNF [[15], [10, 18]]) 2 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_57

theorem s_M8_rng_p_59 : FcLB (evalCNF [[8, 15], [10, 18]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_58

theorem s_M8_rng_p_60 : FcLB (evalCNF [[14], [8, 15], [10, 18]]) 4 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_59

theorem s_M8_rng_p_61 : FcLB (evalCNF [[15]]) 0 :=
  cnf_triv [[15]]

theorem s_M8_rng_p_62 : FcLB (evalCNF [[8, 15]]) 1 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_61

theorem s_M8_rng_p_63 : FcLB (evalCNF [[14], [8, 15]]) 2 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_62

theorem s_M8_rng_p_64 : FcLB (evalCNF [[14], [18], [8, 15]]) 3 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_63

theorem s_M8_rng_p_65 : FcLB (evalCNF [[8, 15], [10, 18], [14, 17], [14, 15, 18]]) 7 :=
  cnf_f1_pair_cc (v1 := 10) (v2 := 17) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_49 s_M8_rng_p_50 s_M8_rng_p_55 s_M8_rng_p_60 s_M8_rng_p_64

theorem s_M8_rng_p_66 : FcLB (evalCNF [[8, 9], [8, 15], [10, 18], [9, 10, 17]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_67 : FcLB (evalCNF [[8, 9], [8, 15], [9, 10], [10, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_68 : FcLB (evalCNF [[14], [8, 9], [8, 15], [9, 10], [10, 18]]) 6 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_67

theorem s_M8_rng_p_69 : FcLB (evalCNF [[8, 9], [8, 15], [9, 17], [14, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_70 : FcLB (evalCNF [[18], [8, 9], [8, 15], [9, 17], [14, 17]]) 6 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_69

theorem s_M8_rng_p_71 : FcLB (evalCNF [[10, 17], [10, 18], [14, 17], [14, 15, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_72 : FcLB (evalCNF [[8], [10, 17], [10, 18], [14, 17], [14, 15, 18]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_71

theorem s_M8_rng_p_73 : FcLB (evalCNF [[8, 9], [8, 15], [10, 18], [15, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_74 : FcLB (evalCNF [[17], [8, 9], [8, 15], [10, 18], [15, 18]]) 6 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_73

theorem s_M8_rng_p_75 : FcLB (evalCNF [[8, 9], [8, 15], [14, 15], [14, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_76 : FcLB (evalCNF [[10], [8, 9], [8, 15], [14, 15], [14, 17]]) 6 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_75

theorem s_M8_rng_p_77 : FcLB (evalCNF [[8, 9], [10, 18], [9, 10, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_78 : FcLB (evalCNF [[10, 18], [14, 17], [9, 10, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_79 : FcLB (evalCNF [[9]]) 0 :=
  cnf_triv [[9]]

theorem s_M8_rng_p_80 : FcLB (evalCNF [[8, 9]]) 1 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_79

theorem s_M8_rng_p_81 : FcLB (evalCNF [[10], [8, 9]]) 2 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_80

theorem s_M8_rng_p_82 : FcLB (evalCNF [[8, 9], [10, 18]]) 3 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_81

theorem s_M8_rng_p_83 : FcLB (evalCNF [[17], [8, 9], [10, 18]]) 4 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_82

theorem s_M8_rng_p_84 : FcLB (evalCNF [[10], [14, 17]]) 2 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_52

theorem s_M8_rng_p_85 : FcLB (evalCNF [[10, 18], [14, 17]]) 3 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_84

theorem s_M8_rng_p_86 : FcLB (evalCNF [[9], [10, 18], [14, 17]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_85

theorem s_M8_rng_p_87 : FcLB (evalCNF [[9], [10, 18]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_57

theorem s_M8_rng_p_88 : FcLB (evalCNF [[9], [17], [10, 18]]) 3 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_87

theorem s_M8_rng_p_89 : FcLB (evalCNF [[8, 9], [10, 18], [14, 17], [9, 10, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 14) (v2 := 8) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_77 s_M8_rng_p_78 s_M8_rng_p_83 s_M8_rng_p_86 s_M8_rng_p_88

theorem s_M8_rng_p_90 : FcLB (evalCNF [[10, 18], [14, 17], [14, 18], [9, 10, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_91 : FcLB (evalCNF [[8], [10, 18], [14, 17], [14, 18], [9, 10, 17]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_90

theorem s_M8_rng_p_92 : FcLB (evalCNF [[8, 9], [8, 15], [10, 18], [14, 17], [9, 10, 17], [14, 15, 18]]) 9 :=
  have hn : isNormCNF [[8, 9], [8, 15], [10, 18], [14, 17], [9, 10, 17], [14, 15, 18]] = true := rfl
  have hr0_8 : restrictCNF [[8, 9], [8, 15], [10, 18], [14, 17], [9, 10, 17], [14, 15, 18]] 8 false = [[9], [15], [10, 18], [14, 17]] := rfl
  have hn0_8 : isNormCNF [[9], [15], [10, 18], [14, 17]] = true := rfl
  have hr1_8 : restrictCNF [[8, 9], [8, 15], [10, 18], [14, 17], [9, 10, 17], [14, 15, 18]] 8 true = [[10, 18], [14, 17], [9, 10, 17], [14, 15, 18]] := rfl
  have hn1_8 : isNormCNF [[10, 18], [14, 17], [9, 10, 17], [14, 15, 18]] = true := rfl
  have hr0_9 : restrictCNF [[8, 9], [8, 15], [10, 18], [14, 17], [9, 10, 17], [14, 15, 18]] 9 false = [[8], [10, 17], [10, 18], [14, 17], [14, 15, 18]] := rfl
  have hn0_9 : isNormCNF [[8], [10, 17], [10, 18], [14, 17], [14, 15, 18]] = true := rfl
  have hr1_9 : restrictCNF [[8, 9], [8, 15], [10, 18], [14, 17], [9, 10, 17], [14, 15, 18]] 9 true = [[8, 15], [10, 18], [14, 17], [14, 15, 18]] := rfl
  have hn1_9 : isNormCNF [[8, 15], [10, 18], [14, 17], [14, 15, 18]] = true := rfl
  have hr0_10 : restrictCNF [[8, 9], [8, 15], [10, 18], [14, 17], [9, 10, 17], [14, 15, 18]] 10 false = [[18], [8, 9], [8, 15], [9, 17], [14, 17]] := rfl
  have hn0_10 : isNormCNF [[18], [8, 9], [8, 15], [9, 17], [14, 17]] = true := rfl
  have hr1_10 : restrictCNF [[8, 9], [8, 15], [10, 18], [14, 17], [9, 10, 17], [14, 15, 18]] 10 true = [[8, 9], [8, 15], [14, 17], [14, 15, 18]] := rfl
  have hn1_10 : isNormCNF [[8, 9], [8, 15], [14, 17], [14, 15, 18]] = true := rfl
  have hr0_14 : restrictCNF [[8, 9], [8, 15], [10, 18], [14, 17], [9, 10, 17], [14, 15, 18]] 14 false = [[17], [8, 9], [8, 15], [10, 18], [15, 18]] := rfl
  have hn0_14 : isNormCNF [[17], [8, 9], [8, 15], [10, 18], [15, 18]] = true := rfl
  have hr1_14 : restrictCNF [[8, 9], [8, 15], [10, 18], [14, 17], [9, 10, 17], [14, 15, 18]] 14 true = [[8, 9], [8, 15], [10, 18], [9, 10, 17]] := rfl
  have hn1_14 : isNormCNF [[8, 9], [8, 15], [10, 18], [9, 10, 17]] = true := rfl
  have hr0_15 : restrictCNF [[8, 9], [8, 15], [10, 18], [14, 17], [9, 10, 17], [14, 15, 18]] 15 false = [[8], [10, 18], [14, 17], [14, 18], [9, 10, 17]] := rfl
  have hn0_15 : isNormCNF [[8], [10, 18], [14, 17], [14, 18], [9, 10, 17]] = true := rfl
  have hr1_15 : restrictCNF [[8, 9], [8, 15], [10, 18], [14, 17], [9, 10, 17], [14, 15, 18]] 15 true = [[8, 9], [10, 18], [14, 17], [9, 10, 17]] := rfl
  have hn1_15 : isNormCNF [[8, 9], [10, 18], [14, 17], [9, 10, 17]] = true := rfl
  have hr0_17 : restrictCNF [[8, 9], [8, 15], [10, 18], [14, 17], [9, 10, 17], [14, 15, 18]] 17 false = [[14], [8, 9], [8, 15], [9, 10], [10, 18]] := rfl
  have hn0_17 : isNormCNF [[14], [8, 9], [8, 15], [9, 10], [10, 18]] = true := rfl
  have hr1_17 : restrictCNF [[8, 9], [8, 15], [10, 18], [14, 17], [9, 10, 17], [14, 15, 18]] 17 true = [[8, 9], [8, 15], [10, 18], [14, 15, 18]] := rfl
  have hn1_17 : isNormCNF [[8, 9], [8, 15], [10, 18], [14, 15, 18]] = true := rfl
  have hr0_18 : restrictCNF [[8, 9], [8, 15], [10, 18], [14, 17], [9, 10, 17], [14, 15, 18]] 18 false = [[10], [8, 9], [8, 15], [14, 15], [14, 17]] := rfl
  have hr1_18 : restrictCNF [[8, 9], [8, 15], [10, 18], [14, 17], [9, 10, 17], [14, 15, 18]] 18 true = [[8, 9], [8, 15], [14, 17], [9, 10, 17]] := rfl
  cnf_first_gate (vs := [8, 9, 10, 14, 15, 17, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_72) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_65) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_46) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_46)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_70) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_43) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_46) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_46)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_74) (fg_km2_d2 hn hn0_8 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_66) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_46) (fg_km1_d2 hn hn1_14 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_46)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_91) (fg_km2_d2 hn hn0_8 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_89) (fg_km1_d2 hn hn0_15 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_46) (fg_km1_d2 hn hn1_15 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_46)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_68) (fg_km2_d2 hn hn0_8 hr0_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_47) (fg_km1_d2 hn hn0_17 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_46) (fg_km1_d2 hn hn1_17 hr1_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_46)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_76) (fg_km2_d2 hn hn0_8 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_48) (fg_km2_d2 hn hn1_8 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_76) (fg_km2_d2 hn hn1_8 hr1_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_48)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_70) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_43) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_70) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_43)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_74) (fg_km2_d2 hn hn0_9 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_66) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_74) (fg_km2_d2 hn hn1_9 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_66)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_72) (fg_km1_d2 hn hn1_15 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_72) (fg_km1_d2 hn hn0_15 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_65) (fg_km1_d2 hn hn1_15 hr1_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_65)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_68) (fg_km2_d2 hn hn0_9 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_47) (fg_km2_d2 hn hn1_9 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_68) (fg_km2_d2 hn hn1_9 hr1_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_47)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_76) (fg_km2_d2 hn hn0_9 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_48) (fg_km2_d2 hn hn1_9 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_76) (fg_km2_d2 hn hn1_9 hr1_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_48)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_70) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_70) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_43) (fg_km1_d2 hn hn1_14 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_43)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_70) (fg_km1_d2 hn hn1_15 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_70) (fg_km1_d2 hn hn0_15 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_43) (fg_km1_d2 hn hn1_15 hr1_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_43)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_68) (fg_km2_d2 hn hn0_10 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_47) (fg_km2_d2 hn hn1_10 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_68) (fg_km2_d2 hn hn1_10 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_47)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_76) (fg_km2_d2 hn hn0_10 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_48) (fg_km2_d2 hn hn1_10 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_76) (fg_km2_d2 hn hn1_10 hr1_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_48)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_74) (fg_km1_d2 hn hn1_15 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_74) (fg_km1_d2 hn hn0_15 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_66) (fg_km1_d2 hn hn1_15 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_66)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_68) (fg_km2_d2 hn hn0_14 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_47) (fg_km2_d2 hn hn1_14 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_68) (fg_km2_d2 hn hn1_14 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_47)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_76) (fg_km2_d2 hn hn0_14 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_48) (fg_km2_d2 hn hn1_14 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_76) (fg_km2_d2 hn hn1_14 hr1_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_48)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_68) (fg_km2_d2 hn hn0_15 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_47) (fg_km2_d2 hn hn1_15 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_68) (fg_km2_d2 hn hn1_15 hr1_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_47)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_76) (fg_km2_d2 hn hn0_15 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_48) (fg_km2_d2 hn hn1_15 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_76) (fg_km2_d2 hn hn1_15 hr1_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_48)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_17 hr0_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_76) (fg_km2_d2 hn hn0_17 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_48) (fg_km2_d2 hn hn1_17 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_76) (fg_km2_d2 hn hn1_17 hr1_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_48)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rng_p_93 : FcLB (evalCNF [[10, 17], [10, 18], [14, 17]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_94 : FcLB (evalCNF [[15], [10, 17], [10, 18], [14, 17]]) 5 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_93

theorem s_M8_rng_p_95 : FcLB (evalCNF [[8, 15], [10, 17], [10, 18], [14, 17], [14, 15, 18]]) 7 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_94 s_M8_rng_p_71

theorem s_M8_rng_p_96 : FcLB (evalCNF [[8, 15], [14, 17], [14, 15, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_97 : FcLB (evalCNF [[8, 15], [14, 17]]) 3 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_63

theorem s_M8_rng_p_98 : FcLB (evalCNF [[18], [8, 15], [14, 17]]) 4 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_97

theorem s_M8_rng_p_99 : FcLB (evalCNF [[14], [10, 18]]) 2 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_57

theorem s_M8_rng_p_100 : FcLB (evalCNF [[10, 18], [14, 17]]) 3 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_99

theorem s_M8_rng_p_101 : FcLB (evalCNF [[15], [10, 18], [14, 17]]) 4 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_100

theorem s_M8_rng_p_102 : FcLB (evalCNF [[15], [18], [14, 17]]) 3 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_53

theorem s_M8_rng_p_103 : FcLB (evalCNF [[8, 15], [10, 18], [14, 17], [14, 15, 18]]) 7 :=
  cnf_f1_pair_cc (v1 := 10) (v2 := 8) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_96 s_M8_rng_p_45 s_M8_rng_p_98 s_M8_rng_p_101 s_M8_rng_p_102

theorem s_M8_rng_p_104 : FcLB (evalCNF [[8, 15], [10, 18], [14, 17], [9, 10, 17], [14, 15, 18]]) 9 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_95 s_M8_rng_p_103

theorem s_M8_rng_p_105 : FcLB (evalCNF [[8, 15], [10, 18], [14, 17], [8, 9, 16], [9, 10, 17], [14, 15, 18]]) 11 :=
  cnf_split2 (v := 16) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_92 s_M8_rng_p_104

theorem s_M8_rng_p_106 : FcLB (evalCNF [[8, 15], [10, 18], [8, 9, 16], [9, 10, 17], [13, 14, 17], [14, 15, 18]]) 12 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_105

theorem s_M8_rng_p_107 : FcLB (evalCNF [[8, 15], [10, 18], [8, 9, 16], [9, 10, 17], [12, 13, 16], [13, 14, 17], [14, 15, 18]]) 14 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_42 s_M8_rng_p_106

theorem s_M8_rng_p_108 : FcLB (evalCNF [[4, 12], [8, 15], [10, 18], [8, 9, 16], [9, 10, 17], [12, 13, 16], [13, 14, 17], [14, 15, 18]]) 15 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_107

theorem s_M8_rng_p_109 : FcLB (evalCNF [[4, 12], [9, 16], [12, 13, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_110 : FcLB (evalCNF [[9, 16], [13, 17], [12, 13, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_111 : FcLB (evalCNF [[12]]) 0 :=
  cnf_triv [[12]]

theorem s_M8_rng_p_112 : FcLB (evalCNF [[4, 12]]) 1 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_111

theorem s_M8_rng_p_113 : FcLB (evalCNF [[16], [4, 12]]) 2 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_112

theorem s_M8_rng_p_114 : FcLB (evalCNF [[4, 12], [9, 16]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_113

theorem s_M8_rng_p_115 : FcLB (evalCNF [[13], [4, 12], [9, 16]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_114

theorem s_M8_rng_p_116 : FcLB (evalCNF [[17]]) 0 :=
  cnf_triv [[17]]

theorem s_M8_rng_p_117 : FcLB (evalCNF [[13, 17]]) 1 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_116

theorem s_M8_rng_p_118 : FcLB (evalCNF [[16], [13, 17]]) 2 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_117

theorem s_M8_rng_p_119 : FcLB (evalCNF [[9, 16], [13, 17]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_118

theorem s_M8_rng_p_120 : FcLB (evalCNF [[12], [9, 16], [13, 17]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_119

theorem s_M8_rng_p_121 : FcLB (evalCNF [[16]]) 0 :=
  cnf_triv [[16]]

theorem s_M8_rng_p_122 : FcLB (evalCNF [[9, 16]]) 1 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_121

theorem s_M8_rng_p_123 : FcLB (evalCNF [[12], [9, 16]]) 2 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_122

theorem s_M8_rng_p_124 : FcLB (evalCNF [[12], [13], [9, 16]]) 3 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_123

theorem s_M8_rng_p_125 : FcLB (evalCNF [[4, 12], [9, 16], [13, 17], [12, 13, 16]]) 7 :=
  cnf_f1_pair_cc (v1 := 17) (v2 := 4) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_109 s_M8_rng_p_110 s_M8_rng_p_115 s_M8_rng_p_120 s_M8_rng_p_124

theorem s_M8_rng_p_126 : FcLB (evalCNF [[4, 12], [9, 16], [12, 13, 16], [13, 14, 17]]) 8 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_125

theorem s_M8_rng_p_127 : FcLB (evalCNF [[4, 12], [9, 16], [14, 18], [12, 13, 16], [13, 14, 17]]) 9 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_126

theorem s_M8_rng_p_128 : FcLB (evalCNF [[9, 16], [9, 17], [13, 17]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_129 : FcLB (evalCNF [[12], [9, 16], [9, 17], [13, 17]]) 5 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_128

theorem s_M8_rng_p_130 : FcLB (evalCNF [[9, 16], [9, 17], [13, 17], [12, 13, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_131 : FcLB (evalCNF [[4, 12], [9, 16], [9, 17], [13, 17], [12, 13, 16]]) 7 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_129 s_M8_rng_p_130

theorem s_M8_rng_p_132 : FcLB (evalCNF [[4, 12], [13, 17], [12, 13, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_133 : FcLB (evalCNF [[9, 16], [13, 17], [12, 13, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_134 : FcLB (evalCNF [[13], [4, 12]]) 2 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_112

theorem s_M8_rng_p_135 : FcLB (evalCNF [[4, 12], [13, 17]]) 3 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_134

theorem s_M8_rng_p_136 : FcLB (evalCNF [[16], [4, 12], [13, 17]]) 4 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_135

theorem s_M8_rng_p_137 : FcLB (evalCNF [[9, 16]]) 1 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_79

theorem s_M8_rng_p_138 : FcLB (evalCNF [[13], [9, 16]]) 2 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_137

theorem s_M8_rng_p_139 : FcLB (evalCNF [[9, 16], [13, 17]]) 3 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_138

theorem s_M8_rng_p_140 : FcLB (evalCNF [[12], [9, 16], [13, 17]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_139

theorem s_M8_rng_p_141 : FcLB (evalCNF [[13]]) 0 :=
  cnf_triv [[13]]

theorem s_M8_rng_p_142 : FcLB (evalCNF [[13, 17]]) 1 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_141

theorem s_M8_rng_p_143 : FcLB (evalCNF [[12], [13, 17]]) 2 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_142

theorem s_M8_rng_p_144 : FcLB (evalCNF [[12], [16], [13, 17]]) 3 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_143

theorem s_M8_rng_p_145 : FcLB (evalCNF [[4, 12], [9, 16], [13, 17], [12, 13, 16]]) 7 :=
  cnf_f1_pair_cc (v1 := 9) (v2 := 4) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_132 s_M8_rng_p_133 s_M8_rng_p_136 s_M8_rng_p_140 s_M8_rng_p_144

theorem s_M8_rng_p_146 : FcLB (evalCNF [[4, 12], [9, 16], [13, 17], [9, 10, 17], [12, 13, 16]]) 9 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_131 s_M8_rng_p_145

theorem s_M8_rng_p_147 : FcLB (evalCNF [[4, 12], [9, 16], [9, 10, 17], [12, 13, 16], [13, 14, 17]]) 10 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_146

theorem s_M8_rng_p_148 : FcLB (evalCNF [[9, 10], [9, 16], [10, 18], [14, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_149 : FcLB (evalCNF [[9, 16], [13, 14], [13, 16], [14, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_150 : FcLB (evalCNF [[9, 10], [9, 16], [13, 14], [13, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_151 : FcLB (evalCNF [[10, 18], [13, 14], [13, 16], [14, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_152 : FcLB (evalCNF [[9, 10], [10, 18], [13, 14], [14, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_153 : FcLB (evalCNF [[9, 10], [9, 16], [10, 18], [13, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_154 : FcLB (evalCNF [[9, 16], [13, 16]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_M8_rng_p_155 : FcLB (evalCNF [[10], [9, 16], [13, 16]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_154

theorem s_M8_rng_p_156 : FcLB (evalCNF [[10], [14], [9, 16], [13, 16]]) 4 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_155

theorem s_M8_rng_p_157 : FcLB (evalCNF [[9, 10], [10, 18]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_M8_rng_p_158 : FcLB (evalCNF [[16], [9, 10], [10, 18]]) 3 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_157

theorem s_M8_rng_p_159 : FcLB (evalCNF [[14], [16], [9, 10], [10, 18]]) 4 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_158

theorem s_M8_rng_p_160 : FcLB (evalCNF [[13, 14], [13, 16]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_M8_rng_p_161 : FcLB (evalCNF [[18], [13, 14], [13, 16]]) 3 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_160

theorem s_M8_rng_p_162 : FcLB (evalCNF [[9], [18], [13, 14], [13, 16]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_161

theorem s_M8_rng_p_163 : FcLB (evalCNF [[10, 18], [14, 18]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_M8_rng_p_164 : FcLB (evalCNF [[13], [10, 18], [14, 18]]) 3 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_163

theorem s_M8_rng_p_165 : FcLB (evalCNF [[9], [13], [10, 18], [14, 18]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_164

theorem s_M8_rng_p_166 : FcLB (evalCNF [[13, 14], [14, 18]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_M8_rng_p_167 : FcLB (evalCNF [[10], [13, 14], [14, 18]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_166

theorem s_M8_rng_p_168 : FcLB (evalCNF [[10], [16], [13, 14], [14, 18]]) 4 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_167

theorem s_M8_rng_p_169 : FcLB (evalCNF [[9, 10], [9, 16], [10, 18], [13, 14], [13, 16], [14, 18]]) 8 :=
  have hn : isNormCNF [[9, 10], [9, 16], [10, 18], [13, 14], [13, 16], [14, 18]] = true := rfl
  have hr0_9 : restrictCNF [[9, 10], [9, 16], [10, 18], [13, 14], [13, 16], [14, 18]] 9 false = [[10], [16], [13, 14], [14, 18]] := rfl
  have hn0_9 : isNormCNF [[10], [16], [13, 14], [14, 18]] = true := rfl
  have hr1_9 : restrictCNF [[9, 10], [9, 16], [10, 18], [13, 14], [13, 16], [14, 18]] 9 true = [[10, 18], [13, 14], [13, 16], [14, 18]] := rfl
  have hn1_9 : isNormCNF [[10, 18], [13, 14], [13, 16], [14, 18]] = true := rfl
  have hr0_10 : restrictCNF [[9, 10], [9, 16], [10, 18], [13, 14], [13, 16], [14, 18]] 10 false = [[9], [18], [13, 14], [13, 16]] := rfl
  have hn0_10 : isNormCNF [[9], [18], [13, 14], [13, 16]] = true := rfl
  have hr1_10 : restrictCNF [[9, 10], [9, 16], [10, 18], [13, 14], [13, 16], [14, 18]] 10 true = [[9, 16], [13, 14], [13, 16], [14, 18]] := rfl
  have hn1_10 : isNormCNF [[9, 16], [13, 14], [13, 16], [14, 18]] = true := rfl
  have hr0_13 : restrictCNF [[9, 10], [9, 16], [10, 18], [13, 14], [13, 16], [14, 18]] 13 false = [[14], [16], [9, 10], [10, 18]] := rfl
  have hn0_13 : isNormCNF [[14], [16], [9, 10], [10, 18]] = true := rfl
  have hr1_13 : restrictCNF [[9, 10], [9, 16], [10, 18], [13, 14], [13, 16], [14, 18]] 13 true = [[9, 10], [9, 16], [10, 18], [14, 18]] := rfl
  have hr0_14 : restrictCNF [[9, 10], [9, 16], [10, 18], [13, 14], [13, 16], [14, 18]] 14 false = [[13], [18], [9, 10], [9, 16]] := rfl
  have hn0_14 : isNormCNF [[13], [18], [9, 10], [9, 16]] = true := rfl
  have hr1_14 : restrictCNF [[9, 10], [9, 16], [10, 18], [13, 14], [13, 16], [14, 18]] 14 true = [[9, 10], [9, 16], [10, 18], [13, 16]] := rfl
  have hn1_14 : isNormCNF [[9, 10], [9, 16], [10, 18], [13, 16]] = true := rfl
  have hr0_16 : restrictCNF [[9, 10], [9, 16], [10, 18], [13, 14], [13, 16], [14, 18]] 16 false = [[9], [13], [10, 18], [14, 18]] := rfl
  have hn0_16 : isNormCNF [[9], [13], [10, 18], [14, 18]] = true := rfl
  have hr1_16 : restrictCNF [[9, 10], [9, 16], [10, 18], [13, 14], [13, 16], [14, 18]] 16 true = [[9, 10], [10, 18], [13, 14], [14, 18]] := rfl
  have hn1_16 : isNormCNF [[9, 10], [10, 18], [13, 14], [14, 18]] = true := rfl
  have hr0_18 : restrictCNF [[9, 10], [9, 16], [10, 18], [13, 14], [13, 16], [14, 18]] 18 false = [[10], [14], [9, 16], [13, 16]] := rfl
  have hn0_18 : isNormCNF [[10], [14], [9, 16], [13, 16]] = true := rfl
  have hr1_18 : restrictCNF [[9, 10], [9, 16], [10, 18], [13, 14], [13, 16], [14, 18]] 18 true = [[9, 10], [9, 16], [13, 14], [13, 16]] := rfl
  have hn1_18 : isNormCNF [[9, 10], [9, 16], [13, 14], [13, 16]] = true := rfl
  cnf_first_gate (vs := [9, 10, 13, 14, 16, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_162 rfl (le_of_ble rfl) s_M8_rng_p_149) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_149) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_151) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_149)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_159 rfl (le_of_ble rfl) s_M8_rng_p_148) (fg_km2_d2 hn hn0_9 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_148) (fg_km1_d2 hn hn0_13 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_151) (fg_km2_d2 hn hn1_9 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_148)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_168 rfl (le_of_ble rfl) s_M8_rng_p_151) (fg_km2_d2 hn hn0_9 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_153) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_151) (fg_km1_d2 hn hn1_14 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_151)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_168 rfl (le_of_ble rfl) s_M8_rng_p_151) (fg_km2_d2 hn hn0_9 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_152) (fg_km1_d2 hn hn0_16 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_151) (fg_km1_d2 hn hn1_16 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_151)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_156 rfl (le_of_ble rfl) s_M8_rng_p_150) (fg_km2_d2 hn hn0_9 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_150) (fg_km1_d2 hn hn0_18 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_151) (fg_km2_d2 hn hn1_9 hr1_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_150)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_159 rfl (le_of_ble rfl) s_M8_rng_p_148) (fg_km2_d2 hn hn0_10 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_148) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_149) (fg_km2_d2 hn hn1_10 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_148)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_162 rfl (le_of_ble rfl) s_M8_rng_p_149) (fg_km2_d2 hn hn0_10 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_153) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_149) (fg_km1_d2 hn hn1_14 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_149)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_10 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_162 rfl (le_of_ble rfl) s_M8_rng_p_149) (fg_km2_d2 hn hn0_10 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_152) (fg_km1_d2 hn hn0_16 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_149) (fg_km1_d2 hn hn1_16 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_149)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_10 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_162 rfl (le_of_ble rfl) s_M8_rng_p_149) (fg_km2_d2 hn hn0_10 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_150) (fg_km1_d2 hn hn0_18 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_149) (fg_km1_d2 hn hn1_18 hr1_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_149)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_159 rfl (le_of_ble rfl) s_M8_rng_p_148) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_153) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_148) (fg_km1_d2 hn hn1_14 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_148)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_159 rfl (le_of_ble rfl) s_M8_rng_p_148) (fg_km2_d2 hn hn0_13 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_152) (fg_km1_d2 hn hn0_16 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_148) (fg_km1_d2 hn hn1_16 hr1_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_148)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_13 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_159 rfl (le_of_ble rfl) s_M8_rng_p_148) (fg_km2_d2 hn hn0_13 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_150) (fg_km1_d2 hn hn0_18 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_148) (fg_km1_d2 hn hn1_18 hr1_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_148)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_14 hr0_14 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_165 rfl (le_of_ble rfl) s_M8_rng_p_152) (fg_km2_d2 hn hn0_14 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_152) (fg_km1_d2 hn hn0_16 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_153) (fg_km2_d2 hn hn1_14 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_152)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_14 hr0_14 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_156 rfl (le_of_ble rfl) s_M8_rng_p_150) (fg_km2_d2 hn hn0_14 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_150) (fg_km1_d2 hn hn0_18 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_153) (fg_km2_d2 hn hn1_14 hr1_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_150)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_16 hr0_16 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_156 rfl (le_of_ble rfl) s_M8_rng_p_150) (fg_km2_d2 hn hn0_16 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_150) (fg_km1_d2 hn hn0_18 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_152) (fg_km2_d2 hn hn1_16 hr1_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_150)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_M8_rng_p_170 : FcLB (evalCNF [[9, 16], [10, 18], [13, 16], [14, 18], [9, 10, 17], [13, 14, 17]]) 9 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_169

theorem s_M8_rng_p_171 : FcLB (evalCNF [[4], [9, 16], [10, 18], [13, 16], [14, 18], [9, 10, 17], [13, 14, 17]]) 10 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_170

theorem s_M8_rng_p_172 : FcLB (evalCNF [[4, 12], [9, 16], [12, 16]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_173 : FcLB (evalCNF [[10], [4, 12], [9, 16], [12, 16]]) 5 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_172

theorem s_M8_rng_p_174 : FcLB (evalCNF [[4, 12], [9, 10], [9, 16], [12, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_175 : FcLB (evalCNF [[4, 12], [9, 10], [9, 16], [10, 18], [12, 16]]) 7 :=
  cnf_split2 (v := 18) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_173 s_M8_rng_p_174

theorem s_M8_rng_p_176 : FcLB (evalCNF [[4, 12], [9, 16], [10, 18], [12, 16], [9, 10, 17]]) 8 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_175

theorem s_M8_rng_p_177 : FcLB (evalCNF [[4, 12], [9, 16], [10, 18], [9, 10, 17], [12, 13, 16]]) 9 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_176

theorem s_M8_rng_p_178 : FcLB (evalCNF [[10, 17], [10, 18], [14, 18], [13, 14, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_179 : FcLB (evalCNF [[10, 18], [14, 17], [14, 18]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_180 : FcLB (evalCNF [[10, 18], [14, 18], [13, 14, 17]]) 5 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_179

theorem s_M8_rng_p_181 : FcLB (evalCNF [[10, 18], [14, 18], [9, 10, 17], [13, 14, 17]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_178 s_M8_rng_p_180

theorem s_M8_rng_p_182 : FcLB (evalCNF [[4], [10, 18], [14, 18], [9, 10, 17], [13, 14, 17]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_181

theorem s_M8_rng_p_183 : FcLB (evalCNF [[4, 12], [10, 18], [14, 18], [9, 10, 17], [13, 14, 17]]) 9 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_182

theorem s_M8_rng_p_184 : FcLB (evalCNF [[10, 18], [13, 14], [14, 18]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_185 : FcLB (evalCNF [[12], [10, 18], [13, 14], [14, 18]]) 5 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_184

theorem s_M8_rng_p_186 : FcLB (evalCNF [[10, 18], [12, 13], [13, 14], [14, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_187 : FcLB (evalCNF [[4, 12], [10, 18], [12, 13], [13, 14], [14, 18]]) 7 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_185 s_M8_rng_p_186

theorem s_M8_rng_p_188 : FcLB (evalCNF [[4, 12], [10, 18], [13, 14], [14, 18], [12, 13, 16]]) 8 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_187

theorem s_M8_rng_p_189 : FcLB (evalCNF [[4, 12], [10, 18], [14, 18], [12, 13, 16], [13, 14, 17]]) 9 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_188

theorem s_M8_rng_p_190 : FcLB (evalCNF [[10, 18], [14, 17], [14, 18]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_191 : FcLB (evalCNF [[9], [10, 18], [14, 17], [14, 18]]) 5 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_190

theorem s_M8_rng_p_192 : FcLB (evalCNF [[10, 18], [14, 17], [14, 18], [9, 10, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_193 : FcLB (evalCNF [[9, 16], [10, 18], [14, 17], [14, 18], [9, 10, 17]]) 7 :=
  cnf_split2 (v := 16) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_191 s_M8_rng_p_192

theorem s_M8_rng_p_194 : FcLB (evalCNF [[12], [9, 16], [10, 18], [14, 17], [14, 18], [9, 10, 17]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_193

theorem s_M8_rng_p_195 : FcLB (evalCNF [[9, 16], [10, 18], [12, 16], [14, 17], [14, 18], [9, 10, 17]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_193

theorem s_M8_rng_p_196 : FcLB (evalCNF [[4, 12], [9, 16], [10, 18], [12, 16], [14, 17], [14, 18], [9, 10, 17]]) 10 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_194 s_M8_rng_p_195

theorem s_M8_rng_p_197 : FcLB (evalCNF [[9, 16], [10, 18], [14, 18], [9, 10, 17], [12, 13, 16], [13, 14, 17]]) 10 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_170

theorem s_M8_rng_p_198 : FcLB (evalCNF [[9, 16], [9, 17], [13, 16], [13, 14, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_199 : FcLB (evalCNF [[9, 16], [9, 17], [13, 17]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_200 : FcLB (evalCNF [[9, 16], [9, 17], [13, 14, 17]]) 5 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_199

theorem s_M8_rng_p_201 : FcLB (evalCNF [[9, 16], [9, 17], [12, 13, 16], [13, 14, 17]]) 7 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_198 s_M8_rng_p_200

theorem s_M8_rng_p_202 : FcLB (evalCNF [[4, 12], [9, 16], [9, 17], [12, 13, 16], [13, 14, 17]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_201

theorem s_M8_rng_p_203 : FcLB (evalCNF [[18], [4, 12], [9, 16], [9, 17], [12, 13, 16], [13, 14, 17]]) 9 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_202

theorem s_M8_rng_p_204 : FcLB (evalCNF [[4, 12], [12, 13], [13, 14]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_205 : FcLB (evalCNF [[18], [4, 12], [12, 13], [13, 14]]) 5 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_204

theorem s_M8_rng_p_206 : FcLB (evalCNF [[4, 12], [12, 13], [13, 14], [14, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_207 : FcLB (evalCNF [[4, 12], [10, 18], [12, 13], [13, 14], [14, 18]]) 7 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_205 s_M8_rng_p_206

theorem s_M8_rng_p_208 : FcLB (evalCNF [[4, 12], [10, 18], [12, 13], [14, 18], [13, 14, 17]]) 8 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_207

theorem s_M8_rng_p_209 : FcLB (evalCNF [[9], [4, 12], [10, 18], [12, 13], [14, 18], [13, 14, 17]]) 9 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_208

theorem s_M8_rng_p_210 : FcLB (evalCNF [[18], [4, 12], [9, 16], [13, 17], [9, 10, 17], [12, 13, 16]]) 10 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_146

theorem s_M8_rng_p_211 : FcLB (evalCNF [[9, 10], [9, 16], [10, 18], [14, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_212 : FcLB (evalCNF [[9, 10], [9, 16], [13, 14], [13, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_213 : FcLB (evalCNF [[9, 16], [13, 14], [13, 16], [14, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_214 : FcLB (evalCNF [[9, 10], [10, 18], [13, 14], [14, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_215 : FcLB (evalCNF [[9, 10], [10, 18]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_M8_rng_p_216 : FcLB (evalCNF [[14], [9, 10], [10, 18]]) 3 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_215

theorem s_M8_rng_p_217 : FcLB (evalCNF [[14], [16], [9, 10], [10, 18]]) 4 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_216

theorem s_M8_rng_p_218 : FcLB (evalCNF [[9, 10], [9, 16]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_M8_rng_p_219 : FcLB (evalCNF [[13], [9, 10], [9, 16]]) 3 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_218

theorem s_M8_rng_p_220 : FcLB (evalCNF [[13], [18], [9, 10], [9, 16]]) 4 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_219

theorem s_M8_rng_p_221 : FcLB (evalCNF [[13, 14], [13, 16]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_M8_rng_p_222 : FcLB (evalCNF [[9], [13, 14], [13, 16]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_221

theorem s_M8_rng_p_223 : FcLB (evalCNF [[9], [18], [13, 14], [13, 16]]) 4 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_222

theorem s_M8_rng_p_224 : FcLB (evalCNF [[9, 16], [13, 16]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_M8_rng_p_225 : FcLB (evalCNF [[14], [9, 16], [13, 16]]) 3 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_224

theorem s_M8_rng_p_226 : FcLB (evalCNF [[10], [14], [9, 16], [13, 16]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_225

theorem s_M8_rng_p_227 : FcLB (evalCNF [[9, 10], [9, 16], [10, 18], [13, 14], [13, 16], [14, 18]]) 8 :=
  have hn : isNormCNF [[9, 10], [9, 16], [10, 18], [13, 14], [13, 16], [14, 18]] = true := rfl
  have hr0_9 : restrictCNF [[9, 10], [9, 16], [10, 18], [13, 14], [13, 16], [14, 18]] 9 false = [[10], [16], [13, 14], [14, 18]] := rfl
  have hn0_9 : isNormCNF [[10], [16], [13, 14], [14, 18]] = true := rfl
  have hr1_9 : restrictCNF [[9, 10], [9, 16], [10, 18], [13, 14], [13, 16], [14, 18]] 9 true = [[10, 18], [13, 14], [13, 16], [14, 18]] := rfl
  have hr0_10 : restrictCNF [[9, 10], [9, 16], [10, 18], [13, 14], [13, 16], [14, 18]] 10 false = [[9], [18], [13, 14], [13, 16]] := rfl
  have hn0_10 : isNormCNF [[9], [18], [13, 14], [13, 16]] = true := rfl
  have hr1_10 : restrictCNF [[9, 10], [9, 16], [10, 18], [13, 14], [13, 16], [14, 18]] 10 true = [[9, 16], [13, 14], [13, 16], [14, 18]] := rfl
  have hn1_10 : isNormCNF [[9, 16], [13, 14], [13, 16], [14, 18]] = true := rfl
  have hr0_13 : restrictCNF [[9, 10], [9, 16], [10, 18], [13, 14], [13, 16], [14, 18]] 13 false = [[14], [16], [9, 10], [10, 18]] := rfl
  have hn0_13 : isNormCNF [[14], [16], [9, 10], [10, 18]] = true := rfl
  have hr1_13 : restrictCNF [[9, 10], [9, 16], [10, 18], [13, 14], [13, 16], [14, 18]] 13 true = [[9, 10], [9, 16], [10, 18], [14, 18]] := rfl
  have hn1_13 : isNormCNF [[9, 10], [9, 16], [10, 18], [14, 18]] = true := rfl
  have hr0_14 : restrictCNF [[9, 10], [9, 16], [10, 18], [13, 14], [13, 16], [14, 18]] 14 false = [[13], [18], [9, 10], [9, 16]] := rfl
  have hn0_14 : isNormCNF [[13], [18], [9, 10], [9, 16]] = true := rfl
  have hr1_14 : restrictCNF [[9, 10], [9, 16], [10, 18], [13, 14], [13, 16], [14, 18]] 14 true = [[9, 10], [9, 16], [10, 18], [13, 16]] := rfl
  have hn1_14 : isNormCNF [[9, 10], [9, 16], [10, 18], [13, 16]] = true := rfl
  have hr0_16 : restrictCNF [[9, 10], [9, 16], [10, 18], [13, 14], [13, 16], [14, 18]] 16 false = [[9], [13], [10, 18], [14, 18]] := rfl
  have hn0_16 : isNormCNF [[9], [13], [10, 18], [14, 18]] = true := rfl
  have hr1_16 : restrictCNF [[9, 10], [9, 16], [10, 18], [13, 14], [13, 16], [14, 18]] 16 true = [[9, 10], [10, 18], [13, 14], [14, 18]] := rfl
  have hn1_16 : isNormCNF [[9, 10], [10, 18], [13, 14], [14, 18]] = true := rfl
  have hr0_18 : restrictCNF [[9, 10], [9, 16], [10, 18], [13, 14], [13, 16], [14, 18]] 18 false = [[10], [14], [9, 16], [13, 16]] := rfl
  have hn0_18 : isNormCNF [[10], [14], [9, 16], [13, 16]] = true := rfl
  have hr1_18 : restrictCNF [[9, 10], [9, 16], [10, 18], [13, 14], [13, 16], [14, 18]] 18 true = [[9, 10], [9, 16], [13, 14], [13, 16]] := rfl
  have hn1_18 : isNormCNF [[9, 10], [9, 16], [13, 14], [13, 16]] = true := rfl
  cnf_first_gate (vs := [9, 10, 13, 14, 16, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_168 rfl (le_of_ble rfl) s_M8_rng_p_151) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_213) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_151) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_151)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_168 rfl (le_of_ble rfl) s_M8_rng_p_151) (fg_km2_d2 hn hn0_9 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_211) (fg_km1_d2 hn hn0_13 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_151) (fg_km1_d2 hn hn1_13 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_151)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_168 rfl (le_of_ble rfl) s_M8_rng_p_151) (fg_km2_d2 hn hn0_9 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_153) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_151) (fg_km1_d2 hn hn1_14 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_151)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_168 rfl (le_of_ble rfl) s_M8_rng_p_151) (fg_km2_d2 hn hn0_9 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_214) (fg_km1_d2 hn hn0_16 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_151) (fg_km1_d2 hn hn1_16 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_151)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_9 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_168 rfl (le_of_ble rfl) s_M8_rng_p_151) (fg_km2_d2 hn hn0_9 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_212) (fg_km1_d2 hn hn0_18 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_151) (fg_km1_d2 hn hn1_18 hr1_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_151)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_217 rfl (le_of_ble rfl) s_M8_rng_p_211) (fg_km2_d2 hn hn0_10 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_211) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_213) (fg_km2_d2 hn hn1_10 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_211)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_220 rfl (le_of_ble rfl) s_M8_rng_p_153) (fg_km2_d2 hn hn0_10 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_153) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_213) (fg_km2_d2 hn hn1_10 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_153)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_10 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_223 rfl (le_of_ble rfl) s_M8_rng_p_213) (fg_km2_d2 hn hn0_10 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_214) (fg_km1_d2 hn hn0_16 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_213) (fg_km1_d2 hn hn1_16 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_213)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_226 rfl (le_of_ble rfl) s_M8_rng_p_212) (fg_km2_d2 hn hn0_10 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_212) (fg_km1_d2 hn hn0_18 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_213) (fg_km2_d2 hn hn1_10 hr1_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_212)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_220 rfl (le_of_ble rfl) s_M8_rng_p_153) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_153) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_211) (fg_km2_d2 hn hn1_13 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_153)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_217 rfl (le_of_ble rfl) s_M8_rng_p_211) (fg_km2_d2 hn hn0_13 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_214) (fg_km1_d2 hn hn0_16 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_211) (fg_km1_d2 hn hn1_16 hr1_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_211)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_13 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_217 rfl (le_of_ble rfl) s_M8_rng_p_211) (fg_km2_d2 hn hn0_13 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_212) (fg_km1_d2 hn hn0_18 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_211) (fg_km1_d2 hn hn1_18 hr1_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_211)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_14 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_220 rfl (le_of_ble rfl) s_M8_rng_p_153) (fg_km2_d2 hn hn0_14 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_214) (fg_km1_d2 hn hn0_16 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_153) (fg_km1_d2 hn hn1_16 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_153)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_14 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_220 rfl (le_of_ble rfl) s_M8_rng_p_153) (fg_km2_d2 hn hn0_14 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_212) (fg_km1_d2 hn hn0_18 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_153) (fg_km1_d2 hn hn1_18 hr1_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_153)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_16 hr0_16 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_226 rfl (le_of_ble rfl) s_M8_rng_p_212) (fg_km2_d2 hn hn0_16 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_212) (fg_km1_d2 hn hn0_18 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_214) (fg_km2_d2 hn hn1_16 hr1_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_212)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_M8_rng_p_228 : FcLB (evalCNF [[9, 10], [9, 16], [10, 18], [13, 14], [14, 18], [12, 13, 16]]) 9 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_227

theorem s_M8_rng_p_229 : FcLB (evalCNF [[4, 12], [9, 10], [9, 16], [10, 18], [13, 14], [14, 18], [12, 13, 16]]) 10 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_228

theorem s_M8_rng_p_230 : FcLB (evalCNF [[9, 16], [10, 18], [14, 18], [9, 10, 17], [13, 14, 17]]) 8 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_181

theorem s_M8_rng_p_231 : FcLB (evalCNF [[12], [9, 16], [10, 18], [14, 18], [9, 10, 17], [13, 14, 17]]) 9 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_230

set_option maxHeartbeats 4000000 in
theorem s_M8_rng_p_232 : FcLB (evalCNF [[4, 12], [9, 16], [10, 18], [14, 18], [9, 10, 17], [12, 13, 16], [13, 14, 17]]) 12 :=
  have hn : isNormCNF [[4, 12], [9, 16], [10, 18], [14, 18], [9, 10, 17], [12, 13, 16], [13, 14, 17]] = true := rfl
  have hr0_4 : restrictCNF [[4, 12], [9, 16], [10, 18], [14, 18], [9, 10, 17], [12, 13, 16], [13, 14, 17]] 4 false = [[12], [9, 16], [10, 18], [14, 18], [9, 10, 17], [13, 14, 17]] := rfl
  have hn0_4 : isNormCNF [[12], [9, 16], [10, 18], [14, 18], [9, 10, 17], [13, 14, 17]] = true := rfl
  have hr1_4 : restrictCNF [[4, 12], [9, 16], [10, 18], [14, 18], [9, 10, 17], [12, 13, 16], [13, 14, 17]] 4 true = [[9, 16], [10, 18], [14, 18], [9, 10, 17], [12, 13, 16], [13, 14, 17]] := rfl
  have hn1_4 : isNormCNF [[9, 16], [10, 18], [14, 18], [9, 10, 17], [12, 13, 16], [13, 14, 17]] = true := rfl
  have hr0_9 : restrictCNF [[4, 12], [9, 16], [10, 18], [14, 18], [9, 10, 17], [12, 13, 16], [13, 14, 17]] 9 false = [[16], [4, 12], [10, 17], [10, 18], [14, 18], [13, 14, 17]] := rfl
  have hn0_9 : isNormCNF [[16], [4, 12], [10, 17], [10, 18], [14, 18], [13, 14, 17]] = true := rfl
  have hr1_9 : restrictCNF [[4, 12], [9, 16], [10, 18], [14, 18], [9, 10, 17], [12, 13, 16], [13, 14, 17]] 9 true = [[4, 12], [10, 18], [14, 18], [12, 13, 16], [13, 14, 17]] := rfl
  have hn1_9 : isNormCNF [[4, 12], [10, 18], [14, 18], [12, 13, 16], [13, 14, 17]] = true := rfl
  have hr0_10 : restrictCNF [[4, 12], [9, 16], [10, 18], [14, 18], [9, 10, 17], [12, 13, 16], [13, 14, 17]] 10 false = [[18], [4, 12], [9, 16], [9, 17], [12, 13, 16], [13, 14, 17]] := rfl
  have hn0_10 : isNormCNF [[18], [4, 12], [9, 16], [9, 17], [12, 13, 16], [13, 14, 17]] = true := rfl
  have hr1_10 : restrictCNF [[4, 12], [9, 16], [10, 18], [14, 18], [9, 10, 17], [12, 13, 16], [13, 14, 17]] 10 true = [[4, 12], [9, 16], [14, 18], [12, 13, 16], [13, 14, 17]] := rfl
  have hn1_10 : isNormCNF [[4, 12], [9, 16], [14, 18], [12, 13, 16], [13, 14, 17]] = true := rfl
  have hr0_12 : restrictCNF [[4, 12], [9, 16], [10, 18], [14, 18], [9, 10, 17], [12, 13, 16], [13, 14, 17]] 12 false = [[4], [9, 16], [10, 18], [13, 16], [14, 18], [9, 10, 17], [13, 14, 17]] := rfl
  have hr1_12 : restrictCNF [[4, 12], [9, 16], [10, 18], [14, 18], [9, 10, 17], [12, 13, 16], [13, 14, 17]] 12 true = [[9, 16], [10, 18], [14, 18], [9, 10, 17], [13, 14, 17]] := rfl
  have hn1_12 : isNormCNF [[9, 16], [10, 18], [14, 18], [9, 10, 17], [13, 14, 17]] = true := rfl
  have hr0_13 : restrictCNF [[4, 12], [9, 16], [10, 18], [14, 18], [9, 10, 17], [12, 13, 16], [13, 14, 17]] 13 false = [[4, 12], [9, 16], [10, 18], [12, 16], [14, 17], [14, 18], [9, 10, 17]] := rfl
  have hn0_13 : isNormCNF [[4, 12], [9, 16], [10, 18], [12, 16], [14, 17], [14, 18], [9, 10, 17]] = true := rfl
  have hr1_13 : restrictCNF [[4, 12], [9, 16], [10, 18], [14, 18], [9, 10, 17], [12, 13, 16], [13, 14, 17]] 13 true = [[4, 12], [9, 16], [10, 18], [14, 18], [9, 10, 17]] := rfl
  have hn1_13 : isNormCNF [[4, 12], [9, 16], [10, 18], [14, 18], [9, 10, 17]] = true := rfl
  have hr0_14 : restrictCNF [[4, 12], [9, 16], [10, 18], [14, 18], [9, 10, 17], [12, 13, 16], [13, 14, 17]] 14 false = [[18], [4, 12], [9, 16], [13, 17], [9, 10, 17], [12, 13, 16]] := rfl
  have hn0_14 : isNormCNF [[18], [4, 12], [9, 16], [13, 17], [9, 10, 17], [12, 13, 16]] = true := rfl
  have hr1_14 : restrictCNF [[4, 12], [9, 16], [10, 18], [14, 18], [9, 10, 17], [12, 13, 16], [13, 14, 17]] 14 true = [[4, 12], [9, 16], [10, 18], [9, 10, 17], [12, 13, 16]] := rfl
  have hn1_14 : isNormCNF [[4, 12], [9, 16], [10, 18], [9, 10, 17], [12, 13, 16]] = true := rfl
  have hr0_16 : restrictCNF [[4, 12], [9, 16], [10, 18], [14, 18], [9, 10, 17], [12, 13, 16], [13, 14, 17]] 16 false = [[9], [4, 12], [10, 18], [12, 13], [14, 18], [13, 14, 17]] := rfl
  have hn0_16 : isNormCNF [[9], [4, 12], [10, 18], [12, 13], [14, 18], [13, 14, 17]] = true := rfl
  have hr1_16 : restrictCNF [[4, 12], [9, 16], [10, 18], [14, 18], [9, 10, 17], [12, 13, 16], [13, 14, 17]] 16 true = [[4, 12], [10, 18], [14, 18], [9, 10, 17], [13, 14, 17]] := rfl
  have hn1_16 : isNormCNF [[4, 12], [10, 18], [14, 18], [9, 10, 17], [13, 14, 17]] = true := rfl
  have hr0_17 : restrictCNF [[4, 12], [9, 16], [10, 18], [14, 18], [9, 10, 17], [12, 13, 16], [13, 14, 17]] 17 false = [[4, 12], [9, 10], [9, 16], [10, 18], [13, 14], [14, 18], [12, 13, 16]] := rfl
  have hn0_17 : isNormCNF [[4, 12], [9, 10], [9, 16], [10, 18], [13, 14], [14, 18], [12, 13, 16]] = true := rfl
  have hr1_17 : restrictCNF [[4, 12], [9, 16], [10, 18], [14, 18], [9, 10, 17], [12, 13, 16], [13, 14, 17]] 17 true = [[4, 12], [9, 16], [10, 18], [14, 18], [12, 13, 16]] := rfl
  have hn1_17 : isNormCNF [[4, 12], [9, 16], [10, 18], [14, 18], [12, 13, 16]] = true := rfl
  have hr0_18 : restrictCNF [[4, 12], [9, 16], [10, 18], [14, 18], [9, 10, 17], [12, 13, 16], [13, 14, 17]] 18 false = [[10], [14], [4, 12], [9, 16], [12, 13, 16]] := rfl
  have hn0_18 : isNormCNF [[10], [14], [4, 12], [9, 16], [12, 13, 16]] = true := rfl
  have hr1_18 : restrictCNF [[4, 12], [9, 16], [10, 18], [14, 18], [9, 10, 17], [12, 13, 16], [13, 14, 17]] 18 true = [[4, 12], [9, 16], [9, 10, 17], [12, 13, 16], [13, 14, 17]] := rfl
  have hn1_18 : isNormCNF [[4, 12], [9, 16], [9, 10, 17], [12, 13, 16], [13, 14, 17]] = true := rfl
  cnf_first_gate (vs := [4, 9, 10, 12, 13, 14, 16, 17, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_231) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_231) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_197) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_197)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_231) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_231) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_197) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_197)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_171) (fg_km4 hn hn0_4 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_171) (fg_km2_d2 hn hn1_4 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_171) (fg_km1_d1 hn hr1_4 rfl (le_of_ble rfl) s_M8_rng_p_197)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_196) (fg_km1_d2 hn hn1_13 hr0_4 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_231) (fg_km2_d2 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_196) (fg_km1_d2 hn hn1_13 hr1_4 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_197)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_4 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_231) (fg_km1_d2 hn hn1_14 hr0_4 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_231) (fg_km1_d2 hn hn0_14 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_197) (fg_km1_d2 hn hn1_14 hr1_4 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_197)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_4 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_231) (fg_km1_d2 hn hn1_16 hr0_4 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_231) (fg_km1_d2 hn hn0_16 hr1_4 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_197) (fg_km1_d2 hn hn1_16 hr1_4 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_197)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_4 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_231) (fg_km1_d2 hn hn1_17 hr0_4 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_231) (fg_km1_d2 hn hn0_17 hr1_4 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_197) (fg_km1_d2 hn hn1_17 hr1_4 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_197)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_4 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_231) (fg_km1_d2 hn hn1_18 hr0_4 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_231) (fg_km1_d2 hn hn0_18 hr1_4 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_197) (fg_km1_d2 hn hn1_18 hr1_4 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_197)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_203) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_127) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_203) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_127)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_171) (fg_km4 hn hn0_9 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_171) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_171) (fg_km1_d2 hn hn1_12 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_189)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_196) (fg_km4 hn hn0_9 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_196) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_196) (fg_km1_d2 hn hn1_13 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_189)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_210) (fg_km2_d2 hn hn0_9 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_177) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_210) (fg_km2_d2 hn hn1_9 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_177)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_209) (fg_km2_d2 hn hn0_9 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_183) (fg_km2_d2 hn hn1_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_209) (fg_km2_d2 hn hn1_9 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_183)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_229) (fg_km4 hn hn0_9 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_229) (fg_km2_d2 hn hn1_9 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_229) (fg_km1_d2 hn hn1_17 hr1_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_189)) (forall_mem_cons (forall_bool2 (fg_km4 hn hn0_9 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_147) (fg_km2_d2 hn hn0_9 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_147) (fg_km1_d2 hn hn0_18 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_189) (fg_km2_d2 hn hn1_9 hr1_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_147)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_171) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_203) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_171) (fg_km1_d2 hn hn1_12 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_127)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_196) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_203) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_196) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_127)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_203) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_203) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_127) (fg_km1_d2 hn hn1_14 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_127)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_203) (fg_km1_d2 hn hn1_16 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_203) (fg_km1_d2 hn hn0_16 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_127) (fg_km1_d2 hn hn1_16 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_127)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_203) (fg_km1_d2 hn hn1_17 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_203) (fg_km1_d2 hn hn0_17 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_127) (fg_km1_d2 hn hn1_17 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_127)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_203) (fg_km1_d2 hn hn1_18 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_203) (fg_km1_d2 hn hn0_18 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_127) (fg_km1_d2 hn hn1_18 hr1_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_127)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_171) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_171) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_196) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_171)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_171) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_171) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_210) (fg_km2_d2 hn hn1_12 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_177)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_171) (fg_km1_d2 hn hn1_16 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_171) (fg_km2_d2 hn hn1_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_209) (fg_km2_d2 hn hn1_12 hr1_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_183)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_171) (fg_km1_d2 hn hn1_17 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_171) (fg_km2_d2 hn hn1_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_229) (fg_km3 hn hn1_17 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_171)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_171) (fg_km1_d2 hn hn1_18 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_171) (fg_km3 hn hn0_18 hr0_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_171) (fg_km2_d2 hn hn1_12 hr1_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_147)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_196) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_196) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_210) (fg_km2_d2 hn hn1_13 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_177)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_196) (fg_km1_d2 hn hn1_16 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_196) (fg_km2_d2 hn hn1_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_209) (fg_km2_d2 hn hn1_13 hr1_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_183)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_196) (fg_km1_d2 hn hn1_17 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_196) (fg_km2_d2 hn hn1_13 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_229) (fg_km3 hn hn1_17 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_196)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_196) (fg_km1_d2 hn hn1_18 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_196) (fg_km3 hn hn0_18 hr0_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_196) (fg_km2_d2 hn hn1_13 hr1_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_147)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_210) (fg_km1_d2 hn hn1_16 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_210) (fg_km1_d2 hn hn0_16 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_177) (fg_km1_d2 hn hn1_16 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_177)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_210) (fg_km1_d2 hn hn1_17 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_210) (fg_km1_d2 hn hn0_17 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_177) (fg_km1_d2 hn hn1_17 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_177)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_210) (fg_km1_d2 hn hn1_18 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_210) (fg_km1_d2 hn hn0_18 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_177) (fg_km1_d2 hn hn1_18 hr1_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_177)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_16 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_229) (fg_km1_d2 hn hn1_17 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_209) (fg_km2_d2 hn hn1_16 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_229) (fg_km1_d2 hn hn1_17 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_183)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_209) (fg_km2_d2 hn hn0_16 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_147) (fg_km1_d2 hn hn0_18 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_183) (fg_km2_d2 hn hn1_16 hr1_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_147)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d1 hn hr0_17 rfl (le_of_ble rfl) s_M8_rng_p_229) (fg_km2_d2 hn hn0_17 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_147) (fg_km4 hn hn1_17 hr1_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_147) (fg_km2_d2 hn hn1_17 hr1_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_147)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rng_p_233 : FcLB (evalCNF [[4, 12], [10, 18], [14, 18], [8, 9, 16], [9, 10, 17], [12, 13, 16], [13, 14, 17]]) 13 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_232

theorem s_M8_rng_p_234 : FcLB (evalCNF [[8, 9], [13, 17], [9, 10, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_235 : FcLB (evalCNF [[8, 9], [10, 18], [9, 10, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_236 : FcLB (evalCNF [[9], [13, 17]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_117

theorem s_M8_rng_p_237 : FcLB (evalCNF [[8, 9], [13, 17]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_236

theorem s_M8_rng_p_238 : FcLB (evalCNF [[10], [8, 9], [13, 17]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_237

theorem s_M8_rng_p_239 : FcLB (evalCNF [[18]]) 0 :=
  cnf_triv [[18]]

theorem s_M8_rng_p_240 : FcLB (evalCNF [[10, 18]]) 1 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_239

theorem s_M8_rng_p_241 : FcLB (evalCNF [[9], [10, 18]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_240

theorem s_M8_rng_p_242 : FcLB (evalCNF [[8, 9], [10, 18]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_241

theorem s_M8_rng_p_243 : FcLB (evalCNF [[17], [8, 9], [10, 18]]) 4 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_242

theorem s_M8_rng_p_244 : FcLB (evalCNF [[17], [8, 9]]) 2 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_80

theorem s_M8_rng_p_245 : FcLB (evalCNF [[10], [17], [8, 9]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_244

theorem s_M8_rng_p_246 : FcLB (evalCNF [[8, 9], [10, 18], [13, 17], [9, 10, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 18) (v2 := 13) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_234 s_M8_rng_p_235 s_M8_rng_p_238 s_M8_rng_p_243 s_M8_rng_p_245

theorem s_M8_rng_p_247 : FcLB (evalCNF [[12], [8, 9], [10, 18], [13, 17], [9, 10, 17]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_246

theorem s_M8_rng_p_248 : FcLB (evalCNF [[8, 9], [10, 18], [12, 13], [13, 17], [9, 10, 17]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_246

theorem s_M8_rng_p_249 : FcLB (evalCNF [[4, 12], [8, 9], [10, 18], [12, 13], [13, 17], [9, 10, 17]]) 10 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_247 s_M8_rng_p_248

end FcKernel.Certs
