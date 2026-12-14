import FcKernel.CertHelpers
import FcKernel.Certs.M8_rng_p_c0
import FcKernel.Certs.M8_rng_p_c1
import FcKernel.Certs.M8_rng_p_c2
import FcKernel.Certs.M8_rng_p_c3
import FcKernel.Certs.M8_rng_p_c4
import FcKernel.Certs.M8_rng_p_c5
import FcKernel.Certs.M8_rng_p_c6
import FcKernel.Certs.M8_rng_p_c7
import FcKernel.Certs.M8_rng_p_c8
import FcKernel.Certs.M8_rng_p_c9
import FcKernel.Certs.M8_rng_p_c10
import FcKernel.Certs.M8_rng_p_c11

namespace FcKernel.Certs

theorem s_M8_rng_p_3000 : FcLB (evalCNF [[10], [17], [9, 16]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2999

theorem s_M8_rng_p_3001 : FcLB (evalCNF [[9, 16], [10, 11], [14, 17], [9, 10, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 11) (v2 := 14) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_2993 s_M8_rng_p_1457 s_M8_rng_p_2995 s_M8_rng_p_2998 s_M8_rng_p_3000

theorem s_M8_rng_p_3002 : FcLB (evalCNF [[9, 16], [14, 17], [9, 10, 17], [10, 11, 18]]) 8 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3001

theorem s_M8_rng_p_3003 : FcLB (evalCNF [[9, 16], [9, 10, 17], [10, 11, 18], [13, 14, 17]]) 9 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3002

theorem s_M8_rng_p_3004 : FcLB (evalCNF [[15], [9, 16], [9, 10, 17], [10, 11, 18], [13, 14, 17]]) 10 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3003

theorem s_M8_rng_p_3005 : FcLB (evalCNF [[0, 15], [10, 18], [14, 17], [14, 15, 18]]) 7 :=
  cnf_f1_pair_cc (v1 := 17) (v2 := 10) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_2945 s_M8_rng_p_2788 s_M8_rng_p_2947 s_M8_rng_p_2792 s_M8_rng_p_2794

theorem s_M8_rng_p_3006 : FcLB (evalCNF [[0, 15], [10, 18], [13, 14, 17], [14, 15, 18]]) 8 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3005

theorem s_M8_rng_p_3007 : FcLB (evalCNF [[0, 15], [10, 11, 18], [13, 14, 17], [14, 15, 18]]) 9 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3006

theorem s_M8_rng_p_3008 : FcLB (evalCNF [[9], [0, 15], [10, 11, 18], [13, 14, 17], [14, 15, 18]]) 10 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3007

theorem s_M8_rng_p_3009 : FcLB (evalCNF [[0, 15], [9, 16], [14, 17], [9, 10, 17], [10, 11, 18], [14, 15, 18]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2988

theorem s_M8_rng_p_3010 : FcLB (evalCNF [[0, 15], [9, 16], [10, 18], [9, 10, 17], [13, 14, 17], [14, 15, 18]]) 11 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2899

theorem s_M8_rng_p_3011 : FcLB (evalCNF [[9, 16], [10, 18], [9, 10, 17], [13, 14, 17]]) 8 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_333

theorem s_M8_rng_p_3012 : FcLB (evalCNF [[9, 16], [9, 10, 17], [10, 11, 18], [13, 14, 17]]) 9 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3011

set_option maxHeartbeats 4000000 in
theorem s_M8_rng_p_3013 : FcLB (evalCNF [[0, 15], [9, 16], [9, 10, 17], [10, 11, 18], [13, 14, 17], [14, 15, 18]]) 13 :=
  have hn : isNormCNF [[0, 15], [9, 16], [9, 10, 17], [10, 11, 18], [13, 14, 17], [14, 15, 18]] = true := rfl
  have hr0_0 : restrictCNF [[0, 15], [9, 16], [9, 10, 17], [10, 11, 18], [13, 14, 17], [14, 15, 18]] 0 false = [[15], [9, 16], [9, 10, 17], [10, 11, 18], [13, 14, 17]] := rfl
  have hn0_0 : isNormCNF [[15], [9, 16], [9, 10, 17], [10, 11, 18], [13, 14, 17]] = true := rfl
  have hr1_0 : restrictCNF [[0, 15], [9, 16], [9, 10, 17], [10, 11, 18], [13, 14, 17], [14, 15, 18]] 0 true = [[9, 16], [9, 10, 17], [10, 11, 18], [13, 14, 17], [14, 15, 18]] := rfl
  have hn1_0 : isNormCNF [[9, 16], [9, 10, 17], [10, 11, 18], [13, 14, 17], [14, 15, 18]] = true := rfl
  have hr0_9 : restrictCNF [[0, 15], [9, 16], [9, 10, 17], [10, 11, 18], [13, 14, 17], [14, 15, 18]] 9 false = [[16], [0, 15], [10, 17], [10, 11, 18], [13, 14, 17], [14, 15, 18]] := rfl
  have hn0_9 : isNormCNF [[16], [0, 15], [10, 17], [10, 11, 18], [13, 14, 17], [14, 15, 18]] = true := rfl
  have hr1_9 : restrictCNF [[0, 15], [9, 16], [9, 10, 17], [10, 11, 18], [13, 14, 17], [14, 15, 18]] 9 true = [[0, 15], [10, 11, 18], [13, 14, 17], [14, 15, 18]] := rfl
  have hn1_9 : isNormCNF [[0, 15], [10, 11, 18], [13, 14, 17], [14, 15, 18]] = true := rfl
  have hr0_10 : restrictCNF [[0, 15], [9, 16], [9, 10, 17], [10, 11, 18], [13, 14, 17], [14, 15, 18]] 10 false = [[0, 15], [9, 16], [9, 17], [11, 18], [13, 14, 17], [14, 15, 18]] := rfl
  have hn0_10 : isNormCNF [[0, 15], [9, 16], [9, 17], [11, 18], [13, 14, 17], [14, 15, 18]] = true := rfl
  have hr1_10 : restrictCNF [[0, 15], [9, 16], [9, 10, 17], [10, 11, 18], [13, 14, 17], [14, 15, 18]] 10 true = [[0, 15], [9, 16], [13, 14, 17], [14, 15, 18]] := rfl
  have hn1_10 : isNormCNF [[0, 15], [9, 16], [13, 14, 17], [14, 15, 18]] = true := rfl
  have hr0_11 : restrictCNF [[0, 15], [9, 16], [9, 10, 17], [10, 11, 18], [13, 14, 17], [14, 15, 18]] 11 false = [[0, 15], [9, 16], [10, 18], [9, 10, 17], [13, 14, 17], [14, 15, 18]] := rfl
  have hn0_11 : isNormCNF [[0, 15], [9, 16], [10, 18], [9, 10, 17], [13, 14, 17], [14, 15, 18]] = true := rfl
  have hr1_11 : restrictCNF [[0, 15], [9, 16], [9, 10, 17], [10, 11, 18], [13, 14, 17], [14, 15, 18]] 11 true = [[0, 15], [9, 16], [9, 10, 17], [13, 14, 17], [14, 15, 18]] := rfl
  have hn1_11 : isNormCNF [[0, 15], [9, 16], [9, 10, 17], [13, 14, 17], [14, 15, 18]] = true := rfl
  have hr0_13 : restrictCNF [[0, 15], [9, 16], [9, 10, 17], [10, 11, 18], [13, 14, 17], [14, 15, 18]] 13 false = [[0, 15], [9, 16], [14, 17], [9, 10, 17], [10, 11, 18], [14, 15, 18]] := rfl
  have hn0_13 : isNormCNF [[0, 15], [9, 16], [14, 17], [9, 10, 17], [10, 11, 18], [14, 15, 18]] = true := rfl
  have hr1_13 : restrictCNF [[0, 15], [9, 16], [9, 10, 17], [10, 11, 18], [13, 14, 17], [14, 15, 18]] 13 true = [[0, 15], [9, 16], [9, 10, 17], [10, 11, 18], [14, 15, 18]] := rfl
  have hn1_13 : isNormCNF [[0, 15], [9, 16], [9, 10, 17], [10, 11, 18], [14, 15, 18]] = true := rfl
  have hr0_14 : restrictCNF [[0, 15], [9, 16], [9, 10, 17], [10, 11, 18], [13, 14, 17], [14, 15, 18]] 14 false = [[0, 15], [9, 16], [13, 17], [15, 18], [9, 10, 17], [10, 11, 18]] := rfl
  have hn0_14 : isNormCNF [[0, 15], [9, 16], [13, 17], [15, 18], [9, 10, 17], [10, 11, 18]] = true := rfl
  have hr1_14 : restrictCNF [[0, 15], [9, 16], [9, 10, 17], [10, 11, 18], [13, 14, 17], [14, 15, 18]] 14 true = [[0, 15], [9, 16], [9, 10, 17], [10, 11, 18]] := rfl
  have hn1_14 : isNormCNF [[0, 15], [9, 16], [9, 10, 17], [10, 11, 18]] = true := rfl
  have hr0_15 : restrictCNF [[0, 15], [9, 16], [9, 10, 17], [10, 11, 18], [13, 14, 17], [14, 15, 18]] 15 false = [[0], [9, 16], [14, 18], [9, 10, 17], [10, 11, 18], [13, 14, 17]] := rfl
  have hn0_15 : isNormCNF [[0], [9, 16], [14, 18], [9, 10, 17], [10, 11, 18], [13, 14, 17]] = true := rfl
  have hr1_15 : restrictCNF [[0, 15], [9, 16], [9, 10, 17], [10, 11, 18], [13, 14, 17], [14, 15, 18]] 15 true = [[9, 16], [9, 10, 17], [10, 11, 18], [13, 14, 17]] := rfl
  have hn1_15 : isNormCNF [[9, 16], [9, 10, 17], [10, 11, 18], [13, 14, 17]] = true := rfl
  have hr0_16 : restrictCNF [[0, 15], [9, 16], [9, 10, 17], [10, 11, 18], [13, 14, 17], [14, 15, 18]] 16 false = [[9], [0, 15], [10, 11, 18], [13, 14, 17], [14, 15, 18]] := rfl
  have hn0_16 : isNormCNF [[9], [0, 15], [10, 11, 18], [13, 14, 17], [14, 15, 18]] = true := rfl
  have hr1_16 : restrictCNF [[0, 15], [9, 16], [9, 10, 17], [10, 11, 18], [13, 14, 17], [14, 15, 18]] 16 true = [[0, 15], [9, 10, 17], [10, 11, 18], [13, 14, 17], [14, 15, 18]] := rfl
  have hr0_17 : restrictCNF [[0, 15], [9, 16], [9, 10, 17], [10, 11, 18], [13, 14, 17], [14, 15, 18]] 17 false = [[0, 15], [9, 10], [9, 16], [13, 14], [10, 11, 18], [14, 15, 18]] := rfl
  have hn0_17 : isNormCNF [[0, 15], [9, 10], [9, 16], [13, 14], [10, 11, 18], [14, 15, 18]] = true := rfl
  have hr1_17 : restrictCNF [[0, 15], [9, 16], [9, 10, 17], [10, 11, 18], [13, 14, 17], [14, 15, 18]] 17 true = [[0, 15], [9, 16], [10, 11, 18], [14, 15, 18]] := rfl
  have hn1_17 : isNormCNF [[0, 15], [9, 16], [10, 11, 18], [14, 15, 18]] = true := rfl
  have hr0_18 : restrictCNF [[0, 15], [9, 16], [9, 10, 17], [10, 11, 18], [13, 14, 17], [14, 15, 18]] 18 false = [[0, 15], [9, 16], [10, 11], [14, 15], [9, 10, 17], [13, 14, 17]] := rfl
  have hn0_18 : isNormCNF [[0, 15], [9, 16], [10, 11], [14, 15], [9, 10, 17], [13, 14, 17]] = true := rfl
  have hr1_18 : restrictCNF [[0, 15], [9, 16], [9, 10, 17], [10, 11, 18], [13, 14, 17], [14, 15, 18]] 18 true = [[0, 15], [9, 16], [9, 10, 17], [13, 14, 17]] := rfl
  have hn1_18 : isNormCNF [[0, 15], [9, 16], [9, 10, 17], [13, 14, 17]] = true := rfl
  cnf_first_gate (vs := [0, 9, 10, 11, 13, 14, 15, 16, 17, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_3004) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_3004) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_2989) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_2989)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_3004) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_3004) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_2989) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_2989)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_3004) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_3004) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2989) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2989)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_3009) (fg_km2_d2 hn hn0_0 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2973) (fg_km2_d2 hn hn1_0 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_3009) (fg_km2_d2 hn hn1_0 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2973)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2944) (fg_km1_d2 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_3004) (fg_km2_d2 hn hn1_0 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2944) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2989)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_0 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_3004) (fg_km6 hn hn0_0 hr0_0 hr1_15 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_3012 rfl (le_of_ble rfl) s_M8_rng_p_2992) (fg_km1_d2 hn hn0_15 hr1_0 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2989) (fg_km1_d1 hn hr1_0 rfl (le_of_ble rfl) s_M8_rng_p_2989)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_3008) (fg_km2_d2 hn hn0_0 hr0_0 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2977) (fg_km2_d2 hn hn1_0 hr1_0 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_3008) (fg_km2_d2 hn hn1_0 hr1_0 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2977)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2954) (fg_km1_d2 hn hn1_17 hr0_0 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_3004) (fg_km2_d2 hn hn1_0 hr1_0 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2954) (fg_km1_d2 hn hn1_17 hr1_0 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2989)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2940) (fg_km1_d2 hn hn1_18 hr0_0 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_3004) (fg_km2_d2 hn hn1_0 hr1_0 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2940) (fg_km1_d2 hn hn1_18 hr1_0 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2989)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_2966) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_2966) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_2961) (fg_km4 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_2961)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_3010) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2984) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_3010) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2984)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_3009) (fg_km2_d2 hn hn0_9 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2973) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_3009) (fg_km2_d2 hn hn1_9 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2973)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2944) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2966) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2944) (fg_km4 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2944)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2966) (fg_km1_d2 hn hn1_15 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2966) (fg_km2_d2 hn hn1_9 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2992) (fg_km5 hn hn1_15 hr1_9 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2962 rfl (le_of_ble rfl) s_M8_rng_p_2966)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_3008) (fg_km2_d2 hn hn0_9 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2977) (fg_km5 hn hn0_16 hr1_9 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2962 rfl (le_of_ble rfl) s_M8_rng_p_2966) (fg_km2_d1 hn hr1_16 rfl (le_of_ble rfl) s_M8_rng_p_2977)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2954) (fg_km1_d2 hn hn1_17 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2966) (fg_km2_d2 hn hn1_9 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2954) (fg_km4 hn hn1_9 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2954)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2940) (fg_km1_d2 hn hn1_18 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2966) (fg_km2_d2 hn hn1_9 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2940) (fg_km4 hn hn1_9 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2940)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_3010) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2984) (fg_km2_d1 hn hr0_11 rfl (le_of_ble rfl) s_M8_rng_p_3010) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2961)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_3009) (fg_km2_d2 hn hn0_10 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2973) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_3009) (fg_km2_d2 hn hn1_10 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2973)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2944) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2961) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2944) (fg_km4 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2944)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2992) (fg_km1_d2 hn hn1_15 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2961) (fg_km2_d2 hn hn1_10 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2992) (fg_km3 hn hn1_15 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2961)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_3008) (fg_km2_d2 hn hn0_10 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2977) (fg_km2_d2 hn hn1_10 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_3008) (fg_km2_d2 hn hn1_10 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2977)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2954) (fg_km1_d2 hn hn1_17 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2961) (fg_km2_d2 hn hn1_10 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2954) (fg_km4 hn hn1_10 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2954)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2940) (fg_km1_d2 hn hn1_18 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2961) (fg_km2_d2 hn hn1_10 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2940) (fg_km4 hn hn1_10 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2940)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_3009) (fg_km2_d2 hn hn0_11 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2973) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_3009) (fg_km2_d2 hn hn1_11 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2973)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2944) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_3010) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2944) (fg_km1_d2 hn hn1_14 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2984)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_3010) (fg_km1_d2 hn hn1_15 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_3010) (fg_km1_d2 hn hn0_15 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2984) (fg_km1_d2 hn hn1_15 hr1_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2984)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_3008) (fg_km2_d2 hn hn0_11 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2977) (fg_km2_d2 hn hn1_11 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_3008) (fg_km2_d2 hn hn1_11 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2977)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2954) (fg_km1_d2 hn hn1_17 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_3010) (fg_km2_d2 hn hn1_11 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2954) (fg_km1_d2 hn hn1_17 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2984)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2940) (fg_km1_d1 hn hr0_11 rfl (le_of_ble rfl) s_M8_rng_p_3010) (fg_km2_d2 hn hn1_11 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2940) (fg_km4 hn hn1_11 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2940)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_3009) (fg_km1_d1 hn hr0_13 rfl (le_of_ble rfl) s_M8_rng_p_3009) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2973) (fg_km4 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2944)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_3009) (fg_km1_d2 hn hn1_15 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_3009) (fg_km1_d2 hn hn0_15 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2973) (fg_km1_d2 hn hn1_15 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2973)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_3008) (fg_km2_d2 hn hn0_13 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2977) (fg_km2_d2 hn hn1_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_3008) (fg_km2_d2 hn hn1_13 hr1_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2977)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_3009) (fg_km1_d1 hn hr0_13 rfl (le_of_ble rfl) s_M8_rng_p_3009) (fg_km1_d2 hn hn0_17 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2973) (fg_km4 hn hn1_13 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2954)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_3009) (fg_km1_d2 hn hn1_18 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_3009) (fg_km1_d2 hn hn0_18 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2973) (fg_km1_d2 hn hn1_18 hr1_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2973)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2944) (fg_km1_d2 hn hn1_15 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2944) (fg_km2_d2 hn hn1_14 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2992) (fg_km3 hn hn1_15 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2944)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_3008) (fg_km2_d2 hn hn0_14 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2977) (fg_km2_d2 hn hn1_14 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_3008) (fg_km2_d2 hn hn1_14 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2977)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2954) (fg_km1_d2 hn hn1_17 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2944) (fg_km2_d2 hn hn1_14 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2954) (fg_km4 hn hn1_14 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2954)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2940) (fg_km1_d2 hn hn1_18 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2944) (fg_km2_d2 hn hn1_14 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2940) (fg_km4 hn hn1_14 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2940)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_3008) (fg_km2_d2 hn hn0_15 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2977) (fg_km2_d2 hn hn1_15 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_3008) (fg_km2_d2 hn hn1_15 hr1_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2977)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2954) (fg_km1_d2 hn hn1_17 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2992) (fg_km2_d2 hn hn1_15 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2954) (fg_km4 hn hn1_15 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2954)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2940) (fg_km1_d2 hn hn1_18 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2992) (fg_km2_d2 hn hn1_15 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2940) (fg_km4 hn hn1_15 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2940)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_3008) (fg_km1_d2 hn hn1_17 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_3008) (fg_km1_d2 hn hn0_17 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2977) (fg_km1_d2 hn hn1_17 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2977)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_3008) (fg_km1_d2 hn hn1_18 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_3008) (fg_km1_d2 hn hn0_18 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2977) (fg_km1_d2 hn hn1_18 hr1_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2977)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2954) (fg_km1_d2 hn hn1_18 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2954) (fg_km2_d2 hn hn1_17 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2940) (fg_km3 hn hn1_18 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2954)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rng_p_3014 : FcLB (evalCNF [[0, 15], [9, 16], [9, 10, 17], [10, 11, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]]) 15 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_2927 s_M8_rng_p_3013

theorem s_M8_rng_p_3015 : FcLB (evalCNF [[0, 15], [9, 16], [4, 11, 12], [9, 10, 17], [10, 11, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]]) 17 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_2888 s_M8_rng_p_3014

theorem s_M8_rng_p_3016 : FcLB (evalCNF [[0, 15], [9, 16], [4, 11, 12], [9, 10, 17], [10, 11, 18], [12, 13, 16], [14, 15, 18], [6, 13, 14, 17]]) 18 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3015

theorem s_M8_rng_p_3017 : FcLB (evalCNF [[0, 15], [9, 16], [4, 11, 12], [10, 11, 18], [12, 13, 16], [14, 15, 18], [2, 9, 10, 17], [6, 13, 14, 17]]) 19 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3016

theorem s_M8_rng_p_3018 : FcLB (evalCNF [[14], [10, 11], [11, 12], [12, 13]]) 5 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1224

theorem s_M8_rng_p_3019 : FcLB (evalCNF [[10, 11], [11, 12], [12, 13], [13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_3020 : FcLB (evalCNF [[10, 11], [11, 12], [12, 13], [13, 14], [14, 15]]) 7 :=
  cnf_split2 (v := 15) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_3018 s_M8_rng_p_3019

theorem s_M8_rng_p_3021 : FcLB (evalCNF [[8, 15], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3020

theorem s_M8_rng_p_3022 : FcLB (evalCNF [[9], [10, 11], [11, 12], [12, 13]]) 5 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2285

theorem s_M8_rng_p_3023 : FcLB (evalCNF [[9, 10], [10, 11], [11, 12], [12, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_3024 : FcLB (evalCNF [[8, 9], [9, 10], [10, 11], [11, 12], [12, 13]]) 7 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_3022 s_M8_rng_p_3023

theorem s_M8_rng_p_3025 : FcLB (evalCNF [[8, 9], [8, 15], [9, 10], [10, 11], [11, 12], [12, 13]]) 8 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3024

theorem s_M8_rng_p_3026 : FcLB (evalCNF [[8], [9, 10], [10, 11], [11, 12]]) 5 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_594

theorem s_M8_rng_p_3027 : FcLB (evalCNF [[8, 9], [9, 10], [10, 11], [11, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_3028 : FcLB (evalCNF [[8, 9], [8, 15], [9, 10], [10, 11], [11, 12]]) 7 :=
  cnf_split2 (v := 15) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_3026 s_M8_rng_p_3027

theorem s_M8_rng_p_3029 : FcLB (evalCNF [[8, 9], [8, 15], [9, 10], [10, 11], [11, 12], [14, 15]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3028

theorem s_M8_rng_p_3030 : FcLB (evalCNF [[15], [11, 12], [12, 13], [13, 14]]) 5 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_479

theorem s_M8_rng_p_3031 : FcLB (evalCNF [[11, 12], [12, 13], [13, 14], [14, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_3032 : FcLB (evalCNF [[8, 15], [11, 12], [12, 13], [13, 14], [14, 15]]) 7 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_3030 s_M8_rng_p_3031

theorem s_M8_rng_p_3033 : FcLB (evalCNF [[8, 9], [8, 15], [11, 12], [12, 13], [13, 14], [14, 15]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3032

theorem s_M8_rng_p_3034 : FcLB (evalCNF [[15], [10, 11], [11, 12], [12, 13], [13, 14]]) 6 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_540

theorem s_M8_rng_p_3035 : FcLB (evalCNF [[9], [15], [10, 11], [11, 12], [12, 13], [13, 14]]) 7 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3034

theorem s_M8_rng_p_3036 : FcLB (evalCNF [[11], [8, 9], [8, 15], [9, 10], [14, 15]]) 6 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_615

theorem s_M8_rng_p_3037 : FcLB (evalCNF [[11], [13], [8, 9], [8, 15], [9, 10], [14, 15]]) 7 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3036

theorem s_M8_rng_p_3038 : FcLB (evalCNF [[14], [8, 9], [8, 15], [9, 10], [10, 11]]) 6 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_608

theorem s_M8_rng_p_3039 : FcLB (evalCNF [[12], [14], [8, 9], [8, 15], [9, 10], [10, 11]]) 7 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3038

theorem s_M8_rng_p_3040 : FcLB (evalCNF [[15], [8, 9], [9, 10], [10, 11], [11, 12]]) 6 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3027

theorem s_M8_rng_p_3041 : FcLB (evalCNF [[13], [15], [8, 9], [9, 10], [10, 11], [11, 12]]) 7 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3040

theorem s_M8_rng_p_3042 : FcLB (evalCNF [[8], [11, 12], [12, 13], [13, 14], [14, 15]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3031

theorem s_M8_rng_p_3043 : FcLB (evalCNF [[8], [10], [11, 12], [12, 13], [13, 14], [14, 15]]) 7 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3042

theorem s_M8_rng_p_3044 : FcLB (evalCNF [[8, 9], [8, 15], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15]]) 11 :=
  have hn : isNormCNF [[8, 9], [8, 15], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15]] = true := rfl
  have hr0_8 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15]] 8 false = [[9], [15], [10, 11], [11, 12], [12, 13], [13, 14]] := rfl
  have hn0_8 : isNormCNF [[9], [15], [10, 11], [11, 12], [12, 13], [13, 14]] = true := rfl
  have hr1_8 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15]] 8 true = [[9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15]] := rfl
  have hn1_8 : isNormCNF [[9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15]] = true := rfl
  have hr0_9 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15]] 9 false = [[8], [10], [11, 12], [12, 13], [13, 14], [14, 15]] := rfl
  have hn0_9 : isNormCNF [[8], [10], [11, 12], [12, 13], [13, 14], [14, 15]] = true := rfl
  have hr1_9 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15]] 9 true = [[8, 15], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15]] := rfl
  have hn1_9 : isNormCNF [[8, 15], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15]] = true := rfl
  have hr0_10 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15]] 10 false = [[9], [11], [8, 15], [12, 13], [13, 14], [14, 15]] := rfl
  have hn0_10 : isNormCNF [[9], [11], [8, 15], [12, 13], [13, 14], [14, 15]] = true := rfl
  have hr1_10 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15]] 10 true = [[8, 9], [8, 15], [11, 12], [12, 13], [13, 14], [14, 15]] := rfl
  have hn1_10 : isNormCNF [[8, 9], [8, 15], [11, 12], [12, 13], [13, 14], [14, 15]] = true := rfl
  have hr0_11 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15]] 11 false = [[10], [12], [8, 9], [8, 15], [13, 14], [14, 15]] := rfl
  have hn0_11 : isNormCNF [[10], [12], [8, 9], [8, 15], [13, 14], [14, 15]] = true := rfl
  have hr1_11 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15]] 11 true = [[8, 9], [8, 15], [9, 10], [12, 13], [13, 14], [14, 15]] := rfl
  have hn1_11 : isNormCNF [[8, 9], [8, 15], [9, 10], [12, 13], [13, 14], [14, 15]] = true := rfl
  have hr0_12 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15]] 12 false = [[11], [13], [8, 9], [8, 15], [9, 10], [14, 15]] := rfl
  have hn0_12 : isNormCNF [[11], [13], [8, 9], [8, 15], [9, 10], [14, 15]] = true := rfl
  have hr1_12 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15]] 12 true = [[8, 9], [8, 15], [9, 10], [10, 11], [13, 14], [14, 15]] := rfl
  have hn1_12 : isNormCNF [[8, 9], [8, 15], [9, 10], [10, 11], [13, 14], [14, 15]] = true := rfl
  have hr0_13 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15]] 13 false = [[12], [14], [8, 9], [8, 15], [9, 10], [10, 11]] := rfl
  have hn0_13 : isNormCNF [[12], [14], [8, 9], [8, 15], [9, 10], [10, 11]] = true := rfl
  have hr1_13 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15]] 13 true = [[8, 9], [8, 15], [9, 10], [10, 11], [11, 12], [14, 15]] := rfl
  have hn1_13 : isNormCNF [[8, 9], [8, 15], [9, 10], [10, 11], [11, 12], [14, 15]] = true := rfl
  have hr0_14 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15]] 14 false = [[13], [15], [8, 9], [9, 10], [10, 11], [11, 12]] := rfl
  have hn0_14 : isNormCNF [[13], [15], [8, 9], [9, 10], [10, 11], [11, 12]] = true := rfl
  have hr1_14 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15]] 14 true = [[8, 9], [8, 15], [9, 10], [10, 11], [11, 12], [12, 13]] := rfl
  have hn1_14 : isNormCNF [[8, 9], [8, 15], [9, 10], [10, 11], [11, 12], [12, 13]] = true := rfl
  have hr0_15 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15]] 15 false = [[8], [14], [9, 10], [10, 11], [11, 12], [12, 13]] := rfl
  have hn0_15 : isNormCNF [[8], [14], [9, 10], [10, 11], [11, 12], [12, 13]] = true := rfl
  have hr1_15 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15]] 15 true = [[8, 9], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14]] := rfl
  cnf_first_gate (vs := [8, 9, 10, 11, 12, 13, 14, 15]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_3043 rfl (le_of_ble rfl) s_M8_rng_p_3021) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_3021) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_613) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_3021)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_3035 rfl (le_of_ble rfl) s_M8_rng_p_613) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_3033) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_613) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_613)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_571 rfl (le_of_ble rfl) s_M8_rng_p_538) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_538) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_613) (fg_km2_d2 hn hn1_8 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_538)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_3035 rfl (le_of_ble rfl) s_M8_rng_p_613) (fg_km2_d2 hn hn0_8 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_610) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_613) (fg_km1_d2 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_613)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_3039 rfl (le_of_ble rfl) s_M8_rng_p_3029) (fg_km2_d2 hn hn0_8 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_3029) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_613) (fg_km2_d2 hn hn1_8 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_3029)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_3041 rfl (le_of_ble rfl) s_M8_rng_p_3025) (fg_km2_d2 hn hn0_8 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_3025) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_613) (fg_km2_d2 hn hn1_8 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_3025)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_583 rfl (le_of_ble rfl) s_M8_rng_p_542) (fg_km2_d2 hn hn0_8 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_542) (fg_km1_d2 hn hn0_15 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_613) (fg_km2_d2 hn hn1_8 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_542)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_3043 rfl (le_of_ble rfl) s_M8_rng_p_3021) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_3033) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_3021) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_3021)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_3043 rfl (le_of_ble rfl) s_M8_rng_p_3021) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_538) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_3021) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_3021)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_3043 rfl (le_of_ble rfl) s_M8_rng_p_3021) (fg_km2_d2 hn hn0_9 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_610) (fg_km1_d2 hn hn0_12 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_3021) (fg_km1_d2 hn hn1_12 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_3021)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_3043 rfl (le_of_ble rfl) s_M8_rng_p_3021) (fg_km2_d2 hn hn0_9 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_3029) (fg_km1_d2 hn hn0_13 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_3021) (fg_km1_d2 hn hn1_13 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_3021)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_3043 rfl (le_of_ble rfl) s_M8_rng_p_3021) (fg_km2_d2 hn hn0_9 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_3025) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_3021) (fg_km1_d2 hn hn1_14 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_3021)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_583 rfl (le_of_ble rfl) s_M8_rng_p_542) (fg_km2_d2 hn hn0_9 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_542) (fg_km1_d2 hn hn0_15 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_3021) (fg_km2_d2 hn hn1_9 hr1_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_542)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_571 rfl (le_of_ble rfl) s_M8_rng_p_538) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_538) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_3033) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_538)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_3037 rfl (le_of_ble rfl) s_M8_rng_p_610) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_610) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_3033) (fg_km2_d2 hn hn1_10 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_610)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_3039 rfl (le_of_ble rfl) s_M8_rng_p_3029) (fg_km2_d2 hn hn0_10 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_3029) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_3033) (fg_km2_d2 hn hn1_10 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_3029)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_3041 rfl (le_of_ble rfl) s_M8_rng_p_3025) (fg_km2_d2 hn hn0_10 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_3025) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_3033) (fg_km2_d2 hn hn1_10 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_3025)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_583 rfl (le_of_ble rfl) s_M8_rng_p_542) (fg_km2_d2 hn hn0_10 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_542) (fg_km1_d2 hn hn0_15 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_3033) (fg_km2_d2 hn hn1_10 hr1_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_542)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_571 rfl (le_of_ble rfl) s_M8_rng_p_538) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_610) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_538) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_538)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_571 rfl (le_of_ble rfl) s_M8_rng_p_538) (fg_km2_d2 hn hn0_11 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_3029) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_538) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_538)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_3041 rfl (le_of_ble rfl) s_M8_rng_p_3025) (fg_km2_d2 hn hn0_11 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_3025) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_538) (fg_km2_d2 hn hn1_11 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_3025)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_583 rfl (le_of_ble rfl) s_M8_rng_p_542) (fg_km2_d2 hn hn0_11 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_542) (fg_km1_d2 hn hn0_15 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_538) (fg_km2_d2 hn hn1_11 hr1_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_542)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_3039 rfl (le_of_ble rfl) s_M8_rng_p_3029) (fg_km2_d2 hn hn0_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_3029) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_610) (fg_km2_d2 hn hn1_12 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_3029)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_3041 rfl (le_of_ble rfl) s_M8_rng_p_3025) (fg_km2_d2 hn hn0_12 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_3025) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_610) (fg_km2_d2 hn hn1_12 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_3025)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_583 rfl (le_of_ble rfl) s_M8_rng_p_542) (fg_km2_d2 hn hn0_12 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_542) (fg_km1_d2 hn hn0_15 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_610) (fg_km2_d2 hn hn1_12 hr1_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_542)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_3041 rfl (le_of_ble rfl) s_M8_rng_p_3025) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_3025) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_3029) (fg_km2_d2 hn hn1_13 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_3025)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_583 rfl (le_of_ble rfl) s_M8_rng_p_542) (fg_km2_d2 hn hn0_13 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_542) (fg_km1_d2 hn hn0_15 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_3029) (fg_km2_d2 hn hn1_13 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_542)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_14 hr0_14 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_583 rfl (le_of_ble rfl) s_M8_rng_p_542) (fg_km2_d2 hn hn0_14 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_542) (fg_km1_d2 hn hn0_15 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_3025) (fg_km2_d2 hn hn1_14 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_542)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rng_p_3045 : FcLB (evalCNF [[8, 9], [8, 15], [10, 11], [11, 12], [12, 13], [14, 15], [9, 10, 17], [13, 14, 17]]) 12 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3044

theorem s_M8_rng_p_3046 : FcLB (evalCNF [[8, 9], [8, 15], [10, 11], [12, 13], [14, 15], [4, 11, 12], [9, 10, 17], [13, 14, 17]]) 13 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3045

theorem s_M8_rng_p_3047 : FcLB (evalCNF [[10, 17], [12, 13], [13, 17]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_3048 : FcLB (evalCNF [[10, 11], [10, 17], [13, 17]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_3049 : FcLB (evalCNF [[11], [13], [10, 17]]) 3 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1041

theorem s_M8_rng_p_3050 : FcLB (evalCNF [[12], [17], [10, 11]]) 3 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1273

theorem s_M8_rng_p_3051 : FcLB (evalCNF [[11], [17], [12, 13]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2193

theorem s_M8_rng_p_3052 : FcLB (evalCNF [[10], [12], [13, 17]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_143

theorem s_M8_rng_p_3053 : FcLB (evalCNF [[10, 11], [10, 17], [11, 12], [12, 13], [13, 17]]) 7 :=
  have hn : isNormCNF [[10, 11], [10, 17], [11, 12], [12, 13], [13, 17]] = true := rfl
  have hr0_10 : restrictCNF [[10, 11], [10, 17], [11, 12], [12, 13], [13, 17]] 10 false = [[11], [17], [12, 13]] := rfl
  have hn0_10 : isNormCNF [[11], [17], [12, 13]] = true := rfl
  have hr1_10 : restrictCNF [[10, 11], [10, 17], [11, 12], [12, 13], [13, 17]] 10 true = [[11, 12], [12, 13], [13, 17]] := rfl
  have hn1_10 : isNormCNF [[11, 12], [12, 13], [13, 17]] = true := rfl
  have hr0_11 : restrictCNF [[10, 11], [10, 17], [11, 12], [12, 13], [13, 17]] 11 false = [[10], [12], [13, 17]] := rfl
  have hn0_11 : isNormCNF [[10], [12], [13, 17]] = true := rfl
  have hr1_11 : restrictCNF [[10, 11], [10, 17], [11, 12], [12, 13], [13, 17]] 11 true = [[10, 17], [12, 13], [13, 17]] := rfl
  have hn1_11 : isNormCNF [[10, 17], [12, 13], [13, 17]] = true := rfl
  have hr0_12 : restrictCNF [[10, 11], [10, 17], [11, 12], [12, 13], [13, 17]] 12 false = [[11], [13], [10, 17]] := rfl
  have hn0_12 : isNormCNF [[11], [13], [10, 17]] = true := rfl
  have hr1_12 : restrictCNF [[10, 11], [10, 17], [11, 12], [12, 13], [13, 17]] 12 true = [[10, 11], [10, 17], [13, 17]] := rfl
  have hn1_12 : isNormCNF [[10, 11], [10, 17], [13, 17]] = true := rfl
  have hr0_13 : restrictCNF [[10, 11], [10, 17], [11, 12], [12, 13], [13, 17]] 13 false = [[12], [17], [10, 11]] := rfl
  have hn0_13 : isNormCNF [[12], [17], [10, 11]] = true := rfl
  have hr1_13 : restrictCNF [[10, 11], [10, 17], [11, 12], [12, 13], [13, 17]] 13 true = [[10, 11], [10, 17], [11, 12]] := rfl
  have hr0_17 : restrictCNF [[10, 11], [10, 17], [11, 12], [12, 13], [13, 17]] 17 false = [[10], [13], [11, 12]] := rfl
  have hn0_17 : isNormCNF [[10], [13], [11, 12]] = true := rfl
  have hr1_17 : restrictCNF [[10, 11], [10, 17], [11, 12], [12, 13], [13, 17]] 17 true = [[10, 11], [11, 12], [12, 13]] := rfl
  have hn1_17 : isNormCNF [[10, 11], [11, 12], [12, 13]] = true := rfl
  cnf_first_gate (vs := [10, 11, 12, 13, 17]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_3051 rfl (le_of_ble rfl) s_M8_rng_p_1227) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_3047) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1227) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1227)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_3051 rfl (le_of_ble rfl) s_M8_rng_p_1227) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_3048) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1227) (fg_km1_d2 hn hn1_12 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1227)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_3050 rfl (le_of_ble rfl) s_M8_rng_p_1794) (fg_km2_d2 hn hn0_10 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1794) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1227) (fg_km2_d2 hn hn1_10 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1794)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_10 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_3051 rfl (le_of_ble rfl) s_M8_rng_p_1227) (fg_km2_d2 hn hn0_10 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2285) (fg_km1_d2 hn hn0_17 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1227) (fg_km1_d2 hn hn1_17 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1227)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_3049 rfl (le_of_ble rfl) s_M8_rng_p_3048) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_3048) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_3047) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_3048)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_3050 rfl (le_of_ble rfl) s_M8_rng_p_1794) (fg_km2_d2 hn hn0_11 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1794) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_3047) (fg_km2_d2 hn hn1_11 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1794)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_11 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_3052 rfl (le_of_ble rfl) s_M8_rng_p_3047) (fg_km2_d2 hn hn0_11 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2285) (fg_km1_d2 hn hn0_17 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_3047) (fg_km1_d2 hn hn1_17 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_3047)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_3050 rfl (le_of_ble rfl) s_M8_rng_p_1794) (fg_km2_d2 hn hn0_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1794) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_3048) (fg_km2_d2 hn hn1_12 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1794)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_3049 rfl (le_of_ble rfl) s_M8_rng_p_3048) (fg_km2_d2 hn hn0_12 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2285) (fg_km1_d2 hn hn0_17 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_3048) (fg_km1_d2 hn hn1_17 hr1_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_3048)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_13 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_3050 rfl (le_of_ble rfl) s_M8_rng_p_1794) (fg_km2_d2 hn hn0_13 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2285) (fg_km1_d2 hn hn0_17 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1794) (fg_km1_d2 hn hn1_17 hr1_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1794)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_M8_rng_p_3054 : FcLB (evalCNF [[10, 11], [11, 12], [12, 13], [13, 17], [9, 10, 17]]) 8 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3053

theorem s_M8_rng_p_3055 : FcLB (evalCNF [[10, 11], [11, 12], [12, 13], [9, 10, 17], [13, 14, 17]]) 9 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3054

theorem s_M8_rng_p_3056 : FcLB (evalCNF [[8, 9], [10, 11], [11, 12], [12, 13], [9, 10, 17], [13, 14, 17]]) 10 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3055

theorem s_M8_rng_p_3057 : FcLB (evalCNF [[8, 9], [10, 11], [11, 12], [12, 13], [14, 15], [9, 10, 17], [13, 14, 17]]) 11 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3056

theorem s_M8_rng_p_3058 : FcLB (evalCNF [[8, 9], [10, 11], [9, 10, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_3059 : FcLB (evalCNF [[8, 9], [10, 11]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1427

theorem s_M8_rng_p_3060 : FcLB (evalCNF [[17], [8, 9], [10, 11]]) 4 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3059

theorem s_M8_rng_p_3061 : FcLB (evalCNF [[8, 9], [13, 17]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_329

theorem s_M8_rng_p_3062 : FcLB (evalCNF [[10], [8, 9], [13, 17]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3061

theorem s_M8_rng_p_3063 : FcLB (evalCNF [[8, 9], [10, 11], [13, 17], [9, 10, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 13) (v2 := 11) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_3058 s_M8_rng_p_234 s_M8_rng_p_3060 s_M8_rng_p_3062 s_M8_rng_p_1863

theorem s_M8_rng_p_3064 : FcLB (evalCNF [[8, 9], [10, 11], [9, 10, 17], [13, 14, 17]]) 8 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3063

theorem s_M8_rng_p_3065 : FcLB (evalCNF [[8, 9], [10, 11], [14, 15], [9, 10, 17], [13, 14, 17]]) 9 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3064

theorem s_M8_rng_p_3066 : FcLB (evalCNF [[8, 9], [10, 11], [14, 17], [9, 10, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 14) (v2 := 11) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_3058 s_M8_rng_p_1857 s_M8_rng_p_3060 s_M8_rng_p_1862 s_M8_rng_p_1863

theorem s_M8_rng_p_3067 : FcLB (evalCNF [[8, 9], [10, 11], [9, 10, 17], [13, 14, 17]]) 8 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3066

theorem s_M8_rng_p_3068 : FcLB (evalCNF [[8, 9], [10, 11], [12, 13], [9, 10, 17], [13, 14, 17]]) 9 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3067

theorem s_M8_rng_p_3069 : FcLB (evalCNF [[14], [8, 9], [10, 11], [9, 10, 17]]) 6 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3058

theorem s_M8_rng_p_3070 : FcLB (evalCNF [[8, 9], [10, 11], [14, 15], [9, 10, 17]]) 7 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3069

theorem s_M8_rng_p_3071 : FcLB (evalCNF [[13], [8, 9], [10, 11], [14, 15], [9, 10, 17]]) 8 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3070

theorem s_M8_rng_p_3072 : FcLB (evalCNF [[12], [8, 9], [10, 11], [9, 10, 17]]) 6 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3058

theorem s_M8_rng_p_3073 : FcLB (evalCNF [[8, 9], [10, 11], [12, 13], [9, 10, 17]]) 7 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3072

theorem s_M8_rng_p_3074 : FcLB (evalCNF [[14], [8, 9], [10, 11], [12, 13], [9, 10, 17]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3073

theorem s_M8_rng_p_3075 : FcLB (evalCNF [[8, 9], [10, 11], [9, 10, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_3076 : FcLB (evalCNF [[13], [8, 9], [10, 11], [9, 10, 17]]) 6 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3075

theorem s_M8_rng_p_3077 : FcLB (evalCNF [[13], [14], [8, 9], [10, 11], [9, 10, 17]]) 7 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3076

theorem s_M8_rng_p_3078 : FcLB (evalCNF [[8, 9], [10, 11], [12, 13], [14, 15], [9, 10, 17], [13, 14, 17]]) 11 :=
  cnf_f1_pair_cc (v1 := 12) (v2 := 15) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_3065 s_M8_rng_p_3068 s_M8_rng_p_3071 s_M8_rng_p_3074 s_M8_rng_p_3077

theorem s_M8_rng_p_3079 : FcLB (evalCNF [[8, 9], [10, 11], [12, 13], [14, 15], [4, 11, 12], [9, 10, 17], [13, 14, 17]]) 13 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_3057 s_M8_rng_p_3078

theorem s_M8_rng_p_3080 : FcLB (evalCNF [[8, 9], [10, 11], [12, 13], [14, 15], [0, 8, 15], [4, 11, 12], [9, 10, 17], [13, 14, 17]]) 15 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_3046 s_M8_rng_p_3079

theorem s_M8_rng_p_3081 : FcLB (evalCNF [[8, 9], [10, 11], [12, 13], [14, 15], [0, 8, 15], [4, 11, 12], [9, 10, 17], [6, 13, 14, 17]]) 16 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3080

theorem s_M8_rng_p_3082 : FcLB (evalCNF [[8, 9], [10, 11], [12, 13], [14, 15], [0, 8, 15], [4, 11, 12], [2, 9, 10, 17], [6, 13, 14, 17]]) 17 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3081

theorem s_M8_rng_p_3083 : FcLB (evalCNF [[11, 12], [14, 18], [8, 9, 16], [10, 11, 18], [12, 13, 16], [13, 14, 17], [2, 9, 10, 17]]) 15 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2132

theorem s_M8_rng_p_3084 : FcLB (evalCNF [[11, 12], [14, 18], [8, 9, 16], [10, 11, 18], [12, 13, 16], [2, 9, 10, 17], [6, 13, 14, 17]]) 16 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3083

theorem s_M8_rng_p_3085 : FcLB (evalCNF [[11, 12], [8, 9, 16], [10, 11, 18], [12, 13, 16], [14, 15, 18], [2, 9, 10, 17], [6, 13, 14, 17]]) 17 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3084

theorem s_M8_rng_p_3086 : FcLB (evalCNF [[4, 11, 12], [8, 9, 16], [10, 11, 18], [12, 13, 16], [14, 15, 18], [2, 9, 10, 17], [6, 13, 14, 17]]) 18 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3085

theorem s_M8_rng_p_3087 : FcLB (evalCNF [[9, 16], [10, 11], [11, 12], [12, 16], [2, 9, 10]]) 8 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1644

theorem s_M8_rng_p_3088 : FcLB (evalCNF [[9, 16], [11, 12], [12, 16], [2, 9, 10], [10, 11, 18]]) 9 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3087

theorem s_M8_rng_p_3089 : FcLB (evalCNF [[9, 16], [11, 12], [2, 9, 10], [10, 11, 18], [12, 13, 16]]) 10 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3088

theorem s_M8_rng_p_3090 : FcLB (evalCNF [[9, 16], [2, 9, 10], [4, 11, 12], [10, 11, 18], [12, 13, 16]]) 11 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3089

theorem s_M8_rng_p_3091 : FcLB (evalCNF [[2, 9, 10], [4, 11, 12], [8, 9, 16], [10, 11, 18], [12, 13, 16]]) 12 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3090

theorem s_M8_rng_p_3092 : FcLB (evalCNF [[11], [8, 15], [9, 10], [13, 16], [8, 9, 16]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_910

theorem s_M8_rng_p_3093 : FcLB (evalCNF [[4, 11], [8, 15], [9, 10], [13, 16], [8, 9, 16]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3092

theorem s_M8_rng_p_3094 : FcLB (evalCNF [[4, 11], [8, 15], [13, 16], [2, 9, 10], [8, 9, 16]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3093

theorem s_M8_rng_p_3095 : FcLB (evalCNF [[4, 11], [9, 10], [13, 16], [8, 9, 16], [10, 11, 18]]) 9 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1574

theorem s_M8_rng_p_3096 : FcLB (evalCNF [[4, 11], [13, 16], [2, 9, 10], [8, 9, 16], [10, 11, 18]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3095

theorem s_M8_rng_p_3097 : FcLB (evalCNF [[13], [4, 11], [9, 10], [15, 18], [10, 11, 18]]) 8 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1532

theorem s_M8_rng_p_3098 : FcLB (evalCNF [[4, 11], [9, 10], [13, 16], [15, 18], [10, 11, 18]]) 9 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3097

theorem s_M8_rng_p_3099 : FcLB (evalCNF [[4, 11], [13, 16], [15, 18], [2, 9, 10], [10, 11, 18]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3098

theorem s_M8_rng_p_3100 : FcLB (evalCNF [[2, 10], [4, 11], [10, 11, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_3101 : FcLB (evalCNF [[2, 10]]) 1 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_658

theorem s_M8_rng_p_3102 : FcLB (evalCNF [[11], [2, 10]]) 2 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3101

theorem s_M8_rng_p_3103 : FcLB (evalCNF [[2, 10], [4, 11]]) 3 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3102

theorem s_M8_rng_p_3104 : FcLB (evalCNF [[18], [2, 10], [4, 11]]) 4 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3103

theorem s_M8_rng_p_3105 : FcLB (evalCNF [[2, 10], [4, 11], [15, 18], [10, 11, 18]]) 7 :=
  cnf_f1_pair_cc (v1 := 2) (v2 := 15) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_1132 s_M8_rng_p_3100 s_M8_rng_p_1579 s_M8_rng_p_3104 s_M8_rng_p_1125

theorem s_M8_rng_p_3106 : FcLB (evalCNF [[8], [2, 10], [4, 11], [15, 18], [10, 11, 18]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3105

theorem s_M8_rng_p_3107 : FcLB (evalCNF [[2, 10], [4, 11], [8, 15], [15, 18], [10, 11, 18]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3105

theorem s_M8_rng_p_3108 : FcLB (evalCNF [[2, 10], [4, 11], [8, 15], [8, 16], [15, 18], [10, 11, 18]]) 10 :=
  cnf_split2 (v := 16) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_3106 s_M8_rng_p_3107

theorem s_M8_rng_p_3109 : FcLB (evalCNF [[2, 10], [4, 11], [8, 15], [8, 16], [13, 16], [15, 18], [10, 11, 18]]) 11 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3108

theorem s_M8_rng_p_3110 : FcLB (evalCNF [[8, 9], [8, 15], [15, 18], [2, 9, 10], [10, 11, 18]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1570

theorem s_M8_rng_p_3111 : FcLB (evalCNF [[4, 11], [8, 9], [8, 15], [15, 18], [2, 9, 10], [10, 11, 18]]) 10 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3110

theorem s_M8_rng_p_3112 : FcLB (evalCNF [[13], [4, 11], [8, 9], [8, 15], [15, 18], [2, 9, 10], [10, 11, 18]]) 11 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3111

theorem s_M8_rng_p_3113 : FcLB (evalCNF [[2, 9], [8, 15], [8, 9, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_3114 : FcLB (evalCNF [[2, 9], [8, 15]]) 3 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_639

theorem s_M8_rng_p_3115 : FcLB (evalCNF [[16], [2, 9], [8, 15]]) 4 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3114

theorem s_M8_rng_p_3116 : FcLB (evalCNF [[2, 9], [13, 16]]) 3 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1003

theorem s_M8_rng_p_3117 : FcLB (evalCNF [[8], [2, 9], [13, 16]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3116

theorem s_M8_rng_p_3118 : FcLB (evalCNF [[8], [2, 9]]) 2 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_779

theorem s_M8_rng_p_3119 : FcLB (evalCNF [[8], [16], [2, 9]]) 3 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3118

theorem s_M8_rng_p_3120 : FcLB (evalCNF [[2, 9], [8, 15], [13, 16], [8, 9, 16]]) 7 :=
  cnf_f1_pair_cc (v1 := 13) (v2 := 15) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_3113 s_M8_rng_p_770 s_M8_rng_p_3115 s_M8_rng_p_3117 s_M8_rng_p_3119

theorem s_M8_rng_p_3121 : FcLB (evalCNF [[18], [2, 9], [8, 15], [13, 16], [8, 9, 16]]) 8 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3120

theorem s_M8_rng_p_3122 : FcLB (evalCNF [[2, 9], [8, 15], [13, 16], [15, 18], [8, 9, 16]]) 8 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3120

theorem s_M8_rng_p_3123 : FcLB (evalCNF [[2, 9], [8, 15], [11, 18], [13, 16], [15, 18], [8, 9, 16]]) 10 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_3121 s_M8_rng_p_3122

theorem s_M8_rng_p_3124 : FcLB (evalCNF [[2, 9], [4, 11], [8, 15], [11, 18], [13, 16], [15, 18], [8, 9, 16]]) 11 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3123

theorem s_M8_rng_p_3125 : FcLB (evalCNF [[8, 15], [15, 18], [2, 9, 10], [8, 9, 16], [10, 11, 18]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1316

theorem s_M8_rng_p_3126 : FcLB (evalCNF [[4, 11], [8, 15], [15, 18], [2, 9, 10], [8, 9, 16], [10, 11, 18]]) 11 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3125

theorem s_M8_rng_p_3127 : FcLB (evalCNF [[8, 15], [10, 18], [13, 16], [15, 18], [8, 9, 16]]) 8 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_27

theorem s_M8_rng_p_3128 : FcLB (evalCNF [[8, 15], [13, 16], [15, 18], [8, 9, 16], [10, 11, 18]]) 9 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3127

theorem s_M8_rng_p_3129 : FcLB (evalCNF [[4, 11], [8, 15], [13, 16], [15, 18], [8, 9, 16], [10, 11, 18]]) 10 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3128

theorem s_M8_rng_p_3130 : FcLB (evalCNF [[8, 15], [15, 18], [2, 9, 10], [8, 9, 16], [10, 11, 18]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1329

theorem s_M8_rng_p_3131 : FcLB (evalCNF [[8, 15], [13, 16], [15, 18], [2, 9, 10], [8, 9, 16], [10, 11, 18]]) 11 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3130

theorem s_M8_rng_p_3132 : FcLB (evalCNF [[4, 11], [10, 11], [13, 16], [2, 9, 10], [8, 9, 16]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1574

theorem s_M8_rng_p_3133 : FcLB (evalCNF [[15], [4, 11], [10, 11], [13, 16], [2, 9, 10], [8, 9, 16]]) 10 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3132

theorem s_M8_rng_p_3134 : FcLB (evalCNF [[8, 15], [10, 18], [15, 18], [2, 9, 10], [8, 9, 16]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_899

theorem s_M8_rng_p_3135 : FcLB (evalCNF [[8, 15], [10, 18], [13, 16], [15, 18], [2, 9, 10], [8, 9, 16]]) 10 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3134

theorem s_M8_rng_p_3136 : FcLB (evalCNF [[4], [8, 15], [10, 18], [13, 16], [15, 18], [2, 9, 10], [8, 9, 16]]) 11 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3135

theorem s_M8_rng_p_3137 : FcLB (evalCNF [[4, 11], [9, 16], [13, 16], [2, 9, 10], [10, 11, 18]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1064

theorem s_M8_rng_p_3138 : FcLB (evalCNF [[15], [4, 11], [9, 16], [13, 16], [2, 9, 10], [10, 11, 18]]) 10 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3137

theorem s_M8_rng_p_3139 : FcLB (evalCNF [[2, 9], [8, 15], [13, 16], [15, 18], [8, 9, 16]]) 8 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_666

theorem s_M8_rng_p_3140 : FcLB (evalCNF [[8, 15], [13, 16], [15, 18], [2, 9, 10], [8, 9, 16]]) 9 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3139

theorem s_M8_rng_p_3141 : FcLB (evalCNF [[11], [8, 15], [13, 16], [15, 18], [2, 9, 10], [8, 9, 16]]) 10 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3140

theorem s_M8_rng_p_3142 : FcLB (evalCNF [[4, 11], [8, 15], [15, 18], [2, 9, 10], [10, 11, 18]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3107

theorem s_M8_rng_p_3143 : FcLB (evalCNF [[16], [4, 11], [8, 15], [15, 18], [2, 9, 10], [10, 11, 18]]) 10 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3142

theorem s_M8_rng_p_3144 : FcLB (evalCNF [[8, 15], [9, 10], [13, 16], [15, 18], [8, 9, 16], [10, 11, 18]]) 10 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1329

theorem s_M8_rng_p_3145 : FcLB (evalCNF [[4, 11], [8, 15], [9, 10], [13, 16], [15, 18], [8, 9, 16], [10, 11, 18]]) 11 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3144

set_option maxHeartbeats 4000000 in
theorem s_M8_rng_p_3146 : FcLB (evalCNF [[4, 11], [8, 15], [13, 16], [15, 18], [2, 9, 10], [8, 9, 16], [10, 11, 18]]) 13 :=
  have hn : isNormCNF [[4, 11], [8, 15], [13, 16], [15, 18], [2, 9, 10], [8, 9, 16], [10, 11, 18]] = true := rfl
  have hr0_2 : restrictCNF [[4, 11], [8, 15], [13, 16], [15, 18], [2, 9, 10], [8, 9, 16], [10, 11, 18]] 2 false = [[4, 11], [8, 15], [9, 10], [13, 16], [15, 18], [8, 9, 16], [10, 11, 18]] := rfl
  have hn0_2 : isNormCNF [[4, 11], [8, 15], [9, 10], [13, 16], [15, 18], [8, 9, 16], [10, 11, 18]] = true := rfl
  have hr1_2 : restrictCNF [[4, 11], [8, 15], [13, 16], [15, 18], [2, 9, 10], [8, 9, 16], [10, 11, 18]] 2 true = [[4, 11], [8, 15], [13, 16], [15, 18], [8, 9, 16], [10, 11, 18]] := rfl
  have hn1_2 : isNormCNF [[4, 11], [8, 15], [13, 16], [15, 18], [8, 9, 16], [10, 11, 18]] = true := rfl
  have hr0_4 : restrictCNF [[4, 11], [8, 15], [13, 16], [15, 18], [2, 9, 10], [8, 9, 16], [10, 11, 18]] 4 false = [[11], [8, 15], [13, 16], [15, 18], [2, 9, 10], [8, 9, 16]] := rfl
  have hn0_4 : isNormCNF [[11], [8, 15], [13, 16], [15, 18], [2, 9, 10], [8, 9, 16]] = true := rfl
  have hr1_4 : restrictCNF [[4, 11], [8, 15], [13, 16], [15, 18], [2, 9, 10], [8, 9, 16], [10, 11, 18]] 4 true = [[8, 15], [13, 16], [15, 18], [2, 9, 10], [8, 9, 16], [10, 11, 18]] := rfl
  have hn1_4 : isNormCNF [[8, 15], [13, 16], [15, 18], [2, 9, 10], [8, 9, 16], [10, 11, 18]] = true := rfl
  have hr0_8 : restrictCNF [[4, 11], [8, 15], [13, 16], [15, 18], [2, 9, 10], [8, 9, 16], [10, 11, 18]] 8 false = [[15], [4, 11], [9, 16], [13, 16], [2, 9, 10], [10, 11, 18]] := rfl
  have hr1_8 : restrictCNF [[4, 11], [8, 15], [13, 16], [15, 18], [2, 9, 10], [8, 9, 16], [10, 11, 18]] 8 true = [[4, 11], [13, 16], [15, 18], [2, 9, 10], [10, 11, 18]] := rfl
  have hr0_9 : restrictCNF [[4, 11], [8, 15], [13, 16], [15, 18], [2, 9, 10], [8, 9, 16], [10, 11, 18]] 9 false = [[2, 10], [4, 11], [8, 15], [8, 16], [13, 16], [15, 18], [10, 11, 18]] := rfl
  have hn0_9 : isNormCNF [[2, 10], [4, 11], [8, 15], [8, 16], [13, 16], [15, 18], [10, 11, 18]] = true := rfl
  have hr1_9 : restrictCNF [[4, 11], [8, 15], [13, 16], [15, 18], [2, 9, 10], [8, 9, 16], [10, 11, 18]] 9 true = [[4, 11], [8, 15], [13, 16], [15, 18], [10, 11, 18]] := rfl
  have hn1_9 : isNormCNF [[4, 11], [8, 15], [13, 16], [15, 18], [10, 11, 18]] = true := rfl
  have hr0_10 : restrictCNF [[4, 11], [8, 15], [13, 16], [15, 18], [2, 9, 10], [8, 9, 16], [10, 11, 18]] 10 false = [[2, 9], [4, 11], [8, 15], [11, 18], [13, 16], [15, 18], [8, 9, 16]] := rfl
  have hn0_10 : isNormCNF [[2, 9], [4, 11], [8, 15], [11, 18], [13, 16], [15, 18], [8, 9, 16]] = true := rfl
  have hr1_10 : restrictCNF [[4, 11], [8, 15], [13, 16], [15, 18], [2, 9, 10], [8, 9, 16], [10, 11, 18]] 10 true = [[4, 11], [8, 15], [13, 16], [15, 18], [8, 9, 16]] := rfl
  have hn1_10 : isNormCNF [[4, 11], [8, 15], [13, 16], [15, 18], [8, 9, 16]] = true := rfl
  have hr0_11 : restrictCNF [[4, 11], [8, 15], [13, 16], [15, 18], [2, 9, 10], [8, 9, 16], [10, 11, 18]] 11 false = [[4], [8, 15], [10, 18], [13, 16], [15, 18], [2, 9, 10], [8, 9, 16]] := rfl
  have hn0_11 : isNormCNF [[4], [8, 15], [10, 18], [13, 16], [15, 18], [2, 9, 10], [8, 9, 16]] = true := rfl
  have hr1_11 : restrictCNF [[4, 11], [8, 15], [13, 16], [15, 18], [2, 9, 10], [8, 9, 16], [10, 11, 18]] 11 true = [[8, 15], [13, 16], [15, 18], [2, 9, 10], [8, 9, 16]] := rfl
  have hn1_11 : isNormCNF [[8, 15], [13, 16], [15, 18], [2, 9, 10], [8, 9, 16]] = true := rfl
  have hr0_13 : restrictCNF [[4, 11], [8, 15], [13, 16], [15, 18], [2, 9, 10], [8, 9, 16], [10, 11, 18]] 13 false = [[16], [4, 11], [8, 15], [15, 18], [2, 9, 10], [10, 11, 18]] := rfl
  have hn0_13 : isNormCNF [[16], [4, 11], [8, 15], [15, 18], [2, 9, 10], [10, 11, 18]] = true := rfl
  have hr1_13 : restrictCNF [[4, 11], [8, 15], [13, 16], [15, 18], [2, 9, 10], [8, 9, 16], [10, 11, 18]] 13 true = [[4, 11], [8, 15], [15, 18], [2, 9, 10], [8, 9, 16], [10, 11, 18]] := rfl
  have hn1_13 : isNormCNF [[4, 11], [8, 15], [15, 18], [2, 9, 10], [8, 9, 16], [10, 11, 18]] = true := rfl
  have hr0_15 : restrictCNF [[4, 11], [8, 15], [13, 16], [15, 18], [2, 9, 10], [8, 9, 16], [10, 11, 18]] 15 false = [[8], [18], [4, 11], [13, 16], [2, 9, 10]] := rfl
  have hn0_15 : isNormCNF [[8], [18], [4, 11], [13, 16], [2, 9, 10]] = true := rfl
  have hr1_15 : restrictCNF [[4, 11], [8, 15], [13, 16], [15, 18], [2, 9, 10], [8, 9, 16], [10, 11, 18]] 15 true = [[4, 11], [13, 16], [2, 9, 10], [8, 9, 16], [10, 11, 18]] := rfl
  have hn1_15 : isNormCNF [[4, 11], [13, 16], [2, 9, 10], [8, 9, 16], [10, 11, 18]] = true := rfl
  have hr0_16 : restrictCNF [[4, 11], [8, 15], [13, 16], [15, 18], [2, 9, 10], [8, 9, 16], [10, 11, 18]] 16 false = [[13], [4, 11], [8, 9], [8, 15], [15, 18], [2, 9, 10], [10, 11, 18]] := rfl
  have hn0_16 : isNormCNF [[13], [4, 11], [8, 9], [8, 15], [15, 18], [2, 9, 10], [10, 11, 18]] = true := rfl
  have hr1_16 : restrictCNF [[4, 11], [8, 15], [13, 16], [15, 18], [2, 9, 10], [8, 9, 16], [10, 11, 18]] 16 true = [[4, 11], [8, 15], [15, 18], [2, 9, 10], [10, 11, 18]] := rfl
  have hn1_16 : isNormCNF [[4, 11], [8, 15], [15, 18], [2, 9, 10], [10, 11, 18]] = true := rfl
  have hr0_18 : restrictCNF [[4, 11], [8, 15], [13, 16], [15, 18], [2, 9, 10], [8, 9, 16], [10, 11, 18]] 18 false = [[15], [4, 11], [10, 11], [13, 16], [2, 9, 10], [8, 9, 16]] := rfl
  have hn0_18 : isNormCNF [[15], [4, 11], [10, 11], [13, 16], [2, 9, 10], [8, 9, 16]] = true := rfl
  have hr1_18 : restrictCNF [[4, 11], [8, 15], [13, 16], [15, 18], [2, 9, 10], [8, 9, 16], [10, 11, 18]] 18 true = [[4, 11], [8, 15], [13, 16], [2, 9, 10], [8, 9, 16]] := rfl
  have hn1_18 : isNormCNF [[4, 11], [8, 15], [13, 16], [2, 9, 10], [8, 9, 16]] = true := rfl
  cnf_first_gate (vs := [2, 4, 8, 9, 10, 11, 13, 15, 16, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_M8_rng_p_3145) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_M8_rng_p_3145) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_M8_rng_p_3129) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_M8_rng_p_3129)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rng_p_3138) (fg_km2_d2 hn hn0_2 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_M8_rng_p_3099) (fg_km2_d2 hn hn1_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rng_p_3138) (fg_km2_d2 hn hn1_2 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_M8_rng_p_3099)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_3145) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_M8_rng_p_3145) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_3129) (fg_km4 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_3109)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_3145) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_M8_rng_p_3145) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_3129) (fg_km4 hn hn1_2 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_3124)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_3145) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_3145) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_3129) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_3129)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_3143) (fg_km2_d2 hn hn0_2 hr0_2 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_3126) (fg_km2_d2 hn hn1_2 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_3143) (fg_km2_d2 hn hn1_2 hr1_2 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_3126)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_2 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_3145) (fg_km2_d2 hn hn0_2 hr0_2 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_3096) (fg_km1_d2 hn hn0_15 hr1_2 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_3129) (fg_km2_d2 hn hn1_2 hr1_2 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_3096)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_3112) (fg_km1_d2 hn hn1_16 hr0_2 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_3145) (fg_km2_d2 hn hn1_2 hr1_2 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_3112) (fg_km1_d2 hn hn1_16 hr1_2 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_3129)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_2 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_3145) (fg_km1_d2 hn hn1_18 hr0_2 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_3145) (fg_km1_d2 hn hn0_18 hr1_2 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_3129) (fg_km1_d2 hn hn1_18 hr1_2 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_3129)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rng_p_3138) (fg_km2_d2 hn hn0_4 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_M8_rng_p_3099) (fg_km2_d2 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rng_p_3138) (fg_km2_d2 hn hn1_4 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_M8_rng_p_3099)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_3109) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_3141) (fg_km2_d2 hn hn1_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_3109) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_3131)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_3124) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_3141) (fg_km2_d2 hn hn1_4 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_3124) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_3131)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_3141) (fg_km4 hn hn0_4 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_3136) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_3131) (fg_km1_d1 hn hr1_4 rfl (le_of_ble rfl) s_M8_rng_p_3131)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_3143) (fg_km2_d2 hn hn0_4 hr0_4 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_3126) (fg_km2_d2 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_3143) (fg_km2_d2 hn hn1_4 hr1_4 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_3126)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_4 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_3141) (fg_km2_d2 hn hn0_4 hr0_4 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_3096) (fg_km1_d2 hn hn0_15 hr1_4 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_3131) (fg_km2_d2 hn hn1_4 hr1_4 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_3096)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_3112) (fg_km1_d2 hn hn1_16 hr0_4 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_3141) (fg_km2_d2 hn hn1_4 hr1_4 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_3112) (fg_km1_d2 hn hn1_16 hr1_4 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_3131)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_4 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_3141) (fg_km1_d2 hn hn1_18 hr0_4 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_3141) (fg_km1_d2 hn hn0_18 hr1_4 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_3131) (fg_km1_d2 hn hn1_18 hr1_4 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_3131)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_3138) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_3138) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_3099) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_3099)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_3138) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_3138) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_3099) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_3099)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_3138) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_3138) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_3099) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_3099)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_3138) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_3138) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_3099) (fg_km1_d2 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_3099)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_3138) (fg_km1_d2 hn hn1_15 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_3138) (fg_km1_d2 hn hn0_15 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_3099) (fg_km1_d2 hn hn1_15 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_3099)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_3138) (fg_km1_d2 hn hn1_16 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_3138) (fg_km1_d2 hn hn0_16 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_3099) (fg_km1_d2 hn hn1_16 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_3099)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_3138) (fg_km1_d2 hn hn1_18 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_3138) (fg_km1_d2 hn hn0_18 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_3099) (fg_km1_d2 hn hn1_18 hr1_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_3099)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_3109) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_3109) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_3124) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_3109)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_3109) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_3109) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_3136) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_3109)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_3143) (fg_km2_d2 hn hn0_9 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_3126) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_3143) (fg_km2_d2 hn hn1_9 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_3126)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_3109) (fg_km2_d2 hn hn0_9 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_3096) (fg_km3 hn hn0_15 hr0_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_3109) (fg_km2_d2 hn hn1_9 hr1_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_3096)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_3112) (fg_km1_d2 hn hn1_16 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_3109) (fg_km2_d2 hn hn1_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_3112) (fg_km4 hn hn1_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_3112)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_3109) (fg_km1_d2 hn hn1_18 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_3109) (fg_km2_d2 hn hn1_9 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_3133) (fg_km2_d2 hn hn1_9 hr1_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_3094)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_3124) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_3124) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_3136) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_3124)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_3143) (fg_km2_d2 hn hn0_10 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_3126) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_3143) (fg_km2_d2 hn hn1_10 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_3126)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_3124) (fg_km2_d2 hn hn0_10 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_3096) (fg_km3 hn hn0_15 hr0_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_3124) (fg_km2_d2 hn hn1_10 hr1_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_3096)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_3112) (fg_km1_d2 hn hn1_16 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_3124) (fg_km2_d2 hn hn1_10 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_3112) (fg_km4 hn hn1_10 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_3112)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_3124) (fg_km1_d2 hn hn1_18 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_3124) (fg_km2_d2 hn hn1_10 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_3133) (fg_km2_d2 hn hn1_10 hr1_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_3094)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_3143) (fg_km2_d2 hn hn0_11 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_3126) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_3143) (fg_km2_d2 hn hn1_11 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_3126)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_3136) (fg_km2_d2 hn hn0_11 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_3096) (fg_km3 hn hn0_15 hr0_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_3136) (fg_km2_d2 hn hn1_11 hr1_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_3096)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_3112) (fg_km1_d2 hn hn1_16 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_3136) (fg_km2_d2 hn hn1_11 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_3112) (fg_km4 hn hn1_11 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_3112)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_3136) (fg_km1_d2 hn hn1_18 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_3136) (fg_km2_d2 hn hn1_11 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_3133) (fg_km2_d2 hn hn1_11 hr1_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_3094)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_3143) (fg_km2_d2 hn hn0_13 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_3096) (fg_km1_d2 hn hn0_15 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_3126) (fg_km2_d2 hn hn1_13 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_3096)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_3112) (fg_km4 hn hn0_13 hr0_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_3112) (fg_km2_d2 hn hn1_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_3112) (fg_km1_d1 hn hr1_13 rfl (le_of_ble rfl) s_M8_rng_p_3126)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_3143) (fg_km1_d2 hn hn1_18 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_3143) (fg_km1_d2 hn hn0_18 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_3126) (fg_km1_d2 hn hn1_18 hr1_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_3126)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_3112) (fg_km4 hn hn0_15 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_3112) (fg_km2_d2 hn hn1_15 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_3112) (fg_km1_d2 hn hn1_16 hr1_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_3096)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_3133) (fg_km2_d2 hn hn0_15 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_3094) (fg_km1_d2 hn hn0_18 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_3096) (fg_km1_d2 hn hn1_18 hr1_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_3096)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_3112) (fg_km1_d2 hn hn1_18 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_3112) (fg_km2_d2 hn hn1_16 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_3133) (fg_km2_d2 hn hn1_16 hr1_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_3094)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rng_p_3147 : FcLB (evalCNF [[2, 10], [8, 15], [8, 16], [11, 12], [12, 16], [15, 18], [10, 11, 18]]) 10 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1617

theorem s_M8_rng_p_3148 : FcLB (evalCNF [[2, 10], [11, 12], [10, 11, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_3149 : FcLB (evalCNF [[2, 10], [11, 12]]) 3 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3102

theorem s_M8_rng_p_3150 : FcLB (evalCNF [[18], [2, 10], [11, 12]]) 4 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3149

theorem s_M8_rng_p_3151 : FcLB (evalCNF [[2, 10], [11, 12], [15, 18], [10, 11, 18]]) 7 :=
  cnf_f1_pair_cc (v1 := 2) (v2 := 15) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_1619 s_M8_rng_p_3148 s_M8_rng_p_1622 s_M8_rng_p_3150 s_M8_rng_p_1625

theorem s_M8_rng_p_3152 : FcLB (evalCNF [[8], [2, 10], [11, 12], [15, 18], [10, 11, 18]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3151

theorem s_M8_rng_p_3153 : FcLB (evalCNF [[2, 10], [8, 15], [11, 12], [15, 18], [10, 11, 18]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3151

theorem s_M8_rng_p_3154 : FcLB (evalCNF [[2, 10], [8, 15], [8, 16], [11, 12], [15, 18], [10, 11, 18]]) 10 :=
  cnf_split2 (v := 16) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_3152 s_M8_rng_p_3153

theorem s_M8_rng_p_3155 : FcLB (evalCNF [[2, 10], [8, 15], [8, 16], [11, 12], [15, 18], [10, 11, 18], [12, 13, 16]]) 12 :=
  cnf_split2 (v := 13) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_3147 s_M8_rng_p_3154

theorem s_M8_rng_p_3156 : FcLB (evalCNF [[2, 10], [8, 15], [8, 16], [15, 18], [4, 11, 12], [10, 11, 18], [12, 13, 16]]) 13 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3155

theorem s_M8_rng_p_3157 : FcLB (evalCNF [[4, 12], [8, 15], [10, 18], [12, 16], [15, 18], [2, 9, 10], [8, 9, 16]]) 12 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1613

theorem s_M8_rng_p_3158 : FcLB (evalCNF [[4, 12], [8, 15], [10, 18], [15, 18], [2, 9, 10], [8, 9, 16], [12, 13, 16]]) 13 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3157

theorem s_M8_rng_p_3159 : FcLB (evalCNF [[8, 9], [8, 15], [11, 12], [12, 13], [15, 18], [2, 9, 10], [10, 11, 18]]) 12 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1608

theorem s_M8_rng_p_3160 : FcLB (evalCNF [[8, 9], [8, 15], [12, 13], [15, 18], [2, 9, 10], [4, 11, 12], [10, 11, 18]]) 13 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3159

theorem s_M8_rng_p_3161 : FcLB (evalCNF [[2, 9], [8, 15], [11, 12], [11, 18], [12, 16], [15, 18], [8, 9, 16]]) 10 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1590

theorem s_M8_rng_p_3162 : FcLB (evalCNF [[2, 9], [12, 16], [8, 9, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_3163 : FcLB (evalCNF [[2, 9], [12, 16]]) 3 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_660

theorem s_M8_rng_p_3164 : FcLB (evalCNF [[8], [2, 9], [12, 16]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3163

theorem s_M8_rng_p_3165 : FcLB (evalCNF [[2, 9], [8, 15], [12, 16], [8, 9, 16]]) 7 :=
  cnf_f1_pair_cc (v1 := 2) (v2 := 15) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_1592 s_M8_rng_p_3162 s_M8_rng_p_1595 s_M8_rng_p_3164 s_M8_rng_p_1599

theorem s_M8_rng_p_3166 : FcLB (evalCNF [[18], [2, 9], [8, 15], [12, 16], [8, 9, 16]]) 8 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3165

theorem s_M8_rng_p_3167 : FcLB (evalCNF [[2, 9], [8, 15], [12, 16], [15, 18], [8, 9, 16]]) 8 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3165

theorem s_M8_rng_p_3168 : FcLB (evalCNF [[2, 9], [8, 15], [11, 18], [12, 16], [15, 18], [8, 9, 16]]) 10 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_3166 s_M8_rng_p_3167

theorem s_M8_rng_p_3169 : FcLB (evalCNF [[2, 9], [8, 15], [11, 18], [12, 16], [15, 18], [4, 11, 12], [8, 9, 16]]) 12 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_3161 s_M8_rng_p_3168

theorem s_M8_rng_p_3170 : FcLB (evalCNF [[2, 9], [8, 15], [11, 18], [15, 18], [4, 11, 12], [8, 9, 16], [12, 13, 16]]) 13 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3169

theorem s_M8_rng_p_3171 : FcLB (evalCNF [[2, 10], [15, 18], [10, 11, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_3172 : FcLB (evalCNF [[2, 10], [4, 11], [10, 11, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_3173 : FcLB (evalCNF [[2, 10], [15, 18]]) 3 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_646

theorem s_M8_rng_p_3174 : FcLB (evalCNF [[11], [2, 10], [15, 18]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3173

theorem s_M8_rng_p_3175 : FcLB (evalCNF [[2, 10], [4, 11]]) 3 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1554

theorem s_M8_rng_p_3176 : FcLB (evalCNF [[18], [2, 10], [4, 11]]) 4 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3175

theorem s_M8_rng_p_3177 : FcLB (evalCNF [[2, 10]]) 1 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_56

theorem s_M8_rng_p_3178 : FcLB (evalCNF [[18], [2, 10]]) 2 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3177

theorem s_M8_rng_p_3179 : FcLB (evalCNF [[11], [18], [2, 10]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3178

theorem s_M8_rng_p_3180 : FcLB (evalCNF [[2, 10], [4, 11], [15, 18], [10, 11, 18]]) 7 :=
  cnf_f1_pair_cc (v1 := 4) (v2 := 15) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_3171 s_M8_rng_p_3172 s_M8_rng_p_3174 s_M8_rng_p_3176 s_M8_rng_p_3179

theorem s_M8_rng_p_3181 : FcLB (evalCNF [[2, 10], [15, 18], [4, 11, 12], [10, 11, 18]]) 8 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3180

theorem s_M8_rng_p_3182 : FcLB (evalCNF [[2, 10], [12, 13], [15, 18], [4, 11, 12], [10, 11, 18]]) 9 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3181

theorem s_M8_rng_p_3183 : FcLB (evalCNF [[2, 10], [15, 18], [4, 11, 12], [10, 11, 18], [12, 13, 16]]) 10 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3182

theorem s_M8_rng_p_3184 : FcLB (evalCNF [[15, 18], [2, 9, 10], [4, 11, 12], [10, 11, 18], [12, 13, 16]]) 11 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3183

theorem s_M8_rng_p_3185 : FcLB (evalCNF [[15], [9, 16], [2, 9, 10], [4, 11, 12], [10, 11, 18], [12, 13, 16]]) 12 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3090

theorem s_M8_rng_p_3186 : FcLB (evalCNF [[8, 15], [12, 16], [15, 18], [4, 11, 12], [8, 9, 16], [10, 11, 18]]) 11 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1503

theorem s_M8_rng_p_3187 : FcLB (evalCNF [[8, 15], [15, 18], [4, 11, 12], [8, 9, 16], [10, 11, 18], [12, 13, 16]]) 12 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3186

theorem s_M8_rng_p_3188 : FcLB (evalCNF [[8, 15], [15, 18], [2, 9, 10], [8, 9, 16], [10, 11, 18], [12, 13, 16]]) 12 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3131

theorem s_M8_rng_p_3189 : FcLB (evalCNF [[8, 15], [11, 12], [15, 18], [2, 9, 10], [8, 9, 16], [10, 11, 18]]) 11 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3125

theorem s_M8_rng_p_3190 : FcLB (evalCNF [[8, 15], [15, 18], [2, 9, 10], [4, 11, 12], [8, 9, 16], [10, 11, 18]]) 12 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3189

theorem s_M8_rng_p_3191 : FcLB (evalCNF [[9, 16], [10, 11], [11, 12], [12, 16], [2, 9, 10]]) 8 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1516

theorem s_M8_rng_p_3192 : FcLB (evalCNF [[10, 11], [11, 12], [12, 16], [2, 9, 10], [8, 9, 16]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3191

theorem s_M8_rng_p_3193 : FcLB (evalCNF [[10, 11], [12, 16], [2, 9, 10], [4, 11, 12], [8, 9, 16]]) 10 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3192

theorem s_M8_rng_p_3194 : FcLB (evalCNF [[10, 11], [2, 9, 10], [4, 11, 12], [8, 9, 16], [12, 13, 16]]) 11 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3193

theorem s_M8_rng_p_3195 : FcLB (evalCNF [[15], [10, 11], [2, 9, 10], [4, 11, 12], [8, 9, 16], [12, 13, 16]]) 12 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3194

theorem s_M8_rng_p_3196 : FcLB (evalCNF [[2, 9], [8, 15], [8, 9, 16], [12, 13, 16]]) 8 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3120

theorem s_M8_rng_p_3197 : FcLB (evalCNF [[2, 9], [8, 15], [11, 12], [8, 9, 16], [12, 13, 16]]) 9 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3196

theorem s_M8_rng_p_3198 : FcLB (evalCNF [[2, 9], [8, 15], [4, 11, 12], [8, 9, 16], [12, 13, 16]]) 10 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3197

theorem s_M8_rng_p_3199 : FcLB (evalCNF [[8, 15], [2, 9, 10], [4, 11, 12], [8, 9, 16], [12, 13, 16]]) 11 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3198

theorem s_M8_rng_p_3200 : FcLB (evalCNF [[8, 15], [9, 10], [12, 16], [15, 18], [4, 11, 12], [8, 9, 16], [10, 11, 18]]) 12 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2055

theorem s_M8_rng_p_3201 : FcLB (evalCNF [[8, 15], [9, 10], [15, 18], [4, 11, 12], [8, 9, 16], [10, 11, 18], [12, 13, 16]]) 13 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3200

theorem s_M8_rng_p_3202 : FcLB (evalCNF [[8, 15], [11, 12], [12, 16], [15, 18], [2, 9, 10], [8, 9, 16], [10, 11, 18]]) 12 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1699

theorem s_M8_rng_p_3203 : FcLB (evalCNF [[8, 15], [11, 12], [15, 18], [2, 9, 10], [8, 9, 16], [10, 11, 18], [12, 13, 16]]) 13 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3202

theorem s_M8_rng_p_3204 : FcLB (evalCNF [[8, 15], [11, 12], [12, 16], [15, 18], [2, 9, 10], [8, 9, 16], [10, 11, 18]]) 12 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1691

theorem s_M8_rng_p_3205 : FcLB (evalCNF [[8, 15], [12, 16], [15, 18], [2, 9, 10], [4, 11, 12], [8, 9, 16], [10, 11, 18]]) 13 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3204

set_option maxHeartbeats 4000000 in
theorem s_M8_rng_p_3206 : FcLB (evalCNF [[8, 15], [15, 18], [2, 9, 10], [4, 11, 12], [8, 9, 16], [10, 11, 18], [12, 13, 16]]) 15 :=
  have hn : isNormCNF [[8, 15], [15, 18], [2, 9, 10], [4, 11, 12], [8, 9, 16], [10, 11, 18], [12, 13, 16]] = true := rfl
  have hr0_2 : restrictCNF [[8, 15], [15, 18], [2, 9, 10], [4, 11, 12], [8, 9, 16], [10, 11, 18], [12, 13, 16]] 2 false = [[8, 15], [9, 10], [15, 18], [4, 11, 12], [8, 9, 16], [10, 11, 18], [12, 13, 16]] := rfl
  have hn0_2 : isNormCNF [[8, 15], [9, 10], [15, 18], [4, 11, 12], [8, 9, 16], [10, 11, 18], [12, 13, 16]] = true := rfl
  have hr1_2 : restrictCNF [[8, 15], [15, 18], [2, 9, 10], [4, 11, 12], [8, 9, 16], [10, 11, 18], [12, 13, 16]] 2 true = [[8, 15], [15, 18], [4, 11, 12], [8, 9, 16], [10, 11, 18], [12, 13, 16]] := rfl
  have hn1_2 : isNormCNF [[8, 15], [15, 18], [4, 11, 12], [8, 9, 16], [10, 11, 18], [12, 13, 16]] = true := rfl
  have hr0_4 : restrictCNF [[8, 15], [15, 18], [2, 9, 10], [4, 11, 12], [8, 9, 16], [10, 11, 18], [12, 13, 16]] 4 false = [[8, 15], [11, 12], [15, 18], [2, 9, 10], [8, 9, 16], [10, 11, 18], [12, 13, 16]] := rfl
  have hn0_4 : isNormCNF [[8, 15], [11, 12], [15, 18], [2, 9, 10], [8, 9, 16], [10, 11, 18], [12, 13, 16]] = true := rfl
  have hr1_4 : restrictCNF [[8, 15], [15, 18], [2, 9, 10], [4, 11, 12], [8, 9, 16], [10, 11, 18], [12, 13, 16]] 4 true = [[8, 15], [15, 18], [2, 9, 10], [8, 9, 16], [10, 11, 18], [12, 13, 16]] := rfl
  have hn1_4 : isNormCNF [[8, 15], [15, 18], [2, 9, 10], [8, 9, 16], [10, 11, 18], [12, 13, 16]] = true := rfl
  have hr0_8 : restrictCNF [[8, 15], [15, 18], [2, 9, 10], [4, 11, 12], [8, 9, 16], [10, 11, 18], [12, 13, 16]] 8 false = [[15], [9, 16], [2, 9, 10], [4, 11, 12], [10, 11, 18], [12, 13, 16]] := rfl
  have hn0_8 : isNormCNF [[15], [9, 16], [2, 9, 10], [4, 11, 12], [10, 11, 18], [12, 13, 16]] = true := rfl
  have hr1_8 : restrictCNF [[8, 15], [15, 18], [2, 9, 10], [4, 11, 12], [8, 9, 16], [10, 11, 18], [12, 13, 16]] 8 true = [[15, 18], [2, 9, 10], [4, 11, 12], [10, 11, 18], [12, 13, 16]] := rfl
  have hn1_8 : isNormCNF [[15, 18], [2, 9, 10], [4, 11, 12], [10, 11, 18], [12, 13, 16]] = true := rfl
  have hr0_9 : restrictCNF [[8, 15], [15, 18], [2, 9, 10], [4, 11, 12], [8, 9, 16], [10, 11, 18], [12, 13, 16]] 9 false = [[2, 10], [8, 15], [8, 16], [15, 18], [4, 11, 12], [10, 11, 18], [12, 13, 16]] := rfl
  have hn0_9 : isNormCNF [[2, 10], [8, 15], [8, 16], [15, 18], [4, 11, 12], [10, 11, 18], [12, 13, 16]] = true := rfl
  have hr1_9 : restrictCNF [[8, 15], [15, 18], [2, 9, 10], [4, 11, 12], [8, 9, 16], [10, 11, 18], [12, 13, 16]] 9 true = [[8, 15], [15, 18], [4, 11, 12], [10, 11, 18], [12, 13, 16]] := rfl
  have hn1_9 : isNormCNF [[8, 15], [15, 18], [4, 11, 12], [10, 11, 18], [12, 13, 16]] = true := rfl
  have hr0_10 : restrictCNF [[8, 15], [15, 18], [2, 9, 10], [4, 11, 12], [8, 9, 16], [10, 11, 18], [12, 13, 16]] 10 false = [[2, 9], [8, 15], [11, 18], [15, 18], [4, 11, 12], [8, 9, 16], [12, 13, 16]] := rfl
  have hr1_10 : restrictCNF [[8, 15], [15, 18], [2, 9, 10], [4, 11, 12], [8, 9, 16], [10, 11, 18], [12, 13, 16]] 10 true = [[8, 15], [15, 18], [4, 11, 12], [8, 9, 16], [12, 13, 16]] := rfl
  have hn1_10 : isNormCNF [[8, 15], [15, 18], [4, 11, 12], [8, 9, 16], [12, 13, 16]] = true := rfl
  have hr0_11 : restrictCNF [[8, 15], [15, 18], [2, 9, 10], [4, 11, 12], [8, 9, 16], [10, 11, 18], [12, 13, 16]] 11 false = [[4, 12], [8, 15], [10, 18], [15, 18], [2, 9, 10], [8, 9, 16], [12, 13, 16]] := rfl
  have hn0_11 : isNormCNF [[4, 12], [8, 15], [10, 18], [15, 18], [2, 9, 10], [8, 9, 16], [12, 13, 16]] = true := rfl
  have hr1_11 : restrictCNF [[8, 15], [15, 18], [2, 9, 10], [4, 11, 12], [8, 9, 16], [10, 11, 18], [12, 13, 16]] 11 true = [[8, 15], [15, 18], [2, 9, 10], [8, 9, 16], [12, 13, 16]] := rfl
  have hn1_11 : isNormCNF [[8, 15], [15, 18], [2, 9, 10], [8, 9, 16], [12, 13, 16]] = true := rfl
  have hr0_12 : restrictCNF [[8, 15], [15, 18], [2, 9, 10], [4, 11, 12], [8, 9, 16], [10, 11, 18], [12, 13, 16]] 12 false = [[4, 11], [8, 15], [13, 16], [15, 18], [2, 9, 10], [8, 9, 16], [10, 11, 18]] := rfl
  have hn0_12 : isNormCNF [[4, 11], [8, 15], [13, 16], [15, 18], [2, 9, 10], [8, 9, 16], [10, 11, 18]] = true := rfl
  have hr1_12 : restrictCNF [[8, 15], [15, 18], [2, 9, 10], [4, 11, 12], [8, 9, 16], [10, 11, 18], [12, 13, 16]] 12 true = [[8, 15], [15, 18], [2, 9, 10], [8, 9, 16], [10, 11, 18]] := rfl
  have hn1_12 : isNormCNF [[8, 15], [15, 18], [2, 9, 10], [8, 9, 16], [10, 11, 18]] = true := rfl
  have hr0_13 : restrictCNF [[8, 15], [15, 18], [2, 9, 10], [4, 11, 12], [8, 9, 16], [10, 11, 18], [12, 13, 16]] 13 false = [[8, 15], [12, 16], [15, 18], [2, 9, 10], [4, 11, 12], [8, 9, 16], [10, 11, 18]] := rfl
  have hn0_13 : isNormCNF [[8, 15], [12, 16], [15, 18], [2, 9, 10], [4, 11, 12], [8, 9, 16], [10, 11, 18]] = true := rfl
  have hr1_13 : restrictCNF [[8, 15], [15, 18], [2, 9, 10], [4, 11, 12], [8, 9, 16], [10, 11, 18], [12, 13, 16]] 13 true = [[8, 15], [15, 18], [2, 9, 10], [4, 11, 12], [8, 9, 16], [10, 11, 18]] := rfl
  have hn1_13 : isNormCNF [[8, 15], [15, 18], [2, 9, 10], [4, 11, 12], [8, 9, 16], [10, 11, 18]] = true := rfl
  have hr0_15 : restrictCNF [[8, 15], [15, 18], [2, 9, 10], [4, 11, 12], [8, 9, 16], [10, 11, 18], [12, 13, 16]] 15 false = [[8], [18], [2, 9, 10], [4, 11, 12], [12, 13, 16]] := rfl
  have hn0_15 : isNormCNF [[8], [18], [2, 9, 10], [4, 11, 12], [12, 13, 16]] = true := rfl
  have hr1_15 : restrictCNF [[8, 15], [15, 18], [2, 9, 10], [4, 11, 12], [8, 9, 16], [10, 11, 18], [12, 13, 16]] 15 true = [[2, 9, 10], [4, 11, 12], [8, 9, 16], [10, 11, 18], [12, 13, 16]] := rfl
  have hn1_15 : isNormCNF [[2, 9, 10], [4, 11, 12], [8, 9, 16], [10, 11, 18], [12, 13, 16]] = true := rfl
  have hr0_16 : restrictCNF [[8, 15], [15, 18], [2, 9, 10], [4, 11, 12], [8, 9, 16], [10, 11, 18], [12, 13, 16]] 16 false = [[8, 9], [8, 15], [12, 13], [15, 18], [2, 9, 10], [4, 11, 12], [10, 11, 18]] := rfl
  have hn0_16 : isNormCNF [[8, 9], [8, 15], [12, 13], [15, 18], [2, 9, 10], [4, 11, 12], [10, 11, 18]] = true := rfl
  have hr1_16 : restrictCNF [[8, 15], [15, 18], [2, 9, 10], [4, 11, 12], [8, 9, 16], [10, 11, 18], [12, 13, 16]] 16 true = [[8, 15], [15, 18], [2, 9, 10], [4, 11, 12], [10, 11, 18]] := rfl
  have hn1_16 : isNormCNF [[8, 15], [15, 18], [2, 9, 10], [4, 11, 12], [10, 11, 18]] = true := rfl
  have hr0_18 : restrictCNF [[8, 15], [15, 18], [2, 9, 10], [4, 11, 12], [8, 9, 16], [10, 11, 18], [12, 13, 16]] 18 false = [[15], [10, 11], [2, 9, 10], [4, 11, 12], [8, 9, 16], [12, 13, 16]] := rfl
  have hn0_18 : isNormCNF [[15], [10, 11], [2, 9, 10], [4, 11, 12], [8, 9, 16], [12, 13, 16]] = true := rfl
  have hr1_18 : restrictCNF [[8, 15], [15, 18], [2, 9, 10], [4, 11, 12], [8, 9, 16], [10, 11, 18], [12, 13, 16]] 18 true = [[8, 15], [2, 9, 10], [4, 11, 12], [8, 9, 16], [12, 13, 16]] := rfl
  have hn1_18 : isNormCNF [[8, 15], [2, 9, 10], [4, 11, 12], [8, 9, 16], [12, 13, 16]] = true := rfl
  cnf_first_gate (vs := [2, 4, 8, 9, 10, 11, 12, 13, 15, 16, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_M8_rng_p_3203) (fg_km2_d2 hn hn0_2 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_M8_rng_p_3188) (fg_km2_d2 hn hn1_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_M8_rng_p_3203) (fg_km2_d2 hn hn1_2 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_M8_rng_p_3188)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rng_p_3185) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_M8_rng_p_3201) (fg_km2_d2 hn hn1_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rng_p_3185) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_M8_rng_p_3187)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_3156) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_M8_rng_p_3201) (fg_km2_d2 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_3156) (fg_km4 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_3156)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_3170) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_M8_rng_p_3201) (fg_km2_d2 hn hn1_2 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_3170) (fg_km4 hn hn1_2 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_3170)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_3158) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_3201) (fg_km2_d2 hn hn1_2 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_3158) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_3187)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_3146) (fg_km1_d2 hn hn1_12 hr0_2 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_3201) (fg_km2_d2 hn hn1_2 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_3146) (fg_km1_d2 hn hn1_12 hr1_2 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_3187)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_3201) (fg_km1_d2 hn hn1_13 hr0_2 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_3201) (fg_km1_d2 hn hn0_13 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_3187) (fg_km1_d2 hn hn1_13 hr1_2 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_3187)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_2 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_3201) (fg_km2_d2 hn hn0_2 hr0_2 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_3091) (fg_km1_d2 hn hn0_15 hr1_2 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_3187) (fg_km2_d2 hn hn1_2 hr1_2 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_3091)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_3160) (fg_km1_d2 hn hn1_16 hr0_2 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_3201) (fg_km2_d2 hn hn1_2 hr1_2 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_3160) (fg_km1_d2 hn hn1_16 hr1_2 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_3187)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_3195) (fg_km1_d2 hn hn1_18 hr0_2 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_3201) (fg_km2_d2 hn hn1_2 hr1_2 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_3195) (fg_km1_d2 hn hn1_18 hr1_2 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_3187)) forall_mem_nil)))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rng_p_3185) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_M8_rng_p_3203) (fg_km2_d2 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rng_p_3185) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_M8_rng_p_3188)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_3156) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_3203) (fg_km2_d2 hn hn1_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_3156) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_3188)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_3170) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_3203) (fg_km2_d2 hn hn1_4 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_3170) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_3188)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_3203) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_M8_rng_p_3203) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_3188) (fg_km4 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_3158)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_3203) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_M8_rng_p_3203) (fg_km1_d2 hn hn0_12 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_3188) (fg_km4 hn hn1_4 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_3146)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_3203) (fg_km1_d2 hn hn1_13 hr0_4 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_3203) (fg_km1_d2 hn hn0_13 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_3188) (fg_km1_d2 hn hn1_13 hr1_4 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_3188)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_4 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_3203) (fg_km2_d2 hn hn0_4 hr0_4 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_3091) (fg_km1_d2 hn hn0_15 hr1_4 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_3188) (fg_km2_d2 hn hn1_4 hr1_4 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_3091)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_3160) (fg_km1_d2 hn hn1_16 hr0_4 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_3203) (fg_km2_d2 hn hn1_4 hr1_4 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_3160) (fg_km1_d2 hn hn1_16 hr1_4 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_3188)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_3195) (fg_km1_d2 hn hn1_18 hr0_4 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_3203) (fg_km2_d2 hn hn1_4 hr1_4 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_3195) (fg_km1_d2 hn hn1_18 hr1_4 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_3188)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_3156) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_3185) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_3156) (fg_km4 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_3156)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_3170) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_3185) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_3170) (fg_km4 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_3170)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_3185) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_3185) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_3158) (fg_km4 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_3158)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_3185) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_3185) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_3146) (fg_km4 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_3146)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_3185) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_3185) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_3205) (fg_km2_d2 hn hn1_8 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_3190)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_3185) (fg_km1_d2 hn hn1_15 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_3185) (fg_km5 hn hn0_15 hr1_8 hr0_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_3184 rfl (le_of_ble rfl) s_M8_rng_p_3185) (fg_km2_d2 hn hn1_8 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_3091)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_3160) (fg_km1_d2 hn hn1_16 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_3185) (fg_km2_d2 hn hn1_8 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_3160) (fg_km4 hn hn1_8 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_3160)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_3185) (fg_km1_d2 hn hn1_18 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_3185) (fg_km2_d2 hn hn1_8 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_3195) (fg_km5 hn hn1_18 hr1_8 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_3184 rfl (le_of_ble rfl) s_M8_rng_p_3185)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_3170) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_3156) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_3170) (fg_km4 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_3170)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_3156) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_3156) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_3158) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_3156)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_3156) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_3156) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_3146) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_3156)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_3156) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_3156) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_3205) (fg_km2_d2 hn hn1_9 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_3190)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_3156) (fg_km1_d2 hn hn1_15 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_3156) (fg_km3 hn hn0_15 hr0_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_3156) (fg_km2_d2 hn hn1_9 hr1_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_3091)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_3160) (fg_km1_d2 hn hn1_16 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_3156) (fg_km2_d2 hn hn1_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_3160) (fg_km4 hn hn1_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_3160)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_3156) (fg_km1_d2 hn hn1_18 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_3156) (fg_km2_d2 hn hn1_9 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_3195) (fg_km3 hn hn1_18 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_3156)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_3170) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_3170) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_3158) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_3170)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_3170) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_3170) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_3146) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_3170)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_3170) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_3170) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_3205) (fg_km2_d2 hn hn1_10 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_3190)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_3170) (fg_km1_d2 hn hn1_15 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_3170) (fg_km3 hn hn0_15 hr0_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_3170) (fg_km2_d2 hn hn1_10 hr1_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_3091)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_3170) (fg_km1_d2 hn hn1_16 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_3170) (fg_km2_d2 hn hn1_10 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_3160) (fg_km3 hn hn1_16 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_3170)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_3170) (fg_km1_d2 hn hn1_18 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_3170) (fg_km2_d2 hn hn1_10 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_3195) (fg_km3 hn hn1_18 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_3170)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_3158) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_3158) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_3146) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_3158)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_3158) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_3158) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_3205) (fg_km2_d2 hn hn1_11 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_3190)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_3158) (fg_km2_d2 hn hn0_11 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_3091) (fg_km3 hn hn0_15 hr0_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_3158) (fg_km2_d2 hn hn1_11 hr1_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_3091)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_3160) (fg_km1_d2 hn hn1_16 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_3158) (fg_km2_d2 hn hn1_11 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_3160) (fg_km4 hn hn1_11 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_3160)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_3195) (fg_km1_d2 hn hn1_18 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_3158) (fg_km2_d2 hn hn1_11 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_3195) (fg_km3 hn hn1_18 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_3158)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_3146) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_3146) (fg_km2_d1 hn hr0_13 rfl (le_of_ble rfl) s_M8_rng_p_3205) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_3146)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_3146) (fg_km2_d2 hn hn0_12 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_3091) (fg_km3 hn hn0_15 hr0_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_3146) (fg_km2_d2 hn hn1_12 hr1_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_3091)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_3160) (fg_km1_d2 hn hn1_16 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_3146) (fg_km2_d2 hn hn1_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_3160) (fg_km4 hn hn1_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_3160)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_3195) (fg_km1_d2 hn hn1_18 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_3146) (fg_km2_d2 hn hn1_12 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_3195) (fg_km3 hn hn1_18 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_3146)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_3205) (fg_km2_d2 hn hn0_13 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_3091) (fg_km1_d2 hn hn0_15 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_3190) (fg_km2_d2 hn hn1_13 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_3091)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_3160) (fg_km1_d1 hn hr0_13 rfl (le_of_ble rfl) s_M8_rng_p_3205) (fg_km2_d2 hn hn1_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_3160) (fg_km4 hn hn1_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_3160)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_3195) (fg_km1_d2 hn hn1_18 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_3205) (fg_km2_d2 hn hn1_13 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_3195) (fg_km1_d2 hn hn1_18 hr1_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_3190)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_3160) (fg_km4 hn hn0_15 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_3160) (fg_km2_d2 hn hn1_15 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_3160) (fg_km1_d2 hn hn1_16 hr1_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_3091)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_3195) (fg_km6 hn hn0_15 hr0_15 hr1_18 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_3199 rfl (le_of_ble rfl) s_M8_rng_p_3195) (fg_km1_d2 hn hn0_18 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_3091) (fg_km1_d2 hn hn1_18 hr1_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_3091)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_3160) (fg_km1_d2 hn hn1_18 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_3160) (fg_km2_d2 hn hn1_16 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_3195) (fg_km3 hn hn1_18 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_3160)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rng_p_3207 : FcLB (evalCNF [[15, 18], [0, 8, 15], [2, 9, 10], [4, 11, 12], [8, 9, 16], [10, 11, 18], [12, 13, 16]]) 16 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3206

theorem s_M8_rng_p_3208 : FcLB (evalCNF [[0, 8, 15], [2, 9, 10], [4, 11, 12], [8, 9, 16], [10, 11, 18], [12, 13, 16], [14, 15, 18]]) 17 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3207

theorem s_M8_rng_p_3209 : FcLB (evalCNF [[0, 8, 15], [4, 11, 12], [8, 9, 16], [10, 11, 18], [12, 13, 16], [14, 15, 18], [2, 9, 10, 17]]) 18 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3208

theorem s_M8_rng_p_3210 : FcLB (evalCNF [[8, 15], [4, 11, 12], [8, 9, 16], [10, 11, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]]) 16 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2600

theorem s_M8_rng_p_3211 : FcLB (evalCNF [[0, 8, 15], [4, 11, 12], [8, 9, 16], [10, 11, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]]) 17 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3210

theorem s_M8_rng_p_3212 : FcLB (evalCNF [[0, 8, 15], [4, 11, 12], [8, 9, 16], [10, 11, 18], [12, 13, 16], [14, 15, 18], [6, 13, 14, 17]]) 18 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3211

theorem s_M8_rng_p_3213 : FcLB (evalCNF [[8, 15], [10, 18], [8, 9, 16], [9, 10, 17], [12, 13, 16], [14, 15, 18], [6, 13, 14, 17]]) 15 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_107

theorem s_M8_rng_p_3214 : FcLB (evalCNF [[8, 15], [10, 18], [8, 9, 16], [12, 13, 16], [14, 15, 18], [2, 9, 10, 17], [6, 13, 14, 17]]) 16 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3213

theorem s_M8_rng_p_3215 : FcLB (evalCNF [[8, 15], [8, 9, 16], [10, 11, 18], [12, 13, 16], [14, 15, 18], [2, 9, 10, 17], [6, 13, 14, 17]]) 17 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3214

theorem s_M8_rng_p_3216 : FcLB (evalCNF [[0, 8, 15], [8, 9, 16], [10, 11, 18], [12, 13, 16], [14, 15, 18], [2, 9, 10, 17], [6, 13, 14, 17]]) 18 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3215

theorem s_M8_rng_p_3217 : FcLB (evalCNF [[8, 15], [10, 11], [11, 12], [12, 16], [14, 15], [6, 14, 17], [8, 9, 16], [9, 10, 17]]) 14 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_1848 s_M8_rng_p_2012

theorem s_M8_rng_p_3218 : FcLB (evalCNF [[8, 15], [10, 11], [11, 12], [12, 16], [14, 15], [6, 14, 17], [8, 9, 16], [2, 9, 10, 17]]) 15 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3217

theorem s_M8_rng_p_3219 : FcLB (evalCNF [[8, 15], [10, 11], [11, 12], [14, 15], [8, 9, 16], [12, 13, 16], [2, 9, 10, 17], [6, 13, 14, 17]]) 16 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3218

theorem s_M8_rng_p_3220 : FcLB (evalCNF [[10, 11], [11, 12], [14, 15], [0, 8, 15], [8, 9, 16], [12, 13, 16], [2, 9, 10, 17], [6, 13, 14, 17]]) 17 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3219

theorem s_M8_rng_p_3221 : FcLB (evalCNF [[10, 11], [14, 15], [0, 8, 15], [4, 11, 12], [8, 9, 16], [12, 13, 16], [2, 9, 10, 17], [6, 13, 14, 17]]) 18 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3220

theorem s_M8_rng_p_3222 : FcLB (evalCNF [[8, 9], [8, 15], [11, 12], [12, 13], [15, 18], [6, 13, 17], [9, 10, 17], [10, 11, 18]]) 14 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_1401 s_M8_rng_p_1609

theorem s_M8_rng_p_3223 : FcLB (evalCNF [[8, 9], [8, 15], [11, 12], [12, 13], [15, 18], [6, 13, 17], [10, 11, 18], [2, 9, 10, 17]]) 15 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3222

theorem s_M8_rng_p_3224 : FcLB (evalCNF [[8, 9], [8, 15], [11, 12], [12, 13], [10, 11, 18], [14, 15, 18], [2, 9, 10, 17], [6, 13, 14, 17]]) 16 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3223

theorem s_M8_rng_p_3225 : FcLB (evalCNF [[8, 9], [8, 15], [12, 13], [4, 11, 12], [10, 11, 18], [14, 15, 18], [2, 9, 10, 17], [6, 13, 14, 17]]) 17 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3224

theorem s_M8_rng_p_3226 : FcLB (evalCNF [[8, 9], [12, 13], [0, 8, 15], [4, 11, 12], [10, 11, 18], [14, 15, 18], [2, 9, 10, 17], [6, 13, 14, 17]]) 18 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3225

theorem s_M8_rng_p_3227 : FcLB (evalCNF [[10, 11], [13, 17]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_344

theorem s_M8_rng_p_3228 : FcLB (evalCNF [[9], [10, 11], [13, 17]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3227

theorem s_M8_rng_p_3229 : FcLB (evalCNF [[9, 16], [10, 11], [13, 17], [9, 10, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 16) (v2 := 13) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_1421 s_M8_rng_p_1420 s_M8_rng_p_3228 s_M8_rng_p_2934 s_M8_rng_p_2935

theorem s_M8_rng_p_3230 : FcLB (evalCNF [[9, 10], [9, 16], [10, 11], [11, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_3231 : FcLB (evalCNF [[13], [9, 10], [9, 16], [10, 11], [11, 12]]) 6 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3230

theorem s_M8_rng_p_3232 : FcLB (evalCNF [[9, 16], [10, 11], [11, 12], [13, 17], [9, 10, 17], [12, 13, 16]]) 9 :=
  have hn : isNormCNF [[9, 16], [10, 11], [11, 12], [13, 17], [9, 10, 17], [12, 13, 16]] = true := rfl
  have hr0_9 : restrictCNF [[9, 16], [10, 11], [11, 12], [13, 17], [9, 10, 17], [12, 13, 16]] 9 false = [[16], [10, 11], [10, 17], [11, 12], [13, 17]] := rfl
  have hr1_9 : restrictCNF [[9, 16], [10, 11], [11, 12], [13, 17], [9, 10, 17], [12, 13, 16]] 9 true = [[10, 11], [11, 12], [13, 17], [12, 13, 16]] := rfl
  have hr0_10 : restrictCNF [[9, 16], [10, 11], [11, 12], [13, 17], [9, 10, 17], [12, 13, 16]] 10 false = [[11], [9, 16], [9, 17], [13, 17], [12, 13, 16]] := rfl
  have hn0_10 : isNormCNF [[11], [9, 16], [9, 17], [13, 17], [12, 13, 16]] = true := rfl
  have hr1_10 : restrictCNF [[9, 16], [10, 11], [11, 12], [13, 17], [9, 10, 17], [12, 13, 16]] 10 true = [[9, 16], [11, 12], [13, 17], [12, 13, 16]] := rfl
  have hn1_10 : isNormCNF [[9, 16], [11, 12], [13, 17], [12, 13, 16]] = true := rfl
  have hr0_11 : restrictCNF [[9, 16], [10, 11], [11, 12], [13, 17], [9, 10, 17], [12, 13, 16]] 11 false = [[10], [12], [9, 16], [13, 17]] := rfl
  have hn0_11 : isNormCNF [[10], [12], [9, 16], [13, 17]] = true := rfl
  have hr1_11 : restrictCNF [[9, 16], [10, 11], [11, 12], [13, 17], [9, 10, 17], [12, 13, 16]] 11 true = [[9, 16], [13, 17], [9, 10, 17], [12, 13, 16]] := rfl
  have hn1_11 : isNormCNF [[9, 16], [13, 17], [9, 10, 17], [12, 13, 16]] = true := rfl
  have hr0_12 : restrictCNF [[9, 16], [10, 11], [11, 12], [13, 17], [9, 10, 17], [12, 13, 16]] 12 false = [[11], [9, 16], [13, 16], [13, 17], [9, 10, 17]] := rfl
  have hn0_12 : isNormCNF [[11], [9, 16], [13, 16], [13, 17], [9, 10, 17]] = true := rfl
  have hr1_12 : restrictCNF [[9, 16], [10, 11], [11, 12], [13, 17], [9, 10, 17], [12, 13, 16]] 12 true = [[9, 16], [10, 11], [13, 17], [9, 10, 17]] := rfl
  have hn1_12 : isNormCNF [[9, 16], [10, 11], [13, 17], [9, 10, 17]] = true := rfl
  have hr0_13 : restrictCNF [[9, 16], [10, 11], [11, 12], [13, 17], [9, 10, 17], [12, 13, 16]] 13 false = [[17], [9, 16], [10, 11], [11, 12], [12, 16]] := rfl
  have hn0_13 : isNormCNF [[17], [9, 16], [10, 11], [11, 12], [12, 16]] = true := rfl
  have hr1_13 : restrictCNF [[9, 16], [10, 11], [11, 12], [13, 17], [9, 10, 17], [12, 13, 16]] 13 true = [[9, 16], [10, 11], [11, 12], [9, 10, 17]] := rfl
  have hn1_13 : isNormCNF [[9, 16], [10, 11], [11, 12], [9, 10, 17]] = true := rfl
  have hr0_16 : restrictCNF [[9, 16], [10, 11], [11, 12], [13, 17], [9, 10, 17], [12, 13, 16]] 16 false = [[9], [10, 11], [11, 12], [12, 13], [13, 17]] := rfl
  have hn0_16 : isNormCNF [[9], [10, 11], [11, 12], [12, 13], [13, 17]] = true := rfl
  have hr1_16 : restrictCNF [[9, 16], [10, 11], [11, 12], [13, 17], [9, 10, 17], [12, 13, 16]] 16 true = [[10, 11], [11, 12], [13, 17], [9, 10, 17]] := rfl
  have hn1_16 : isNormCNF [[10, 11], [11, 12], [13, 17], [9, 10, 17]] = true := rfl
  have hr0_17 : restrictCNF [[9, 16], [10, 11], [11, 12], [13, 17], [9, 10, 17], [12, 13, 16]] 17 false = [[13], [9, 10], [9, 16], [10, 11], [11, 12]] := rfl
  have hn0_17 : isNormCNF [[13], [9, 10], [9, 16], [10, 11], [11, 12]] = true := rfl
  have hr1_17 : restrictCNF [[9, 16], [10, 11], [11, 12], [13, 17], [9, 10, 17], [12, 13, 16]] 17 true = [[9, 16], [10, 11], [11, 12], [12, 13, 16]] := rfl
  have hn1_17 : isNormCNF [[9, 16], [10, 11], [11, 12], [12, 13, 16]] = true := rfl
  cnf_first_gate (vs := [9, 10, 11, 12, 13, 16, 17]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_1262) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_1262) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_1254) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_1254)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1262) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1262) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1254) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1254)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1262) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1262) (fg_km1_d2 hn hn0_12 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1254) (fg_km1_d2 hn hn1_12 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1254)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1262) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1262) (fg_km1_d2 hn hn0_13 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1254) (fg_km1_d2 hn hn1_13 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1254)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1262) (fg_km1_d2 hn hn1_16 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1262) (fg_km1_d2 hn hn0_16 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1254) (fg_km1_d2 hn hn1_16 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1254)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1262) (fg_km1_d2 hn hn1_17 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1262) (fg_km1_d2 hn hn0_17 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1254) (fg_km1_d2 hn hn1_17 hr1_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1254)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1265) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2228) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1287) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2228)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1281) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_3229) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1281) (fg_km2_d2 hn hn1_10 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_3229)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1269) (fg_km2_d2 hn hn0_10 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1255) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1269) (fg_km2_d2 hn hn1_10 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1255)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1431) (fg_km2_d2 hn hn0_10 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1260) (fg_km2_d2 hn hn1_10 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1431) (fg_km2_d2 hn hn1_10 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1260)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_3231) (fg_km2_d2 hn hn0_10 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1252) (fg_km2_d2 hn hn1_10 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_3231) (fg_km2_d2 hn hn1_10 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1252)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1281) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_3229) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2228) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2228)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1269) (fg_km2_d2 hn hn0_11 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1255) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2228) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2228)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1431) (fg_km2_d2 hn hn0_11 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1260) (fg_km1_d2 hn hn0_16 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2228) (fg_km1_d2 hn hn1_16 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2228)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_3231) (fg_km2_d2 hn hn0_11 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1252) (fg_km1_d2 hn hn0_17 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2228) (fg_km1_d2 hn hn1_17 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2228)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1269) (fg_km2_d2 hn hn0_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1255) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1269) (fg_km2_d2 hn hn1_12 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1255)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1431) (fg_km2_d2 hn hn0_12 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1260) (fg_km2_d2 hn hn1_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1431) (fg_km2_d2 hn hn1_12 hr1_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1260)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_3231) (fg_km2_d2 hn hn0_12 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1252) (fg_km2_d2 hn hn1_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_3231) (fg_km2_d2 hn hn1_12 hr1_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1252)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1269) (fg_km1_d2 hn hn1_16 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1269) (fg_km1_d2 hn hn0_16 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1255) (fg_km1_d2 hn hn1_16 hr1_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1255)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1269) (fg_km1_d2 hn hn1_17 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1269) (fg_km1_d2 hn hn0_17 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1255) (fg_km1_d2 hn hn1_17 hr1_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1255)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1431) (fg_km1_d2 hn hn1_17 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1431) (fg_km1_d2 hn hn0_17 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1260) (fg_km1_d2 hn hn1_17 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1260)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rng_p_3233 : FcLB (evalCNF [[9, 16], [10, 11], [11, 12], [9, 10, 17], [12, 13, 16]]) 9 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1645

theorem s_M8_rng_p_3234 : FcLB (evalCNF [[9, 16], [10, 11], [11, 12], [9, 10, 17], [12, 13, 16], [13, 14, 17]]) 11 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_3232 s_M8_rng_p_3233

theorem s_M8_rng_p_3235 : FcLB (evalCNF [[10, 11], [11, 12], [8, 9, 16], [9, 10, 17], [12, 13, 16], [13, 14, 17]]) 12 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3234

theorem s_M8_rng_p_3236 : FcLB (evalCNF [[11, 12], [8, 9, 16], [9, 10, 17], [10, 11, 18], [12, 13, 16], [13, 14, 17]]) 13 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3235

theorem s_M8_rng_p_3237 : FcLB (evalCNF [[10, 17], [12, 13]]) 3 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1195

theorem s_M8_rng_p_3238 : FcLB (evalCNF [[14], [10, 17], [12, 13]]) 4 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3237

theorem s_M8_rng_p_3239 : FcLB (evalCNF [[10, 17], [12, 13], [14, 18], [13, 14, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 18) (v2 := 10) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_2396 s_M8_rng_p_2186 s_M8_rng_p_3238 s_M8_rng_p_2192 s_M8_rng_p_2194

theorem s_M8_rng_p_3240 : FcLB (evalCNF [[11, 12], [12, 13], [13, 14], [14, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_3241 : FcLB (evalCNF [[10], [11, 12], [12, 13], [13, 14], [14, 18]]) 6 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3240

theorem s_M8_rng_p_3242 : FcLB (evalCNF [[10, 17], [11, 12], [12, 13], [14, 18], [10, 11, 18], [13, 14, 17]]) 9 :=
  have hn : isNormCNF [[10, 17], [11, 12], [12, 13], [14, 18], [10, 11, 18], [13, 14, 17]] = true := rfl
  have hr0_10 : restrictCNF [[10, 17], [11, 12], [12, 13], [14, 18], [10, 11, 18], [13, 14, 17]] 10 false = [[17], [11, 12], [11, 18], [12, 13], [14, 18]] := rfl
  have hn0_10 : isNormCNF [[17], [11, 12], [11, 18], [12, 13], [14, 18]] = true := rfl
  have hr1_10 : restrictCNF [[10, 17], [11, 12], [12, 13], [14, 18], [10, 11, 18], [13, 14, 17]] 10 true = [[11, 12], [12, 13], [14, 18], [13, 14, 17]] := rfl
  have hn1_10 : isNormCNF [[11, 12], [12, 13], [14, 18], [13, 14, 17]] = true := rfl
  have hr0_11 : restrictCNF [[10, 17], [11, 12], [12, 13], [14, 18], [10, 11, 18], [13, 14, 17]] 11 false = [[12], [10, 17], [10, 18], [14, 18], [13, 14, 17]] := rfl
  have hn0_11 : isNormCNF [[12], [10, 17], [10, 18], [14, 18], [13, 14, 17]] = true := rfl
  have hr1_11 : restrictCNF [[10, 17], [11, 12], [12, 13], [14, 18], [10, 11, 18], [13, 14, 17]] 11 true = [[10, 17], [12, 13], [14, 18], [13, 14, 17]] := rfl
  have hn1_11 : isNormCNF [[10, 17], [12, 13], [14, 18], [13, 14, 17]] = true := rfl
  have hr0_12 : restrictCNF [[10, 17], [11, 12], [12, 13], [14, 18], [10, 11, 18], [13, 14, 17]] 12 false = [[11], [13], [10, 17], [14, 18]] := rfl
  have hn0_12 : isNormCNF [[11], [13], [10, 17], [14, 18]] = true := rfl
  have hr1_12 : restrictCNF [[10, 17], [11, 12], [12, 13], [14, 18], [10, 11, 18], [13, 14, 17]] 12 true = [[10, 17], [14, 18], [10, 11, 18], [13, 14, 17]] := rfl
  have hn1_12 : isNormCNF [[10, 17], [14, 18], [10, 11, 18], [13, 14, 17]] = true := rfl
  have hr0_13 : restrictCNF [[10, 17], [11, 12], [12, 13], [14, 18], [10, 11, 18], [13, 14, 17]] 13 false = [[12], [10, 17], [14, 17], [14, 18], [10, 11, 18]] := rfl
  have hn0_13 : isNormCNF [[12], [10, 17], [14, 17], [14, 18], [10, 11, 18]] = true := rfl
  have hr1_13 : restrictCNF [[10, 17], [11, 12], [12, 13], [14, 18], [10, 11, 18], [13, 14, 17]] 13 true = [[10, 17], [11, 12], [14, 18], [10, 11, 18]] := rfl
  have hn1_13 : isNormCNF [[10, 17], [11, 12], [14, 18], [10, 11, 18]] = true := rfl
  have hr0_14 : restrictCNF [[10, 17], [11, 12], [12, 13], [14, 18], [10, 11, 18], [13, 14, 17]] 14 false = [[18], [10, 17], [11, 12], [12, 13], [13, 17]] := rfl
  have hr1_14 : restrictCNF [[10, 17], [11, 12], [12, 13], [14, 18], [10, 11, 18], [13, 14, 17]] 14 true = [[10, 17], [11, 12], [12, 13], [10, 11, 18]] := rfl
  have hr0_17 : restrictCNF [[10, 17], [11, 12], [12, 13], [14, 18], [10, 11, 18], [13, 14, 17]] 17 false = [[10], [11, 12], [12, 13], [13, 14], [14, 18]] := rfl
  have hn0_17 : isNormCNF [[10], [11, 12], [12, 13], [13, 14], [14, 18]] = true := rfl
  have hr1_17 : restrictCNF [[10, 17], [11, 12], [12, 13], [14, 18], [10, 11, 18], [13, 14, 17]] 17 true = [[11, 12], [12, 13], [14, 18], [10, 11, 18]] := rfl
  have hn1_17 : isNormCNF [[11, 12], [12, 13], [14, 18], [10, 11, 18]] = true := rfl
  have hr0_18 : restrictCNF [[10, 17], [11, 12], [12, 13], [14, 18], [10, 11, 18], [13, 14, 17]] 18 false = [[14], [10, 11], [10, 17], [11, 12], [12, 13]] := rfl
  have hn0_18 : isNormCNF [[14], [10, 11], [10, 17], [11, 12], [12, 13]] = true := rfl
  have hr1_18 : restrictCNF [[10, 17], [11, 12], [12, 13], [14, 18], [10, 11, 18], [13, 14, 17]] 18 true = [[10, 17], [11, 12], [12, 13], [13, 14, 17]] := rfl
  have hn1_18 : isNormCNF [[10, 17], [11, 12], [12, 13], [13, 14, 17]] = true := rfl
  cnf_first_gate (vs := [10, 11, 12, 13, 14, 17, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2303) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2303) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2110) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2110)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2303) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2963) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2110) (fg_km2_d2 hn hn1_10 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2963)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2303) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2303) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2110) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2110)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2114) (fg_km2_d2 hn hn0_10 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2103) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2114) (fg_km2_d2 hn hn1_10 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2103)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2303) (fg_km1_d2 hn hn1_17 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2303) (fg_km1_d2 hn hn0_17 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2110) (fg_km1_d2 hn hn1_17 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2110)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2303) (fg_km1_d2 hn hn1_18 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2303) (fg_km1_d2 hn hn0_18 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2110) (fg_km1_d2 hn hn1_18 hr1_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2110)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2313) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2963) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_3239) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2963)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2313) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2313) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_3239) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_3239)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2114) (fg_km2_d2 hn hn0_11 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2103) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2114) (fg_km2_d2 hn hn1_11 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2103)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_3241) (fg_km2_d2 hn hn0_11 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2105) (fg_km2_d2 hn hn1_11 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_3241) (fg_km2_d2 hn hn1_11 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2105)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2119) (fg_km2_d2 hn hn0_11 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2106) (fg_km2_d2 hn hn1_11 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2119) (fg_km2_d2 hn hn1_11 hr1_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2106)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2299) (fg_km2_d2 hn hn0_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1941) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2963) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2963)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2114) (fg_km2_d2 hn hn0_12 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2103) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2114) (fg_km2_d2 hn hn1_12 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2103)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_3241) (fg_km2_d2 hn hn0_12 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2105) (fg_km1_d2 hn hn0_17 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2963) (fg_km1_d2 hn hn1_17 hr1_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2963)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2119) (fg_km2_d2 hn hn0_12 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2106) (fg_km1_d2 hn hn0_18 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2963) (fg_km1_d2 hn hn1_18 hr1_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2963)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2114) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2103) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2114) (fg_km2_d2 hn hn1_13 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2103)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_3241) (fg_km2_d2 hn hn0_13 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2105) (fg_km2_d2 hn hn1_13 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_3241) (fg_km2_d2 hn hn1_13 hr1_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2105)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2119) (fg_km2_d2 hn hn0_13 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2106) (fg_km2_d2 hn hn1_13 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2119) (fg_km2_d2 hn hn1_13 hr1_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2106)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2114) (fg_km1_d2 hn hn1_17 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2114) (fg_km1_d2 hn hn0_17 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2103) (fg_km1_d2 hn hn1_17 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2103)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2114) (fg_km1_d2 hn hn1_18 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2114) (fg_km1_d2 hn hn0_18 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2103) (fg_km1_d2 hn hn1_18 hr1_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2103)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_17 hr0_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2119) (fg_km2_d2 hn hn0_17 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2106) (fg_km2_d2 hn hn1_17 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2119) (fg_km2_d2 hn hn1_17 hr1_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2106)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rng_p_3243 : FcLB (evalCNF [[11, 12], [12, 13], [14, 18], [10, 11, 18], [13, 14, 17]]) 9 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2555

theorem s_M8_rng_p_3244 : FcLB (evalCNF [[11, 12], [12, 13], [14, 18], [9, 10, 17], [10, 11, 18], [13, 14, 17]]) 11 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_3242 s_M8_rng_p_3243

theorem s_M8_rng_p_3245 : FcLB (evalCNF [[11, 12], [12, 13], [9, 10, 17], [10, 11, 18], [13, 14, 17], [14, 15, 18]]) 12 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3244

theorem s_M8_rng_p_3246 : FcLB (evalCNF [[11, 12], [9, 10, 17], [10, 11, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]]) 13 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3245

theorem s_M8_rng_p_3247 : FcLB (evalCNF [[8, 9], [8, 15], [10, 18], [9, 10, 17], [14, 15, 18]]) 9 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1415

theorem s_M8_rng_p_3248 : FcLB (evalCNF [[8, 9], [8, 15], [9, 10, 17], [10, 11, 18], [14, 15, 18]]) 10 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3247

theorem s_M8_rng_p_3249 : FcLB (evalCNF [[8, 9], [8, 15], [11, 12], [9, 10, 17], [10, 11, 18], [14, 15, 18]]) 11 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_3248

end FcKernel.Certs
