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

namespace FcKernel.Certs

theorem s_M8_rng_p_2500 : FcLB (evalCNF [[4, 12], [8, 16]]) 3 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1241

theorem s_M8_rng_p_2501 : FcLB (evalCNF [[13], [4, 12], [8, 16]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2500

theorem s_M8_rng_p_2502 : FcLB (evalCNF [[4, 12], [8, 16], [13, 17], [12, 13, 16]]) 7 :=
  cnf_f1_pair_cc (v1 := 17) (v2 := 8) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_275 s_M8_rng_p_274 s_M8_rng_p_2501 s_M8_rng_p_359 s_M8_rng_p_268

theorem s_M8_rng_p_2503 : FcLB (evalCNF [[4, 12], [8, 15], [8, 16], [13, 17], [12, 13, 16]]) 8 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2502

theorem s_M8_rng_p_2504 : FcLB (evalCNF [[4, 12], [8, 15], [8, 16], [12, 13, 16], [13, 14, 17]]) 9 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2503

theorem s_M8_rng_p_2505 : FcLB (evalCNF [[18], [4, 12], [8, 15], [8, 16], [12, 13, 16], [13, 14, 17]]) 10 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2504

theorem s_M8_rng_p_2506 : FcLB (evalCNF [[8, 15], [8, 16], [10, 18], [13, 14, 17], [14, 15, 18]]) 9 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2471

theorem s_M8_rng_p_2507 : FcLB (evalCNF [[12], [8, 15], [8, 16], [10, 18], [13, 14, 17], [14, 15, 18]]) 10 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2506

theorem s_M8_rng_p_2508 : FcLB (evalCNF [[4, 12], [8, 15], [8, 16], [13, 14], [12, 13, 16], [14, 15, 18]]) 10 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_588

theorem s_M8_rng_p_2509 : FcLB (evalCNF [[4, 12], [8, 15], [8, 16], [10, 18], [13, 14], [12, 13, 16], [14, 15, 18]]) 11 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2508

set_option maxHeartbeats 4000000 in
theorem s_M8_rng_p_2510 : FcLB (evalCNF [[4, 12], [8, 15], [8, 16], [10, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]]) 13 :=
  have hn : isNormCNF [[4, 12], [8, 15], [8, 16], [10, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]] = true := rfl
  have hr0_4 : restrictCNF [[4, 12], [8, 15], [8, 16], [10, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 4 false = [[12], [8, 15], [8, 16], [10, 18], [13, 14, 17], [14, 15, 18]] := rfl
  have hn0_4 : isNormCNF [[12], [8, 15], [8, 16], [10, 18], [13, 14, 17], [14, 15, 18]] = true := rfl
  have hr1_4 : restrictCNF [[4, 12], [8, 15], [8, 16], [10, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 4 true = [[8, 15], [8, 16], [10, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]] := rfl
  have hn1_4 : isNormCNF [[8, 15], [8, 16], [10, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]] = true := rfl
  have hr0_8 : restrictCNF [[4, 12], [8, 15], [8, 16], [10, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 8 false = [[15], [16], [4, 12], [10, 18], [13, 14, 17]] := rfl
  have hn0_8 : isNormCNF [[15], [16], [4, 12], [10, 18], [13, 14, 17]] = true := rfl
  have hr1_8 : restrictCNF [[4, 12], [8, 15], [8, 16], [10, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 8 true = [[4, 12], [10, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]] := rfl
  have hn1_8 : isNormCNF [[4, 12], [10, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]] = true := rfl
  have hr0_10 : restrictCNF [[4, 12], [8, 15], [8, 16], [10, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 10 false = [[18], [4, 12], [8, 15], [8, 16], [12, 13, 16], [13, 14, 17]] := rfl
  have hn0_10 : isNormCNF [[18], [4, 12], [8, 15], [8, 16], [12, 13, 16], [13, 14, 17]] = true := rfl
  have hr1_10 : restrictCNF [[4, 12], [8, 15], [8, 16], [10, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 10 true = [[4, 12], [8, 15], [8, 16], [12, 13, 16], [13, 14, 17], [14, 15, 18]] := rfl
  have hn1_10 : isNormCNF [[4, 12], [8, 15], [8, 16], [12, 13, 16], [13, 14, 17], [14, 15, 18]] = true := rfl
  have hr0_12 : restrictCNF [[4, 12], [8, 15], [8, 16], [10, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 12 false = [[4], [8, 15], [8, 16], [10, 18], [13, 16], [13, 14, 17], [14, 15, 18]] := rfl
  have hn0_12 : isNormCNF [[4], [8, 15], [8, 16], [10, 18], [13, 16], [13, 14, 17], [14, 15, 18]] = true := rfl
  have hr1_12 : restrictCNF [[4, 12], [8, 15], [8, 16], [10, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 12 true = [[8, 15], [8, 16], [10, 18], [13, 14, 17], [14, 15, 18]] := rfl
  have hn1_12 : isNormCNF [[8, 15], [8, 16], [10, 18], [13, 14, 17], [14, 15, 18]] = true := rfl
  have hr0_13 : restrictCNF [[4, 12], [8, 15], [8, 16], [10, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 13 false = [[4, 12], [8, 15], [8, 16], [10, 18], [12, 16], [14, 17], [14, 15, 18]] := rfl
  have hn0_13 : isNormCNF [[4, 12], [8, 15], [8, 16], [10, 18], [12, 16], [14, 17], [14, 15, 18]] = true := rfl
  have hr1_13 : restrictCNF [[4, 12], [8, 15], [8, 16], [10, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 13 true = [[4, 12], [8, 15], [8, 16], [10, 18], [14, 15, 18]] := rfl
  have hn1_13 : isNormCNF [[4, 12], [8, 15], [8, 16], [10, 18], [14, 15, 18]] = true := rfl
  have hr0_14 : restrictCNF [[4, 12], [8, 15], [8, 16], [10, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 14 false = [[4, 12], [8, 15], [8, 16], [10, 18], [13, 17], [15, 18], [12, 13, 16]] := rfl
  have hn0_14 : isNormCNF [[4, 12], [8, 15], [8, 16], [10, 18], [13, 17], [15, 18], [12, 13, 16]] = true := rfl
  have hr1_14 : restrictCNF [[4, 12], [8, 15], [8, 16], [10, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 14 true = [[4, 12], [8, 15], [8, 16], [10, 18], [12, 13, 16]] := rfl
  have hn1_14 : isNormCNF [[4, 12], [8, 15], [8, 16], [10, 18], [12, 13, 16]] = true := rfl
  have hr0_15 : restrictCNF [[4, 12], [8, 15], [8, 16], [10, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 15 false = [[8], [4, 12], [10, 18], [14, 18], [12, 13, 16], [13, 14, 17]] := rfl
  have hn0_15 : isNormCNF [[8], [4, 12], [10, 18], [14, 18], [12, 13, 16], [13, 14, 17]] = true := rfl
  have hr1_15 : restrictCNF [[4, 12], [8, 15], [8, 16], [10, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 15 true = [[4, 12], [8, 16], [10, 18], [12, 13, 16], [13, 14, 17]] := rfl
  have hn1_15 : isNormCNF [[4, 12], [8, 16], [10, 18], [12, 13, 16], [13, 14, 17]] = true := rfl
  have hr0_16 : restrictCNF [[4, 12], [8, 15], [8, 16], [10, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 16 false = [[8], [4, 12], [10, 18], [12, 13], [13, 14, 17], [14, 15, 18]] := rfl
  have hr1_16 : restrictCNF [[4, 12], [8, 15], [8, 16], [10, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 16 true = [[4, 12], [8, 15], [10, 18], [13, 14, 17], [14, 15, 18]] := rfl
  have hr0_17 : restrictCNF [[4, 12], [8, 15], [8, 16], [10, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 17 false = [[4, 12], [8, 15], [8, 16], [10, 18], [13, 14], [12, 13, 16], [14, 15, 18]] := rfl
  have hn0_17 : isNormCNF [[4, 12], [8, 15], [8, 16], [10, 18], [13, 14], [12, 13, 16], [14, 15, 18]] = true := rfl
  have hr1_17 : restrictCNF [[4, 12], [8, 15], [8, 16], [10, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 17 true = [[4, 12], [8, 15], [8, 16], [10, 18], [12, 13, 16], [14, 15, 18]] := rfl
  have hn1_17 : isNormCNF [[4, 12], [8, 15], [8, 16], [10, 18], [12, 13, 16], [14, 15, 18]] = true := rfl
  have hr0_18 : restrictCNF [[4, 12], [8, 15], [8, 16], [10, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 18 false = [[10], [4, 12], [8, 15], [8, 16], [14, 15], [12, 13, 16], [13, 14, 17]] := rfl
  have hn0_18 : isNormCNF [[10], [4, 12], [8, 15], [8, 16], [14, 15], [12, 13, 16], [13, 14, 17]] = true := rfl
  have hr1_18 : restrictCNF [[4, 12], [8, 15], [8, 16], [10, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 18 true = [[4, 12], [8, 15], [8, 16], [12, 13, 16], [13, 14, 17]] := rfl
  have hn1_18 : isNormCNF [[4, 12], [8, 15], [8, 16], [12, 13, 16], [13, 14, 17]] = true := rfl
  cnf_first_gate (vs := [4, 8, 10, 12, 13, 14, 15, 16, 17, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rng_p_2507) (fg_km2_d2 hn hn0_4 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_M8_rng_p_2466) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rng_p_2485) (fg_km2_d2 hn hn1_4 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_M8_rng_p_2466)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_2507) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_2507) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_2485) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_2485)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2476) (fg_km4 hn hn0_4 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2476) (fg_km2_d2 hn hn1_4 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2476) (fg_km1_d1 hn hr1_4 rfl (le_of_ble rfl) s_M8_rng_p_2485)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2507) (fg_km1_d2 hn hn1_13 hr0_4 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2507) (fg_km1_d2 hn hn0_13 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2485) (fg_km1_d2 hn hn1_13 hr1_4 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2485)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_4 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2507) (fg_km1_d2 hn hn1_14 hr0_4 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2507) (fg_km1_d2 hn hn0_14 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2485) (fg_km1_d2 hn hn1_14 hr1_4 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2485)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_4 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2507) (fg_km1_d2 hn hn1_15 hr0_4 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2507) (fg_km1_d2 hn hn0_15 hr1_4 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2485) (fg_km1_d2 hn hn1_15 hr1_4 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2485)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2499) (fg_km2_d2 hn hn0_4 hr0_4 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2469) (fg_km2_d2 hn hn1_4 hr1_4 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2499) (fg_km2_d2 hn hn1_4 hr1_4 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2469)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_4 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2507) (fg_km1_d2 hn hn1_17 hr0_4 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2507) (fg_km1_d2 hn hn0_17 hr1_4 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2485) (fg_km1_d2 hn hn1_17 hr1_4 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2485)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_4 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2507) (fg_km1_d2 hn hn1_18 hr0_4 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2507) (fg_km1_d2 hn hn0_18 hr1_4 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2485) (fg_km1_d2 hn hn1_18 hr1_4 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2485)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_2505) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_2490) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_2466) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_2466)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2476) (fg_km4 hn hn0_8 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2476) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2476) (fg_km1_d2 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2466)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2473) (fg_km4 hn hn0_8 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2473) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2466) (fg_km1_d2 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2466)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2484) (fg_km4 hn hn0_8 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2484) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2466) (fg_km1_d2 hn hn1_14 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2466)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2491) (fg_km2_d2 hn hn0_8 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2464) (fg_km1_d2 hn hn0_15 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2466) (fg_km1_d2 hn hn1_15 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2466)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2499) (fg_km2_d2 hn hn0_8 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2469) (fg_km2_d2 hn hn1_8 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2499) (fg_km2_d2 hn hn1_8 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2469)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2509) (fg_km2_d2 hn hn0_8 hr0_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2489) (fg_km1_d2 hn hn0_17 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2466) (fg_km1_d2 hn hn1_17 hr1_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2466)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2496) (fg_km4 hn hn0_8 hr0_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2496) (fg_km1_d2 hn hn0_18 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2466) (fg_km1_d2 hn hn1_18 hr1_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2466)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2476) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2505) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2476) (fg_km1_d2 hn hn1_12 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2490)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2473) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2505) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2473) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2490)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2484) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2505) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2484) (fg_km1_d2 hn hn1_14 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2490)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2505) (fg_km1_d2 hn hn1_15 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2505) (fg_km1_d2 hn hn0_15 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2490) (fg_km1_d2 hn hn1_15 hr1_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2490)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2499) (fg_km2_d2 hn hn0_10 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2469) (fg_km2_d2 hn hn1_10 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2499) (fg_km2_d2 hn hn1_10 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2469)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2509) (fg_km2_d2 hn hn0_10 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2489) (fg_km2_d2 hn hn1_10 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2509) (fg_km2_d2 hn hn1_10 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2489)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2505) (fg_km4 hn hn0_10 hr0_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2496) (fg_km1_d2 hn hn0_18 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2490) (fg_km1_d1 hn hr1_10 rfl (le_of_ble rfl) s_M8_rng_p_2490)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2476) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2476) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2473) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2476)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2476) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2476) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2484) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2476)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2476) (fg_km1_d2 hn hn1_15 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2476) (fg_km2_d2 hn hn1_12 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2491) (fg_km2_d2 hn hn1_12 hr1_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2464)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2499) (fg_km2_d2 hn hn0_12 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2469) (fg_km2_d2 hn hn1_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2499) (fg_km2_d2 hn hn1_12 hr1_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2469)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2476) (fg_km1_d2 hn hn1_17 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2476) (fg_km2_d2 hn hn1_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2509) (fg_km2_d2 hn hn1_12 hr1_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2489)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2476) (fg_km1_d2 hn hn1_18 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2476) (fg_km2_d2 hn hn1_12 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2496) (fg_km3 hn hn1_18 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2476)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2473) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2473) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2484) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2473)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2473) (fg_km1_d2 hn hn1_15 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2473) (fg_km2_d2 hn hn1_13 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2491) (fg_km2_d2 hn hn1_13 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2464)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2499) (fg_km2_d2 hn hn0_13 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2469) (fg_km2_d2 hn hn1_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2499) (fg_km2_d2 hn hn1_13 hr1_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2469)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2509) (fg_km2_d2 hn hn0_13 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2489) (fg_km2_d1 hn hr0_17 rfl (le_of_ble rfl) s_M8_rng_p_2509) (fg_km3 hn hn1_17 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2473)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2473) (fg_km1_d2 hn hn1_18 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2473) (fg_km2_d2 hn hn1_13 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2496) (fg_km3 hn hn1_18 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2473)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2484) (fg_km1_d2 hn hn1_15 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2484) (fg_km2_d2 hn hn1_14 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2491) (fg_km2_d2 hn hn1_14 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2464)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2499) (fg_km2_d2 hn hn0_14 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2469) (fg_km2_d2 hn hn1_14 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2499) (fg_km2_d2 hn hn1_14 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2469)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2509) (fg_km2_d2 hn hn0_14 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2489) (fg_km2_d1 hn hr0_17 rfl (le_of_ble rfl) s_M8_rng_p_2509) (fg_km3 hn hn1_17 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2484)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2484) (fg_km1_d2 hn hn1_18 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2484) (fg_km2_d2 hn hn1_14 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2496) (fg_km3 hn hn1_18 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2484)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2499) (fg_km2_d2 hn hn0_15 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2469) (fg_km2_d2 hn hn1_15 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2499) (fg_km2_d2 hn hn1_15 hr1_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2469)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2509) (fg_km2_d2 hn hn0_15 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2489) (fg_km2_d2 hn hn1_15 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2509) (fg_km2_d2 hn hn1_15 hr1_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2489)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2496) (fg_km1_d2 hn hn1_18 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2491) (fg_km2_d2 hn hn1_15 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2496) (fg_km1_d2 hn hn1_18 hr1_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2464)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2499) (fg_km1_d2 hn hn1_17 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2499) (fg_km1_d2 hn hn0_17 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2469) (fg_km1_d2 hn hn1_17 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2469)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2499) (fg_km1_d2 hn hn1_18 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2499) (fg_km1_d2 hn hn0_18 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2469) (fg_km1_d2 hn hn1_18 hr1_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2469)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2509) (fg_km1_d2 hn hn1_18 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2509) (fg_km1_d2 hn hn0_18 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2489) (fg_km1_d2 hn hn1_18 hr1_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2489)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rng_p_2511 : FcLB (evalCNF [[8, 15], [8, 16], [11, 12], [11, 18], [12, 16], [15, 18]]) 8 :=
  have hn : isNormCNF [[8, 15], [8, 16], [11, 12], [11, 18], [12, 16], [15, 18]] = true := rfl
  have hr0_8 : restrictCNF [[8, 15], [8, 16], [11, 12], [11, 18], [12, 16], [15, 18]] 8 false = [[15], [16], [11, 12], [11, 18]] := rfl
  have hn0_8 : isNormCNF [[15], [16], [11, 12], [11, 18]] = true := rfl
  have hr1_8 : restrictCNF [[8, 15], [8, 16], [11, 12], [11, 18], [12, 16], [15, 18]] 8 true = [[11, 12], [11, 18], [12, 16], [15, 18]] := rfl
  have hn1_8 : isNormCNF [[11, 12], [11, 18], [12, 16], [15, 18]] = true := rfl
  have hr0_11 : restrictCNF [[8, 15], [8, 16], [11, 12], [11, 18], [12, 16], [15, 18]] 11 false = [[12], [18], [8, 15], [8, 16]] := rfl
  have hn0_11 : isNormCNF [[12], [18], [8, 15], [8, 16]] = true := rfl
  have hr1_11 : restrictCNF [[8, 15], [8, 16], [11, 12], [11, 18], [12, 16], [15, 18]] 11 true = [[8, 15], [8, 16], [12, 16], [15, 18]] := rfl
  have hr0_12 : restrictCNF [[8, 15], [8, 16], [11, 12], [11, 18], [12, 16], [15, 18]] 12 false = [[11], [16], [8, 15], [15, 18]] := rfl
  have hn0_12 : isNormCNF [[11], [16], [8, 15], [15, 18]] = true := rfl
  have hr1_12 : restrictCNF [[8, 15], [8, 16], [11, 12], [11, 18], [12, 16], [15, 18]] 12 true = [[8, 15], [8, 16], [11, 18], [15, 18]] := rfl
  have hn1_12 : isNormCNF [[8, 15], [8, 16], [11, 18], [15, 18]] = true := rfl
  have hr0_15 : restrictCNF [[8, 15], [8, 16], [11, 12], [11, 18], [12, 16], [15, 18]] 15 false = [[8], [18], [11, 12], [12, 16]] := rfl
  have hn0_15 : isNormCNF [[8], [18], [11, 12], [12, 16]] = true := rfl
  have hr1_15 : restrictCNF [[8, 15], [8, 16], [11, 12], [11, 18], [12, 16], [15, 18]] 15 true = [[8, 16], [11, 12], [11, 18], [12, 16]] := rfl
  have hn1_15 : isNormCNF [[8, 16], [11, 12], [11, 18], [12, 16]] = true := rfl
  have hr0_16 : restrictCNF [[8, 15], [8, 16], [11, 12], [11, 18], [12, 16], [15, 18]] 16 false = [[8], [12], [11, 18], [15, 18]] := rfl
  have hn0_16 : isNormCNF [[8], [12], [11, 18], [15, 18]] = true := rfl
  have hr1_16 : restrictCNF [[8, 15], [8, 16], [11, 12], [11, 18], [12, 16], [15, 18]] 16 true = [[8, 15], [11, 12], [11, 18], [15, 18]] := rfl
  have hn1_16 : isNormCNF [[8, 15], [11, 12], [11, 18], [15, 18]] = true := rfl
  have hr0_18 : restrictCNF [[8, 15], [8, 16], [11, 12], [11, 18], [12, 16], [15, 18]] 18 false = [[11], [15], [8, 16], [12, 16]] := rfl
  have hn0_18 : isNormCNF [[11], [15], [8, 16], [12, 16]] = true := rfl
  have hr1_18 : restrictCNF [[8, 15], [8, 16], [11, 12], [11, 18], [12, 16], [15, 18]] 18 true = [[8, 15], [8, 16], [11, 12], [12, 16]] := rfl
  have hn1_18 : isNormCNF [[8, 15], [8, 16], [11, 12], [12, 16]] = true := rfl
  cnf_first_gate (vs := [8, 11, 12, 15, 16, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1299 rfl (le_of_ble rfl) s_M8_rng_p_1293) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1293) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1295) (fg_km2_d2 hn hn1_8 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1293)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1308 rfl (le_of_ble rfl) s_M8_rng_p_1295) (fg_km2_d2 hn hn0_8 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1292) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1295) (fg_km1_d2 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1295)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_8 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1308 rfl (le_of_ble rfl) s_M8_rng_p_1295) (fg_km2_d2 hn hn0_8 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1291) (fg_km1_d2 hn hn0_15 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1295) (fg_km1_d2 hn hn1_15 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1295)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_8 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1308 rfl (le_of_ble rfl) s_M8_rng_p_1295) (fg_km2_d2 hn hn0_8 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1369) (fg_km1_d2 hn hn0_16 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1295) (fg_km1_d2 hn hn1_16 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1295)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_8 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1308 rfl (le_of_ble rfl) s_M8_rng_p_1295) (fg_km2_d2 hn hn0_8 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1814) (fg_km1_d2 hn hn0_18 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1295) (fg_km1_d2 hn hn1_18 hr1_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1295)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1299 rfl (le_of_ble rfl) s_M8_rng_p_1293) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1292) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1293) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1293)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_11 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1299 rfl (le_of_ble rfl) s_M8_rng_p_1293) (fg_km2_d2 hn hn0_11 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1291) (fg_km1_d2 hn hn0_15 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1293) (fg_km1_d2 hn hn1_15 hr1_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1293)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_11 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1299 rfl (le_of_ble rfl) s_M8_rng_p_1293) (fg_km2_d2 hn hn0_11 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1369) (fg_km1_d2 hn hn0_16 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1293) (fg_km1_d2 hn hn1_16 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1293)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_11 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1299 rfl (le_of_ble rfl) s_M8_rng_p_1293) (fg_km2_d2 hn hn0_11 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1814) (fg_km1_d2 hn hn0_18 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1293) (fg_km1_d2 hn hn1_18 hr1_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1293)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1302 rfl (le_of_ble rfl) s_M8_rng_p_1291) (fg_km2_d2 hn hn0_12 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1291) (fg_km1_d2 hn hn0_15 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1292) (fg_km2_d2 hn hn1_12 hr1_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1291)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2433 rfl (le_of_ble rfl) s_M8_rng_p_1369) (fg_km2_d2 hn hn0_12 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1369) (fg_km1_d2 hn hn0_16 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1292) (fg_km2_d2 hn hn1_12 hr1_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1369)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_12 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1305 rfl (le_of_ble rfl) s_M8_rng_p_1292) (fg_km2_d2 hn hn0_12 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1814) (fg_km1_d2 hn hn0_18 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1292) (fg_km1_d2 hn hn1_18 hr1_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1292)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_15 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1302 rfl (le_of_ble rfl) s_M8_rng_p_1291) (fg_km2_d2 hn hn0_15 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1369) (fg_km1_d2 hn hn0_16 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1291) (fg_km1_d2 hn hn1_16 hr1_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1291)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_15 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1302 rfl (le_of_ble rfl) s_M8_rng_p_1291) (fg_km2_d2 hn hn0_15 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1814) (fg_km1_d2 hn hn0_18 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1291) (fg_km1_d2 hn hn1_18 hr1_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1291)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_16 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2433 rfl (le_of_ble rfl) s_M8_rng_p_1369) (fg_km2_d2 hn hn0_16 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1814) (fg_km1_d2 hn hn0_18 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1369) (fg_km1_d2 hn hn1_18 hr1_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1369)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_M8_rng_p_2512 : FcLB (evalCNF [[8, 15], [8, 16], [11, 12], [11, 18], [12, 16], [14, 15, 18]]) 9 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2511

theorem s_M8_rng_p_2513 : FcLB (evalCNF [[8, 15], [8, 16], [11, 12], [11, 18], [12, 16], [14, 17], [14, 15, 18]]) 10 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2512

theorem s_M8_rng_p_2514 : FcLB (evalCNF [[8, 15], [11, 18], [14, 15, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_2515 : FcLB (evalCNF [[11, 18], [14, 17], [14, 15, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_2516 : FcLB (evalCNF [[8, 15], [11, 18]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_380

theorem s_M8_rng_p_2517 : FcLB (evalCNF [[14], [8, 15], [11, 18]]) 4 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2516

theorem s_M8_rng_p_2518 : FcLB (evalCNF [[11, 18], [14, 17]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1756

theorem s_M8_rng_p_2519 : FcLB (evalCNF [[15], [11, 18], [14, 17]]) 4 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2518

theorem s_M8_rng_p_2520 : FcLB (evalCNF [[14], [15], [11, 18]]) 3 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1722

theorem s_M8_rng_p_2521 : FcLB (evalCNF [[8, 15], [11, 18], [14, 17], [14, 15, 18]]) 7 :=
  cnf_f1_pair_cc (v1 := 17) (v2 := 8) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_2514 s_M8_rng_p_2515 s_M8_rng_p_2517 s_M8_rng_p_2519 s_M8_rng_p_2520

theorem s_M8_rng_p_2522 : FcLB (evalCNF [[16], [8, 15], [11, 18], [14, 17], [14, 15, 18]]) 8 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2521

theorem s_M8_rng_p_2523 : FcLB (evalCNF [[8, 15], [8, 16], [11, 18], [14, 17], [14, 15, 18]]) 8 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2521

theorem s_M8_rng_p_2524 : FcLB (evalCNF [[8, 15], [8, 16], [11, 18], [12, 16], [14, 17], [14, 15, 18]]) 10 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_2522 s_M8_rng_p_2523

theorem s_M8_rng_p_2525 : FcLB (evalCNF [[8, 15], [8, 16], [11, 18], [12, 16], [14, 17], [4, 11, 12], [14, 15, 18]]) 12 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_2513 s_M8_rng_p_2524

theorem s_M8_rng_p_2526 : FcLB (evalCNF [[8, 15], [8, 16], [12, 16], [14, 17], [4, 11, 12], [10, 11, 18], [14, 15, 18]]) 13 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2525

theorem s_M8_rng_p_2527 : FcLB (evalCNF [[11], [8, 15], [8, 16], [13, 14], [14, 15], [12, 13, 16]]) 9 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2493

theorem s_M8_rng_p_2528 : FcLB (evalCNF [[8, 15], [8, 16], [11, 12], [13, 14], [14, 15], [12, 13, 16]]) 9 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2493

theorem s_M8_rng_p_2529 : FcLB (evalCNF [[8, 15], [8, 16], [10, 11], [11, 12], [13, 14], [14, 15], [12, 13, 16]]) 11 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_2527 s_M8_rng_p_2528

theorem s_M8_rng_p_2530 : FcLB (evalCNF [[8, 15], [8, 16], [10, 11], [11, 12], [14, 15], [12, 13, 16], [13, 14, 17]]) 12 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2529

theorem s_M8_rng_p_2531 : FcLB (evalCNF [[8, 15], [8, 16], [10, 11], [14, 15], [4, 11, 12], [12, 13, 16], [13, 14, 17]]) 13 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2530

theorem s_M8_rng_p_2532 : FcLB (evalCNF [[11], [8, 15], [8, 16], [13, 14], [13, 16], [14, 15, 18]]) 9 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_740

theorem s_M8_rng_p_2533 : FcLB (evalCNF [[8, 15], [8, 16], [11, 18], [13, 14], [13, 16], [14, 15, 18]]) 9 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_740

theorem s_M8_rng_p_2534 : FcLB (evalCNF [[4, 11], [8, 15], [8, 16], [11, 18], [13, 14], [13, 16], [14, 15, 18]]) 11 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_2532 s_M8_rng_p_2533

theorem s_M8_rng_p_2535 : FcLB (evalCNF [[4, 11], [8, 15], [8, 16], [11, 18], [13, 16], [13, 14, 17], [14, 15, 18]]) 12 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2534

theorem s_M8_rng_p_2536 : FcLB (evalCNF [[4, 11], [8, 15], [8, 16], [13, 16], [10, 11, 18], [13, 14, 17], [14, 15, 18]]) 13 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2535

theorem s_M8_rng_p_2537 : FcLB (evalCNF [[8, 15], [8, 16], [11, 12], [11, 18], [12, 16], [15, 18]]) 8 :=
  have hn : isNormCNF [[8, 15], [8, 16], [11, 12], [11, 18], [12, 16], [15, 18]] = true := rfl
  have hr0_8 : restrictCNF [[8, 15], [8, 16], [11, 12], [11, 18], [12, 16], [15, 18]] 8 false = [[15], [16], [11, 12], [11, 18]] := rfl
  have hn0_8 : isNormCNF [[15], [16], [11, 12], [11, 18]] = true := rfl
  have hr1_8 : restrictCNF [[8, 15], [8, 16], [11, 12], [11, 18], [12, 16], [15, 18]] 8 true = [[11, 12], [11, 18], [12, 16], [15, 18]] := rfl
  have hn1_8 : isNormCNF [[11, 12], [11, 18], [12, 16], [15, 18]] = true := rfl
  have hr0_11 : restrictCNF [[8, 15], [8, 16], [11, 12], [11, 18], [12, 16], [15, 18]] 11 false = [[12], [18], [8, 15], [8, 16]] := rfl
  have hn0_11 : isNormCNF [[12], [18], [8, 15], [8, 16]] = true := rfl
  have hr1_11 : restrictCNF [[8, 15], [8, 16], [11, 12], [11, 18], [12, 16], [15, 18]] 11 true = [[8, 15], [8, 16], [12, 16], [15, 18]] := rfl
  have hr0_12 : restrictCNF [[8, 15], [8, 16], [11, 12], [11, 18], [12, 16], [15, 18]] 12 false = [[11], [16], [8, 15], [15, 18]] := rfl
  have hn0_12 : isNormCNF [[11], [16], [8, 15], [15, 18]] = true := rfl
  have hr1_12 : restrictCNF [[8, 15], [8, 16], [11, 12], [11, 18], [12, 16], [15, 18]] 12 true = [[8, 15], [8, 16], [11, 18], [15, 18]] := rfl
  have hn1_12 : isNormCNF [[8, 15], [8, 16], [11, 18], [15, 18]] = true := rfl
  have hr0_15 : restrictCNF [[8, 15], [8, 16], [11, 12], [11, 18], [12, 16], [15, 18]] 15 false = [[8], [18], [11, 12], [12, 16]] := rfl
  have hn0_15 : isNormCNF [[8], [18], [11, 12], [12, 16]] = true := rfl
  have hr1_15 : restrictCNF [[8, 15], [8, 16], [11, 12], [11, 18], [12, 16], [15, 18]] 15 true = [[8, 16], [11, 12], [11, 18], [12, 16]] := rfl
  have hn1_15 : isNormCNF [[8, 16], [11, 12], [11, 18], [12, 16]] = true := rfl
  have hr0_16 : restrictCNF [[8, 15], [8, 16], [11, 12], [11, 18], [12, 16], [15, 18]] 16 false = [[8], [12], [11, 18], [15, 18]] := rfl
  have hn0_16 : isNormCNF [[8], [12], [11, 18], [15, 18]] = true := rfl
  have hr1_16 : restrictCNF [[8, 15], [8, 16], [11, 12], [11, 18], [12, 16], [15, 18]] 16 true = [[8, 15], [11, 12], [11, 18], [15, 18]] := rfl
  have hn1_16 : isNormCNF [[8, 15], [11, 12], [11, 18], [15, 18]] = true := rfl
  have hr0_18 : restrictCNF [[8, 15], [8, 16], [11, 12], [11, 18], [12, 16], [15, 18]] 18 false = [[11], [15], [8, 16], [12, 16]] := rfl
  have hn0_18 : isNormCNF [[11], [15], [8, 16], [12, 16]] = true := rfl
  have hr1_18 : restrictCNF [[8, 15], [8, 16], [11, 12], [11, 18], [12, 16], [15, 18]] 18 true = [[8, 15], [8, 16], [11, 12], [12, 16]] := rfl
  have hn1_18 : isNormCNF [[8, 15], [8, 16], [11, 12], [12, 16]] = true := rfl
  cnf_first_gate (vs := [8, 11, 12, 15, 16, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2430 rfl (le_of_ble rfl) s_M8_rng_p_2424) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2424) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2423) (fg_km2_d2 hn hn1_8 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2424)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2427 rfl (le_of_ble rfl) s_M8_rng_p_2423) (fg_km2_d2 hn hn0_8 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1292) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2423) (fg_km1_d2 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2423)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_8 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2427 rfl (le_of_ble rfl) s_M8_rng_p_2423) (fg_km2_d2 hn hn0_8 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1291) (fg_km1_d2 hn hn0_15 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2423) (fg_km1_d2 hn hn1_15 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2423)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_8 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2427 rfl (le_of_ble rfl) s_M8_rng_p_2423) (fg_km2_d2 hn hn0_8 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1369) (fg_km1_d2 hn hn0_16 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2423) (fg_km1_d2 hn hn1_16 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2423)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_8 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2427 rfl (le_of_ble rfl) s_M8_rng_p_2423) (fg_km2_d2 hn hn0_8 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1814) (fg_km1_d2 hn hn0_18 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2423) (fg_km1_d2 hn hn1_18 hr1_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2423)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2430 rfl (le_of_ble rfl) s_M8_rng_p_2424) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1292) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2424) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2424)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_11 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2430 rfl (le_of_ble rfl) s_M8_rng_p_2424) (fg_km2_d2 hn hn0_11 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1291) (fg_km1_d2 hn hn0_15 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2424) (fg_km1_d2 hn hn1_15 hr1_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2424)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_11 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2430 rfl (le_of_ble rfl) s_M8_rng_p_2424) (fg_km2_d2 hn hn0_11 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1369) (fg_km1_d2 hn hn0_16 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2424) (fg_km1_d2 hn hn1_16 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2424)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_11 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2430 rfl (le_of_ble rfl) s_M8_rng_p_2424) (fg_km2_d2 hn hn0_11 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1814) (fg_km1_d2 hn hn0_18 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2424) (fg_km1_d2 hn hn1_18 hr1_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2424)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1302 rfl (le_of_ble rfl) s_M8_rng_p_1291) (fg_km2_d2 hn hn0_12 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1291) (fg_km1_d2 hn hn0_15 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1292) (fg_km2_d2 hn hn1_12 hr1_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1291)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2433 rfl (le_of_ble rfl) s_M8_rng_p_1369) (fg_km2_d2 hn hn0_12 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1369) (fg_km1_d2 hn hn0_16 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1292) (fg_km2_d2 hn hn1_12 hr1_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1369)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2321 rfl (le_of_ble rfl) s_M8_rng_p_1814) (fg_km2_d2 hn hn0_12 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1814) (fg_km1_d2 hn hn0_18 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1292) (fg_km2_d2 hn hn1_12 hr1_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1814)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_15 hr0_15 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2433 rfl (le_of_ble rfl) s_M8_rng_p_1369) (fg_km2_d2 hn hn0_15 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1369) (fg_km1_d2 hn hn0_16 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1291) (fg_km2_d2 hn hn1_15 hr1_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1369)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_15 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1302 rfl (le_of_ble rfl) s_M8_rng_p_1291) (fg_km2_d2 hn hn0_15 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1814) (fg_km1_d2 hn hn0_18 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1291) (fg_km1_d2 hn hn1_18 hr1_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1291)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_16 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2433 rfl (le_of_ble rfl) s_M8_rng_p_1369) (fg_km2_d2 hn hn0_16 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1814) (fg_km1_d2 hn hn0_18 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1369) (fg_km1_d2 hn hn1_18 hr1_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1369)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_M8_rng_p_2538 : FcLB (evalCNF [[8, 15], [8, 16], [11, 12], [11, 18], [15, 18], [12, 13, 16]]) 9 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2537

theorem s_M8_rng_p_2539 : FcLB (evalCNF [[8, 15], [8, 16], [11, 12], [11, 18], [13, 17], [15, 18], [12, 13, 16]]) 10 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2538

theorem s_M8_rng_p_2540 : FcLB (evalCNF [[8, 15], [8, 16], [11, 12], [13, 17], [15, 18], [10, 11, 18], [12, 13, 16]]) 12 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_2539 s_M8_rng_p_1250

theorem s_M8_rng_p_2541 : FcLB (evalCNF [[8, 15], [8, 16], [13, 17], [15, 18], [4, 11, 12], [10, 11, 18], [12, 13, 16]]) 13 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2540

theorem s_M8_rng_p_2542 : FcLB (evalCNF [[8, 15], [14, 17], [10, 11, 18], [14, 15, 18]]) 8 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_103

theorem s_M8_rng_p_2543 : FcLB (evalCNF [[4, 11], [8, 15], [14, 17], [10, 11, 18], [14, 15, 18]]) 9 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2542

theorem s_M8_rng_p_2544 : FcLB (evalCNF [[8, 15], [14, 17], [4, 11, 12], [10, 11, 18], [14, 15, 18]]) 10 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2543

theorem s_M8_rng_p_2545 : FcLB (evalCNF [[8, 15], [4, 11, 12], [10, 11, 18], [13, 14, 17], [14, 15, 18]]) 11 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2544

theorem s_M8_rng_p_2546 : FcLB (evalCNF [[8], [12, 13], [4, 11, 12], [10, 11, 18], [13, 14, 17], [14, 15, 18]]) 12 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2450

theorem s_M8_rng_p_2547 : FcLB (evalCNF [[8, 15], [8, 16], [4, 11, 12], [10, 11, 18], [12, 13, 16], [14, 15, 18]]) 12 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2325

theorem s_M8_rng_p_2548 : FcLB (evalCNF [[8, 15], [8, 16], [4, 11, 12], [12, 13, 16], [13, 14, 17], [14, 15, 18]]) 12 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2490

theorem s_M8_rng_p_2549 : FcLB (evalCNF [[8, 15], [8, 16], [11, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]]) 11 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2333

theorem s_M8_rng_p_2550 : FcLB (evalCNF [[8, 15], [8, 16], [10, 11, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]]) 12 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2549

theorem s_M8_rng_p_2551 : FcLB (evalCNF [[11, 12], [11, 18], [12, 13]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_2552 : FcLB (evalCNF [[13], [18], [11, 12]]) 3 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_496

theorem s_M8_rng_p_2553 : FcLB (evalCNF [[11], [14], [12, 13]]) 3 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2286

theorem s_M8_rng_p_2554 : FcLB (evalCNF [[11, 12], [11, 18], [12, 13], [13, 14], [14, 18]]) 7 :=
  have hn : isNormCNF [[11, 12], [11, 18], [12, 13], [13, 14], [14, 18]] = true := rfl
  have hr0_11 : restrictCNF [[11, 12], [11, 18], [12, 13], [13, 14], [14, 18]] 11 false = [[12], [18], [13, 14]] := rfl
  have hn0_11 : isNormCNF [[12], [18], [13, 14]] = true := rfl
  have hr1_11 : restrictCNF [[11, 12], [11, 18], [12, 13], [13, 14], [14, 18]] 11 true = [[12, 13], [13, 14], [14, 18]] := rfl
  have hn1_11 : isNormCNF [[12, 13], [13, 14], [14, 18]] = true := rfl
  have hr0_12 : restrictCNF [[11, 12], [11, 18], [12, 13], [13, 14], [14, 18]] 12 false = [[11], [13], [14, 18]] := rfl
  have hn0_12 : isNormCNF [[11], [13], [14, 18]] = true := rfl
  have hr1_12 : restrictCNF [[11, 12], [11, 18], [12, 13], [13, 14], [14, 18]] 12 true = [[11, 18], [13, 14], [14, 18]] := rfl
  have hr0_13 : restrictCNF [[11, 12], [11, 18], [12, 13], [13, 14], [14, 18]] 13 false = [[12], [14], [11, 18]] := rfl
  have hn0_13 : isNormCNF [[12], [14], [11, 18]] = true := rfl
  have hr1_13 : restrictCNF [[11, 12], [11, 18], [12, 13], [13, 14], [14, 18]] 13 true = [[11, 12], [11, 18], [14, 18]] := rfl
  have hn1_13 : isNormCNF [[11, 12], [11, 18], [14, 18]] = true := rfl
  have hr0_14 : restrictCNF [[11, 12], [11, 18], [12, 13], [13, 14], [14, 18]] 14 false = [[13], [18], [11, 12]] := rfl
  have hn0_14 : isNormCNF [[13], [18], [11, 12]] = true := rfl
  have hr1_14 : restrictCNF [[11, 12], [11, 18], [12, 13], [13, 14], [14, 18]] 14 true = [[11, 12], [11, 18], [12, 13]] := rfl
  have hn1_14 : isNormCNF [[11, 12], [11, 18], [12, 13]] = true := rfl
  have hr0_18 : restrictCNF [[11, 12], [11, 18], [12, 13], [13, 14], [14, 18]] 18 false = [[11], [14], [12, 13]] := rfl
  have hn0_18 : isNormCNF [[11], [14], [12, 13]] = true := rfl
  have hr1_18 : restrictCNF [[11, 12], [11, 18], [12, 13], [13, 14], [14, 18]] 18 true = [[11, 12], [12, 13], [13, 14]] := rfl
  have hn1_18 : isNormCNF [[11, 12], [12, 13], [13, 14]] = true := rfl
  cnf_first_gate (vs := [11, 12, 13, 14, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_481 rfl (le_of_ble rfl) s_M8_rng_p_478) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_478) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_476) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_478)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_483 rfl (le_of_ble rfl) s_M8_rng_p_476) (fg_km2_d2 hn hn0_11 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_475) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_476) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_476)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2552 rfl (le_of_ble rfl) s_M8_rng_p_2551) (fg_km2_d2 hn hn0_11 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2551) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_476) (fg_km2_d2 hn hn1_11 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2551)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_11 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_483 rfl (le_of_ble rfl) s_M8_rng_p_476) (fg_km2_d2 hn hn0_11 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_479) (fg_km1_d2 hn hn0_18 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_476) (fg_km1_d2 hn hn1_18 hr1_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_476)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_481 rfl (le_of_ble rfl) s_M8_rng_p_478) (fg_km2_d2 hn hn0_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_475) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_478) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_478)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_481 rfl (le_of_ble rfl) s_M8_rng_p_478) (fg_km2_d2 hn hn0_12 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2551) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_478) (fg_km1_d2 hn hn1_14 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_478)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_12 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_481 rfl (le_of_ble rfl) s_M8_rng_p_478) (fg_km2_d2 hn hn0_12 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_479) (fg_km1_d2 hn hn0_18 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_478) (fg_km1_d2 hn hn1_18 hr1_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_478)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2552 rfl (le_of_ble rfl) s_M8_rng_p_2551) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2551) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_475) (fg_km2_d2 hn hn1_13 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2551)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2553 rfl (le_of_ble rfl) s_M8_rng_p_479) (fg_km2_d2 hn hn0_13 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_479) (fg_km1_d2 hn hn0_18 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_475) (fg_km2_d2 hn hn1_13 hr1_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_479)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_14 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2552 rfl (le_of_ble rfl) s_M8_rng_p_2551) (fg_km2_d2 hn hn0_14 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_479) (fg_km1_d2 hn hn0_18 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2551) (fg_km1_d2 hn hn1_18 hr1_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2551)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_M8_rng_p_2555 : FcLB (evalCNF [[11, 12], [11, 18], [12, 13], [14, 18], [13, 14, 17]]) 8 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2554

theorem s_M8_rng_p_2556 : FcLB (evalCNF [[11, 12], [11, 18], [14, 18], [12, 13, 16], [13, 14, 17]]) 9 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2555

theorem s_M8_rng_p_2557 : FcLB (evalCNF [[11, 12], [14, 18], [10, 11, 18], [12, 13, 16], [13, 14, 17]]) 10 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2556

theorem s_M8_rng_p_2558 : FcLB (evalCNF [[14, 18], [4, 11, 12], [10, 11, 18], [12, 13, 16], [13, 14, 17]]) 11 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2557

theorem s_M8_rng_p_2559 : FcLB (evalCNF [[8], [14, 18], [4, 11, 12], [10, 11, 18], [12, 13, 16], [13, 14, 17]]) 12 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2558

theorem s_M8_rng_p_2560 : FcLB (evalCNF [[8, 16], [13, 17], [4, 11, 12], [12, 13, 16]]) 8 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2480

theorem s_M8_rng_p_2561 : FcLB (evalCNF [[8, 16], [11, 18], [13, 17], [4, 11, 12], [12, 13, 16]]) 9 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2560

theorem s_M8_rng_p_2562 : FcLB (evalCNF [[8, 16], [13, 17], [4, 11, 12], [10, 11, 18], [12, 13, 16]]) 10 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2561

theorem s_M8_rng_p_2563 : FcLB (evalCNF [[8, 16], [4, 11, 12], [10, 11, 18], [12, 13, 16], [13, 14, 17]]) 11 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2562

theorem s_M8_rng_p_2564 : FcLB (evalCNF [[11], [8, 15], [8, 16], [13, 14], [13, 16], [14, 15, 18]]) 9 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_714

theorem s_M8_rng_p_2565 : FcLB (evalCNF [[8], [11, 12], [11, 18], [12, 13], [13, 14], [14, 15, 18]]) 9 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_490

theorem s_M8_rng_p_2566 : FcLB (evalCNF [[8, 15], [8, 16], [11, 18], [13, 14], [14, 15, 18]]) 8 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_686

theorem s_M8_rng_p_2567 : FcLB (evalCNF [[11, 18], [13, 14]]) 3 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_700

theorem s_M8_rng_p_2568 : FcLB (evalCNF [[15], [11, 18], [13, 14]]) 4 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2567

theorem s_M8_rng_p_2569 : FcLB (evalCNF [[8, 15], [11, 18], [13, 14], [14, 15, 18]]) 7 :=
  cnf_f1_pair_cc (v1 := 8) (v2 := 11) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_678 s_M8_rng_p_677 s_M8_rng_p_2568 s_M8_rng_p_892 s_M8_rng_p_893

theorem s_M8_rng_p_2570 : FcLB (evalCNF [[8, 15], [11, 12], [11, 18], [13, 14], [14, 15, 18]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2569

theorem s_M8_rng_p_2571 : FcLB (evalCNF [[8, 15], [11, 18], [13, 14], [14, 15, 18]]) 7 :=
  cnf_f1_pair_cc (v1 := 13) (v2 := 11) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_1721 s_M8_rng_p_874 s_M8_rng_p_1724 s_M8_rng_p_883 s_M8_rng_p_884

theorem s_M8_rng_p_2572 : FcLB (evalCNF [[8, 15], [8, 16], [11, 12], [11, 18], [13, 14], [12, 13, 16], [14, 15, 18]]) 11 :=
  cnf_f1_pair_cc (v1 := 12) (v2 := 16) (a1 := true) (a2 := true)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_2564 s_M8_rng_p_2565 s_M8_rng_p_2566 s_M8_rng_p_2570 s_M8_rng_p_2571

theorem s_M8_rng_p_2573 : FcLB (evalCNF [[8, 15], [8, 16], [11, 12], [13, 14], [10, 11, 18], [12, 13, 16], [14, 15, 18]]) 12 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2572

theorem s_M8_rng_p_2574 : FcLB (evalCNF [[8, 15], [8, 16], [13, 14], [4, 11, 12], [10, 11, 18], [12, 13, 16], [14, 15, 18]]) 13 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2573

theorem s_M8_rng_p_2575 : FcLB (evalCNF [[11, 12], [11, 18], [12, 13], [13, 14], [14, 18]]) 7 :=
  have hn : isNormCNF [[11, 12], [11, 18], [12, 13], [13, 14], [14, 18]] = true := rfl
  have hr0_11 : restrictCNF [[11, 12], [11, 18], [12, 13], [13, 14], [14, 18]] 11 false = [[12], [18], [13, 14]] := rfl
  have hn0_11 : isNormCNF [[12], [18], [13, 14]] = true := rfl
  have hr1_11 : restrictCNF [[11, 12], [11, 18], [12, 13], [13, 14], [14, 18]] 11 true = [[12, 13], [13, 14], [14, 18]] := rfl
  have hr0_12 : restrictCNF [[11, 12], [11, 18], [12, 13], [13, 14], [14, 18]] 12 false = [[11], [13], [14, 18]] := rfl
  have hn0_12 : isNormCNF [[11], [13], [14, 18]] = true := rfl
  have hr1_12 : restrictCNF [[11, 12], [11, 18], [12, 13], [13, 14], [14, 18]] 12 true = [[11, 18], [13, 14], [14, 18]] := rfl
  have hn1_12 : isNormCNF [[11, 18], [13, 14], [14, 18]] = true := rfl
  have hr0_13 : restrictCNF [[11, 12], [11, 18], [12, 13], [13, 14], [14, 18]] 13 false = [[12], [14], [11, 18]] := rfl
  have hn0_13 : isNormCNF [[12], [14], [11, 18]] = true := rfl
  have hr1_13 : restrictCNF [[11, 12], [11, 18], [12, 13], [13, 14], [14, 18]] 13 true = [[11, 12], [11, 18], [14, 18]] := rfl
  have hn1_13 : isNormCNF [[11, 12], [11, 18], [14, 18]] = true := rfl
  have hr0_14 : restrictCNF [[11, 12], [11, 18], [12, 13], [13, 14], [14, 18]] 14 false = [[13], [18], [11, 12]] := rfl
  have hn0_14 : isNormCNF [[13], [18], [11, 12]] = true := rfl
  have hr1_14 : restrictCNF [[11, 12], [11, 18], [12, 13], [13, 14], [14, 18]] 14 true = [[11, 12], [11, 18], [12, 13]] := rfl
  have hn1_14 : isNormCNF [[11, 12], [11, 18], [12, 13]] = true := rfl
  have hr0_18 : restrictCNF [[11, 12], [11, 18], [12, 13], [13, 14], [14, 18]] 18 false = [[11], [14], [12, 13]] := rfl
  have hn0_18 : isNormCNF [[11], [14], [12, 13]] = true := rfl
  have hr1_18 : restrictCNF [[11, 12], [11, 18], [12, 13], [13, 14], [14, 18]] 18 true = [[11, 12], [12, 13], [13, 14]] := rfl
  have hn1_18 : isNormCNF [[11, 12], [12, 13], [13, 14]] = true := rfl
  cnf_first_gate (vs := [11, 12, 13, 14, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2442 rfl (le_of_ble rfl) s_M8_rng_p_2441) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2440) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2441) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2441)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2442 rfl (le_of_ble rfl) s_M8_rng_p_2441) (fg_km2_d2 hn hn0_11 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_475) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2441) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2441)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2442 rfl (le_of_ble rfl) s_M8_rng_p_2441) (fg_km2_d2 hn hn0_11 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_477) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2441) (fg_km1_d2 hn hn1_14 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2441)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_11 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2442 rfl (le_of_ble rfl) s_M8_rng_p_2441) (fg_km2_d2 hn hn0_11 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_522) (fg_km1_d2 hn hn0_18 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2441) (fg_km1_d2 hn hn1_18 hr1_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2441)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_488 rfl (le_of_ble rfl) s_M8_rng_p_475) (fg_km2_d2 hn hn0_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_475) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2440) (fg_km2_d2 hn hn1_12 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_475)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_485 rfl (le_of_ble rfl) s_M8_rng_p_477) (fg_km2_d2 hn hn0_12 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_477) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2440) (fg_km2_d2 hn hn1_12 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_477)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2443 rfl (le_of_ble rfl) s_M8_rng_p_522) (fg_km2_d2 hn hn0_12 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_522) (fg_km1_d2 hn hn0_18 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2440) (fg_km2_d2 hn hn1_12 hr1_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_522)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_488 rfl (le_of_ble rfl) s_M8_rng_p_475) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_477) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_475) (fg_km1_d2 hn hn1_14 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_475)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_13 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_488 rfl (le_of_ble rfl) s_M8_rng_p_475) (fg_km2_d2 hn hn0_13 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_522) (fg_km1_d2 hn hn0_18 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_475) (fg_km1_d2 hn hn1_18 hr1_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_475)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_14 hr0_14 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2443 rfl (le_of_ble rfl) s_M8_rng_p_522) (fg_km2_d2 hn hn0_14 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_522) (fg_km1_d2 hn hn0_18 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_477) (fg_km2_d2 hn hn1_14 hr1_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_522)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_M8_rng_p_2576 : FcLB (evalCNF [[11, 12], [11, 18], [13, 14], [14, 18], [12, 13, 16]]) 8 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2575

theorem s_M8_rng_p_2577 : FcLB (evalCNF [[8], [11, 12], [11, 18], [13, 14], [14, 18], [12, 13, 16]]) 9 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2576

theorem s_M8_rng_p_2578 : FcLB (evalCNF [[11], [8, 15], [8, 16], [13, 14], [14, 15], [12, 13, 16]]) 9 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_471

theorem s_M8_rng_p_2579 : FcLB (evalCNF [[8, 16], [11, 12], [11, 18], [13, 14], [12, 13, 16]]) 8 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_509

theorem s_M8_rng_p_2580 : FcLB (evalCNF [[8, 16], [13, 14]]) 3 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_755

theorem s_M8_rng_p_2581 : FcLB (evalCNF [[12], [8, 16], [13, 14]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2580

theorem s_M8_rng_p_2582 : FcLB (evalCNF [[11, 12], [13, 14]]) 3 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2341

theorem s_M8_rng_p_2583 : FcLB (evalCNF [[16], [11, 12], [13, 14]]) 4 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2582

theorem s_M8_rng_p_2584 : FcLB (evalCNF [[12], [16], [13, 14]]) 3 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_400

theorem s_M8_rng_p_2585 : FcLB (evalCNF [[8, 16], [11, 12], [13, 14], [12, 13, 16]]) 7 :=
  cnf_f1_pair_cc (v1 := 11) (v2 := 8) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_505 s_M8_rng_p_494 s_M8_rng_p_2581 s_M8_rng_p_2583 s_M8_rng_p_2584

theorem s_M8_rng_p_2586 : FcLB (evalCNF [[8, 15], [8, 16], [11, 12], [13, 14], [12, 13, 16]]) 8 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2585

theorem s_M8_rng_p_2587 : FcLB (evalCNF [[11, 12], [13, 14]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_265

theorem s_M8_rng_p_2588 : FcLB (evalCNF [[16], [11, 12], [13, 14]]) 4 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2587

theorem s_M8_rng_p_2589 : FcLB (evalCNF [[8, 16], [11, 12], [13, 14], [12, 13, 16]]) 7 :=
  cnf_f1_pair_cc (v1 := 14) (v2 := 8) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_1239 s_M8_rng_p_518 s_M8_rng_p_1243 s_M8_rng_p_2588 s_M8_rng_p_1246

theorem s_M8_rng_p_2590 : FcLB (evalCNF [[8, 15], [8, 16], [11, 12], [11, 18], [13, 14], [12, 13, 16], [14, 15, 18]]) 11 :=
  cnf_f1_pair_cc (v1 := 15) (v2 := 18) (a1 := true) (a2 := true)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_2577 s_M8_rng_p_2578 s_M8_rng_p_2579 s_M8_rng_p_2586 s_M8_rng_p_2589

theorem s_M8_rng_p_2591 : FcLB (evalCNF [[8, 15], [8, 16], [11, 12], [11, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]]) 12 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2590

theorem s_M8_rng_p_2592 : FcLB (evalCNF [[8, 15], [8, 16], [11, 18], [4, 11, 12], [12, 13, 16], [13, 14, 17], [14, 15, 18]]) 13 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2591

theorem s_M8_rng_p_2593 : FcLB (evalCNF [[18], [13, 14]]) 2 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_289

theorem s_M8_rng_p_2594 : FcLB (evalCNF [[11, 18], [13, 14]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2593

theorem s_M8_rng_p_2595 : FcLB (evalCNF [[15], [11, 18], [13, 14]]) 4 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2594

theorem s_M8_rng_p_2596 : FcLB (evalCNF [[8, 15], [11, 18], [13, 14], [14, 15, 18]]) 7 :=
  cnf_f1_pair_cc (v1 := 13) (v2 := 8) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_2514 s_M8_rng_p_690 s_M8_rng_p_2517 s_M8_rng_p_2595 s_M8_rng_p_2520

theorem s_M8_rng_p_2597 : FcLB (evalCNF [[8, 15], [8, 16], [11, 12], [11, 18], [13, 14], [12, 13, 16], [14, 15, 18]]) 11 :=
  cnf_f1_pair_cc (v1 := 16) (v2 := 12) (a1 := true) (a2 := true)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_2565 s_M8_rng_p_2564 s_M8_rng_p_2570 s_M8_rng_p_2566 s_M8_rng_p_2596

theorem s_M8_rng_p_2598 : FcLB (evalCNF [[8, 15], [8, 16], [11, 12], [11, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]]) 12 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2597

theorem s_M8_rng_p_2599 : FcLB (evalCNF [[8, 15], [8, 16], [11, 12], [10, 11, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]]) 13 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2598

set_option maxHeartbeats 4000000 in
theorem s_M8_rng_p_2600 : FcLB (evalCNF [[8, 15], [8, 16], [4, 11, 12], [10, 11, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]]) 15 :=
  have hn : isNormCNF [[8, 15], [8, 16], [4, 11, 12], [10, 11, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]] = true := rfl
  have hr0_4 : restrictCNF [[8, 15], [8, 16], [4, 11, 12], [10, 11, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 4 false = [[8, 15], [8, 16], [11, 12], [10, 11, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]] := rfl
  have hn0_4 : isNormCNF [[8, 15], [8, 16], [11, 12], [10, 11, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]] = true := rfl
  have hr1_4 : restrictCNF [[8, 15], [8, 16], [4, 11, 12], [10, 11, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 4 true = [[8, 15], [8, 16], [10, 11, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]] := rfl
  have hn1_4 : isNormCNF [[8, 15], [8, 16], [10, 11, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]] = true := rfl
  have hr0_8 : restrictCNF [[8, 15], [8, 16], [4, 11, 12], [10, 11, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 8 false = [[15], [16], [4, 11, 12], [10, 11, 18], [13, 14, 17]] := rfl
  have hn0_8 : isNormCNF [[15], [16], [4, 11, 12], [10, 11, 18], [13, 14, 17]] = true := rfl
  have hr1_8 : restrictCNF [[8, 15], [8, 16], [4, 11, 12], [10, 11, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 8 true = [[4, 11, 12], [10, 11, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]] := rfl
  have hn1_8 : isNormCNF [[4, 11, 12], [10, 11, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]] = true := rfl
  have hr0_10 : restrictCNF [[8, 15], [8, 16], [4, 11, 12], [10, 11, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 10 false = [[8, 15], [8, 16], [11, 18], [4, 11, 12], [12, 13, 16], [13, 14, 17], [14, 15, 18]] := rfl
  have hn0_10 : isNormCNF [[8, 15], [8, 16], [11, 18], [4, 11, 12], [12, 13, 16], [13, 14, 17], [14, 15, 18]] = true := rfl
  have hr1_10 : restrictCNF [[8, 15], [8, 16], [4, 11, 12], [10, 11, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 10 true = [[8, 15], [8, 16], [4, 11, 12], [12, 13, 16], [13, 14, 17], [14, 15, 18]] := rfl
  have hn1_10 : isNormCNF [[8, 15], [8, 16], [4, 11, 12], [12, 13, 16], [13, 14, 17], [14, 15, 18]] = true := rfl
  have hr0_11 : restrictCNF [[8, 15], [8, 16], [4, 11, 12], [10, 11, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 11 false = [[4, 12], [8, 15], [8, 16], [10, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]] := rfl
  have hn0_11 : isNormCNF [[4, 12], [8, 15], [8, 16], [10, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]] = true := rfl
  have hr1_11 : restrictCNF [[8, 15], [8, 16], [4, 11, 12], [10, 11, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 11 true = [[8, 15], [8, 16], [12, 13, 16], [13, 14, 17], [14, 15, 18]] := rfl
  have hn1_11 : isNormCNF [[8, 15], [8, 16], [12, 13, 16], [13, 14, 17], [14, 15, 18]] = true := rfl
  have hr0_12 : restrictCNF [[8, 15], [8, 16], [4, 11, 12], [10, 11, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 12 false = [[4, 11], [8, 15], [8, 16], [13, 16], [10, 11, 18], [13, 14, 17], [14, 15, 18]] := rfl
  have hn0_12 : isNormCNF [[4, 11], [8, 15], [8, 16], [13, 16], [10, 11, 18], [13, 14, 17], [14, 15, 18]] = true := rfl
  have hr1_12 : restrictCNF [[8, 15], [8, 16], [4, 11, 12], [10, 11, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 12 true = [[8, 15], [8, 16], [10, 11, 18], [13, 14, 17], [14, 15, 18]] := rfl
  have hn1_12 : isNormCNF [[8, 15], [8, 16], [10, 11, 18], [13, 14, 17], [14, 15, 18]] = true := rfl
  have hr0_13 : restrictCNF [[8, 15], [8, 16], [4, 11, 12], [10, 11, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 13 false = [[8, 15], [8, 16], [12, 16], [14, 17], [4, 11, 12], [10, 11, 18], [14, 15, 18]] := rfl
  have hn0_13 : isNormCNF [[8, 15], [8, 16], [12, 16], [14, 17], [4, 11, 12], [10, 11, 18], [14, 15, 18]] = true := rfl
  have hr1_13 : restrictCNF [[8, 15], [8, 16], [4, 11, 12], [10, 11, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 13 true = [[8, 15], [8, 16], [4, 11, 12], [10, 11, 18], [14, 15, 18]] := rfl
  have hn1_13 : isNormCNF [[8, 15], [8, 16], [4, 11, 12], [10, 11, 18], [14, 15, 18]] = true := rfl
  have hr0_14 : restrictCNF [[8, 15], [8, 16], [4, 11, 12], [10, 11, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 14 false = [[8, 15], [8, 16], [13, 17], [15, 18], [4, 11, 12], [10, 11, 18], [12, 13, 16]] := rfl
  have hr1_14 : restrictCNF [[8, 15], [8, 16], [4, 11, 12], [10, 11, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 14 true = [[8, 15], [8, 16], [4, 11, 12], [10, 11, 18], [12, 13, 16]] := rfl
  have hn1_14 : isNormCNF [[8, 15], [8, 16], [4, 11, 12], [10, 11, 18], [12, 13, 16]] = true := rfl
  have hr0_15 : restrictCNF [[8, 15], [8, 16], [4, 11, 12], [10, 11, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 15 false = [[8], [14, 18], [4, 11, 12], [10, 11, 18], [12, 13, 16], [13, 14, 17]] := rfl
  have hn0_15 : isNormCNF [[8], [14, 18], [4, 11, 12], [10, 11, 18], [12, 13, 16], [13, 14, 17]] = true := rfl
  have hr1_15 : restrictCNF [[8, 15], [8, 16], [4, 11, 12], [10, 11, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 15 true = [[8, 16], [4, 11, 12], [10, 11, 18], [12, 13, 16], [13, 14, 17]] := rfl
  have hn1_15 : isNormCNF [[8, 16], [4, 11, 12], [10, 11, 18], [12, 13, 16], [13, 14, 17]] = true := rfl
  have hr0_16 : restrictCNF [[8, 15], [8, 16], [4, 11, 12], [10, 11, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 16 false = [[8], [12, 13], [4, 11, 12], [10, 11, 18], [13, 14, 17], [14, 15, 18]] := rfl
  have hn0_16 : isNormCNF [[8], [12, 13], [4, 11, 12], [10, 11, 18], [13, 14, 17], [14, 15, 18]] = true := rfl
  have hr1_16 : restrictCNF [[8, 15], [8, 16], [4, 11, 12], [10, 11, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 16 true = [[8, 15], [4, 11, 12], [10, 11, 18], [13, 14, 17], [14, 15, 18]] := rfl
  have hn1_16 : isNormCNF [[8, 15], [4, 11, 12], [10, 11, 18], [13, 14, 17], [14, 15, 18]] = true := rfl
  have hr0_17 : restrictCNF [[8, 15], [8, 16], [4, 11, 12], [10, 11, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 17 false = [[8, 15], [8, 16], [13, 14], [4, 11, 12], [10, 11, 18], [12, 13, 16], [14, 15, 18]] := rfl
  have hn0_17 : isNormCNF [[8, 15], [8, 16], [13, 14], [4, 11, 12], [10, 11, 18], [12, 13, 16], [14, 15, 18]] = true := rfl
  have hr1_17 : restrictCNF [[8, 15], [8, 16], [4, 11, 12], [10, 11, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 17 true = [[8, 15], [8, 16], [4, 11, 12], [10, 11, 18], [12, 13, 16], [14, 15, 18]] := rfl
  have hn1_17 : isNormCNF [[8, 15], [8, 16], [4, 11, 12], [10, 11, 18], [12, 13, 16], [14, 15, 18]] = true := rfl
  have hr0_18 : restrictCNF [[8, 15], [8, 16], [4, 11, 12], [10, 11, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 18 false = [[8, 15], [8, 16], [10, 11], [14, 15], [4, 11, 12], [12, 13, 16], [13, 14, 17]] := rfl
  have hn0_18 : isNormCNF [[8, 15], [8, 16], [10, 11], [14, 15], [4, 11, 12], [12, 13, 16], [13, 14, 17]] = true := rfl
  have hr1_18 : restrictCNF [[8, 15], [8, 16], [4, 11, 12], [10, 11, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 18 true = [[8, 15], [8, 16], [4, 11, 12], [12, 13, 16], [13, 14, 17]] := rfl
  have hn1_18 : isNormCNF [[8, 15], [8, 16], [4, 11, 12], [12, 13, 16], [13, 14, 17]] = true := rfl
  cnf_first_gate (vs := [4, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rng_p_2599) (fg_km2_d2 hn hn0_4 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_M8_rng_p_2451) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rng_p_2550) (fg_km2_d2 hn hn1_4 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_M8_rng_p_2451)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_2592) (fg_km2_d2 hn hn0_4 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_2548) (fg_km2_d2 hn hn1_4 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_2592) (fg_km2_d2 hn hn1_4 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_2548)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2510) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_M8_rng_p_2599) (fg_km2_d2 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2510) (fg_km4 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2510)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2536) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_M8_rng_p_2599) (fg_km2_d2 hn hn1_4 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2536) (fg_km4 hn hn1_4 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2536)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2526) (fg_km1_d2 hn hn1_13 hr0_4 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2599) (fg_km2_d2 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2526) (fg_km1_d2 hn hn1_13 hr1_4 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2550)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2541) (fg_km1_d2 hn hn1_14 hr0_4 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2599) (fg_km2_d2 hn hn1_4 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2541) (fg_km1_d2 hn hn1_14 hr1_4 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2550)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2559) (fg_km1_d2 hn hn1_15 hr0_4 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2599) (fg_km2_d2 hn hn1_4 hr1_4 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2559) (fg_km1_d2 hn hn1_15 hr1_4 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2550)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2546) (fg_km1_d2 hn hn1_16 hr0_4 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2599) (fg_km2_d2 hn hn1_4 hr1_4 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2546) (fg_km1_d2 hn hn1_16 hr1_4 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2550)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2574) (fg_km2_d2 hn hn0_4 hr0_4 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2547) (fg_km2_d2 hn hn1_4 hr1_4 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2574) (fg_km2_d2 hn hn1_4 hr1_4 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2547)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2531) (fg_km1_d2 hn hn1_18 hr0_4 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2599) (fg_km2_d2 hn hn1_4 hr1_4 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2531) (fg_km1_d2 hn hn1_18 hr1_4 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2550)) forall_mem_nil)))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_2592) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_2548) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_2451) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_2451)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2510) (fg_km4 hn hn0_8 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2510) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2451) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2451)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2536) (fg_km4 hn hn0_8 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2536) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2536) (fg_km1_d2 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2451)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2526) (fg_km4 hn hn0_8 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2526) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2526) (fg_km1_d2 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2451)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2541) (fg_km4 hn hn0_8 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2541) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2541) (fg_km1_d2 hn hn1_14 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2451)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2559) (fg_km6 hn hn0_8 hr0_8 hr1_15 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2563 rfl (le_of_ble rfl) s_M8_rng_p_2559) (fg_km1_d2 hn hn0_15 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2451) (fg_km1_d2 hn hn1_15 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2451)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2546) (fg_km6 hn hn0_8 hr0_8 hr1_16 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2545 rfl (le_of_ble rfl) s_M8_rng_p_2546) (fg_km2_d2 hn hn1_8 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2546) (fg_km1_d2 hn hn1_16 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2451)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2574) (fg_km2_d2 hn hn0_8 hr0_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2547) (fg_km1_d2 hn hn0_17 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2451) (fg_km1_d2 hn hn1_17 hr1_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2451)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2531) (fg_km4 hn hn0_8 hr0_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2531) (fg_km1_d2 hn hn0_18 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2451) (fg_km1_d2 hn hn1_18 hr1_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2451)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2592) (fg_km1_d1 hn hr0_10 rfl (le_of_ble rfl) s_M8_rng_p_2592) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2548) (fg_km4 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2510)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2536) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2592) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2536) (fg_km1_d2 hn hn1_12 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2548)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2526) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2592) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2526) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2548)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2541) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2592) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2541) (fg_km1_d2 hn hn1_14 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2548)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2559) (fg_km1_d2 hn hn1_15 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2592) (fg_km2_d2 hn hn1_10 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2559) (fg_km1_d2 hn hn1_15 hr1_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2548)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2546) (fg_km1_d2 hn hn1_16 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2592) (fg_km2_d2 hn hn1_10 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2546) (fg_km1_d2 hn hn1_16 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2548)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2592) (fg_km1_d2 hn hn1_17 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2592) (fg_km1_d2 hn hn0_17 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2548) (fg_km1_d2 hn hn1_17 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2548)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2592) (fg_km1_d1 hn hr0_10 rfl (le_of_ble rfl) s_M8_rng_p_2592) (fg_km1_d2 hn hn0_18 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2548) (fg_km4 hn hn1_10 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2531)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2536) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2510) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2536) (fg_km4 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2536)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2526) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2510) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2526) (fg_km4 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2526)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2541) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2510) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2541) (fg_km4 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2541)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2559) (fg_km1_d2 hn hn1_15 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2510) (fg_km2_d2 hn hn1_11 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2559) (fg_km3 hn hn1_15 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2510)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2546) (fg_km1_d2 hn hn1_16 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2510) (fg_km2_d2 hn hn1_11 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2546) (fg_km3 hn hn1_16 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2510)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2510) (fg_km1_d2 hn hn1_17 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2510) (fg_km2_d2 hn hn1_11 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2574) (fg_km2_d2 hn hn1_11 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2547)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2531) (fg_km1_d2 hn hn1_18 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2510) (fg_km2_d2 hn hn1_11 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2531) (fg_km4 hn hn1_11 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2531)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2536) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2536) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2526) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2536)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2541) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2536) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2541) (fg_km4 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2541)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2536) (fg_km1_d2 hn hn1_15 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2536) (fg_km2_d2 hn hn1_12 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2559) (fg_km3 hn hn1_15 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2536)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2536) (fg_km1_d2 hn hn1_16 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2536) (fg_km2_d2 hn hn1_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2546) (fg_km3 hn hn1_16 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2536)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2536) (fg_km1_d2 hn hn1_17 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2536) (fg_km2_d2 hn hn1_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2574) (fg_km2_d2 hn hn1_12 hr1_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2547)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2536) (fg_km1_d2 hn hn1_18 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2536) (fg_km2_d2 hn hn1_12 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2531) (fg_km3 hn hn1_18 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2536)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2541) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2526) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2541) (fg_km4 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2541)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2526) (fg_km1_d2 hn hn1_15 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2526) (fg_km2_d2 hn hn1_13 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2559) (fg_km3 hn hn1_15 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2526)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2526) (fg_km1_d2 hn hn1_16 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2526) (fg_km2_d2 hn hn1_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2546) (fg_km3 hn hn1_16 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2526)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2526) (fg_km1_d2 hn hn1_17 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2526) (fg_km2_d1 hn hr0_17 rfl (le_of_ble rfl) s_M8_rng_p_2574) (fg_km3 hn hn1_17 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2526)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2526) (fg_km1_d2 hn hn1_18 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2526) (fg_km2_d2 hn hn1_13 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2531) (fg_km3 hn hn1_18 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2526)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2541) (fg_km1_d2 hn hn1_15 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2541) (fg_km2_d2 hn hn1_14 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2559) (fg_km3 hn hn1_15 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2541)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2541) (fg_km1_d2 hn hn1_16 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2541) (fg_km2_d2 hn hn1_14 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2546) (fg_km3 hn hn1_16 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2541)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2541) (fg_km1_d2 hn hn1_17 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2541) (fg_km2_d1 hn hr0_17 rfl (le_of_ble rfl) s_M8_rng_p_2574) (fg_km3 hn hn1_17 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2541)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2541) (fg_km1_d2 hn hn1_18 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2541) (fg_km2_d2 hn hn1_14 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2531) (fg_km3 hn hn1_18 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2541)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2546) (fg_km1_d2 hn hn1_16 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2559) (fg_km2_d2 hn hn1_15 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2546) (fg_km6 hn hn1_15 hr1_15 hr1_16 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2545 rfl (le_of_ble rfl) s_M8_rng_p_2546)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2559) (fg_km1_d2 hn hn1_17 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2559) (fg_km2_d2 hn hn1_15 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2574) (fg_km2_d2 hn hn1_15 hr1_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2547)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2559) (fg_km1_d2 hn hn1_18 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2559) (fg_km2_d2 hn hn1_15 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2531) (fg_km4 hn hn1_15 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2531)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2546) (fg_km1_d2 hn hn1_17 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2546) (fg_km2_d2 hn hn1_16 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2574) (fg_km2_d2 hn hn1_16 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2547)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2546) (fg_km1_d2 hn hn1_18 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2546) (fg_km2_d2 hn hn1_16 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2531) (fg_km4 hn hn1_16 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2531)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_17 hr0_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2531) (fg_km1_d2 hn hn1_18 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2574) (fg_km2_d2 hn hn1_17 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2531) (fg_km1_d2 hn hn1_18 hr1_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2547)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rng_p_2601 : FcLB (evalCNF [[8, 15], [8, 16], [2, 10, 17], [4, 11, 12], [10, 11, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]]) 17 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_2439 s_M8_rng_p_2600

theorem s_M8_rng_p_2602 : FcLB (evalCNF [[8, 15], [8, 16], [2, 10, 17], [4, 11, 12], [10, 11, 18], [12, 13, 16], [14, 15, 18], [6, 13, 14, 17]]) 18 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2601

theorem s_M8_rng_p_2603 : FcLB (evalCNF [[8, 16], [0, 8, 15], [2, 10, 17], [4, 11, 12], [10, 11, 18], [12, 13, 16], [14, 15, 18], [6, 13, 14, 17]]) 19 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2602

theorem s_M8_rng_p_2604 : FcLB (evalCNF [[8], [17], [14, 15]]) 3 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_736

theorem s_M8_rng_p_2605 : FcLB (evalCNF [[9], [14], [8, 15]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_63

theorem s_M8_rng_p_2606 : FcLB (evalCNF [[8, 9], [8, 15], [9, 17], [14, 15], [14, 17]]) 7 :=
  have hn : isNormCNF [[8, 9], [8, 15], [9, 17], [14, 15], [14, 17]] = true := rfl
  have hr0_8 : restrictCNF [[8, 9], [8, 15], [9, 17], [14, 15], [14, 17]] 8 false = [[9], [15], [14, 17]] := rfl
  have hn0_8 : isNormCNF [[9], [15], [14, 17]] = true := rfl
  have hr1_8 : restrictCNF [[8, 9], [8, 15], [9, 17], [14, 15], [14, 17]] 8 true = [[9, 17], [14, 15], [14, 17]] := rfl
  have hn1_8 : isNormCNF [[9, 17], [14, 15], [14, 17]] = true := rfl
  have hr0_9 : restrictCNF [[8, 9], [8, 15], [9, 17], [14, 15], [14, 17]] 9 false = [[8], [17], [14, 15]] := rfl
  have hn0_9 : isNormCNF [[8], [17], [14, 15]] = true := rfl
  have hr1_9 : restrictCNF [[8, 9], [8, 15], [9, 17], [14, 15], [14, 17]] 9 true = [[8, 15], [14, 15], [14, 17]] := rfl
  have hn1_9 : isNormCNF [[8, 15], [14, 15], [14, 17]] = true := rfl
  have hr0_14 : restrictCNF [[8, 9], [8, 15], [9, 17], [14, 15], [14, 17]] 14 false = [[15], [17], [8, 9]] := rfl
  have hn0_14 : isNormCNF [[15], [17], [8, 9]] = true := rfl
  have hr1_14 : restrictCNF [[8, 9], [8, 15], [9, 17], [14, 15], [14, 17]] 14 true = [[8, 9], [8, 15], [9, 17]] := rfl
  have hn1_14 : isNormCNF [[8, 9], [8, 15], [9, 17]] = true := rfl
  have hr0_15 : restrictCNF [[8, 9], [8, 15], [9, 17], [14, 15], [14, 17]] 15 false = [[8], [14], [9, 17]] := rfl
  have hn0_15 : isNormCNF [[8], [14], [9, 17]] = true := rfl
  have hr1_15 : restrictCNF [[8, 9], [8, 15], [9, 17], [14, 15], [14, 17]] 15 true = [[8, 9], [9, 17], [14, 17]] := rfl
  have hn1_15 : isNormCNF [[8, 9], [9, 17], [14, 17]] = true := rfl
  have hr0_17 : restrictCNF [[8, 9], [8, 15], [9, 17], [14, 15], [14, 17]] 17 false = [[9], [14], [8, 15]] := rfl
  have hn0_17 : isNormCNF [[9], [14], [8, 15]] = true := rfl
  have hr1_17 : restrictCNF [[8, 9], [8, 15], [9, 17], [14, 15], [14, 17]] 17 true = [[8, 9], [8, 15], [14, 15]] := rfl
  cnf_first_gate (vs := [8, 9, 14, 15, 17]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_2604 rfl (le_of_ble rfl) s_M8_rng_p_1868) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_1868) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_1707) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_1868)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1713 rfl (le_of_ble rfl) s_M8_rng_p_1707) (fg_km2_d2 hn hn0_8 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1349) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1707) (fg_km1_d2 hn hn1_14 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1707)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1715 rfl (le_of_ble rfl) s_M8_rng_p_1706) (fg_km2_d2 hn hn0_8 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1706) (fg_km1_d2 hn hn0_15 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1707) (fg_km2_d2 hn hn1_8 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1706)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2605 rfl (le_of_ble rfl) s_M8_rng_p_551) (fg_km2_d2 hn hn0_8 hr0_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_551) (fg_km1_d2 hn hn0_17 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1707) (fg_km2_d2 hn hn1_8 hr1_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_551)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2604 rfl (le_of_ble rfl) s_M8_rng_p_1868) (fg_km2_d2 hn hn0_9 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1349) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1868) (fg_km1_d2 hn hn1_14 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1868)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1715 rfl (le_of_ble rfl) s_M8_rng_p_1706) (fg_km2_d2 hn hn0_9 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1706) (fg_km1_d2 hn hn0_15 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1868) (fg_km2_d2 hn hn1_9 hr1_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1706)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2605 rfl (le_of_ble rfl) s_M8_rng_p_551) (fg_km2_d2 hn hn0_9 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_551) (fg_km1_d2 hn hn0_17 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1868) (fg_km2_d2 hn hn1_9 hr1_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_551)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_14 hr0_14 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1715 rfl (le_of_ble rfl) s_M8_rng_p_1706) (fg_km2_d2 hn hn0_14 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1706) (fg_km1_d2 hn hn0_15 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1349) (fg_km2_d2 hn hn1_14 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1706)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_14 hr0_14 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2605 rfl (le_of_ble rfl) s_M8_rng_p_551) (fg_km2_d2 hn hn0_14 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_551) (fg_km1_d2 hn hn0_17 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1349) (fg_km2_d2 hn hn1_14 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_551)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_15 hr0_15 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2605 rfl (le_of_ble rfl) s_M8_rng_p_551) (fg_km2_d2 hn hn0_15 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_551) (fg_km1_d2 hn hn0_17 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1706) (fg_km2_d2 hn hn1_15 hr1_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_551)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_M8_rng_p_2607 : FcLB (evalCNF [[8, 9], [8, 15], [9, 17], [14, 17], [14, 15, 18]]) 8 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2606

theorem s_M8_rng_p_2608 : FcLB (evalCNF [[8, 9], [8, 15], [9, 17], [13, 14, 17], [14, 15, 18]]) 9 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2607

theorem s_M8_rng_p_2609 : FcLB (evalCNF [[8, 15], [9, 17], [8, 9, 16], [13, 14, 17], [14, 15, 18]]) 10 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2608

theorem s_M8_rng_p_2610 : FcLB (evalCNF [[8, 15], [9, 17], [11, 18], [8, 9, 16], [13, 14, 17], [14, 15, 18]]) 11 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2609

theorem s_M8_rng_p_2611 : FcLB (evalCNF [[8, 15], [9, 17], [11, 12], [11, 18], [8, 9, 16], [12, 13, 16]]) 11 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2025

theorem s_M8_rng_p_2612 : FcLB (evalCNF [[9, 17], [13, 16], [8, 9, 16], [13, 14, 17]]) 7 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_981 s_M8_rng_p_1541

theorem s_M8_rng_p_2613 : FcLB (evalCNF [[8, 15], [9, 17], [13, 16], [8, 9, 16]]) 7 :=
  cnf_f1_pair_cc (v1 := 17) (v2 := 13) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_903 s_M8_rng_p_970 s_M8_rng_p_913 s_M8_rng_p_2021 s_M8_rng_p_917

theorem s_M8_rng_p_2614 : FcLB (evalCNF [[15], [9, 17], [13, 16], [13, 17], [8, 9, 16]]) 6 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_965

theorem s_M8_rng_p_2615 : FcLB (evalCNF [[8, 9], [8, 15], [9, 17], [14, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_2616 : FcLB (evalCNF [[13], [8, 9], [8, 15], [9, 17], [14, 15]]) 6 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2615

theorem s_M8_rng_p_2617 : FcLB (evalCNF [[8, 15], [8, 16], [13, 16], [14, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_2618 : FcLB (evalCNF [[17], [8, 15], [8, 16], [13, 16], [14, 15]]) 6 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2617

theorem s_M8_rng_p_2619 : FcLB (evalCNF [[9, 17], [14, 15], [13, 14, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_2620 : FcLB (evalCNF [[9, 17], [14, 15]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1103

theorem s_M8_rng_p_2621 : FcLB (evalCNF [[13], [9, 17], [14, 15]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2620

theorem s_M8_rng_p_2622 : FcLB (evalCNF [[17], [13, 16]]) 2 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_663

theorem s_M8_rng_p_2623 : FcLB (evalCNF [[9, 17], [13, 16]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2622

theorem s_M8_rng_p_2624 : FcLB (evalCNF [[14], [9, 17], [13, 16]]) 4 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2623

theorem s_M8_rng_p_2625 : FcLB (evalCNF [[13], [14], [9, 17]]) 3 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1714

theorem s_M8_rng_p_2626 : FcLB (evalCNF [[9, 17], [13, 16], [14, 15], [13, 14, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 16) (v2 := 15) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_2619 s_M8_rng_p_296 s_M8_rng_p_2621 s_M8_rng_p_2624 s_M8_rng_p_2625

theorem s_M8_rng_p_2627 : FcLB (evalCNF [[15], [9, 16], [9, 17], [13, 16], [13, 14, 17]]) 6 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_337

theorem s_M8_rng_p_2628 : FcLB (evalCNF [[8, 15], [9, 17], [13, 16], [14, 15], [8, 9, 16], [13, 14, 17]]) 9 :=
  have hn : isNormCNF [[8, 15], [9, 17], [13, 16], [14, 15], [8, 9, 16], [13, 14, 17]] = true := rfl
  have hr0_8 : restrictCNF [[8, 15], [9, 17], [13, 16], [14, 15], [8, 9, 16], [13, 14, 17]] 8 false = [[15], [9, 16], [9, 17], [13, 16], [13, 14, 17]] := rfl
  have hn0_8 : isNormCNF [[15], [9, 16], [9, 17], [13, 16], [13, 14, 17]] = true := rfl
  have hr1_8 : restrictCNF [[8, 15], [9, 17], [13, 16], [14, 15], [8, 9, 16], [13, 14, 17]] 8 true = [[9, 17], [13, 16], [14, 15], [13, 14, 17]] := rfl
  have hn1_8 : isNormCNF [[9, 17], [13, 16], [14, 15], [13, 14, 17]] = true := rfl
  have hr0_9 : restrictCNF [[8, 15], [9, 17], [13, 16], [14, 15], [8, 9, 16], [13, 14, 17]] 9 false = [[17], [8, 15], [8, 16], [13, 16], [14, 15]] := rfl
  have hr1_9 : restrictCNF [[8, 15], [9, 17], [13, 16], [14, 15], [8, 9, 16], [13, 14, 17]] 9 true = [[8, 15], [13, 16], [14, 15], [13, 14, 17]] := rfl
  have hr0_13 : restrictCNF [[8, 15], [9, 17], [13, 16], [14, 15], [8, 9, 16], [13, 14, 17]] 13 false = [[16], [8, 15], [9, 17], [14, 15], [14, 17]] := rfl
  have hn0_13 : isNormCNF [[16], [8, 15], [9, 17], [14, 15], [14, 17]] = true := rfl
  have hr1_13 : restrictCNF [[8, 15], [9, 17], [13, 16], [14, 15], [8, 9, 16], [13, 14, 17]] 13 true = [[8, 15], [9, 17], [14, 15], [8, 9, 16]] := rfl
  have hn1_13 : isNormCNF [[8, 15], [9, 17], [14, 15], [8, 9, 16]] = true := rfl
  have hr0_14 : restrictCNF [[8, 15], [9, 17], [13, 16], [14, 15], [8, 9, 16], [13, 14, 17]] 14 false = [[15], [9, 17], [13, 16], [13, 17], [8, 9, 16]] := rfl
  have hn0_14 : isNormCNF [[15], [9, 17], [13, 16], [13, 17], [8, 9, 16]] = true := rfl
  have hr1_14 : restrictCNF [[8, 15], [9, 17], [13, 16], [14, 15], [8, 9, 16], [13, 14, 17]] 14 true = [[8, 15], [9, 17], [13, 16], [8, 9, 16]] := rfl
  have hn1_14 : isNormCNF [[8, 15], [9, 17], [13, 16], [8, 9, 16]] = true := rfl
  have hr0_15 : restrictCNF [[8, 15], [9, 17], [13, 16], [14, 15], [8, 9, 16], [13, 14, 17]] 15 false = [[8], [14], [9, 17], [13, 16]] := rfl
  have hn0_15 : isNormCNF [[8], [14], [9, 17], [13, 16]] = true := rfl
  have hr1_15 : restrictCNF [[8, 15], [9, 17], [13, 16], [14, 15], [8, 9, 16], [13, 14, 17]] 15 true = [[9, 17], [13, 16], [8, 9, 16], [13, 14, 17]] := rfl
  have hn1_15 : isNormCNF [[9, 17], [13, 16], [8, 9, 16], [13, 14, 17]] = true := rfl
  have hr0_16 : restrictCNF [[8, 15], [9, 17], [13, 16], [14, 15], [8, 9, 16], [13, 14, 17]] 16 false = [[13], [8, 9], [8, 15], [9, 17], [14, 15]] := rfl
  have hn0_16 : isNormCNF [[13], [8, 9], [8, 15], [9, 17], [14, 15]] = true := rfl
  have hr1_16 : restrictCNF [[8, 15], [9, 17], [13, 16], [14, 15], [8, 9, 16], [13, 14, 17]] 16 true = [[8, 15], [9, 17], [14, 15], [13, 14, 17]] := rfl
  have hn1_16 : isNormCNF [[8, 15], [9, 17], [14, 15], [13, 14, 17]] = true := rfl
  have hr0_17 : restrictCNF [[8, 15], [9, 17], [13, 16], [14, 15], [8, 9, 16], [13, 14, 17]] 17 false = [[9], [8, 15], [13, 14], [13, 16], [14, 15]] := rfl
  have hn0_17 : isNormCNF [[9], [8, 15], [13, 14], [13, 16], [14, 15]] = true := rfl
  have hr1_17 : restrictCNF [[8, 15], [9, 17], [13, 16], [14, 15], [8, 9, 16], [13, 14, 17]] 17 true = [[8, 15], [13, 16], [14, 15], [8, 9, 16]] := rfl
  have hn1_17 : isNormCNF [[8, 15], [13, 16], [14, 15], [8, 9, 16]] = true := rfl
  cnf_first_gate (vs := [8, 9, 13, 14, 15, 16, 17]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_2618) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_976) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_2618) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_976)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_980) (fg_km2_d2 hn hn0_8 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_964) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_980) (fg_km2_d2 hn hn1_8 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_964)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2614) (fg_km2_d2 hn hn0_8 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2613) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2614) (fg_km2_d2 hn hn1_8 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2613)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2627) (fg_km2_d2 hn hn0_8 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2612) (fg_km1_d2 hn hn0_15 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2626) (fg_km2_d2 hn hn1_8 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2612)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2616) (fg_km2_d2 hn hn0_8 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_969) (fg_km2_d2 hn hn1_8 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2616) (fg_km2_d2 hn hn1_8 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_969)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_978) (fg_km2_d2 hn hn0_8 hr0_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_968) (fg_km2_d2 hn hn1_8 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_978) (fg_km2_d2 hn hn1_8 hr1_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_968)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2618) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2618) (fg_km1_d2 hn hn0_13 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_976) (fg_km1_d2 hn hn1_13 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_976)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2618) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2618) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_976) (fg_km1_d2 hn hn1_14 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_976)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2618) (fg_km1_d2 hn hn1_15 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2618) (fg_km1_d2 hn hn0_15 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_976) (fg_km1_d2 hn hn1_15 hr1_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_976)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2618) (fg_km1_d2 hn hn1_16 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2618) (fg_km1_d2 hn hn0_16 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_976) (fg_km1_d2 hn hn1_16 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_976)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2618) (fg_km1_d2 hn hn1_17 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2618) (fg_km1_d2 hn hn0_17 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_976) (fg_km1_d2 hn hn1_17 hr1_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_976)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_980) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_980) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_964) (fg_km1_d2 hn hn1_14 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_964)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_980) (fg_km2_d2 hn hn0_13 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2612) (fg_km1_d2 hn hn0_15 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_964) (fg_km2_d2 hn hn1_13 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2612)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_980) (fg_km1_d2 hn hn1_16 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_980) (fg_km1_d2 hn hn0_16 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_964) (fg_km1_d2 hn hn1_16 hr1_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_964)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_980) (fg_km1_d2 hn hn1_17 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_980) (fg_km1_d2 hn hn0_17 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_964) (fg_km1_d2 hn hn1_17 hr1_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_964)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2614) (fg_km2_d2 hn hn0_14 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2612) (fg_km1_d2 hn hn0_15 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2613) (fg_km2_d2 hn hn1_14 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2612)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2616) (fg_km2_d2 hn hn0_14 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_969) (fg_km2_d2 hn hn1_14 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2616) (fg_km2_d2 hn hn1_14 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_969)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_978) (fg_km2_d2 hn hn0_14 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_968) (fg_km2_d2 hn hn1_14 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_978) (fg_km2_d2 hn hn1_14 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_968)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2616) (fg_km2_d2 hn hn0_15 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_969) (fg_km1_d2 hn hn0_16 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2612) (fg_km1_d2 hn hn1_16 hr1_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2612)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_978) (fg_km2_d2 hn hn0_15 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_968) (fg_km1_d2 hn hn0_17 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2612) (fg_km1_d2 hn hn1_17 hr1_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2612)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_16 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_978) (fg_km2_d2 hn hn0_16 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_968) (fg_km2_d2 hn hn1_16 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_978) (fg_km2_d2 hn hn1_16 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_968)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rng_p_2629 : FcLB (evalCNF [[8, 15], [9, 17], [13, 16], [13, 17], [8, 9, 16]]) 7 :=
  cnf_split2 (v := 15) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_2239 s_M8_rng_p_965

theorem s_M8_rng_p_2630 : FcLB (evalCNF [[8, 15], [9, 17], [13, 16], [8, 9, 16], [13, 14, 17]]) 9 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_2629 s_M8_rng_p_1546

theorem s_M8_rng_p_2631 : FcLB (evalCNF [[8, 15], [9, 17], [13, 16], [8, 9, 16], [13, 14, 17], [14, 15, 18]]) 11 :=
  cnf_split2 (v := 18) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_2628 s_M8_rng_p_2630

theorem s_M8_rng_p_2632 : FcLB (evalCNF [[8, 15], [9, 17], [8, 9, 16], [12, 13, 16], [13, 14, 17], [14, 15, 18]]) 12 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2631

theorem s_M8_rng_p_2633 : FcLB (evalCNF [[8, 15], [8, 16], [11, 12], [11, 18], [12, 13, 16], [14, 15, 18]]) 10 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2512

theorem s_M8_rng_p_2634 : FcLB (evalCNF [[8, 15], [11, 12], [11, 18], [8, 9, 16], [12, 13, 16], [14, 15, 18]]) 11 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2633

theorem s_M8_rng_p_2635 : FcLB (evalCNF [[11, 12], [11, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]]) 10 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_591

theorem s_M8_rng_p_2636 : FcLB (evalCNF [[8, 15], [11, 12], [11, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]]) 11 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2635

theorem s_M8_rng_p_2637 : FcLB (evalCNF [[11], [9, 17], [13, 17], [8, 9, 16], [12, 13, 16]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1323

theorem s_M8_rng_p_2638 : FcLB (evalCNF [[9, 17], [11, 12], [13, 17], [8, 9, 16], [12, 13, 16]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1320

theorem s_M8_rng_p_2639 : FcLB (evalCNF [[9, 17], [11, 12], [11, 18], [13, 17], [8, 9, 16], [12, 13, 16]]) 10 :=
  cnf_split2 (v := 18) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_2637 s_M8_rng_p_2638

theorem s_M8_rng_p_2640 : FcLB (evalCNF [[9, 17], [11, 12], [11, 18], [8, 9, 16], [12, 13, 16], [13, 14, 17]]) 11 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2639

theorem s_M8_rng_p_2641 : FcLB (evalCNF [[11, 12], [11, 18], [13, 14], [12, 13, 16], [14, 15, 18]]) 9 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2576

theorem s_M8_rng_p_2642 : FcLB (evalCNF [[11, 12], [11, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]]) 10 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2641

theorem s_M8_rng_p_2643 : FcLB (evalCNF [[9, 17], [11, 12], [11, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]]) 11 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2642

theorem s_M8_rng_p_2644 : FcLB (evalCNF [[8, 15], [9, 17], [8, 9, 16], [12, 13, 16], [13, 14, 17]]) 10 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2630

theorem s_M8_rng_p_2645 : FcLB (evalCNF [[8, 15], [9, 17], [11, 12], [8, 9, 16], [12, 13, 16], [13, 14, 17]]) 11 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2644

theorem s_M8_rng_p_2646 : FcLB (evalCNF [[17], [8, 15], [8, 16], [11, 12], [11, 18], [12, 16], [14, 15, 18]]) 10 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2512

theorem s_M8_rng_p_2647 : FcLB (evalCNF [[11, 18], [14, 17], [14, 15, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_2648 : FcLB (evalCNF [[11, 18], [14, 17]]) 3 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_700

theorem s_M8_rng_p_2649 : FcLB (evalCNF [[15], [11, 18], [14, 17]]) 4 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2648

theorem s_M8_rng_p_2650 : FcLB (evalCNF [[8, 15], [14, 17]]) 3 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_890

theorem s_M8_rng_p_2651 : FcLB (evalCNF [[18], [8, 15], [14, 17]]) 4 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2650

theorem s_M8_rng_p_2652 : FcLB (evalCNF [[18], [14, 17]]) 2 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_52

theorem s_M8_rng_p_2653 : FcLB (evalCNF [[15], [18], [14, 17]]) 3 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2652

theorem s_M8_rng_p_2654 : FcLB (evalCNF [[8, 15], [11, 18], [14, 17], [14, 15, 18]]) 7 :=
  cnf_f1_pair_cc (v1 := 8) (v2 := 11) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_2647 s_M8_rng_p_96 s_M8_rng_p_2649 s_M8_rng_p_2651 s_M8_rng_p_2653

theorem s_M8_rng_p_2655 : FcLB (evalCNF [[12], [8, 15], [11, 18], [14, 17], [14, 15, 18]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2654

theorem s_M8_rng_p_2656 : FcLB (evalCNF [[8, 15], [11, 12], [11, 18], [14, 17], [14, 15, 18]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2654

theorem s_M8_rng_p_2657 : FcLB (evalCNF [[8, 15], [11, 12], [11, 18], [12, 16], [14, 17], [14, 15, 18]]) 10 :=
  cnf_split2 (v := 16) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_2655 s_M8_rng_p_2656

theorem s_M8_rng_p_2658 : FcLB (evalCNF [[8, 15], [9, 17], [11, 12], [11, 18], [12, 16], [14, 17], [8, 9, 16], [14, 15, 18]]) 12 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_2646 s_M8_rng_p_2657

theorem s_M8_rng_p_2659 : FcLB (evalCNF [[18], [11, 12], [12, 13], [13, 17]]) 5 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1227

theorem s_M8_rng_p_2660 : FcLB (evalCNF [[11, 12], [11, 18], [12, 13], [13, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_2661 : FcLB (evalCNF [[11, 12], [11, 18], [12, 13], [13, 17], [15, 18]]) 7 :=
  cnf_split2 (v := 15) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_2659 s_M8_rng_p_2660

theorem s_M8_rng_p_2662 : FcLB (evalCNF [[8, 15], [11, 12], [11, 18], [12, 13], [13, 17], [15, 18]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2661

theorem s_M8_rng_p_2663 : FcLB (evalCNF [[9, 17], [12, 13], [13, 17]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_2664 : FcLB (evalCNF [[8], [9, 17], [12, 13], [13, 17]]) 5 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2663

theorem s_M8_rng_p_2665 : FcLB (evalCNF [[8, 9], [9, 17], [12, 13], [13, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_2666 : FcLB (evalCNF [[8, 9], [8, 15], [9, 17], [12, 13], [13, 17]]) 7 :=
  cnf_split2 (v := 15) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_2664 s_M8_rng_p_2665

theorem s_M8_rng_p_2667 : FcLB (evalCNF [[8, 9], [8, 15], [9, 17], [12, 13], [13, 17], [15, 18]]) 8 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2666

theorem s_M8_rng_p_2668 : FcLB (evalCNF [[17], [11, 12], [11, 18], [12, 13]]) 5 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_477

theorem s_M8_rng_p_2669 : FcLB (evalCNF [[9, 17], [11, 12], [11, 18], [12, 13], [13, 17]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_2668 s_M8_rng_p_1388

theorem s_M8_rng_p_2670 : FcLB (evalCNF [[8, 9], [9, 17], [11, 12], [11, 18], [12, 13], [13, 17]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2669

theorem s_M8_rng_p_2671 : FcLB (evalCNF [[15], [11, 12], [11, 18], [12, 13]]) 5 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2551

theorem s_M8_rng_p_2672 : FcLB (evalCNF [[11, 12], [11, 18], [12, 13], [15, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_2673 : FcLB (evalCNF [[8, 15], [11, 12], [11, 18], [12, 13], [15, 18]]) 7 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_2671 s_M8_rng_p_2672

theorem s_M8_rng_p_2674 : FcLB (evalCNF [[8, 9], [8, 15], [11, 12], [11, 18], [12, 13], [15, 18]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2673

theorem s_M8_rng_p_2675 : FcLB (evalCNF [[11, 12], [11, 18], [15, 18]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_2676 : FcLB (evalCNF [[8], [11, 12], [11, 18], [15, 18]]) 5 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2675

theorem s_M8_rng_p_2677 : FcLB (evalCNF [[8, 9], [8, 15], [11, 12], [11, 18], [15, 18]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_2676 s_M8_rng_p_1294

theorem s_M8_rng_p_2678 : FcLB (evalCNF [[8, 9], [8, 15], [9, 17], [11, 12], [11, 18], [15, 18]]) 8 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2677

theorem s_M8_rng_p_2679 : FcLB (evalCNF [[9], [11, 12], [12, 13], [13, 17]]) 5 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1441

theorem s_M8_rng_p_2680 : FcLB (evalCNF [[8, 9], [9, 17], [11, 12], [12, 13], [13, 17]]) 7 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_2679 s_M8_rng_p_1395

theorem s_M8_rng_p_2681 : FcLB (evalCNF [[8, 9], [8, 15], [9, 17], [11, 12], [12, 13], [13, 17]]) 8 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2680

theorem s_M8_rng_p_2682 : FcLB (evalCNF [[9], [11, 12], [11, 18], [12, 13], [13, 17]]) 6 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2660

theorem s_M8_rng_p_2683 : FcLB (evalCNF [[9], [15], [11, 12], [11, 18], [12, 13], [13, 17]]) 7 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2682

theorem s_M8_rng_p_2684 : FcLB (evalCNF [[11], [8, 9], [8, 15], [9, 17], [15, 18]]) 6 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1360

theorem s_M8_rng_p_2685 : FcLB (evalCNF [[11], [13], [8, 9], [8, 15], [9, 17], [15, 18]]) 7 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2684

theorem s_M8_rng_p_2686 : FcLB (evalCNF [[9], [8, 15], [11, 12], [11, 18], [15, 18]]) 6 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1294

theorem s_M8_rng_p_2687 : FcLB (evalCNF [[9], [13], [8, 15], [11, 12], [11, 18], [15, 18]]) 7 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2686

theorem s_M8_rng_p_2688 : FcLB (evalCNF [[8, 9], [8, 15], [9, 17], [11, 12], [11, 18], [12, 13], [13, 17], [15, 18]]) 11 :=
  have hn : isNormCNF [[8, 9], [8, 15], [9, 17], [11, 12], [11, 18], [12, 13], [13, 17], [15, 18]] = true := rfl
  have hr0_8 : restrictCNF [[8, 9], [8, 15], [9, 17], [11, 12], [11, 18], [12, 13], [13, 17], [15, 18]] 8 false = [[9], [15], [11, 12], [11, 18], [12, 13], [13, 17]] := rfl
  have hn0_8 : isNormCNF [[9], [15], [11, 12], [11, 18], [12, 13], [13, 17]] = true := rfl
  have hr1_8 : restrictCNF [[8, 9], [8, 15], [9, 17], [11, 12], [11, 18], [12, 13], [13, 17], [15, 18]] 8 true = [[9, 17], [11, 12], [11, 18], [12, 13], [13, 17], [15, 18]] := rfl
  have hn1_8 : isNormCNF [[9, 17], [11, 12], [11, 18], [12, 13], [13, 17], [15, 18]] = true := rfl
  have hr0_9 : restrictCNF [[8, 9], [8, 15], [9, 17], [11, 12], [11, 18], [12, 13], [13, 17], [15, 18]] 9 false = [[8], [17], [11, 12], [11, 18], [12, 13], [15, 18]] := rfl
  have hn0_9 : isNormCNF [[8], [17], [11, 12], [11, 18], [12, 13], [15, 18]] = true := rfl
  have hr1_9 : restrictCNF [[8, 9], [8, 15], [9, 17], [11, 12], [11, 18], [12, 13], [13, 17], [15, 18]] 9 true = [[8, 15], [11, 12], [11, 18], [12, 13], [13, 17], [15, 18]] := rfl
  have hr0_11 : restrictCNF [[8, 9], [8, 15], [9, 17], [11, 12], [11, 18], [12, 13], [13, 17], [15, 18]] 11 false = [[12], [18], [8, 9], [8, 15], [9, 17], [13, 17]] := rfl
  have hn0_11 : isNormCNF [[12], [18], [8, 9], [8, 15], [9, 17], [13, 17]] = true := rfl
  have hr1_11 : restrictCNF [[8, 9], [8, 15], [9, 17], [11, 12], [11, 18], [12, 13], [13, 17], [15, 18]] 11 true = [[8, 9], [8, 15], [9, 17], [12, 13], [13, 17], [15, 18]] := rfl
  have hn1_11 : isNormCNF [[8, 9], [8, 15], [9, 17], [12, 13], [13, 17], [15, 18]] = true := rfl
  have hr0_12 : restrictCNF [[8, 9], [8, 15], [9, 17], [11, 12], [11, 18], [12, 13], [13, 17], [15, 18]] 12 false = [[11], [13], [8, 9], [8, 15], [9, 17], [15, 18]] := rfl
  have hn0_12 : isNormCNF [[11], [13], [8, 9], [8, 15], [9, 17], [15, 18]] = true := rfl
  have hr1_12 : restrictCNF [[8, 9], [8, 15], [9, 17], [11, 12], [11, 18], [12, 13], [13, 17], [15, 18]] 12 true = [[8, 9], [8, 15], [9, 17], [11, 18], [13, 17], [15, 18]] := rfl
  have hn1_12 : isNormCNF [[8, 9], [8, 15], [9, 17], [11, 18], [13, 17], [15, 18]] = true := rfl
  have hr0_13 : restrictCNF [[8, 9], [8, 15], [9, 17], [11, 12], [11, 18], [12, 13], [13, 17], [15, 18]] 13 false = [[12], [17], [8, 9], [8, 15], [11, 18], [15, 18]] := rfl
  have hn0_13 : isNormCNF [[12], [17], [8, 9], [8, 15], [11, 18], [15, 18]] = true := rfl
  have hr1_13 : restrictCNF [[8, 9], [8, 15], [9, 17], [11, 12], [11, 18], [12, 13], [13, 17], [15, 18]] 13 true = [[8, 9], [8, 15], [9, 17], [11, 12], [11, 18], [15, 18]] := rfl
  have hn1_13 : isNormCNF [[8, 9], [8, 15], [9, 17], [11, 12], [11, 18], [15, 18]] = true := rfl
  have hr0_15 : restrictCNF [[8, 9], [8, 15], [9, 17], [11, 12], [11, 18], [12, 13], [13, 17], [15, 18]] 15 false = [[8], [18], [9, 17], [11, 12], [12, 13], [13, 17]] := rfl
  have hn0_15 : isNormCNF [[8], [18], [9, 17], [11, 12], [12, 13], [13, 17]] = true := rfl
  have hr1_15 : restrictCNF [[8, 9], [8, 15], [9, 17], [11, 12], [11, 18], [12, 13], [13, 17], [15, 18]] 15 true = [[8, 9], [9, 17], [11, 12], [11, 18], [12, 13], [13, 17]] := rfl
  have hn1_15 : isNormCNF [[8, 9], [9, 17], [11, 12], [11, 18], [12, 13], [13, 17]] = true := rfl
  have hr0_17 : restrictCNF [[8, 9], [8, 15], [9, 17], [11, 12], [11, 18], [12, 13], [13, 17], [15, 18]] 17 false = [[9], [13], [8, 15], [11, 12], [11, 18], [15, 18]] := rfl
  have hn0_17 : isNormCNF [[9], [13], [8, 15], [11, 12], [11, 18], [15, 18]] = true := rfl
  have hr1_17 : restrictCNF [[8, 9], [8, 15], [9, 17], [11, 12], [11, 18], [12, 13], [13, 17], [15, 18]] 17 true = [[8, 9], [8, 15], [11, 12], [11, 18], [12, 13], [15, 18]] := rfl
  have hn1_17 : isNormCNF [[8, 9], [8, 15], [11, 12], [11, 18], [12, 13], [15, 18]] = true := rfl
  have hr0_18 : restrictCNF [[8, 9], [8, 15], [9, 17], [11, 12], [11, 18], [12, 13], [13, 17], [15, 18]] 18 false = [[11], [15], [8, 9], [9, 17], [12, 13], [13, 17]] := rfl
  have hn0_18 : isNormCNF [[11], [15], [8, 9], [9, 17], [12, 13], [13, 17]] = true := rfl
  have hr1_18 : restrictCNF [[8, 9], [8, 15], [9, 17], [11, 12], [11, 18], [12, 13], [13, 17], [15, 18]] 18 true = [[8, 9], [8, 15], [9, 17], [11, 12], [12, 13], [13, 17]] := rfl
  have hn1_18 : isNormCNF [[8, 9], [8, 15], [9, 17], [11, 12], [12, 13], [13, 17]] = true := rfl
  cnf_first_gate (vs := [8, 9, 11, 12, 13, 15, 17, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_1392 rfl (le_of_ble rfl) s_M8_rng_p_2662) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_2662) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_1378) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_2662)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1399 rfl (le_of_ble rfl) s_M8_rng_p_2667) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2667) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1378) (fg_km2_d2 hn hn1_8 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2667)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2683 rfl (le_of_ble rfl) s_M8_rng_p_1378) (fg_km2_d2 hn hn0_8 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1373) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1378) (fg_km1_d2 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1378)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1385 rfl (le_of_ble rfl) s_M8_rng_p_2678) (fg_km2_d2 hn hn0_8 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2678) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1378) (fg_km2_d2 hn hn1_8 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2678)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1397 rfl (le_of_ble rfl) s_M8_rng_p_2670) (fg_km2_d2 hn hn0_8 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2670) (fg_km1_d2 hn hn0_15 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1378) (fg_km2_d2 hn hn1_8 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2670)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2687 rfl (le_of_ble rfl) s_M8_rng_p_2674) (fg_km2_d2 hn hn0_8 hr0_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2674) (fg_km1_d2 hn hn0_17 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1378) (fg_km2_d2 hn hn1_8 hr1_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2674)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_8 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2683 rfl (le_of_ble rfl) s_M8_rng_p_1378) (fg_km2_d2 hn hn0_8 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2681) (fg_km1_d2 hn hn0_18 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1378) (fg_km1_d2 hn hn1_18 hr1_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1378)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1392 rfl (le_of_ble rfl) s_M8_rng_p_2662) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2667) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2662) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2662)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1392 rfl (le_of_ble rfl) s_M8_rng_p_2662) (fg_km2_d2 hn hn0_9 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1373) (fg_km1_d2 hn hn0_12 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2662) (fg_km1_d2 hn hn1_12 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2662)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1392 rfl (le_of_ble rfl) s_M8_rng_p_2662) (fg_km2_d2 hn hn0_9 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2678) (fg_km1_d2 hn hn0_13 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2662) (fg_km1_d2 hn hn1_13 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2662)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_9 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1392 rfl (le_of_ble rfl) s_M8_rng_p_2662) (fg_km2_d2 hn hn0_9 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2670) (fg_km1_d2 hn hn0_15 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2662) (fg_km1_d2 hn hn1_15 hr1_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2662)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_9 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1392 rfl (le_of_ble rfl) s_M8_rng_p_2662) (fg_km2_d2 hn hn0_9 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2674) (fg_km1_d2 hn hn0_17 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2662) (fg_km1_d2 hn hn1_17 hr1_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2662)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_9 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1392 rfl (le_of_ble rfl) s_M8_rng_p_2662) (fg_km2_d2 hn hn0_9 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2681) (fg_km1_d2 hn hn0_18 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2662) (fg_km1_d2 hn hn1_18 hr1_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2662)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1399 rfl (le_of_ble rfl) s_M8_rng_p_2667) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1373) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2667) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2667)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1399 rfl (le_of_ble rfl) s_M8_rng_p_2667) (fg_km2_d2 hn hn0_11 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2678) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2667) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2667)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1397 rfl (le_of_ble rfl) s_M8_rng_p_2670) (fg_km2_d2 hn hn0_11 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2670) (fg_km1_d2 hn hn0_15 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2667) (fg_km2_d2 hn hn1_11 hr1_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2670)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2687 rfl (le_of_ble rfl) s_M8_rng_p_2674) (fg_km2_d2 hn hn0_11 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2674) (fg_km1_d2 hn hn0_17 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2667) (fg_km2_d2 hn hn1_11 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2674)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_11 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1399 rfl (le_of_ble rfl) s_M8_rng_p_2667) (fg_km2_d2 hn hn0_11 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2681) (fg_km1_d2 hn hn0_18 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2667) (fg_km1_d2 hn hn1_18 hr1_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2667)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1385 rfl (le_of_ble rfl) s_M8_rng_p_2678) (fg_km2_d2 hn hn0_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2678) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1373) (fg_km2_d2 hn hn1_12 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2678)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1397 rfl (le_of_ble rfl) s_M8_rng_p_2670) (fg_km2_d2 hn hn0_12 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2670) (fg_km1_d2 hn hn0_15 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1373) (fg_km2_d2 hn hn1_12 hr1_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2670)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2687 rfl (le_of_ble rfl) s_M8_rng_p_2674) (fg_km2_d2 hn hn0_12 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2674) (fg_km1_d2 hn hn0_17 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1373) (fg_km2_d2 hn hn1_12 hr1_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2674)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_12 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2685 rfl (le_of_ble rfl) s_M8_rng_p_1373) (fg_km2_d2 hn hn0_12 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2681) (fg_km1_d2 hn hn0_18 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1373) (fg_km1_d2 hn hn1_18 hr1_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1373)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1397 rfl (le_of_ble rfl) s_M8_rng_p_2670) (fg_km2_d2 hn hn0_13 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2670) (fg_km1_d2 hn hn0_15 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2678) (fg_km2_d2 hn hn1_13 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2670)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2687 rfl (le_of_ble rfl) s_M8_rng_p_2674) (fg_km2_d2 hn hn0_13 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2674) (fg_km1_d2 hn hn0_17 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2678) (fg_km2_d2 hn hn1_13 hr1_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2674)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_13 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1385 rfl (le_of_ble rfl) s_M8_rng_p_2678) (fg_km2_d2 hn hn0_13 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2681) (fg_km1_d2 hn hn0_18 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2678) (fg_km1_d2 hn hn1_18 hr1_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2678)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_15 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1397 rfl (le_of_ble rfl) s_M8_rng_p_2670) (fg_km2_d2 hn hn0_15 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2674) (fg_km1_d2 hn hn0_17 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2670) (fg_km1_d2 hn hn1_17 hr1_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2670)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_15 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1397 rfl (le_of_ble rfl) s_M8_rng_p_2670) (fg_km2_d2 hn hn0_15 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2681) (fg_km1_d2 hn hn0_18 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2670) (fg_km1_d2 hn hn1_18 hr1_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2670)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_17 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2687 rfl (le_of_ble rfl) s_M8_rng_p_2674) (fg_km2_d2 hn hn0_17 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2681) (fg_km1_d2 hn hn0_18 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2674) (fg_km1_d2 hn hn1_18 hr1_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2674)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rng_p_2689 : FcLB (evalCNF [[8, 9], [8, 15], [9, 17], [11, 12], [11, 18], [12, 13], [13, 14, 17], [14, 15, 18]]) 12 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2688

theorem s_M8_rng_p_2690 : FcLB (evalCNF [[9, 16], [9, 17], [12, 13, 16]]) 5 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1066

theorem s_M8_rng_p_2691 : FcLB (evalCNF [[9, 16], [9, 17], [12, 13, 16], [13, 14, 17]]) 7 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_130 s_M8_rng_p_2690

theorem s_M8_rng_p_2692 : FcLB (evalCNF [[11], [9, 16], [9, 17], [12, 13, 16], [13, 14, 17]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2691

theorem s_M8_rng_p_2693 : FcLB (evalCNF [[9, 16], [9, 17], [11, 12], [12, 13, 16], [13, 14, 17]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_201

theorem s_M8_rng_p_2694 : FcLB (evalCNF [[9, 16], [9, 17], [11, 12], [11, 18], [12, 13, 16], [13, 14, 17]]) 10 :=
  cnf_split2 (v := 18) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_2692 s_M8_rng_p_2693

theorem s_M8_rng_p_2695 : FcLB (evalCNF [[15], [9, 16], [9, 17], [11, 12], [11, 18], [12, 13, 16], [13, 14, 17]]) 11 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2694

theorem s_M8_rng_p_2696 : FcLB (evalCNF [[9, 17], [11, 12], [11, 18], [14, 18], [12, 13, 16], [13, 14, 17]]) 10 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2556

theorem s_M8_rng_p_2697 : FcLB (evalCNF [[8], [9, 17], [11, 12], [11, 18], [14, 18], [12, 13, 16], [13, 14, 17]]) 11 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2696

theorem s_M8_rng_p_2698 : FcLB (evalCNF [[9, 17], [14, 15], [13, 14, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_2699 : FcLB (evalCNF [[13, 16], [14, 15]]) 3 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_403

theorem s_M8_rng_p_2700 : FcLB (evalCNF [[17], [13, 16], [14, 15]]) 4 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2699

theorem s_M8_rng_p_2701 : FcLB (evalCNF [[14], [9, 17]]) 2 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_971

theorem s_M8_rng_p_2702 : FcLB (evalCNF [[9, 17], [14, 15]]) 3 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2701

theorem s_M8_rng_p_2703 : FcLB (evalCNF [[13], [9, 17], [14, 15]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2702

theorem s_M8_rng_p_2704 : FcLB (evalCNF [[13], [17], [14, 15]]) 3 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_710

theorem s_M8_rng_p_2705 : FcLB (evalCNF [[9, 17], [13, 16], [14, 15], [13, 14, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 9) (v2 := 16) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_1096 s_M8_rng_p_2698 s_M8_rng_p_2700 s_M8_rng_p_2703 s_M8_rng_p_2704

theorem s_M8_rng_p_2706 : FcLB (evalCNF [[8, 15], [9, 17], [14, 15], [14, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_2707 : FcLB (evalCNF [[16], [8, 15], [9, 17], [14, 15], [14, 17]]) 6 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2706

theorem s_M8_rng_p_2708 : FcLB (evalCNF [[8, 15], [9, 17], [13, 16], [14, 15], [8, 9, 16], [13, 14, 17]]) 9 :=
  have hn : isNormCNF [[8, 15], [9, 17], [13, 16], [14, 15], [8, 9, 16], [13, 14, 17]] = true := rfl
  have hr0_8 : restrictCNF [[8, 15], [9, 17], [13, 16], [14, 15], [8, 9, 16], [13, 14, 17]] 8 false = [[15], [9, 16], [9, 17], [13, 16], [13, 14, 17]] := rfl
  have hn0_8 : isNormCNF [[15], [9, 16], [9, 17], [13, 16], [13, 14, 17]] = true := rfl
  have hr1_8 : restrictCNF [[8, 15], [9, 17], [13, 16], [14, 15], [8, 9, 16], [13, 14, 17]] 8 true = [[9, 17], [13, 16], [14, 15], [13, 14, 17]] := rfl
  have hn1_8 : isNormCNF [[9, 17], [13, 16], [14, 15], [13, 14, 17]] = true := rfl
  have hr0_9 : restrictCNF [[8, 15], [9, 17], [13, 16], [14, 15], [8, 9, 16], [13, 14, 17]] 9 false = [[17], [8, 15], [8, 16], [13, 16], [14, 15]] := rfl
  have hn0_9 : isNormCNF [[17], [8, 15], [8, 16], [13, 16], [14, 15]] = true := rfl
  have hr1_9 : restrictCNF [[8, 15], [9, 17], [13, 16], [14, 15], [8, 9, 16], [13, 14, 17]] 9 true = [[8, 15], [13, 16], [14, 15], [13, 14, 17]] := rfl
  have hn1_9 : isNormCNF [[8, 15], [13, 16], [14, 15], [13, 14, 17]] = true := rfl
  have hr0_13 : restrictCNF [[8, 15], [9, 17], [13, 16], [14, 15], [8, 9, 16], [13, 14, 17]] 13 false = [[16], [8, 15], [9, 17], [14, 15], [14, 17]] := rfl
  have hn0_13 : isNormCNF [[16], [8, 15], [9, 17], [14, 15], [14, 17]] = true := rfl
  have hr1_13 : restrictCNF [[8, 15], [9, 17], [13, 16], [14, 15], [8, 9, 16], [13, 14, 17]] 13 true = [[8, 15], [9, 17], [14, 15], [8, 9, 16]] := rfl
  have hn1_13 : isNormCNF [[8, 15], [9, 17], [14, 15], [8, 9, 16]] = true := rfl
  have hr0_14 : restrictCNF [[8, 15], [9, 17], [13, 16], [14, 15], [8, 9, 16], [13, 14, 17]] 14 false = [[15], [9, 17], [13, 16], [13, 17], [8, 9, 16]] := rfl
  have hn0_14 : isNormCNF [[15], [9, 17], [13, 16], [13, 17], [8, 9, 16]] = true := rfl
  have hr1_14 : restrictCNF [[8, 15], [9, 17], [13, 16], [14, 15], [8, 9, 16], [13, 14, 17]] 14 true = [[8, 15], [9, 17], [13, 16], [8, 9, 16]] := rfl
  have hn1_14 : isNormCNF [[8, 15], [9, 17], [13, 16], [8, 9, 16]] = true := rfl
  have hr0_15 : restrictCNF [[8, 15], [9, 17], [13, 16], [14, 15], [8, 9, 16], [13, 14, 17]] 15 false = [[8], [14], [9, 17], [13, 16]] := rfl
  have hn0_15 : isNormCNF [[8], [14], [9, 17], [13, 16]] = true := rfl
  have hr1_15 : restrictCNF [[8, 15], [9, 17], [13, 16], [14, 15], [8, 9, 16], [13, 14, 17]] 15 true = [[9, 17], [13, 16], [8, 9, 16], [13, 14, 17]] := rfl
  have hn1_15 : isNormCNF [[9, 17], [13, 16], [8, 9, 16], [13, 14, 17]] = true := rfl
  have hr0_16 : restrictCNF [[8, 15], [9, 17], [13, 16], [14, 15], [8, 9, 16], [13, 14, 17]] 16 false = [[13], [8, 9], [8, 15], [9, 17], [14, 15]] := rfl
  have hn0_16 : isNormCNF [[13], [8, 9], [8, 15], [9, 17], [14, 15]] = true := rfl
  have hr1_16 : restrictCNF [[8, 15], [9, 17], [13, 16], [14, 15], [8, 9, 16], [13, 14, 17]] 16 true = [[8, 15], [9, 17], [14, 15], [13, 14, 17]] := rfl
  have hn1_16 : isNormCNF [[8, 15], [9, 17], [14, 15], [13, 14, 17]] = true := rfl
  have hr0_17 : restrictCNF [[8, 15], [9, 17], [13, 16], [14, 15], [8, 9, 16], [13, 14, 17]] 17 false = [[9], [8, 15], [13, 14], [13, 16], [14, 15]] := rfl
  have hr1_17 : restrictCNF [[8, 15], [9, 17], [13, 16], [14, 15], [8, 9, 16], [13, 14, 17]] 17 true = [[8, 15], [13, 16], [14, 15], [8, 9, 16]] := rfl
  cnf_first_gate (vs := [8, 9, 13, 14, 15, 16, 17]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_2618) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_976) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_2618) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_976)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2707) (fg_km2_d2 hn hn0_8 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_964) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2707) (fg_km2_d2 hn hn1_8 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_964)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_995) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_995) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2705) (fg_km1_d2 hn hn1_14 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2705)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_995) (fg_km2_d2 hn hn0_8 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_339) (fg_km1_d2 hn hn0_15 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2705) (fg_km2_d2 hn hn1_8 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_339)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_986) (fg_km2_d2 hn hn0_8 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_969) (fg_km2_d2 hn hn1_8 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_986) (fg_km2_d2 hn hn1_8 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_969)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_978) (fg_km2_d2 hn hn0_8 hr0_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_968) (fg_km2_d2 hn hn1_8 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_978) (fg_km2_d2 hn hn1_8 hr1_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_968)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2618) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2618) (fg_km1_d2 hn hn0_13 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_976) (fg_km1_d2 hn hn1_13 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_976)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2618) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2618) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_976) (fg_km1_d2 hn hn1_14 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_976)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2618) (fg_km2_d2 hn hn0_9 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_339) (fg_km1_d2 hn hn0_15 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_976) (fg_km2_d2 hn hn1_9 hr1_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_339)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_986) (fg_km2_d2 hn hn0_9 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_969) (fg_km2_d2 hn hn1_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_986) (fg_km2_d2 hn hn1_9 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_969)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_978) (fg_km2_d2 hn hn0_9 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_968) (fg_km2_d2 hn hn1_9 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_978) (fg_km2_d2 hn hn1_9 hr1_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_968)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2707) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2707) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_964) (fg_km1_d2 hn hn1_14 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_964)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2707) (fg_km2_d2 hn hn0_13 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_339) (fg_km1_d2 hn hn0_15 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_964) (fg_km2_d2 hn hn1_13 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_339)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_986) (fg_km2_d2 hn hn0_13 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_969) (fg_km2_d2 hn hn1_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_986) (fg_km2_d2 hn hn1_13 hr1_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_969)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_978) (fg_km2_d2 hn hn0_13 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_968) (fg_km2_d2 hn hn1_13 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_978) (fg_km2_d2 hn hn1_13 hr1_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_968)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_982) (fg_km2_d2 hn hn0_14 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_339) (fg_km1_d2 hn hn0_15 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1007) (fg_km2_d2 hn hn1_14 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_339)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_986) (fg_km2_d2 hn hn0_14 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_969) (fg_km2_d2 hn hn1_14 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_986) (fg_km2_d2 hn hn1_14 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_969)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_978) (fg_km2_d2 hn hn0_14 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_968) (fg_km2_d2 hn hn1_14 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_978) (fg_km2_d2 hn hn1_14 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_968)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_986) (fg_km2_d2 hn hn0_15 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_969) (fg_km1_d2 hn hn0_16 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_339) (fg_km1_d2 hn hn1_16 hr1_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_339)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_978) (fg_km2_d2 hn hn0_15 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_968) (fg_km2_d2 hn hn1_15 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_978) (fg_km2_d2 hn hn1_15 hr1_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_968)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_16 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_978) (fg_km2_d2 hn hn0_16 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_968) (fg_km2_d2 hn hn1_16 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_978) (fg_km2_d2 hn hn1_16 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_968)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rng_p_2709 : FcLB (evalCNF [[8, 9], [8, 15], [9, 17], [14, 15], [14, 17]]) 7 :=
  have hn : isNormCNF [[8, 9], [8, 15], [9, 17], [14, 15], [14, 17]] = true := rfl
  have hr0_8 : restrictCNF [[8, 9], [8, 15], [9, 17], [14, 15], [14, 17]] 8 false = [[9], [15], [14, 17]] := rfl
  have hn0_8 : isNormCNF [[9], [15], [14, 17]] = true := rfl
  have hr1_8 : restrictCNF [[8, 9], [8, 15], [9, 17], [14, 15], [14, 17]] 8 true = [[9, 17], [14, 15], [14, 17]] := rfl
  have hn1_8 : isNormCNF [[9, 17], [14, 15], [14, 17]] = true := rfl
  have hr0_9 : restrictCNF [[8, 9], [8, 15], [9, 17], [14, 15], [14, 17]] 9 false = [[8], [17], [14, 15]] := rfl
  have hn0_9 : isNormCNF [[8], [17], [14, 15]] = true := rfl
  have hr1_9 : restrictCNF [[8, 9], [8, 15], [9, 17], [14, 15], [14, 17]] 9 true = [[8, 15], [14, 15], [14, 17]] := rfl
  have hn1_9 : isNormCNF [[8, 15], [14, 15], [14, 17]] = true := rfl
  have hr0_14 : restrictCNF [[8, 9], [8, 15], [9, 17], [14, 15], [14, 17]] 14 false = [[15], [17], [8, 9]] := rfl
  have hn0_14 : isNormCNF [[15], [17], [8, 9]] = true := rfl
  have hr1_14 : restrictCNF [[8, 9], [8, 15], [9, 17], [14, 15], [14, 17]] 14 true = [[8, 9], [8, 15], [9, 17]] := rfl
  have hn1_14 : isNormCNF [[8, 9], [8, 15], [9, 17]] = true := rfl
  have hr0_15 : restrictCNF [[8, 9], [8, 15], [9, 17], [14, 15], [14, 17]] 15 false = [[8], [14], [9, 17]] := rfl
  have hn0_15 : isNormCNF [[8], [14], [9, 17]] = true := rfl
  have hr1_15 : restrictCNF [[8, 9], [8, 15], [9, 17], [14, 15], [14, 17]] 15 true = [[8, 9], [9, 17], [14, 17]] := rfl
  have hr0_17 : restrictCNF [[8, 9], [8, 15], [9, 17], [14, 15], [14, 17]] 17 false = [[9], [14], [8, 15]] := rfl
  have hn0_17 : isNormCNF [[9], [14], [8, 15]] = true := rfl
  have hr1_17 : restrictCNF [[8, 9], [8, 15], [9, 17], [14, 15], [14, 17]] 17 true = [[8, 9], [8, 15], [14, 15]] := rfl
  have hn1_17 : isNormCNF [[8, 9], [8, 15], [14, 15]] = true := rfl
  cnf_first_gate (vs := [8, 9, 14, 15, 17]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_1713 rfl (le_of_ble rfl) s_M8_rng_p_1707) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_1868) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_1707) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_1707)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1713 rfl (le_of_ble rfl) s_M8_rng_p_1707) (fg_km2_d2 hn hn0_8 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1379) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1707) (fg_km1_d2 hn hn1_14 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1707)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1715 rfl (le_of_ble rfl) s_M8_rng_p_1706) (fg_km2_d2 hn hn0_8 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1706) (fg_km1_d2 hn hn0_15 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1707) (fg_km2_d2 hn hn1_8 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1706)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2605 rfl (le_of_ble rfl) s_M8_rng_p_551) (fg_km2_d2 hn hn0_8 hr0_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_551) (fg_km1_d2 hn hn0_17 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1707) (fg_km2_d2 hn hn1_8 hr1_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_551)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2604 rfl (le_of_ble rfl) s_M8_rng_p_1868) (fg_km2_d2 hn hn0_9 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1379) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1868) (fg_km1_d2 hn hn1_14 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1868)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1715 rfl (le_of_ble rfl) s_M8_rng_p_1706) (fg_km2_d2 hn hn0_9 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1706) (fg_km1_d2 hn hn0_15 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1868) (fg_km2_d2 hn hn1_9 hr1_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1706)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2605 rfl (le_of_ble rfl) s_M8_rng_p_551) (fg_km2_d2 hn hn0_9 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_551) (fg_km1_d2 hn hn0_17 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1868) (fg_km2_d2 hn hn1_9 hr1_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_551)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_14 hr0_14 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1715 rfl (le_of_ble rfl) s_M8_rng_p_1706) (fg_km2_d2 hn hn0_14 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1706) (fg_km1_d2 hn hn0_15 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1379) (fg_km2_d2 hn hn1_14 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1706)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_14 hr0_14 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2605 rfl (le_of_ble rfl) s_M8_rng_p_551) (fg_km2_d2 hn hn0_14 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_551) (fg_km1_d2 hn hn0_17 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1379) (fg_km2_d2 hn hn1_14 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_551)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_15 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1715 rfl (le_of_ble rfl) s_M8_rng_p_1706) (fg_km2_d2 hn hn0_15 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_551) (fg_km1_d2 hn hn0_17 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1706) (fg_km1_d2 hn hn1_17 hr1_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1706)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_M8_rng_p_2710 : FcLB (evalCNF [[8, 9], [8, 15], [9, 17], [14, 15], [13, 14, 17]]) 8 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2709

theorem s_M8_rng_p_2711 : FcLB (evalCNF [[8, 15], [9, 17], [14, 15], [8, 9, 16], [13, 14, 17]]) 9 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2710

theorem s_M8_rng_p_2712 : FcLB (evalCNF [[8, 15], [9, 17], [14, 15], [8, 9, 16], [12, 13, 16], [13, 14, 17]]) 11 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_2708 s_M8_rng_p_2711

theorem s_M8_rng_p_2713 : FcLB (evalCNF [[11], [8, 15], [9, 17], [14, 15], [8, 9, 16], [12, 13, 16], [13, 14, 17]]) 12 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2712

theorem s_M8_rng_p_2714 : FcLB (evalCNF [[11], [8, 15], [9, 17], [13, 16], [8, 9, 16], [13, 14, 17], [14, 15, 18]]) 12 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1009

theorem s_M8_rng_p_2715 : FcLB (evalCNF [[8], [9, 17], [11, 12], [12, 13], [13, 17]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1473

theorem s_M8_rng_p_2716 : FcLB (evalCNF [[8], [18], [9, 17], [11, 12], [12, 13], [13, 17]]) 7 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2715

theorem s_M8_rng_p_2717 : FcLB (evalCNF [[12], [8, 9], [8, 15], [11, 18], [15, 18]]) 6 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_672

theorem s_M8_rng_p_2718 : FcLB (evalCNF [[12], [17], [8, 9], [8, 15], [11, 18], [15, 18]]) 7 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2717

theorem s_M8_rng_p_2719 : FcLB (evalCNF [[8], [11, 12], [11, 18], [12, 13], [15, 18]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2672

theorem s_M8_rng_p_2720 : FcLB (evalCNF [[8], [17], [11, 12], [11, 18], [12, 13], [15, 18]]) 7 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2719

theorem s_M8_rng_p_2721 : FcLB (evalCNF [[15], [8, 9], [9, 17], [12, 13], [13, 17]]) 6 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2665

theorem s_M8_rng_p_2722 : FcLB (evalCNF [[11], [15], [8, 9], [9, 17], [12, 13], [13, 17]]) 7 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2721

theorem s_M8_rng_p_2723 : FcLB (evalCNF [[8, 9], [8, 15], [9, 17], [11, 12], [11, 18], [12, 13], [13, 17], [15, 18]]) 11 :=
  have hn : isNormCNF [[8, 9], [8, 15], [9, 17], [11, 12], [11, 18], [12, 13], [13, 17], [15, 18]] = true := rfl
  have hr0_8 : restrictCNF [[8, 9], [8, 15], [9, 17], [11, 12], [11, 18], [12, 13], [13, 17], [15, 18]] 8 false = [[9], [15], [11, 12], [11, 18], [12, 13], [13, 17]] := rfl
  have hn0_8 : isNormCNF [[9], [15], [11, 12], [11, 18], [12, 13], [13, 17]] = true := rfl
  have hr1_8 : restrictCNF [[8, 9], [8, 15], [9, 17], [11, 12], [11, 18], [12, 13], [13, 17], [15, 18]] 8 true = [[9, 17], [11, 12], [11, 18], [12, 13], [13, 17], [15, 18]] := rfl
  have hr0_9 : restrictCNF [[8, 9], [8, 15], [9, 17], [11, 12], [11, 18], [12, 13], [13, 17], [15, 18]] 9 false = [[8], [17], [11, 12], [11, 18], [12, 13], [15, 18]] := rfl
  have hn0_9 : isNormCNF [[8], [17], [11, 12], [11, 18], [12, 13], [15, 18]] = true := rfl
  have hr1_9 : restrictCNF [[8, 9], [8, 15], [9, 17], [11, 12], [11, 18], [12, 13], [13, 17], [15, 18]] 9 true = [[8, 15], [11, 12], [11, 18], [12, 13], [13, 17], [15, 18]] := rfl
  have hn1_9 : isNormCNF [[8, 15], [11, 12], [11, 18], [12, 13], [13, 17], [15, 18]] = true := rfl
  have hr0_11 : restrictCNF [[8, 9], [8, 15], [9, 17], [11, 12], [11, 18], [12, 13], [13, 17], [15, 18]] 11 false = [[12], [18], [8, 9], [8, 15], [9, 17], [13, 17]] := rfl
  have hn0_11 : isNormCNF [[12], [18], [8, 9], [8, 15], [9, 17], [13, 17]] = true := rfl
  have hr1_11 : restrictCNF [[8, 9], [8, 15], [9, 17], [11, 12], [11, 18], [12, 13], [13, 17], [15, 18]] 11 true = [[8, 9], [8, 15], [9, 17], [12, 13], [13, 17], [15, 18]] := rfl
  have hn1_11 : isNormCNF [[8, 9], [8, 15], [9, 17], [12, 13], [13, 17], [15, 18]] = true := rfl
  have hr0_12 : restrictCNF [[8, 9], [8, 15], [9, 17], [11, 12], [11, 18], [12, 13], [13, 17], [15, 18]] 12 false = [[11], [13], [8, 9], [8, 15], [9, 17], [15, 18]] := rfl
  have hn0_12 : isNormCNF [[11], [13], [8, 9], [8, 15], [9, 17], [15, 18]] = true := rfl
  have hr1_12 : restrictCNF [[8, 9], [8, 15], [9, 17], [11, 12], [11, 18], [12, 13], [13, 17], [15, 18]] 12 true = [[8, 9], [8, 15], [9, 17], [11, 18], [13, 17], [15, 18]] := rfl
  have hn1_12 : isNormCNF [[8, 9], [8, 15], [9, 17], [11, 18], [13, 17], [15, 18]] = true := rfl
  have hr0_13 : restrictCNF [[8, 9], [8, 15], [9, 17], [11, 12], [11, 18], [12, 13], [13, 17], [15, 18]] 13 false = [[12], [17], [8, 9], [8, 15], [11, 18], [15, 18]] := rfl
  have hn0_13 : isNormCNF [[12], [17], [8, 9], [8, 15], [11, 18], [15, 18]] = true := rfl
  have hr1_13 : restrictCNF [[8, 9], [8, 15], [9, 17], [11, 12], [11, 18], [12, 13], [13, 17], [15, 18]] 13 true = [[8, 9], [8, 15], [9, 17], [11, 12], [11, 18], [15, 18]] := rfl
  have hn1_13 : isNormCNF [[8, 9], [8, 15], [9, 17], [11, 12], [11, 18], [15, 18]] = true := rfl
  have hr0_15 : restrictCNF [[8, 9], [8, 15], [9, 17], [11, 12], [11, 18], [12, 13], [13, 17], [15, 18]] 15 false = [[8], [18], [9, 17], [11, 12], [12, 13], [13, 17]] := rfl
  have hn0_15 : isNormCNF [[8], [18], [9, 17], [11, 12], [12, 13], [13, 17]] = true := rfl
  have hr1_15 : restrictCNF [[8, 9], [8, 15], [9, 17], [11, 12], [11, 18], [12, 13], [13, 17], [15, 18]] 15 true = [[8, 9], [9, 17], [11, 12], [11, 18], [12, 13], [13, 17]] := rfl
  have hn1_15 : isNormCNF [[8, 9], [9, 17], [11, 12], [11, 18], [12, 13], [13, 17]] = true := rfl
  have hr0_17 : restrictCNF [[8, 9], [8, 15], [9, 17], [11, 12], [11, 18], [12, 13], [13, 17], [15, 18]] 17 false = [[9], [13], [8, 15], [11, 12], [11, 18], [15, 18]] := rfl
  have hn0_17 : isNormCNF [[9], [13], [8, 15], [11, 12], [11, 18], [15, 18]] = true := rfl
  have hr1_17 : restrictCNF [[8, 9], [8, 15], [9, 17], [11, 12], [11, 18], [12, 13], [13, 17], [15, 18]] 17 true = [[8, 9], [8, 15], [11, 12], [11, 18], [12, 13], [15, 18]] := rfl
  have hn1_17 : isNormCNF [[8, 9], [8, 15], [11, 12], [11, 18], [12, 13], [15, 18]] = true := rfl
  have hr0_18 : restrictCNF [[8, 9], [8, 15], [9, 17], [11, 12], [11, 18], [12, 13], [13, 17], [15, 18]] 18 false = [[11], [15], [8, 9], [9, 17], [12, 13], [13, 17]] := rfl
  have hn0_18 : isNormCNF [[11], [15], [8, 9], [9, 17], [12, 13], [13, 17]] = true := rfl
  have hr1_18 : restrictCNF [[8, 9], [8, 15], [9, 17], [11, 12], [11, 18], [12, 13], [13, 17], [15, 18]] 18 true = [[8, 9], [8, 15], [9, 17], [11, 12], [12, 13], [13, 17]] := rfl
  have hn1_18 : isNormCNF [[8, 9], [8, 15], [9, 17], [11, 12], [12, 13], [13, 17]] = true := rfl
  cnf_first_gate (vs := [8, 9, 11, 12, 13, 15, 17, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_1485 rfl (le_of_ble rfl) s_M8_rng_p_1475) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_2662) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_1475) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_1475)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1485 rfl (le_of_ble rfl) s_M8_rng_p_1475) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2667) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1475) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1475)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1485 rfl (le_of_ble rfl) s_M8_rng_p_1475) (fg_km2_d2 hn hn0_8 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1470) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1475) (fg_km1_d2 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1475)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1485 rfl (le_of_ble rfl) s_M8_rng_p_1475) (fg_km2_d2 hn hn0_8 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2678) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1475) (fg_km1_d2 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1475)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_8 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1485 rfl (le_of_ble rfl) s_M8_rng_p_1475) (fg_km2_d2 hn hn0_8 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2670) (fg_km1_d2 hn hn0_15 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1475) (fg_km1_d2 hn hn1_15 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1475)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_8 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1485 rfl (le_of_ble rfl) s_M8_rng_p_1475) (fg_km2_d2 hn hn0_8 hr0_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2674) (fg_km1_d2 hn hn0_17 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1475) (fg_km1_d2 hn hn1_17 hr1_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1475)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_8 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1485 rfl (le_of_ble rfl) s_M8_rng_p_1475) (fg_km2_d2 hn hn0_8 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2681) (fg_km1_d2 hn hn0_18 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1475) (fg_km1_d2 hn hn1_18 hr1_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1475)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2720 rfl (le_of_ble rfl) s_M8_rng_p_2662) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2667) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2662) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2662)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2720 rfl (le_of_ble rfl) s_M8_rng_p_2662) (fg_km2_d2 hn hn0_9 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1470) (fg_km1_d2 hn hn0_12 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2662) (fg_km1_d2 hn hn1_12 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2662)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2720 rfl (le_of_ble rfl) s_M8_rng_p_2662) (fg_km2_d2 hn hn0_9 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2678) (fg_km1_d2 hn hn0_13 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2662) (fg_km1_d2 hn hn1_13 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2662)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_9 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2720 rfl (le_of_ble rfl) s_M8_rng_p_2662) (fg_km2_d2 hn hn0_9 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2670) (fg_km1_d2 hn hn0_15 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2662) (fg_km1_d2 hn hn1_15 hr1_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2662)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_9 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2720 rfl (le_of_ble rfl) s_M8_rng_p_2662) (fg_km2_d2 hn hn0_9 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2674) (fg_km1_d2 hn hn0_17 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2662) (fg_km1_d2 hn hn1_17 hr1_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2662)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2722 rfl (le_of_ble rfl) s_M8_rng_p_2681) (fg_km2_d2 hn hn0_9 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2681) (fg_km1_d2 hn hn0_18 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2662) (fg_km2_d2 hn hn1_9 hr1_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2681)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1477 rfl (le_of_ble rfl) s_M8_rng_p_1470) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1470) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2667) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1470)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2718 rfl (le_of_ble rfl) s_M8_rng_p_2678) (fg_km2_d2 hn hn0_11 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2678) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2667) (fg_km2_d2 hn hn1_11 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2678)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2716 rfl (le_of_ble rfl) s_M8_rng_p_2670) (fg_km2_d2 hn hn0_11 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2670) (fg_km1_d2 hn hn0_15 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2667) (fg_km2_d2 hn hn1_11 hr1_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2670)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2687 rfl (le_of_ble rfl) s_M8_rng_p_2674) (fg_km2_d2 hn hn0_11 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2674) (fg_km1_d2 hn hn0_17 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2667) (fg_km2_d2 hn hn1_11 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2674)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2722 rfl (le_of_ble rfl) s_M8_rng_p_2681) (fg_km2_d2 hn hn0_11 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2681) (fg_km1_d2 hn hn0_18 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2667) (fg_km2_d2 hn hn1_11 hr1_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2681)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1477 rfl (le_of_ble rfl) s_M8_rng_p_1470) (fg_km2_d2 hn hn0_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2678) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1470) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1470)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_12 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1477 rfl (le_of_ble rfl) s_M8_rng_p_1470) (fg_km2_d2 hn hn0_12 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2670) (fg_km1_d2 hn hn0_15 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1470) (fg_km1_d2 hn hn1_15 hr1_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1470)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1477 rfl (le_of_ble rfl) s_M8_rng_p_1470) (fg_km2_d2 hn hn0_12 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2674) (fg_km1_d2 hn hn0_17 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1470) (fg_km1_d2 hn hn1_17 hr1_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1470)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2722 rfl (le_of_ble rfl) s_M8_rng_p_2681) (fg_km2_d2 hn hn0_12 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2681) (fg_km1_d2 hn hn0_18 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1470) (fg_km2_d2 hn hn1_12 hr1_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2681)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2716 rfl (le_of_ble rfl) s_M8_rng_p_2670) (fg_km2_d2 hn hn0_13 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2670) (fg_km1_d2 hn hn0_15 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2678) (fg_km2_d2 hn hn1_13 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2670)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2687 rfl (le_of_ble rfl) s_M8_rng_p_2674) (fg_km2_d2 hn hn0_13 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2674) (fg_km1_d2 hn hn0_17 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2678) (fg_km2_d2 hn hn1_13 hr1_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2674)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2722 rfl (le_of_ble rfl) s_M8_rng_p_2681) (fg_km2_d2 hn hn0_13 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2681) (fg_km1_d2 hn hn0_18 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2678) (fg_km2_d2 hn hn1_13 hr1_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2681)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_15 hr0_15 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2687 rfl (le_of_ble rfl) s_M8_rng_p_2674) (fg_km2_d2 hn hn0_15 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2674) (fg_km1_d2 hn hn0_17 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2670) (fg_km2_d2 hn hn1_15 hr1_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2674)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_15 hr0_15 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2722 rfl (le_of_ble rfl) s_M8_rng_p_2681) (fg_km2_d2 hn hn0_15 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2681) (fg_km1_d2 hn hn0_18 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2670) (fg_km2_d2 hn hn1_15 hr1_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2681)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_17 hr0_17 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2722 rfl (le_of_ble rfl) s_M8_rng_p_2681) (fg_km2_d2 hn hn0_17 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2681) (fg_km1_d2 hn hn0_18 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2674) (fg_km2_d2 hn hn1_17 hr1_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2681)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rng_p_2724 : FcLB (evalCNF [[8, 15], [9, 17], [11, 12], [11, 18], [13, 17], [15, 18], [8, 9, 16], [12, 13, 16]]) 12 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2723

theorem s_M8_rng_p_2725 : FcLB (evalCNF [[8, 15], [8, 16], [11, 12], [11, 18], [12, 13, 16], [14, 15, 18]]) 10 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2538

theorem s_M8_rng_p_2726 : FcLB (evalCNF [[17], [8, 15], [8, 16], [11, 12], [11, 18], [12, 13, 16], [14, 15, 18]]) 11 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2725

set_option maxHeartbeats 4000000 in
theorem s_M8_rng_p_2727 : FcLB (evalCNF [[8, 15], [9, 17], [11, 12], [11, 18], [8, 9, 16], [12, 13, 16], [13, 14, 17], [14, 15, 18]]) 14 :=
  have hn : isNormCNF [[8, 15], [9, 17], [11, 12], [11, 18], [8, 9, 16], [12, 13, 16], [13, 14, 17], [14, 15, 18]] = true := rfl
  have hr0_8 : restrictCNF [[8, 15], [9, 17], [11, 12], [11, 18], [8, 9, 16], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 8 false = [[15], [9, 16], [9, 17], [11, 12], [11, 18], [12, 13, 16], [13, 14, 17]] := rfl
  have hn0_8 : isNormCNF [[15], [9, 16], [9, 17], [11, 12], [11, 18], [12, 13, 16], [13, 14, 17]] = true := rfl
  have hr1_8 : restrictCNF [[8, 15], [9, 17], [11, 12], [11, 18], [8, 9, 16], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 8 true = [[9, 17], [11, 12], [11, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]] := rfl
  have hn1_8 : isNormCNF [[9, 17], [11, 12], [11, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]] = true := rfl
  have hr0_9 : restrictCNF [[8, 15], [9, 17], [11, 12], [11, 18], [8, 9, 16], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 9 false = [[17], [8, 15], [8, 16], [11, 12], [11, 18], [12, 13, 16], [14, 15, 18]] := rfl
  have hn0_9 : isNormCNF [[17], [8, 15], [8, 16], [11, 12], [11, 18], [12, 13, 16], [14, 15, 18]] = true := rfl
  have hr1_9 : restrictCNF [[8, 15], [9, 17], [11, 12], [11, 18], [8, 9, 16], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 9 true = [[8, 15], [11, 12], [11, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]] := rfl
  have hn1_9 : isNormCNF [[8, 15], [11, 12], [11, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]] = true := rfl
  have hr0_11 : restrictCNF [[8, 15], [9, 17], [11, 12], [11, 18], [8, 9, 16], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 11 false = [[12], [18], [8, 15], [9, 17], [8, 9, 16], [13, 14, 17]] := rfl
  have hn0_11 : isNormCNF [[12], [18], [8, 15], [9, 17], [8, 9, 16], [13, 14, 17]] = true := rfl
  have hr1_11 : restrictCNF [[8, 15], [9, 17], [11, 12], [11, 18], [8, 9, 16], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 11 true = [[8, 15], [9, 17], [8, 9, 16], [12, 13, 16], [13, 14, 17], [14, 15, 18]] := rfl
  have hn1_11 : isNormCNF [[8, 15], [9, 17], [8, 9, 16], [12, 13, 16], [13, 14, 17], [14, 15, 18]] = true := rfl
  have hr0_12 : restrictCNF [[8, 15], [9, 17], [11, 12], [11, 18], [8, 9, 16], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 12 false = [[11], [8, 15], [9, 17], [13, 16], [8, 9, 16], [13, 14, 17], [14, 15, 18]] := rfl
  have hn0_12 : isNormCNF [[11], [8, 15], [9, 17], [13, 16], [8, 9, 16], [13, 14, 17], [14, 15, 18]] = true := rfl
  have hr1_12 : restrictCNF [[8, 15], [9, 17], [11, 12], [11, 18], [8, 9, 16], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 12 true = [[8, 15], [9, 17], [11, 18], [8, 9, 16], [13, 14, 17], [14, 15, 18]] := rfl
  have hn1_12 : isNormCNF [[8, 15], [9, 17], [11, 18], [8, 9, 16], [13, 14, 17], [14, 15, 18]] = true := rfl
  have hr0_13 : restrictCNF [[8, 15], [9, 17], [11, 12], [11, 18], [8, 9, 16], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 13 false = [[8, 15], [9, 17], [11, 12], [11, 18], [12, 16], [14, 17], [8, 9, 16], [14, 15, 18]] := rfl
  have hn0_13 : isNormCNF [[8, 15], [9, 17], [11, 12], [11, 18], [12, 16], [14, 17], [8, 9, 16], [14, 15, 18]] = true := rfl
  have hr1_13 : restrictCNF [[8, 15], [9, 17], [11, 12], [11, 18], [8, 9, 16], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 13 true = [[8, 15], [9, 17], [11, 12], [11, 18], [8, 9, 16], [14, 15, 18]] := rfl
  have hn1_13 : isNormCNF [[8, 15], [9, 17], [11, 12], [11, 18], [8, 9, 16], [14, 15, 18]] = true := rfl
  have hr0_14 : restrictCNF [[8, 15], [9, 17], [11, 12], [11, 18], [8, 9, 16], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 14 false = [[8, 15], [9, 17], [11, 12], [11, 18], [13, 17], [15, 18], [8, 9, 16], [12, 13, 16]] := rfl
  have hr1_14 : restrictCNF [[8, 15], [9, 17], [11, 12], [11, 18], [8, 9, 16], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 14 true = [[8, 15], [9, 17], [11, 12], [11, 18], [8, 9, 16], [12, 13, 16]] := rfl
  have hr0_15 : restrictCNF [[8, 15], [9, 17], [11, 12], [11, 18], [8, 9, 16], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 15 false = [[8], [9, 17], [11, 12], [11, 18], [14, 18], [12, 13, 16], [13, 14, 17]] := rfl
  have hn0_15 : isNormCNF [[8], [9, 17], [11, 12], [11, 18], [14, 18], [12, 13, 16], [13, 14, 17]] = true := rfl
  have hr1_15 : restrictCNF [[8, 15], [9, 17], [11, 12], [11, 18], [8, 9, 16], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 15 true = [[9, 17], [11, 12], [11, 18], [8, 9, 16], [12, 13, 16], [13, 14, 17]] := rfl
  have hn1_15 : isNormCNF [[9, 17], [11, 12], [11, 18], [8, 9, 16], [12, 13, 16], [13, 14, 17]] = true := rfl
  have hr0_16 : restrictCNF [[8, 15], [9, 17], [11, 12], [11, 18], [8, 9, 16], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 16 false = [[8, 9], [8, 15], [9, 17], [11, 12], [11, 18], [12, 13], [13, 14, 17], [14, 15, 18]] := rfl
  have hn0_16 : isNormCNF [[8, 9], [8, 15], [9, 17], [11, 12], [11, 18], [12, 13], [13, 14, 17], [14, 15, 18]] = true := rfl
  have hr1_16 : restrictCNF [[8, 15], [9, 17], [11, 12], [11, 18], [8, 9, 16], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 16 true = [[8, 15], [9, 17], [11, 12], [11, 18], [13, 14, 17], [14, 15, 18]] := rfl
  have hn1_16 : isNormCNF [[8, 15], [9, 17], [11, 12], [11, 18], [13, 14, 17], [14, 15, 18]] = true := rfl
  have hr0_17 : restrictCNF [[8, 15], [9, 17], [11, 12], [11, 18], [8, 9, 16], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 17 false = [[9], [8, 15], [11, 12], [11, 18], [13, 14], [12, 13, 16], [14, 15, 18]] := rfl
  have hn0_17 : isNormCNF [[9], [8, 15], [11, 12], [11, 18], [13, 14], [12, 13, 16], [14, 15, 18]] = true := rfl
  have hr1_17 : restrictCNF [[8, 15], [9, 17], [11, 12], [11, 18], [8, 9, 16], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 17 true = [[8, 15], [11, 12], [11, 18], [8, 9, 16], [12, 13, 16], [14, 15, 18]] := rfl
  have hn1_17 : isNormCNF [[8, 15], [11, 12], [11, 18], [8, 9, 16], [12, 13, 16], [14, 15, 18]] = true := rfl
  have hr0_18 : restrictCNF [[8, 15], [9, 17], [11, 12], [11, 18], [8, 9, 16], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 18 false = [[11], [8, 15], [9, 17], [14, 15], [8, 9, 16], [12, 13, 16], [13, 14, 17]] := rfl
  have hn0_18 : isNormCNF [[11], [8, 15], [9, 17], [14, 15], [8, 9, 16], [12, 13, 16], [13, 14, 17]] = true := rfl
  have hr1_18 : restrictCNF [[8, 15], [9, 17], [11, 12], [11, 18], [8, 9, 16], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 18 true = [[8, 15], [9, 17], [11, 12], [8, 9, 16], [12, 13, 16], [13, 14, 17]] := rfl
  have hn1_18 : isNormCNF [[8, 15], [9, 17], [11, 12], [8, 9, 16], [12, 13, 16], [13, 14, 17]] = true := rfl
  cnf_first_gate (vs := [8, 9, 11, 12, 13, 14, 15, 16, 17, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_2726) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_2636) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_2726) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_2636)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2695) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2632) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2643) (fg_km2_d2 hn hn1_8 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2632)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2695) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2695) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2643) (fg_km1_d2 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2643)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2658) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2695) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2658) (fg_km1_d2 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2643)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2724) (fg_km2_d2 hn hn0_8 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2611) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2724) (fg_km2_d2 hn hn1_8 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2611)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2697) (fg_km2_d2 hn hn0_8 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2640) (fg_km2_d2 hn hn1_8 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2697) (fg_km2_d2 hn hn1_8 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2640)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2689) (fg_km1_d2 hn hn1_16 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2695) (fg_km2_d2 hn hn1_8 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2689) (fg_km1_d2 hn hn1_16 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2643)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_593) (fg_km2_d2 hn hn0_8 hr0_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2634) (fg_km2_d2 hn hn1_8 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_593) (fg_km2_d2 hn hn1_8 hr1_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2634)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2713) (fg_km2_d2 hn hn0_8 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2645) (fg_km2_d2 hn hn1_8 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2713) (fg_km2_d2 hn hn1_8 hr1_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2645)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2726) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2726) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2636) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2636)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2726) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2726) (fg_km1_d2 hn hn0_12 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2636) (fg_km1_d2 hn hn1_12 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2636)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2726) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2726) (fg_km1_d2 hn hn0_13 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2636) (fg_km1_d2 hn hn1_13 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2636)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2724) (fg_km2_d2 hn hn0_9 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2611) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2724) (fg_km2_d2 hn hn1_9 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2611)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2726) (fg_km1_d2 hn hn1_15 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2726) (fg_km1_d2 hn hn0_15 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2636) (fg_km1_d2 hn hn1_15 hr1_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2636)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2726) (fg_km1_d2 hn hn1_16 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2726) (fg_km1_d2 hn hn0_16 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2636) (fg_km1_d2 hn hn1_16 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2636)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2726) (fg_km1_d2 hn hn1_17 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2726) (fg_km1_d2 hn hn0_17 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2636) (fg_km1_d2 hn hn1_17 hr1_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2636)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2726) (fg_km1_d2 hn hn1_18 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2726) (fg_km1_d2 hn hn0_18 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2636) (fg_km1_d2 hn hn1_18 hr1_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2636)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2714) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2610) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2632) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2632)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2658) (fg_km4 hn hn0_11 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2658) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2658) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2632)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2724) (fg_km2_d2 hn hn0_11 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2611) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2724) (fg_km2_d2 hn hn1_11 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2611)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2697) (fg_km2_d2 hn hn0_11 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2640) (fg_km2_d2 hn hn1_11 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2697) (fg_km2_d2 hn hn1_11 hr1_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2640)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2689) (fg_km4 hn hn0_11 hr0_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2689) (fg_km2_d2 hn hn1_11 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2689) (fg_km1_d2 hn hn1_16 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2632)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_593) (fg_km2_d2 hn hn0_11 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2634) (fg_km2_d2 hn hn1_11 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_593) (fg_km2_d2 hn hn1_11 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2634)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2713) (fg_km2_d2 hn hn0_11 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2645) (fg_km2_d2 hn hn1_11 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2713) (fg_km2_d2 hn hn1_11 hr1_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2645)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2658) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2714) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2658) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2610)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2724) (fg_km2_d2 hn hn0_12 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2611) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2724) (fg_km2_d2 hn hn1_12 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2611)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2697) (fg_km2_d2 hn hn0_12 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2640) (fg_km2_d2 hn hn1_12 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2697) (fg_km2_d2 hn hn1_12 hr1_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2640)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2689) (fg_km1_d2 hn hn1_16 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2714) (fg_km2_d2 hn hn1_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2689) (fg_km1_d2 hn hn1_16 hr1_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2610)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_593) (fg_km2_d2 hn hn0_12 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2634) (fg_km2_d2 hn hn1_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_593) (fg_km2_d2 hn hn1_12 hr1_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2634)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2713) (fg_km2_d2 hn hn0_12 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2645) (fg_km2_d2 hn hn1_12 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2713) (fg_km2_d2 hn hn1_12 hr1_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2645)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2724) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2611) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2724) (fg_km2_d2 hn hn1_13 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2611)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2658) (fg_km1_d2 hn hn1_15 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2658) (fg_km2_d2 hn hn1_13 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2697) (fg_km2_d2 hn hn1_13 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2640)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2658) (fg_km1_d2 hn hn1_16 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2658) (fg_km2_d2 hn hn1_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2689) (fg_km3 hn hn1_16 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2658)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2658) (fg_km1_d2 hn hn1_17 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2658) (fg_km2_d2 hn hn1_13 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_593) (fg_km2_d2 hn hn1_13 hr1_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2634)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2713) (fg_km2_d2 hn hn0_13 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2645) (fg_km2_d2 hn hn1_13 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2713) (fg_km2_d2 hn hn1_13 hr1_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2645)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2724) (fg_km1_d2 hn hn1_15 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2724) (fg_km1_d2 hn hn0_15 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2611) (fg_km1_d2 hn hn1_15 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2611)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2724) (fg_km1_d2 hn hn1_16 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2724) (fg_km1_d2 hn hn0_16 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2611) (fg_km1_d2 hn hn1_16 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2611)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2724) (fg_km1_d2 hn hn1_17 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2724) (fg_km1_d2 hn hn0_17 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2611) (fg_km1_d2 hn hn1_17 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2611)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2724) (fg_km1_d2 hn hn1_18 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2724) (fg_km1_d2 hn hn0_18 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2611) (fg_km1_d2 hn hn1_18 hr1_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2611)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2697) (fg_km1_d2 hn hn1_16 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2697) (fg_km1_d2 hn hn0_16 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2640) (fg_km1_d2 hn hn1_16 hr1_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2640)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2697) (fg_km1_d2 hn hn1_17 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2697) (fg_km1_d2 hn hn0_17 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2640) (fg_km1_d2 hn hn1_17 hr1_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2640)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2713) (fg_km2_d2 hn hn0_15 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2645) (fg_km2_d2 hn hn1_15 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2713) (fg_km2_d2 hn hn1_15 hr1_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2645)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2689) (fg_km1_d2 hn hn1_17 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2689) (fg_km2_d2 hn hn1_16 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_593) (fg_km2_d2 hn hn1_16 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2634)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_16 hr0_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2713) (fg_km2_d2 hn hn0_16 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2645) (fg_km2_d2 hn hn1_16 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2713) (fg_km2_d2 hn hn1_16 hr1_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2645)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_17 hr0_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2713) (fg_km2_d2 hn hn0_17 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2645) (fg_km2_d2 hn hn1_17 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2713) (fg_km2_d2 hn hn1_17 hr1_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2645)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rng_p_2728 : FcLB (evalCNF [[9, 17], [11, 12], [11, 18], [0, 8, 15], [8, 9, 16], [12, 13, 16], [13, 14, 17], [14, 15, 18]]) 15 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2727

theorem s_M8_rng_p_2729 : FcLB (evalCNF [[8, 15], [8, 16], [13, 14], [13, 16], [14, 15]]) 7 :=
  have hn : isNormCNF [[8, 15], [8, 16], [13, 14], [13, 16], [14, 15]] = true := rfl
  have hr0_8 : restrictCNF [[8, 15], [8, 16], [13, 14], [13, 16], [14, 15]] 8 false = [[15], [16], [13, 14]] := rfl
  have hn0_8 : isNormCNF [[15], [16], [13, 14]] = true := rfl
  have hr1_8 : restrictCNF [[8, 15], [8, 16], [13, 14], [13, 16], [14, 15]] 8 true = [[13, 14], [13, 16], [14, 15]] := rfl
  have hn1_8 : isNormCNF [[13, 14], [13, 16], [14, 15]] = true := rfl
  have hr0_13 : restrictCNF [[8, 15], [8, 16], [13, 14], [13, 16], [14, 15]] 13 false = [[14], [16], [8, 15]] := rfl
  have hn0_13 : isNormCNF [[14], [16], [8, 15]] = true := rfl
  have hr1_13 : restrictCNF [[8, 15], [8, 16], [13, 14], [13, 16], [14, 15]] 13 true = [[8, 15], [8, 16], [14, 15]] := rfl
  have hn1_13 : isNormCNF [[8, 15], [8, 16], [14, 15]] = true := rfl
  have hr0_14 : restrictCNF [[8, 15], [8, 16], [13, 14], [13, 16], [14, 15]] 14 false = [[13], [15], [8, 16]] := rfl
  have hn0_14 : isNormCNF [[13], [15], [8, 16]] = true := rfl
  have hr1_14 : restrictCNF [[8, 15], [8, 16], [13, 14], [13, 16], [14, 15]] 14 true = [[8, 15], [8, 16], [13, 16]] := rfl
  have hn1_14 : isNormCNF [[8, 15], [8, 16], [13, 16]] = true := rfl
  have hr0_15 : restrictCNF [[8, 15], [8, 16], [13, 14], [13, 16], [14, 15]] 15 false = [[8], [14], [13, 16]] := rfl
  have hn0_15 : isNormCNF [[8], [14], [13, 16]] = true := rfl
  have hr1_15 : restrictCNF [[8, 15], [8, 16], [13, 14], [13, 16], [14, 15]] 15 true = [[8, 16], [13, 14], [13, 16]] := rfl
  have hn1_15 : isNormCNF [[8, 16], [13, 14], [13, 16]] = true := rfl
  have hr0_16 : restrictCNF [[8, 15], [8, 16], [13, 14], [13, 16], [14, 15]] 16 false = [[8], [13], [14, 15]] := rfl
  have hn0_16 : isNormCNF [[8], [13], [14, 15]] = true := rfl
  have hr1_16 : restrictCNF [[8, 15], [8, 16], [13, 14], [13, 16], [14, 15]] 16 true = [[8, 15], [13, 14], [14, 15]] := rfl
  cnf_first_gate (vs := [8, 13, 14, 15, 16]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_712 rfl (le_of_ble rfl) s_M8_rng_p_707) (fg_km2_d2 hn hn0_8 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_392) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_707) (fg_km1_d2 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_707)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_756 rfl (le_of_ble rfl) s_M8_rng_p_734) (fg_km2_d2 hn hn0_8 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_734) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_707) (fg_km2_d2 hn hn1_8 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_734)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_8 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_712 rfl (le_of_ble rfl) s_M8_rng_p_707) (fg_km2_d2 hn hn0_8 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_708) (fg_km1_d2 hn hn0_15 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_707) (fg_km1_d2 hn hn1_15 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_707)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_711 rfl (le_of_ble rfl) s_M8_rng_p_394) (fg_km2_d2 hn hn0_8 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_394) (fg_km1_d2 hn hn0_16 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_707) (fg_km2_d2 hn hn1_8 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_394)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_756 rfl (le_of_ble rfl) s_M8_rng_p_734) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_734) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_392) (fg_km2_d2 hn hn1_13 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_734)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_757 rfl (le_of_ble rfl) s_M8_rng_p_708) (fg_km2_d2 hn hn0_13 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_708) (fg_km1_d2 hn hn0_15 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_392) (fg_km2_d2 hn hn1_13 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_708)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_711 rfl (le_of_ble rfl) s_M8_rng_p_394) (fg_km2_d2 hn hn0_13 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_394) (fg_km1_d2 hn hn0_16 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_392) (fg_km2_d2 hn hn1_13 hr1_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_394)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_14 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_756 rfl (le_of_ble rfl) s_M8_rng_p_734) (fg_km2_d2 hn hn0_14 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_708) (fg_km1_d2 hn hn0_15 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_734) (fg_km1_d2 hn hn1_15 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_734)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_14 hr0_14 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_711 rfl (le_of_ble rfl) s_M8_rng_p_394) (fg_km2_d2 hn hn0_14 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_394) (fg_km1_d2 hn hn0_16 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_734) (fg_km2_d2 hn hn1_14 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_394)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_15 hr0_15 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_711 rfl (le_of_ble rfl) s_M8_rng_p_394) (fg_km2_d2 hn hn0_15 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_394) (fg_km1_d2 hn hn0_16 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_708) (fg_km2_d2 hn hn1_15 hr1_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_394)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_M8_rng_p_2730 : FcLB (evalCNF [[8, 15], [8, 16], [13, 16], [14, 15], [13, 14, 17]]) 8 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2729

theorem s_M8_rng_p_2731 : FcLB (evalCNF [[8, 15], [8, 16], [14, 15], [12, 13, 16], [13, 14, 17]]) 9 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2730

theorem s_M8_rng_p_2732 : FcLB (evalCNF [[8, 16], [14, 15], [0, 8, 15], [12, 13, 16], [13, 14, 17]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2731

theorem s_M8_rng_p_2733 : FcLB (evalCNF [[14, 15], [0, 8, 15], [8, 9, 16], [12, 13, 16], [13, 14, 17]]) 11 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2732

theorem s_M8_rng_p_2734 : FcLB (evalCNF [[0, 8, 15], [8, 9, 16], [12, 13, 16], [13, 14, 17], [14, 15, 18]]) 12 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2733

theorem s_M8_rng_p_2735 : FcLB (evalCNF [[0, 15], [9, 16], [11, 18], [13, 14], [14, 15, 18]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_703

theorem s_M8_rng_p_2736 : FcLB (evalCNF [[0, 15], [9, 16], [11, 18], [13, 14, 17], [14, 15, 18]]) 10 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2735

theorem s_M8_rng_p_2737 : FcLB (evalCNF [[9, 16], [13, 14], [13, 16]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_2738 : FcLB (evalCNF [[15], [9, 16], [13, 14], [13, 16]]) 5 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2737

theorem s_M8_rng_p_2739 : FcLB (evalCNF [[9, 16], [13, 14], [13, 16], [14, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_2740 : FcLB (evalCNF [[0, 15], [9, 16], [13, 14], [13, 16], [14, 15]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_2738 s_M8_rng_p_2739

theorem s_M8_rng_p_2741 : FcLB (evalCNF [[0, 15], [9, 16], [13, 14], [13, 16], [14, 15, 18]]) 8 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2740

theorem s_M8_rng_p_2742 : FcLB (evalCNF [[0, 15], [9, 16], [13, 14], [12, 13, 16], [14, 15, 18]]) 9 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2741

theorem s_M8_rng_p_2743 : FcLB (evalCNF [[0, 15], [9, 16], [12, 13, 16], [13, 14, 17], [14, 15, 18]]) 10 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2742

theorem s_M8_rng_p_2744 : FcLB (evalCNF [[11, 12], [13, 14]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_290

theorem s_M8_rng_p_2745 : FcLB (evalCNF [[16], [11, 12], [13, 14]]) 4 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2744

theorem s_M8_rng_p_2746 : FcLB (evalCNF [[9, 16], [11, 12], [13, 14], [12, 13, 16]]) 7 :=
  cnf_f1_pair_cc (v1 := 9) (v2 := 14) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_518 s_M8_rng_p_1256 s_M8_rng_p_2745 s_M8_rng_p_1452 s_M8_rng_p_1453

theorem s_M8_rng_p_2747 : FcLB (evalCNF [[0], [9, 16], [11, 12], [13, 14], [12, 13, 16]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2746

theorem s_M8_rng_p_2748 : FcLB (evalCNF [[0, 15], [9, 16], [11, 12], [13, 14], [12, 13, 16]]) 9 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2747

theorem s_M8_rng_p_2749 : FcLB (evalCNF [[0, 15], [9, 16], [11, 12], [12, 13, 16], [13, 14, 17]]) 10 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2748

end FcKernel.Certs
