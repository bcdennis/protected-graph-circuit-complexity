import FcKernel.CertHelpers
import FcKernel.Certs.M8_rim_p_c0
import FcKernel.Certs.M8_rim_p_c1
import FcKernel.Certs.M8_rim_p_c2
import FcKernel.Certs.M8_rim_p_c3
import FcKernel.Certs.M8_rim_p_c4
import FcKernel.Certs.M8_rim_p_c5
import FcKernel.Certs.M8_rim_p_c6
import FcKernel.Certs.M8_rim_p_c7
import FcKernel.Certs.M8_rim_p_c8
import FcKernel.Certs.M8_rim_p_c9
import FcKernel.Certs.M8_rim_p_c10
import FcKernel.Certs.M8_rim_p_c11
import FcKernel.Certs.M8_rim_p_c14
import FcKernel.Certs.M8_rim_p_c15
import FcKernel.Certs.M8_rim_p_c16
import FcKernel.Certs.M8_rim_p_c17

namespace FcKernel.Certs

theorem s_M8_rim_p_4500 : FcLB (evalCNF [[11, 16], [14, 15], [9, 10, 18], [10, 11, 15], [13, 14, 18]]) 10 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4499

theorem s_M8_rim_p_4501 : FcLB (evalCNF [[11, 16], [0, 14, 15], [9, 10, 18], [10, 11, 15], [13, 14, 18]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4500

theorem s_M8_rim_p_4502 : FcLB (evalCNF [[10, 15], [10, 18], [14, 18], [0, 14, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_4503 : FcLB (evalCNF [[10, 15], [14, 18], [0, 14, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_4504 : FcLB (evalCNF [[10, 15], [14, 18], [0, 14, 15], [9, 10, 18]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_4502 s_M8_rim_p_4503

theorem s_M8_rim_p_4505 : FcLB (evalCNF [[14, 18], [0, 14, 15], [9, 10, 18], [10, 11, 15]]) 8 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4504

theorem s_M8_rim_p_4506 : FcLB (evalCNF [[11, 16], [14, 18], [0, 14, 15], [9, 10, 18], [10, 11, 15]]) 9 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4505

theorem s_M8_rim_p_4507 : FcLB (evalCNF [[17], [11, 16], [14, 18], [0, 14, 15], [9, 10, 18], [10, 11, 15]]) 10 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4506

theorem s_M8_rim_p_4508 : FcLB (evalCNF [[11, 16], [14, 15], [9, 10, 18], [10, 11, 15]]) 8 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3659

theorem s_M8_rim_p_4509 : FcLB (evalCNF [[11, 16], [0, 14, 15], [9, 10, 18], [10, 11, 15]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4508

theorem s_M8_rim_p_4510 : FcLB (evalCNF [[13], [11, 16], [0, 14, 15], [9, 10, 18], [10, 11, 15]]) 10 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4509

theorem s_M8_rim_p_4511 : FcLB (evalCNF [[13, 17], [14, 15]]) 3 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2235

theorem s_M8_rim_p_4512 : FcLB (evalCNF [[18], [13, 17], [14, 15]]) 4 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4511

theorem s_M8_rim_p_4513 : FcLB (evalCNF [[10, 18], [13, 17], [14, 15], [13, 14, 18]]) 7 :=
  cnf_f1_pair_cc (v1 := 15) (v2 := 10) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_2330 s_M8_rim_p_1073 s_M8_rim_p_2332 s_M8_rim_p_4512 s_M8_rim_p_2338

theorem s_M8_rim_p_4514 : FcLB (evalCNF [[10, 18], [13, 17], [0, 14, 15], [13, 14, 18]]) 8 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4513

theorem s_M8_rim_p_4515 : FcLB (evalCNF [[13, 17], [0, 14, 15], [9, 10, 18], [13, 14, 18]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4514

theorem s_M8_rim_p_4516 : FcLB (evalCNF [[11], [13, 17], [0, 14, 15], [9, 10, 18], [13, 14, 18]]) 10 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4515

theorem s_M8_rim_p_4517 : FcLB (evalCNF [[11, 16], [13, 17], [14, 15], [9, 10, 18], [10, 11, 15], [13, 14, 18]]) 11 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4500

theorem s_M8_rim_p_4518 : FcLB (evalCNF [[10, 18], [11, 16], [13, 17], [0, 14, 15], [10, 11, 15], [13, 14, 18]]) 11 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2364

theorem s_M8_rim_p_4519 : FcLB (evalCNF [[11, 16], [0, 14, 15], [9, 10, 18], [10, 11, 15]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2382

set_option maxHeartbeats 4000000 in
theorem s_M8_rim_p_4520 : FcLB (evalCNF [[11, 16], [13, 17], [0, 14, 15], [9, 10, 18], [10, 11, 15], [13, 14, 18]]) 13 :=
  have hn : isNormCNF [[11, 16], [13, 17], [0, 14, 15], [9, 10, 18], [10, 11, 15], [13, 14, 18]] = true := rfl
  have hr0_0 : restrictCNF [[11, 16], [13, 17], [0, 14, 15], [9, 10, 18], [10, 11, 15], [13, 14, 18]] 0 false = [[11, 16], [13, 17], [14, 15], [9, 10, 18], [10, 11, 15], [13, 14, 18]] := rfl
  have hn0_0 : isNormCNF [[11, 16], [13, 17], [14, 15], [9, 10, 18], [10, 11, 15], [13, 14, 18]] = true := rfl
  have hr1_0 : restrictCNF [[11, 16], [13, 17], [0, 14, 15], [9, 10, 18], [10, 11, 15], [13, 14, 18]] 0 true = [[11, 16], [13, 17], [9, 10, 18], [10, 11, 15], [13, 14, 18]] := rfl
  have hn1_0 : isNormCNF [[11, 16], [13, 17], [9, 10, 18], [10, 11, 15], [13, 14, 18]] = true := rfl
  have hr0_9 : restrictCNF [[11, 16], [13, 17], [0, 14, 15], [9, 10, 18], [10, 11, 15], [13, 14, 18]] 9 false = [[10, 18], [11, 16], [13, 17], [0, 14, 15], [10, 11, 15], [13, 14, 18]] := rfl
  have hn0_9 : isNormCNF [[10, 18], [11, 16], [13, 17], [0, 14, 15], [10, 11, 15], [13, 14, 18]] = true := rfl
  have hr1_9 : restrictCNF [[11, 16], [13, 17], [0, 14, 15], [9, 10, 18], [10, 11, 15], [13, 14, 18]] 9 true = [[11, 16], [13, 17], [0, 14, 15], [10, 11, 15], [13, 14, 18]] := rfl
  have hn1_9 : isNormCNF [[11, 16], [13, 17], [0, 14, 15], [10, 11, 15], [13, 14, 18]] = true := rfl
  have hr0_10 : restrictCNF [[11, 16], [13, 17], [0, 14, 15], [9, 10, 18], [10, 11, 15], [13, 14, 18]] 10 false = [[9, 18], [11, 15], [11, 16], [13, 17], [0, 14, 15], [13, 14, 18]] := rfl
  have hn0_10 : isNormCNF [[9, 18], [11, 15], [11, 16], [13, 17], [0, 14, 15], [13, 14, 18]] = true := rfl
  have hr1_10 : restrictCNF [[11, 16], [13, 17], [0, 14, 15], [9, 10, 18], [10, 11, 15], [13, 14, 18]] 10 true = [[11, 16], [13, 17], [0, 14, 15], [13, 14, 18]] := rfl
  have hn1_10 : isNormCNF [[11, 16], [13, 17], [0, 14, 15], [13, 14, 18]] = true := rfl
  have hr0_11 : restrictCNF [[11, 16], [13, 17], [0, 14, 15], [9, 10, 18], [10, 11, 15], [13, 14, 18]] 11 false = [[16], [10, 15], [13, 17], [0, 14, 15], [9, 10, 18], [13, 14, 18]] := rfl
  have hn0_11 : isNormCNF [[16], [10, 15], [13, 17], [0, 14, 15], [9, 10, 18], [13, 14, 18]] = true := rfl
  have hr1_11 : restrictCNF [[11, 16], [13, 17], [0, 14, 15], [9, 10, 18], [10, 11, 15], [13, 14, 18]] 11 true = [[13, 17], [0, 14, 15], [9, 10, 18], [13, 14, 18]] := rfl
  have hn1_11 : isNormCNF [[13, 17], [0, 14, 15], [9, 10, 18], [13, 14, 18]] = true := rfl
  have hr0_13 : restrictCNF [[11, 16], [13, 17], [0, 14, 15], [9, 10, 18], [10, 11, 15], [13, 14, 18]] 13 false = [[17], [11, 16], [14, 18], [0, 14, 15], [9, 10, 18], [10, 11, 15]] := rfl
  have hn0_13 : isNormCNF [[17], [11, 16], [14, 18], [0, 14, 15], [9, 10, 18], [10, 11, 15]] = true := rfl
  have hr1_13 : restrictCNF [[11, 16], [13, 17], [0, 14, 15], [9, 10, 18], [10, 11, 15], [13, 14, 18]] 13 true = [[11, 16], [0, 14, 15], [9, 10, 18], [10, 11, 15]] := rfl
  have hn1_13 : isNormCNF [[11, 16], [0, 14, 15], [9, 10, 18], [10, 11, 15]] = true := rfl
  have hr0_14 : restrictCNF [[11, 16], [13, 17], [0, 14, 15], [9, 10, 18], [10, 11, 15], [13, 14, 18]] 14 false = [[0, 15], [11, 16], [13, 17], [13, 18], [9, 10, 18], [10, 11, 15]] := rfl
  have hn0_14 : isNormCNF [[0, 15], [11, 16], [13, 17], [13, 18], [9, 10, 18], [10, 11, 15]] = true := rfl
  have hr1_14 : restrictCNF [[11, 16], [13, 17], [0, 14, 15], [9, 10, 18], [10, 11, 15], [13, 14, 18]] 14 true = [[11, 16], [13, 17], [9, 10, 18], [10, 11, 15]] := rfl
  have hn1_14 : isNormCNF [[11, 16], [13, 17], [9, 10, 18], [10, 11, 15]] = true := rfl
  have hr0_15 : restrictCNF [[11, 16], [13, 17], [0, 14, 15], [9, 10, 18], [10, 11, 15], [13, 14, 18]] 15 false = [[0, 14], [10, 11], [11, 16], [13, 17], [9, 10, 18], [13, 14, 18]] := rfl
  have hn0_15 : isNormCNF [[0, 14], [10, 11], [11, 16], [13, 17], [9, 10, 18], [13, 14, 18]] = true := rfl
  have hr1_15 : restrictCNF [[11, 16], [13, 17], [0, 14, 15], [9, 10, 18], [10, 11, 15], [13, 14, 18]] 15 true = [[11, 16], [13, 17], [9, 10, 18], [13, 14, 18]] := rfl
  have hn1_15 : isNormCNF [[11, 16], [13, 17], [9, 10, 18], [13, 14, 18]] = true := rfl
  have hr0_16 : restrictCNF [[11, 16], [13, 17], [0, 14, 15], [9, 10, 18], [10, 11, 15], [13, 14, 18]] 16 false = [[11], [13, 17], [0, 14, 15], [9, 10, 18], [13, 14, 18]] := rfl
  have hn0_16 : isNormCNF [[11], [13, 17], [0, 14, 15], [9, 10, 18], [13, 14, 18]] = true := rfl
  have hr1_16 : restrictCNF [[11, 16], [13, 17], [0, 14, 15], [9, 10, 18], [10, 11, 15], [13, 14, 18]] 16 true = [[13, 17], [0, 14, 15], [9, 10, 18], [10, 11, 15], [13, 14, 18]] := rfl
  have hr0_17 : restrictCNF [[11, 16], [13, 17], [0, 14, 15], [9, 10, 18], [10, 11, 15], [13, 14, 18]] 17 false = [[13], [11, 16], [0, 14, 15], [9, 10, 18], [10, 11, 15]] := rfl
  have hn0_17 : isNormCNF [[13], [11, 16], [0, 14, 15], [9, 10, 18], [10, 11, 15]] = true := rfl
  have hr1_17 : restrictCNF [[11, 16], [13, 17], [0, 14, 15], [9, 10, 18], [10, 11, 15], [13, 14, 18]] 17 true = [[11, 16], [0, 14, 15], [9, 10, 18], [10, 11, 15], [13, 14, 18]] := rfl
  have hn1_17 : isNormCNF [[11, 16], [0, 14, 15], [9, 10, 18], [10, 11, 15], [13, 14, 18]] = true := rfl
  have hr0_18 : restrictCNF [[11, 16], [13, 17], [0, 14, 15], [9, 10, 18], [10, 11, 15], [13, 14, 18]] 18 false = [[9, 10], [11, 16], [13, 14], [13, 17], [0, 14, 15], [10, 11, 15]] := rfl
  have hn0_18 : isNormCNF [[9, 10], [11, 16], [13, 14], [13, 17], [0, 14, 15], [10, 11, 15]] = true := rfl
  have hr1_18 : restrictCNF [[11, 16], [13, 17], [0, 14, 15], [9, 10, 18], [10, 11, 15], [13, 14, 18]] 18 true = [[11, 16], [13, 17], [0, 14, 15], [10, 11, 15]] := rfl
  have hn1_18 : isNormCNF [[11, 16], [13, 17], [0, 14, 15], [10, 11, 15]] = true := rfl
  cnf_first_gate (vs := [0, 9, 10, 11, 13, 14, 15, 16, 17, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_4517) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_4517) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_4489) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_4489)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_4517) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_4517) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_4489) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_4489)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4517) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4517) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4489) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4489)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_4517) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_4517) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_4489) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_4489)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4517) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_M8_rim_p_4517) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4489) (fg_km4 hn hn1_0 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4474)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_0 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4517) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_M8_rim_p_4517) (fg_km1_d2 hn hn0_15 hr1_0 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4489) (fg_km4 hn hn1_0 hr1_0 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4475)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4516) (fg_km2_d2 hn hn0_0 hr0_0 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4491) (fg_km2_d2 hn hn1_0 hr1_0 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4516) (fg_km2_d2 hn hn1_0 hr1_0 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4491)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_0 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4517) (fg_km1_d2 hn hn1_17 hr0_0 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4517) (fg_km1_d2 hn hn0_17 hr1_0 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4489) (fg_km1_d2 hn hn1_17 hr1_0 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4489)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_0 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4517) (fg_km1_d2 hn hn1_18 hr0_0 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4517) (fg_km1_d2 hn hn0_18 hr1_0 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4489) (fg_km1_d2 hn hn1_18 hr1_0 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4489)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_4518) (fg_km1_d1 hn hr0_9 rfl (le_of_ble rfl) s_M8_rim_p_4518) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_4498) (fg_km4 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_4479)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4518) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4518) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4498) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4498)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_4518) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_4518) (fg_km1_d2 hn hn0_13 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_4498) (fg_km1_d2 hn hn1_13 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_4498)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4474) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4518) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4474) (fg_km1_d2 hn hn1_14 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4498)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4475) (fg_km1_d2 hn hn1_15 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4518) (fg_km2_d2 hn hn1_9 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4475) (fg_km1_d2 hn hn1_15 hr1_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4498)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4516) (fg_km2_d2 hn hn0_9 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4491) (fg_km2_d2 hn hn1_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4516) (fg_km2_d2 hn hn1_9 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4491)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4510) (fg_km2_d2 hn hn0_9 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4501) (fg_km2_d2 hn hn1_9 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4510) (fg_km2_d2 hn hn1_9 hr1_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4501)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4470) (fg_km1_d1 hn hr0_9 rfl (le_of_ble rfl) s_M8_rim_p_4518) (fg_km2_d2 hn hn1_9 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4470) (fg_km4 hn hn1_9 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4470)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4486) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4479) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4486) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4479)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_4507) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_4479) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_4507) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_4479)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4474) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4479) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4474) (fg_km4 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4474)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4475) (fg_km1_d2 hn hn1_15 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4479) (fg_km2_d2 hn hn1_10 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4475) (fg_km4 hn hn1_10 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4475)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4516) (fg_km2_d2 hn hn0_10 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4491) (fg_km2_d2 hn hn1_10 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4516) (fg_km2_d2 hn hn1_10 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4491)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4510) (fg_km2_d2 hn hn0_10 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4501) (fg_km2_d2 hn hn1_10 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4510) (fg_km2_d2 hn hn1_10 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4501)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4470) (fg_km1_d2 hn hn1_18 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4479) (fg_km2_d2 hn hn1_10 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4470) (fg_km4 hn hn1_10 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4470)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_4486) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_4486) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_4507) (fg_km5 hn hn1_13 hr1_11 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_4480 rfl (le_of_ble rfl) s_M8_rim_p_4486)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4474) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4486) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4474) (fg_km4 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4474)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4475) (fg_km1_d2 hn hn1_15 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4486) (fg_km2_d2 hn hn1_11 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4475) (fg_km4 hn hn1_11 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4475)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4516) (fg_km2_d2 hn hn0_11 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4491) (fg_km5 hn hn0_16 hr1_11 hr0_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4480 rfl (le_of_ble rfl) s_M8_rim_p_4486) (fg_km2_d1 hn hr1_16 rfl (le_of_ble rfl) s_M8_rim_p_4491)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4510) (fg_km2_d2 hn hn0_11 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4501) (fg_km2_d2 hn hn1_11 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4510) (fg_km2_d2 hn hn1_11 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4501)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4470) (fg_km1_d2 hn hn1_18 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4486) (fg_km2_d2 hn hn1_11 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4470) (fg_km4 hn hn1_11 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4470)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4474) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4507) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4474) (fg_km4 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4474)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4475) (fg_km1_d2 hn hn1_15 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4507) (fg_km2_d2 hn hn1_13 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4475) (fg_km4 hn hn1_13 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4475)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4516) (fg_km2_d2 hn hn0_13 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4491) (fg_km2_d2 hn hn1_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4516) (fg_km2_d2 hn hn1_13 hr1_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4491)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4510) (fg_km2_d2 hn hn0_13 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4501) (fg_km5 hn hn0_17 hr1_13 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4519 rfl (le_of_ble rfl) s_M8_rim_p_4507) (fg_km2_d1 hn hr1_17 rfl (le_of_ble rfl) s_M8_rim_p_4501)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4470) (fg_km1_d2 hn hn1_18 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4507) (fg_km2_d2 hn hn1_13 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4470) (fg_km4 hn hn1_13 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4470)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4475) (fg_km1_d2 hn hn1_15 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4474) (fg_km2_d2 hn hn1_14 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4475) (fg_km4 hn hn1_14 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4475)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4516) (fg_km2_d2 hn hn0_14 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4491) (fg_km2_d2 hn hn1_14 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4516) (fg_km2_d2 hn hn1_14 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4491)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4474) (fg_km1_d2 hn hn1_17 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4474) (fg_km2_d2 hn hn1_14 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4510) (fg_km2_d2 hn hn1_14 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4501)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4470) (fg_km1_d2 hn hn1_18 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4474) (fg_km2_d2 hn hn1_14 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4470) (fg_km4 hn hn1_14 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4470)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4516) (fg_km2_d2 hn hn0_15 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4491) (fg_km2_d2 hn hn1_15 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4516) (fg_km2_d2 hn hn1_15 hr1_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4491)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4475) (fg_km1_d2 hn hn1_17 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4475) (fg_km2_d2 hn hn1_15 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4510) (fg_km2_d2 hn hn1_15 hr1_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4501)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4475) (fg_km1_d2 hn hn1_18 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4475) (fg_km2_d2 hn hn1_15 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4470) (fg_km3 hn hn1_18 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4475)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4516) (fg_km1_d2 hn hn1_17 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4516) (fg_km1_d2 hn hn0_17 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4491) (fg_km1_d2 hn hn1_17 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4491)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4516) (fg_km1_d2 hn hn1_18 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4516) (fg_km1_d2 hn hn0_18 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4491) (fg_km1_d2 hn hn1_18 hr1_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4491)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_17 hr0_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4470) (fg_km1_d2 hn hn1_18 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4510) (fg_km2_d2 hn hn1_17 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4470) (fg_km1_d2 hn hn1_18 hr1_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4501)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rim_p_4521 : FcLB (evalCNF [[11, 16], [13, 17], [0, 14, 15], [9, 10, 18], [10, 11, 15], [7, 13, 14, 18]]) 14 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4520

theorem s_M8_rim_p_4522 : FcLB (evalCNF [[8, 16], [11, 16], [13, 17], [0, 14, 15], [9, 10, 18], [10, 11, 15], [7, 13, 14, 18]]) 15 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4521

theorem s_M8_rim_p_4523 : FcLB (evalCNF [[8, 16], [12, 13], [13, 14], [14, 15], [10, 11, 15], [11, 12, 16]]) 10 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3843

theorem s_M8_rim_p_4524 : FcLB (evalCNF [[8, 16], [9, 10], [12, 13], [13, 14], [14, 15], [10, 11, 15], [11, 12, 16]]) 11 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4523

theorem s_M8_rim_p_4525 : FcLB (evalCNF [[8, 16], [9, 10], [12, 13], [10, 11, 15], [11, 12, 16]]) 9 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2406

theorem s_M8_rim_p_4526 : FcLB (evalCNF [[8, 16], [12, 13], [14, 15], [10, 11, 15], [11, 12, 16]]) 9 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2404

theorem s_M8_rim_p_4527 : FcLB (evalCNF [[10], [8, 16], [12, 13], [11, 12, 16]]) 6 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2254

theorem s_M8_rim_p_4528 : FcLB (evalCNF [[8, 16], [9, 10], [12, 13], [11, 12, 16]]) 7 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4527

theorem s_M8_rim_p_4529 : FcLB (evalCNF [[15], [8, 16], [9, 10], [12, 13], [11, 12, 16]]) 8 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4528

theorem s_M8_rim_p_4530 : FcLB (evalCNF [[14], [8, 16], [12, 13], [11, 12, 16]]) 6 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2254

theorem s_M8_rim_p_4531 : FcLB (evalCNF [[8, 16], [12, 13], [14, 15], [11, 12, 16]]) 7 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4530

theorem s_M8_rim_p_4532 : FcLB (evalCNF [[10], [8, 16], [12, 13], [14, 15], [11, 12, 16]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4531

theorem s_M8_rim_p_4533 : FcLB (evalCNF [[15], [8, 16], [12, 13], [11, 12, 16]]) 6 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2414

theorem s_M8_rim_p_4534 : FcLB (evalCNF [[10], [15], [8, 16], [12, 13], [11, 12, 16]]) 7 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4533

theorem s_M8_rim_p_4535 : FcLB (evalCNF [[8, 16], [9, 10], [12, 13], [14, 15], [10, 11, 15], [11, 12, 16]]) 11 :=
  cnf_f1_pair_cc (v1 := 14) (v2 := 9) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_4525 s_M8_rim_p_4526 s_M8_rim_p_4529 s_M8_rim_p_4532 s_M8_rim_p_4534

theorem s_M8_rim_p_4536 : FcLB (evalCNF [[8, 16], [9, 10], [12, 13], [14, 15], [7, 13, 14], [10, 11, 15], [11, 12, 16]]) 13 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_4524 s_M8_rim_p_4535

theorem s_M8_rim_p_4537 : FcLB (evalCNF [[8, 16], [9, 10], [12, 13], [0, 14, 15], [7, 13, 14], [10, 11, 15], [11, 12, 16]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4536

theorem s_M8_rim_p_4538 : FcLB (evalCNF [[8, 16], [9, 10], [0, 14, 15], [7, 13, 14], [10, 11, 15], [11, 12, 16], [12, 13, 17]]) 15 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4537

theorem s_M8_rim_p_4539 : FcLB (evalCNF [[0, 15], [10, 18], [12, 13], [13, 18], [10, 11, 15], [11, 12, 16]]) 10 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4033

theorem s_M8_rim_p_4540 : FcLB (evalCNF [[0, 15], [8, 16], [10, 18], [12, 13], [13, 18], [10, 11, 15], [11, 12, 16]]) 11 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4539

theorem s_M8_rim_p_4541 : FcLB (evalCNF [[0, 15], [10, 18], [11, 12], [10, 11, 15]]) 7 :=
  cnf_f1_pair_cc (v1 := 12) (v2 := 18) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_552 s_M8_rim_p_551 s_M8_rim_p_2297 s_M8_rim_p_1736 s_M8_rim_p_1738

theorem s_M8_rim_p_4542 : FcLB (evalCNF [[0, 15], [10, 18], [10, 11, 15], [11, 12, 16]]) 8 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4541

theorem s_M8_rim_p_4543 : FcLB (evalCNF [[0, 15], [8, 16], [10, 18], [10, 11, 15], [11, 12, 16]]) 9 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4542

theorem s_M8_rim_p_4544 : FcLB (evalCNF [[0, 15], [10, 18], [10, 11, 15], [11, 12, 16]]) 8 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2302

theorem s_M8_rim_p_4545 : FcLB (evalCNF [[0, 15], [10, 18], [12, 13], [10, 11, 15], [11, 12, 16]]) 9 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4544

theorem s_M8_rim_p_4546 : FcLB (evalCNF [[16], [0, 15], [10, 18], [10, 11, 15]]) 6 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_552

theorem s_M8_rim_p_4547 : FcLB (evalCNF [[0, 15], [8, 16], [10, 18], [10, 11, 15]]) 7 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4546

theorem s_M8_rim_p_4548 : FcLB (evalCNF [[12], [0, 15], [8, 16], [10, 18], [10, 11, 15]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4547

theorem s_M8_rim_p_4549 : FcLB (evalCNF [[13], [0, 15], [10, 18], [10, 11, 15]]) 6 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_552

theorem s_M8_rim_p_4550 : FcLB (evalCNF [[0, 15], [10, 18], [12, 13], [10, 11, 15]]) 7 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4549

theorem s_M8_rim_p_4551 : FcLB (evalCNF [[16], [0, 15], [10, 18], [12, 13], [10, 11, 15]]) 8 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4550

theorem s_M8_rim_p_4552 : FcLB (evalCNF [[0, 15], [10, 18], [10, 11, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_4553 : FcLB (evalCNF [[12], [0, 15], [10, 18], [10, 11, 15]]) 6 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4552

theorem s_M8_rim_p_4554 : FcLB (evalCNF [[12], [16], [0, 15], [10, 18], [10, 11, 15]]) 7 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4553

theorem s_M8_rim_p_4555 : FcLB (evalCNF [[0, 15], [8, 16], [10, 18], [12, 13], [10, 11, 15], [11, 12, 16]]) 11 :=
  cnf_f1_pair_cc (v1 := 13) (v2 := 8) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_4543 s_M8_rim_p_4545 s_M8_rim_p_4548 s_M8_rim_p_4551 s_M8_rim_p_4554

theorem s_M8_rim_p_4556 : FcLB (evalCNF [[0, 15], [8, 16], [10, 18], [12, 13], [7, 13, 18], [10, 11, 15], [11, 12, 16]]) 13 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_4540 s_M8_rim_p_4555

theorem s_M8_rim_p_4557 : FcLB (evalCNF [[0, 15], [8, 16], [10, 18], [7, 13, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17]]) 14 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4556

theorem s_M8_rim_p_4558 : FcLB (evalCNF [[0, 15], [8, 16], [7, 13, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17]]) 15 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4557

theorem s_M8_rim_p_4559 : FcLB (evalCNF [[10, 18], [14, 15], [14, 18], [10, 11, 15], [11, 12, 16]]) 8 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1471

theorem s_M8_rim_p_4560 : FcLB (evalCNF [[8, 16], [10, 18], [14, 15], [14, 18], [10, 11, 15], [11, 12, 16]]) 9 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4559

theorem s_M8_rim_p_4561 : FcLB (evalCNF [[10, 18], [14, 15], [14, 18], [10, 11, 15], [11, 12, 16]]) 8 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2151

theorem s_M8_rim_p_4562 : FcLB (evalCNF [[10, 18], [12, 17], [14, 15], [14, 18], [10, 11, 15], [11, 12, 16]]) 9 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4561

theorem s_M8_rim_p_4563 : FcLB (evalCNF [[16], [10, 18], [14, 15], [14, 18], [10, 11, 15]]) 6 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1140

theorem s_M8_rim_p_4564 : FcLB (evalCNF [[8, 16], [10, 18], [14, 15], [14, 18], [10, 11, 15]]) 7 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4563

theorem s_M8_rim_p_4565 : FcLB (evalCNF [[12], [8, 16], [10, 18], [14, 15], [14, 18], [10, 11, 15]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4564

theorem s_M8_rim_p_4566 : FcLB (evalCNF [[10, 18], [12, 17], [14, 15], [14, 18], [10, 11, 15]]) 7 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1452

theorem s_M8_rim_p_4567 : FcLB (evalCNF [[16], [10, 18], [12, 17], [14, 15], [14, 18], [10, 11, 15]]) 8 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4566

theorem s_M8_rim_p_4568 : FcLB (evalCNF [[12], [16], [10, 18], [14, 15], [14, 18], [10, 11, 15]]) 7 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4563

theorem s_M8_rim_p_4569 : FcLB (evalCNF [[8, 16], [10, 18], [12, 17], [14, 15], [14, 18], [10, 11, 15], [11, 12, 16]]) 11 :=
  cnf_f1_pair_cc (v1 := 17) (v2 := 8) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_4560 s_M8_rim_p_4562 s_M8_rim_p_4565 s_M8_rim_p_4567 s_M8_rim_p_4568

theorem s_M8_rim_p_4570 : FcLB (evalCNF [[15], [8, 16], [12, 17], [11, 12, 16]]) 6 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_470

theorem s_M8_rim_p_4571 : FcLB (evalCNF [[8, 16], [12, 17], [14, 15], [11, 12, 16]]) 7 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4570

theorem s_M8_rim_p_4572 : FcLB (evalCNF [[10], [8, 16], [12, 17], [14, 15], [11, 12, 16]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4571

theorem s_M8_rim_p_4573 : FcLB (evalCNF [[18], [8, 16], [12, 17], [11, 12, 16]]) 6 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_470

theorem s_M8_rim_p_4574 : FcLB (evalCNF [[8, 16], [10, 18], [12, 17], [11, 12, 16]]) 7 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4573

theorem s_M8_rim_p_4575 : FcLB (evalCNF [[15], [8, 16], [10, 18], [12, 17], [11, 12, 16]]) 8 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4574

theorem s_M8_rim_p_4576 : FcLB (evalCNF [[10], [8, 16], [12, 17], [11, 12, 16]]) 6 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2491

theorem s_M8_rim_p_4577 : FcLB (evalCNF [[10], [15], [8, 16], [12, 17], [11, 12, 16]]) 7 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4576

theorem s_M8_rim_p_4578 : FcLB (evalCNF [[8, 16], [10, 18], [12, 17], [14, 15], [10, 11, 15], [11, 12, 16]]) 11 :=
  cnf_f1_pair_cc (v1 := 18) (v2 := 14) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_2484 s_M8_rim_p_2478 s_M8_rim_p_4572 s_M8_rim_p_4575 s_M8_rim_p_4577

theorem s_M8_rim_p_4579 : FcLB (evalCNF [[8, 16], [10, 18], [12, 17], [14, 15], [7, 14, 18], [10, 11, 15], [11, 12, 16]]) 13 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_4569 s_M8_rim_p_4578

theorem s_M8_rim_p_4580 : FcLB (evalCNF [[8, 16], [12, 17], [14, 15], [7, 14, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16]]) 14 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4579

theorem s_M8_rim_p_4581 : FcLB (evalCNF [[8, 16], [12, 17], [0, 14, 15], [7, 14, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16]]) 15 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4580

theorem s_M8_rim_p_4582 : FcLB (evalCNF [[0], [8, 16], [12, 13], [11, 12, 16]]) 6 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2254

theorem s_M8_rim_p_4583 : FcLB (evalCNF [[0, 15], [8, 16], [12, 13], [11, 12, 16]]) 7 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4582

theorem s_M8_rim_p_4584 : FcLB (evalCNF [[10], [0, 15], [8, 16], [12, 13], [11, 12, 16]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4583

theorem s_M8_rim_p_4585 : FcLB (evalCNF [[0, 15], [8, 16], [9, 10], [12, 13], [10, 11, 15], [11, 12, 16]]) 11 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 9) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_4525 s_M8_rim_p_2405 s_M8_rim_p_4529 s_M8_rim_p_4584 s_M8_rim_p_4534

theorem s_M8_rim_p_4586 : FcLB (evalCNF [[0, 15], [8, 16], [9, 10], [10, 11, 15], [11, 12, 16], [12, 13, 17]]) 12 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4585

theorem s_M8_rim_p_4587 : FcLB (evalCNF [[0, 15], [8, 16], [9, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17]]) 13 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4586

theorem s_M8_rim_p_4588 : FcLB (evalCNF [[8, 16], [0, 14, 15], [9, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17]]) 14 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4587

theorem s_M8_rim_p_4589 : FcLB (evalCNF [[11, 12], [12, 13], [14, 15], [9, 10, 18], [10, 11, 15], [7, 13, 14, 18]]) 12 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1191

theorem s_M8_rim_p_4590 : FcLB (evalCNF [[11, 12], [12, 13], [0, 14, 15], [9, 10, 18], [10, 11, 15], [7, 13, 14, 18]]) 13 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4589

theorem s_M8_rim_p_4591 : FcLB (evalCNF [[11, 12], [0, 14, 15], [9, 10, 18], [10, 11, 15], [12, 13, 17], [7, 13, 14, 18]]) 14 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4590

theorem s_M8_rim_p_4592 : FcLB (evalCNF [[0, 14, 15], [9, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17], [7, 13, 14, 18]]) 15 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4591

theorem s_M8_rim_p_4593 : FcLB (evalCNF [[11, 16], [14, 15], [7, 14, 18], [9, 10, 18], [10, 11, 15]]) 10 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4335

theorem s_M8_rim_p_4594 : FcLB (evalCNF [[11, 16], [0, 14, 15], [7, 14, 18], [9, 10, 18], [10, 11, 15]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4593

theorem s_M8_rim_p_4595 : FcLB (evalCNF [[0, 14, 15], [7, 14, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16]]) 12 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4594

theorem s_M8_rim_p_4596 : FcLB (evalCNF [[8, 16], [0, 14, 15], [7, 14, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16]]) 13 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4595

theorem s_M8_rim_p_4597 : FcLB (evalCNF [[8, 16], [0, 14, 15], [9, 10, 18], [10, 11, 15], [11, 12, 16], [7, 13, 14, 18]]) 14 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4596

theorem s_M8_rim_p_4598 : FcLB (evalCNF [[10, 11], [11, 12], [12, 13], [7, 13, 18], [9, 10, 18]]) 9 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1599

theorem s_M8_rim_p_4599 : FcLB (evalCNF [[10, 11], [12, 13], [7, 13, 18], [9, 10, 18], [11, 12, 16]]) 10 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4598

theorem s_M8_rim_p_4600 : FcLB (evalCNF [[10, 11], [7, 13, 18], [9, 10, 18], [11, 12, 16], [12, 13, 17]]) 11 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4599

theorem s_M8_rim_p_4601 : FcLB (evalCNF [[7, 13, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17]]) 12 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4600

theorem s_M8_rim_p_4602 : FcLB (evalCNF [[8, 16], [7, 13, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17]]) 13 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4601

theorem s_M8_rim_p_4603 : FcLB (evalCNF [[8, 16], [9, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17], [7, 13, 14, 18]]) 14 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4602

theorem s_M8_rim_p_4604 : FcLB (evalCNF [[11, 12], [11, 15], [12, 13], [0, 14, 15], [13, 14, 18]]) 9 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2518

theorem s_M8_rim_p_4605 : FcLB (evalCNF [[11, 15], [12, 13], [0, 14, 15], [11, 12, 16], [13, 14, 18]]) 10 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4604

theorem s_M8_rim_p_4606 : FcLB (evalCNF [[11, 15], [0, 14, 15], [11, 12, 16], [12, 13, 17], [13, 14, 18]]) 11 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4605

theorem s_M8_rim_p_4607 : FcLB (evalCNF [[0, 14, 15], [10, 11, 15], [11, 12, 16], [12, 13, 17], [13, 14, 18]]) 12 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4606

theorem s_M8_rim_p_4608 : FcLB (evalCNF [[8, 16], [0, 14, 15], [10, 11, 15], [11, 12, 16], [12, 13, 17], [13, 14, 18]]) 13 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4607

theorem s_M8_rim_p_4609 : FcLB (evalCNF [[8, 16], [0, 14, 15], [10, 11, 15], [11, 12, 16], [12, 13, 17], [7, 13, 14, 18]]) 14 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4608

theorem s_M8_rim_p_4610 : FcLB (evalCNF [[10, 15], [10, 18], [14, 18]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_4611 : FcLB (evalCNF [[10, 15], [10, 18], [13, 14, 18]]) 5 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4610

theorem s_M8_rim_p_4612 : FcLB (evalCNF [[10, 15], [10, 18], [0, 14, 15], [13, 14, 18]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_1178 s_M8_rim_p_4611

theorem s_M8_rim_p_4613 : FcLB (evalCNF [[12], [10, 15], [10, 18], [0, 14, 15], [13, 14, 18]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4612

theorem s_M8_rim_p_4614 : FcLB (evalCNF [[10, 15], [10, 18], [0, 14, 15]]) 5 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2109

theorem s_M8_rim_p_4615 : FcLB (evalCNF [[10, 15], [10, 18], [0, 14, 15], [13, 14, 18]]) 7 :=
  cnf_split2 (v := 13) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_4481 s_M8_rim_p_4614

theorem s_M8_rim_p_4616 : FcLB (evalCNF [[10, 15], [10, 18], [12, 13], [0, 14, 15], [13, 14, 18]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4615

theorem s_M8_rim_p_4617 : FcLB (evalCNF [[10, 15], [10, 18], [12, 13], [12, 16], [0, 14, 15], [13, 14, 18]]) 10 :=
  cnf_split2 (v := 16) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_4613 s_M8_rim_p_4616

theorem s_M8_rim_p_4618 : FcLB (evalCNF [[10, 15], [10, 18], [12, 13], [12, 16], [0, 14, 15], [7, 13, 14, 18]]) 11 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4617

theorem s_M8_rim_p_4619 : FcLB (evalCNF [[10, 15], [12, 13], [12, 16], [0, 14, 15], [9, 10, 18], [7, 13, 14, 18]]) 12 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4618

theorem s_M8_rim_p_4620 : FcLB (evalCNF [[10, 15], [12, 16], [0, 14, 15], [9, 10, 18], [12, 13, 17], [7, 13, 14, 18]]) 13 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4619

theorem s_M8_rim_p_4621 : FcLB (evalCNF [[8, 16], [10, 15], [12, 16], [0, 14, 15], [9, 10, 18], [12, 13, 17], [7, 13, 14, 18]]) 14 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4620

theorem s_M8_rim_p_4622 : FcLB (evalCNF [[10, 18], [14, 15], [10, 11, 15], [11, 12, 16], [12, 13, 17], [13, 14, 18]]) 12 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1805

theorem s_M8_rim_p_4623 : FcLB (evalCNF [[10, 18], [0, 14, 15], [10, 11, 15], [11, 12, 16], [12, 13, 17], [13, 14, 18]]) 13 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4622

theorem s_M8_rim_p_4624 : FcLB (evalCNF [[0, 14, 15], [9, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17], [13, 14, 18]]) 14 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4623

theorem s_M8_rim_p_4625 : FcLB (evalCNF [[8, 16], [0, 14, 15], [9, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17], [13, 14, 18]]) 15 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4624

theorem s_M8_rim_p_4626 : FcLB (evalCNF [[10, 18], [12, 13], [14, 15], [10, 11, 15], [11, 12, 16], [7, 13, 14, 18]]) 12 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2243

theorem s_M8_rim_p_4627 : FcLB (evalCNF [[10, 18], [12, 13], [0, 14, 15], [10, 11, 15], [11, 12, 16], [7, 13, 14, 18]]) 13 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4626

theorem s_M8_rim_p_4628 : FcLB (evalCNF [[12, 13], [0, 14, 15], [9, 10, 18], [10, 11, 15], [11, 12, 16], [7, 13, 14, 18]]) 14 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4627

theorem s_M8_rim_p_4629 : FcLB (evalCNF [[8, 16], [12, 13], [0, 14, 15], [9, 10, 18], [10, 11, 15], [11, 12, 16], [7, 13, 14, 18]]) 15 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4628

theorem s_M8_rim_p_4630 : FcLB (evalCNF [[11, 12], [14, 15], [9, 10, 18], [10, 11, 15], [12, 13, 17], [7, 13, 14, 18]]) 13 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4589

theorem s_M8_rim_p_4631 : FcLB (evalCNF [[14, 15], [9, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17], [7, 13, 14, 18]]) 14 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4630

theorem s_M8_rim_p_4632 : FcLB (evalCNF [[8, 16], [14, 15], [9, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17], [7, 13, 14, 18]]) 15 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4631

theorem s_M8_rim_p_4633 : FcLB (evalCNF [[10, 18], [13, 17], [14, 15], [10, 11, 15], [7, 13, 14, 18]]) 10 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2143

theorem s_M8_rim_p_4634 : FcLB (evalCNF [[13, 17], [14, 15], [9, 10, 18], [10, 11, 15], [7, 13, 14, 18]]) 11 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4633

theorem s_M8_rim_p_4635 : FcLB (evalCNF [[13, 17], [0, 14, 15], [9, 10, 18], [10, 11, 15], [7, 13, 14, 18]]) 12 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4634

theorem s_M8_rim_p_4636 : FcLB (evalCNF [[0, 14, 15], [9, 10, 18], [10, 11, 15], [12, 13, 17], [7, 13, 14, 18]]) 13 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4635

theorem s_M8_rim_p_4637 : FcLB (evalCNF [[16], [0, 14, 15], [9, 10, 18], [10, 11, 15], [12, 13, 17], [7, 13, 14, 18]]) 14 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4636

set_option maxHeartbeats 4000000 in
theorem s_M8_rim_p_4638 : FcLB (evalCNF [[8, 16], [0, 14, 15], [9, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17], [7, 13, 14, 18]]) 17 :=
  have hn : isNormCNF [[8, 16], [0, 14, 15], [9, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17], [7, 13, 14, 18]] = true := rfl
  have hr0_0 : restrictCNF [[8, 16], [0, 14, 15], [9, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17], [7, 13, 14, 18]] 0 false = [[8, 16], [14, 15], [9, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17], [7, 13, 14, 18]] := rfl
  have hr1_0 : restrictCNF [[8, 16], [0, 14, 15], [9, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17], [7, 13, 14, 18]] 0 true = [[8, 16], [9, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17], [7, 13, 14, 18]] := rfl
  have hn1_0 : isNormCNF [[8, 16], [9, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17], [7, 13, 14, 18]] = true := rfl
  have hr0_7 : restrictCNF [[8, 16], [0, 14, 15], [9, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17], [7, 13, 14, 18]] 7 false = [[8, 16], [0, 14, 15], [9, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17], [13, 14, 18]] := rfl
  have hn0_7 : isNormCNF [[8, 16], [0, 14, 15], [9, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17], [13, 14, 18]] = true := rfl
  have hr1_7 : restrictCNF [[8, 16], [0, 14, 15], [9, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17], [7, 13, 14, 18]] 7 true = [[8, 16], [0, 14, 15], [9, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17]] := rfl
  have hn1_7 : isNormCNF [[8, 16], [0, 14, 15], [9, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17]] = true := rfl
  have hr0_8 : restrictCNF [[8, 16], [0, 14, 15], [9, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17], [7, 13, 14, 18]] 8 false = [[16], [0, 14, 15], [9, 10, 18], [10, 11, 15], [12, 13, 17], [7, 13, 14, 18]] := rfl
  have hn0_8 : isNormCNF [[16], [0, 14, 15], [9, 10, 18], [10, 11, 15], [12, 13, 17], [7, 13, 14, 18]] = true := rfl
  have hr1_8 : restrictCNF [[8, 16], [0, 14, 15], [9, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17], [7, 13, 14, 18]] 8 true = [[0, 14, 15], [9, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17], [7, 13, 14, 18]] := rfl
  have hn1_8 : isNormCNF [[0, 14, 15], [9, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17], [7, 13, 14, 18]] = true := rfl
  have hr0_9 : restrictCNF [[8, 16], [0, 14, 15], [9, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17], [7, 13, 14, 18]] 9 false = [[8, 16], [10, 18], [0, 14, 15], [10, 11, 15], [11, 12, 16], [12, 13, 17], [7, 13, 14, 18]] := rfl
  have hn0_9 : isNormCNF [[8, 16], [10, 18], [0, 14, 15], [10, 11, 15], [11, 12, 16], [12, 13, 17], [7, 13, 14, 18]] = true := rfl
  have hr1_9 : restrictCNF [[8, 16], [0, 14, 15], [9, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17], [7, 13, 14, 18]] 9 true = [[8, 16], [0, 14, 15], [10, 11, 15], [11, 12, 16], [12, 13, 17], [7, 13, 14, 18]] := rfl
  have hn1_9 : isNormCNF [[8, 16], [0, 14, 15], [10, 11, 15], [11, 12, 16], [12, 13, 17], [7, 13, 14, 18]] = true := rfl
  have hr0_10 : restrictCNF [[8, 16], [0, 14, 15], [9, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17], [7, 13, 14, 18]] 10 false = [[8, 16], [9, 18], [11, 15], [0, 14, 15], [11, 12, 16], [12, 13, 17], [7, 13, 14, 18]] := rfl
  have hn0_10 : isNormCNF [[8, 16], [9, 18], [11, 15], [0, 14, 15], [11, 12, 16], [12, 13, 17], [7, 13, 14, 18]] = true := rfl
  have hr1_10 : restrictCNF [[8, 16], [0, 14, 15], [9, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17], [7, 13, 14, 18]] 10 true = [[8, 16], [0, 14, 15], [11, 12, 16], [12, 13, 17], [7, 13, 14, 18]] := rfl
  have hn1_10 : isNormCNF [[8, 16], [0, 14, 15], [11, 12, 16], [12, 13, 17], [7, 13, 14, 18]] = true := rfl
  have hr0_11 : restrictCNF [[8, 16], [0, 14, 15], [9, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17], [7, 13, 14, 18]] 11 false = [[8, 16], [10, 15], [12, 16], [0, 14, 15], [9, 10, 18], [12, 13, 17], [7, 13, 14, 18]] := rfl
  have hn0_11 : isNormCNF [[8, 16], [10, 15], [12, 16], [0, 14, 15], [9, 10, 18], [12, 13, 17], [7, 13, 14, 18]] = true := rfl
  have hr1_11 : restrictCNF [[8, 16], [0, 14, 15], [9, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17], [7, 13, 14, 18]] 11 true = [[8, 16], [0, 14, 15], [9, 10, 18], [12, 13, 17], [7, 13, 14, 18]] := rfl
  have hn1_11 : isNormCNF [[8, 16], [0, 14, 15], [9, 10, 18], [12, 13, 17], [7, 13, 14, 18]] = true := rfl
  have hr0_12 : restrictCNF [[8, 16], [0, 14, 15], [9, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17], [7, 13, 14, 18]] 12 false = [[8, 16], [11, 16], [13, 17], [0, 14, 15], [9, 10, 18], [10, 11, 15], [7, 13, 14, 18]] := rfl
  have hn0_12 : isNormCNF [[8, 16], [11, 16], [13, 17], [0, 14, 15], [9, 10, 18], [10, 11, 15], [7, 13, 14, 18]] = true := rfl
  have hr1_12 : restrictCNF [[8, 16], [0, 14, 15], [9, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17], [7, 13, 14, 18]] 12 true = [[8, 16], [0, 14, 15], [9, 10, 18], [10, 11, 15], [7, 13, 14, 18]] := rfl
  have hn1_12 : isNormCNF [[8, 16], [0, 14, 15], [9, 10, 18], [10, 11, 15], [7, 13, 14, 18]] = true := rfl
  have hr0_13 : restrictCNF [[8, 16], [0, 14, 15], [9, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17], [7, 13, 14, 18]] 13 false = [[8, 16], [12, 17], [0, 14, 15], [7, 14, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16]] := rfl
  have hn0_13 : isNormCNF [[8, 16], [12, 17], [0, 14, 15], [7, 14, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16]] = true := rfl
  have hr1_13 : restrictCNF [[8, 16], [0, 14, 15], [9, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17], [7, 13, 14, 18]] 13 true = [[8, 16], [0, 14, 15], [9, 10, 18], [10, 11, 15], [11, 12, 16]] := rfl
  have hn1_13 : isNormCNF [[8, 16], [0, 14, 15], [9, 10, 18], [10, 11, 15], [11, 12, 16]] = true := rfl
  have hr0_14 : restrictCNF [[8, 16], [0, 14, 15], [9, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17], [7, 13, 14, 18]] 14 false = [[0, 15], [8, 16], [7, 13, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17]] := rfl
  have hn0_14 : isNormCNF [[0, 15], [8, 16], [7, 13, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17]] = true := rfl
  have hr1_14 : restrictCNF [[8, 16], [0, 14, 15], [9, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17], [7, 13, 14, 18]] 14 true = [[8, 16], [9, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17]] := rfl
  have hn1_14 : isNormCNF [[8, 16], [9, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17]] = true := rfl
  have hr0_15 : restrictCNF [[8, 16], [0, 14, 15], [9, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17], [7, 13, 14, 18]] 15 false = [[0, 14], [8, 16], [10, 11], [9, 10, 18], [11, 12, 16], [12, 13, 17], [7, 13, 14, 18]] := rfl
  have hn0_15 : isNormCNF [[0, 14], [8, 16], [10, 11], [9, 10, 18], [11, 12, 16], [12, 13, 17], [7, 13, 14, 18]] = true := rfl
  have hr1_15 : restrictCNF [[8, 16], [0, 14, 15], [9, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17], [7, 13, 14, 18]] 15 true = [[8, 16], [9, 10, 18], [11, 12, 16], [12, 13, 17], [7, 13, 14, 18]] := rfl
  have hn1_15 : isNormCNF [[8, 16], [9, 10, 18], [11, 12, 16], [12, 13, 17], [7, 13, 14, 18]] = true := rfl
  have hr0_16 : restrictCNF [[8, 16], [0, 14, 15], [9, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17], [7, 13, 14, 18]] 16 false = [[8], [11, 12], [0, 14, 15], [9, 10, 18], [10, 11, 15], [12, 13, 17], [7, 13, 14, 18]] := rfl
  have hn0_16 : isNormCNF [[8], [11, 12], [0, 14, 15], [9, 10, 18], [10, 11, 15], [12, 13, 17], [7, 13, 14, 18]] = true := rfl
  have hr1_16 : restrictCNF [[8, 16], [0, 14, 15], [9, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17], [7, 13, 14, 18]] 16 true = [[0, 14, 15], [9, 10, 18], [10, 11, 15], [12, 13, 17], [7, 13, 14, 18]] := rfl
  have hn1_16 : isNormCNF [[0, 14, 15], [9, 10, 18], [10, 11, 15], [12, 13, 17], [7, 13, 14, 18]] = true := rfl
  have hr0_17 : restrictCNF [[8, 16], [0, 14, 15], [9, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17], [7, 13, 14, 18]] 17 false = [[8, 16], [12, 13], [0, 14, 15], [9, 10, 18], [10, 11, 15], [11, 12, 16], [7, 13, 14, 18]] := rfl
  have hn0_17 : isNormCNF [[8, 16], [12, 13], [0, 14, 15], [9, 10, 18], [10, 11, 15], [11, 12, 16], [7, 13, 14, 18]] = true := rfl
  have hr1_17 : restrictCNF [[8, 16], [0, 14, 15], [9, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17], [7, 13, 14, 18]] 17 true = [[8, 16], [0, 14, 15], [9, 10, 18], [10, 11, 15], [11, 12, 16], [7, 13, 14, 18]] := rfl
  have hn1_17 : isNormCNF [[8, 16], [0, 14, 15], [9, 10, 18], [10, 11, 15], [11, 12, 16], [7, 13, 14, 18]] = true := rfl
  have hr0_18 : restrictCNF [[8, 16], [0, 14, 15], [9, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17], [7, 13, 14, 18]] 18 false = [[8, 16], [9, 10], [0, 14, 15], [7, 13, 14], [10, 11, 15], [11, 12, 16], [12, 13, 17]] := rfl
  have hn0_18 : isNormCNF [[8, 16], [9, 10], [0, 14, 15], [7, 13, 14], [10, 11, 15], [11, 12, 16], [12, 13, 17]] = true := rfl
  have hr1_18 : restrictCNF [[8, 16], [0, 14, 15], [9, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17], [7, 13, 14, 18]] 18 true = [[8, 16], [0, 14, 15], [10, 11, 15], [11, 12, 16], [12, 13, 17]] := rfl
  have hn1_18 : isNormCNF [[8, 16], [0, 14, 15], [10, 11, 15], [11, 12, 16], [12, 13, 17]] = true := rfl
  cnf_first_gate (vs := [0, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_M8_rim_p_4632) (fg_km1_d2 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_M8_rim_p_4632) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_M8_rim_p_4603) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_M8_rim_p_4603)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_4632) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_4632) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_4603) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_4603)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_4632) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_4632) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_4603) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_4603)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_4632) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_4632) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_4603) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_4603)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4632) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4632) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4603) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4603)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4632) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4632) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4603) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4603)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_4632) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_4632) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_4603) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_4603)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4632) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_M8_rim_p_4632) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4603) (fg_km4 hn hn1_0 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4558)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_0 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4632) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_M8_rim_p_4632) (fg_km1_d2 hn hn0_15 hr1_0 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4603) (fg_km4 hn hn1_0 hr1_0 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4463)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_0 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4632) (fg_km1_d2 hn hn1_16 hr0_0 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4632) (fg_km1_d2 hn hn0_16 hr1_0 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4603) (fg_km1_d2 hn hn1_16 hr1_0 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4603)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_0 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4632) (fg_km1_d2 hn hn1_17 hr0_0 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4632) (fg_km1_d2 hn hn0_17 hr1_0 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4603) (fg_km1_d2 hn hn1_17 hr1_0 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4603)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_0 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4632) (fg_km1_d2 hn hn1_18 hr0_0 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4632) (fg_km1_d2 hn hn0_18 hr1_0 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4603) (fg_km1_d2 hn hn1_18 hr1_0 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4603)) forall_mem_nil)))))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_4637) (fg_km2_d2 hn hn0_7 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_4592) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_4637) (fg_km2_d2 hn hn1_7 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_4592)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_2567) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_4609) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_2567) (fg_km2_d2 hn hn1_7 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_4609)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_4469) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_4625) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_4469) (fg_km1_d2 hn hn1_10 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_4588)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4625) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4625) (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4588) (fg_km1_d2 hn hn1_11 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4588)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4522) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4625) (fg_km2_d2 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4522) (fg_km1_d2 hn hn1_12 hr1_7 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4588)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_4625) (fg_km1_d1 hn hr0_7 rfl (le_of_ble rfl) s_M8_rim_p_4625) (fg_km1_d2 hn hn0_13 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_4588) (fg_km4 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_4581)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4625) (fg_km1_d1 hn hr0_7 rfl (le_of_ble rfl) s_M8_rim_p_4625) (fg_km1_d2 hn hn0_14 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4588) (fg_km4 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4558)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_7 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4625) (fg_km1_d2 hn hn1_15 hr0_7 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4625) (fg_km1_d2 hn hn0_15 hr1_7 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4588) (fg_km1_d2 hn hn1_15 hr1_7 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4588)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_7 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4625) (fg_km1_d2 hn hn1_16 hr0_7 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4625) (fg_km1_d2 hn hn0_16 hr1_7 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4588) (fg_km1_d2 hn hn1_16 hr1_7 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4588)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4629) (fg_km2_d2 hn hn0_7 hr0_7 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4597) (fg_km2_d2 hn hn1_7 hr1_7 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4629) (fg_km2_d2 hn hn1_7 hr1_7 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4597)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4538) (fg_km1_d1 hn hr0_7 rfl (le_of_ble rfl) s_M8_rim_p_4625) (fg_km2_d2 hn hn1_7 hr1_7 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4538) (fg_km4 hn hn1_7 hr1_7 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4538)) forall_mem_nil))))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_4637) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_4637) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_4592) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_4592)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_4637) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_4637) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_4592) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_4592)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4637) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4637) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4592) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4592)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4522) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4637) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4522) (fg_km1_d2 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4592)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_4637) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_4637) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_4592) (fg_km1_d2 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_4592)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4637) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4637) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4592) (fg_km1_d2 hn hn1_14 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4592)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4637) (fg_km1_d2 hn hn1_15 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4637) (fg_km1_d2 hn hn0_15 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4592) (fg_km1_d2 hn hn1_15 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4592)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4637) (fg_km4 hn hn0_8 hr0_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_1791) (fg_km1_d2 hn hn0_16 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4592) (fg_km1_d1 hn hr1_8 rfl (le_of_ble rfl) s_M8_rim_p_4592)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4637) (fg_km1_d2 hn hn1_17 hr0_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4637) (fg_km1_d2 hn hn0_17 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4592) (fg_km1_d2 hn hn1_17 hr1_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4592)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4637) (fg_km1_d2 hn hn1_18 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4637) (fg_km1_d2 hn hn0_18 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4592) (fg_km1_d2 hn hn1_18 hr1_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4592)) forall_mem_nil)))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_4469) (fg_km1_d1 hn hr0_9 rfl (le_of_ble rfl) s_M8_rim_p_2567) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_4469) (fg_km4 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_4469)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2567) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2567) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4609) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4609)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4522) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2567) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4522) (fg_km1_d2 hn hn1_12 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4609)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2567) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2567) (fg_km1_d2 hn hn0_13 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_4609) (fg_km1_d2 hn hn1_13 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_4609)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2567) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2567) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4609) (fg_km1_d2 hn hn1_14 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4609)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2567) (fg_km1_d2 hn hn1_15 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2567) (fg_km1_d2 hn hn0_15 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4609) (fg_km1_d2 hn hn1_15 hr1_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4609)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2567) (fg_km1_d2 hn hn1_16 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2567) (fg_km1_d2 hn hn0_16 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4609) (fg_km1_d2 hn hn1_16 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4609)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4629) (fg_km2_d2 hn hn0_9 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4597) (fg_km2_d2 hn hn1_9 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4629) (fg_km2_d2 hn hn1_9 hr1_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4597)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4538) (fg_km1_d1 hn hr0_9 rfl (le_of_ble rfl) s_M8_rim_p_2567) (fg_km2_d2 hn hn1_9 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4538) (fg_km4 hn hn1_9 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4538)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4469) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4469) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4621) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4469)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4522) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4469) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4522) (fg_km4 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4522)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_4469) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_4469) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_4581) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_4469)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4469) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4469) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4558) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4469)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4469) (fg_km1_d2 hn hn1_15 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4469) (fg_km2_d2 hn hn1_10 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4463) (fg_km3 hn hn1_15 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4469)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4469) (fg_km1_d2 hn hn1_16 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4469) (fg_km2_d2 hn hn1_10 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_1791) (fg_km3 hn hn1_16 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4469)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4469) (fg_km1_d2 hn hn1_17 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4469) (fg_km2_d2 hn hn1_10 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4629) (fg_km2_d2 hn hn1_10 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4597)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4469) (fg_km1_d2 hn hn1_18 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4469) (fg_km2_d2 hn hn1_10 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4538) (fg_km3 hn hn1_18 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4469)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4522) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4621) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4522) (fg_km4 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4522)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_4581) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_4621) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_4581) (fg_km4 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_4581)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4558) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4621) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4558) (fg_km4 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4558)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4463) (fg_km1_d2 hn hn1_15 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4621) (fg_km2_d2 hn hn1_11 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4463) (fg_km4 hn hn1_11 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4463)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_1791) (fg_km1_d2 hn hn1_16 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4621) (fg_km2_d2 hn hn1_11 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_1791) (fg_km4 hn hn1_11 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_1791)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4629) (fg_km2_d2 hn hn0_11 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4597) (fg_km2_d2 hn hn1_11 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4629) (fg_km2_d2 hn hn1_11 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4597)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4538) (fg_km1_d2 hn hn1_18 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4621) (fg_km2_d2 hn hn1_11 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4538) (fg_km4 hn hn1_11 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4538)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_4522) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_4522) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_4581) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_4522)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4522) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4522) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4558) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4522)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4522) (fg_km1_d2 hn hn1_15 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4522) (fg_km2_d2 hn hn1_12 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4463) (fg_km3 hn hn1_15 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4522)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4522) (fg_km1_d2 hn hn1_16 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4522) (fg_km2_d2 hn hn1_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_1791) (fg_km3 hn hn1_16 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4522)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4522) (fg_km1_d2 hn hn1_17 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4522) (fg_km2_d1 hn hr0_17 rfl (le_of_ble rfl) s_M8_rim_p_4629) (fg_km3 hn hn1_17 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4522)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4522) (fg_km1_d2 hn hn1_18 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4522) (fg_km2_d2 hn hn1_12 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4538) (fg_km3 hn hn1_18 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4522)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4581) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4581) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4558) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4581)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4463) (fg_km1_d2 hn hn1_15 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4581) (fg_km2_d2 hn hn1_13 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4463) (fg_km4 hn hn1_13 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4463)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_1791) (fg_km1_d2 hn hn1_16 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4581) (fg_km2_d2 hn hn1_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_1791) (fg_km4 hn hn1_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_1791)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4629) (fg_km2_d2 hn hn0_13 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4597) (fg_km2_d1 hn hr0_17 rfl (le_of_ble rfl) s_M8_rim_p_4629) (fg_km3 hn hn1_17 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4581)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4538) (fg_km1_d2 hn hn1_18 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4581) (fg_km2_d2 hn hn1_13 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4538) (fg_km4 hn hn1_13 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4538)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4463) (fg_km1_d2 hn hn1_15 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4558) (fg_km2_d2 hn hn1_14 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4463) (fg_km4 hn hn1_14 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4463)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_1791) (fg_km1_d2 hn hn1_16 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4558) (fg_km2_d2 hn hn1_14 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_1791) (fg_km4 hn hn1_14 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_1791)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4629) (fg_km2_d2 hn hn0_14 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4597) (fg_km2_d2 hn hn1_14 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4629) (fg_km2_d2 hn hn1_14 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4597)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4538) (fg_km1_d2 hn hn1_18 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4558) (fg_km2_d2 hn hn1_14 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4538) (fg_km4 hn hn1_14 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4538)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4463) (fg_km1_d2 hn hn1_16 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4463) (fg_km2_d2 hn hn1_15 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_1791) (fg_km3 hn hn1_16 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4463)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4629) (fg_km2_d2 hn hn0_15 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4597) (fg_km2_d2 hn hn1_15 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4629) (fg_km2_d2 hn hn1_15 hr1_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4597)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4538) (fg_km1_d2 hn hn1_18 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4463) (fg_km2_d2 hn hn1_15 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4538) (fg_km4 hn hn1_15 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4538)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_16 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4629) (fg_km2_d2 hn hn0_16 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4597) (fg_km2_d2 hn hn1_16 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4629) (fg_km2_d2 hn hn1_16 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4597)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_16 hr0_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4538) (fg_km1_d2 hn hn1_18 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1791) (fg_km2_d2 hn hn1_16 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4538) (fg_km4 hn hn1_16 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4538)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4629) (fg_km1_d2 hn hn1_18 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4629) (fg_km1_d2 hn hn0_18 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4597) (fg_km1_d2 hn hn1_18 hr1_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4597)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rim_p_4639 : FcLB (evalCNF [[8, 16], [0, 14, 15], [10, 11, 15], [11, 12, 16], [12, 13, 17], [3, 9, 10, 18], [7, 13, 14, 18]]) 18 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4638

theorem s_M8_rim_p_4640 : FcLB (evalCNF [[0, 14, 15], [1, 8, 16], [10, 11, 15], [11, 12, 16], [12, 13, 17], [3, 9, 10, 18], [7, 13, 14, 18]]) 19 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4639

theorem s_M8_rim_p_4641 : FcLB (evalCNF [[0, 14, 15], [1, 8, 16], [10, 11, 15], [11, 12, 16], [3, 9, 10, 18], [6, 12, 13, 17], [7, 13, 14, 18]]) 20 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4640

theorem s_M8_rim_p_4642 : FcLB (evalCNF [[13], [8, 16], [8, 17], [12, 16]]) 5 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_130

theorem s_M8_rim_p_4643 : FcLB (evalCNF [[8, 16], [8, 17], [12, 16], [13, 18], [12, 13, 17]]) 7 :=
  cnf_split2 (v := 18) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_4642 s_M8_rim_p_2100

theorem s_M8_rim_p_4644 : FcLB (evalCNF [[8, 17], [12, 16], [13, 18], [1, 8, 16], [12, 13, 17]]) 9 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_4643 s_M8_rim_p_350

theorem s_M8_rim_p_4645 : FcLB (evalCNF [[8, 17], [13, 18], [1, 8, 16], [11, 12, 16], [12, 13, 17]]) 10 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4644

theorem s_M8_rim_p_4646 : FcLB (evalCNF [[15], [8, 17], [13, 18], [1, 8, 16], [11, 12, 16], [12, 13, 17]]) 11 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4645

theorem s_M8_rim_p_4647 : FcLB (evalCNF [[8, 17], [11, 15], [13, 18], [1, 8, 16], [11, 12, 16], [12, 13, 17]]) 11 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4645

theorem s_M8_rim_p_4648 : FcLB (evalCNF [[0, 15], [8, 17], [11, 15], [13, 18], [1, 8, 16], [11, 12, 16], [12, 13, 17]]) 13 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_4646 s_M8_rim_p_4647

theorem s_M8_rim_p_4649 : FcLB (evalCNF [[0, 15], [8, 17], [13, 18], [1, 8, 16], [10, 11, 15], [11, 12, 16], [12, 13, 17]]) 14 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4648

theorem s_M8_rim_p_4650 : FcLB (evalCNF [[0, 15], [13, 18], [1, 8, 16], [8, 9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17]]) 15 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4649

theorem s_M8_rim_p_4651 : FcLB (evalCNF [[8, 16], [8, 17], [12, 16], [13, 14], [12, 13, 17]]) 7 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_4642 s_M8_rim_p_2100

theorem s_M8_rim_p_4652 : FcLB (evalCNF [[8, 17], [12, 16], [13, 14], [1, 8, 16], [12, 13, 17]]) 9 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_4651 s_M8_rim_p_359

theorem s_M8_rim_p_4653 : FcLB (evalCNF [[15], [8, 17], [12, 16], [13, 14], [1, 8, 16], [12, 13, 17]]) 10 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4652

theorem s_M8_rim_p_4654 : FcLB (evalCNF [[8, 17], [12, 16], [13, 14], [14, 15], [1, 8, 16], [12, 13, 17]]) 10 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4652

theorem s_M8_rim_p_4655 : FcLB (evalCNF [[8, 17], [10, 15], [12, 16], [13, 14], [14, 15], [1, 8, 16], [12, 13, 17]]) 12 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_4653 s_M8_rim_p_4654

theorem s_M8_rim_p_4656 : FcLB (evalCNF [[8, 17], [10, 15], [12, 16], [14, 15], [1, 8, 16], [12, 13, 17], [13, 14, 18]]) 13 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4655

theorem s_M8_rim_p_4657 : FcLB (evalCNF [[10, 15], [12, 16], [14, 15], [1, 8, 16], [8, 9, 17], [12, 13, 17], [13, 14, 18]]) 14 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4656

theorem s_M8_rim_p_4658 : FcLB (evalCNF [[10, 15], [12, 16], [0, 14, 15], [1, 8, 16], [8, 9, 17], [12, 13, 17], [13, 14, 18]]) 15 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4657

theorem s_M8_rim_p_4659 : FcLB (evalCNF [[8, 17], [11, 12], [11, 15], [13, 14], [14, 15], [12, 13, 17]]) 9 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1108

theorem s_M8_rim_p_4660 : FcLB (evalCNF [[1, 8], [8, 17], [11, 12], [11, 15], [13, 14], [14, 15], [12, 13, 17]]) 11 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_1109 s_M8_rim_p_4659

theorem s_M8_rim_p_4661 : FcLB (evalCNF [[1, 8], [11, 12], [11, 15], [13, 14], [14, 15], [8, 9, 17], [12, 13, 17]]) 12 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4660

theorem s_M8_rim_p_4662 : FcLB (evalCNF [[1, 8], [11, 12], [11, 15], [13, 14], [0, 14, 15], [8, 9, 17], [12, 13, 17]]) 13 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4661

theorem s_M8_rim_p_4663 : FcLB (evalCNF [[1, 8], [11, 12], [11, 15], [0, 14, 15], [8, 9, 17], [12, 13, 17], [13, 14, 18]]) 14 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4662

theorem s_M8_rim_p_4664 : FcLB (evalCNF [[1, 8], [11, 12], [0, 14, 15], [8, 9, 17], [10, 11, 15], [12, 13, 17], [13, 14, 18]]) 15 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4663

theorem s_M8_rim_p_4665 : FcLB (evalCNF [[13, 14], [13, 17], [14, 15]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_4666 : FcLB (evalCNF [[8], [13, 14], [13, 17], [14, 15]]) 5 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4665

theorem s_M8_rim_p_4667 : FcLB (evalCNF [[8, 17], [13, 14], [13, 17], [14, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_4668 : FcLB (evalCNF [[8, 16], [8, 17], [13, 14], [13, 17], [14, 15]]) 7 :=
  cnf_split2 (v := 16) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_4666 s_M8_rim_p_4667

theorem s_M8_rim_p_4669 : FcLB (evalCNF [[17], [11, 15], [13, 14], [14, 15]]) 5 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1181

theorem s_M8_rim_p_4670 : FcLB (evalCNF [[11, 15], [13, 14], [13, 17], [14, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_4671 : FcLB (evalCNF [[8, 17], [11, 15], [13, 14], [13, 17], [14, 15]]) 7 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_4669 s_M8_rim_p_4670

theorem s_M8_rim_p_4672 : FcLB (evalCNF [[17], [8, 16], [11, 15], [11, 16]]) 5 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2699

theorem s_M8_rim_p_4673 : FcLB (evalCNF [[8, 16], [8, 17], [11, 15], [11, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_4674 : FcLB (evalCNF [[8, 16], [8, 17], [11, 15], [11, 16], [13, 17]]) 7 :=
  cnf_split2 (v := 13) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_4672 s_M8_rim_p_4673

theorem s_M8_rim_p_4675 : FcLB (evalCNF [[8, 16], [11, 15], [11, 16], [13, 14], [14, 15]]) 7 :=
  cnf_split2 (v := 13) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_2743 s_M8_rim_p_2744

theorem s_M8_rim_p_4676 : FcLB (evalCNF [[13], [11, 15], [11, 16], [14, 15]]) 5 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2725

theorem s_M8_rim_p_4677 : FcLB (evalCNF [[8], [13], [11, 15], [11, 16], [14, 15]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4676

theorem s_M8_rim_p_4678 : FcLB (evalCNF [[17], [8, 16], [11, 15], [11, 16]]) 5 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2742

theorem s_M8_rim_p_4679 : FcLB (evalCNF [[14], [17], [8, 16], [11, 15], [11, 16]]) 6 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4678

theorem s_M8_rim_p_4680 : FcLB (evalCNF [[11], [14], [8, 16], [8, 17], [13, 17]]) 6 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2172

theorem s_M8_rim_p_4681 : FcLB (evalCNF [[8], [11], [13, 14], [13, 17], [14, 15]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4493

theorem s_M8_rim_p_4682 : FcLB (evalCNF [[13], [15], [8, 16], [8, 17], [11, 16]]) 6 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_463

theorem s_M8_rim_p_4683 : FcLB (evalCNF [[8, 17], [13, 14], [13, 17]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_4684 : FcLB (evalCNF [[16], [8, 17], [13, 14], [13, 17]]) 5 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4683

theorem s_M8_rim_p_4685 : FcLB (evalCNF [[15], [16], [8, 17], [13, 14], [13, 17]]) 6 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4684

theorem s_M8_rim_p_4686 : FcLB (evalCNF [[8, 16], [8, 17], [11, 15], [11, 16], [13, 14], [13, 17], [14, 15]]) 10 :=
  have hn : isNormCNF [[8, 16], [8, 17], [11, 15], [11, 16], [13, 14], [13, 17], [14, 15]] = true := rfl
  have hr0_8 : restrictCNF [[8, 16], [8, 17], [11, 15], [11, 16], [13, 14], [13, 17], [14, 15]] 8 false = [[16], [17], [11, 15], [13, 14], [14, 15]] := rfl
  have hn0_8 : isNormCNF [[16], [17], [11, 15], [13, 14], [14, 15]] = true := rfl
  have hr1_8 : restrictCNF [[8, 16], [8, 17], [11, 15], [11, 16], [13, 14], [13, 17], [14, 15]] 8 true = [[11, 15], [11, 16], [13, 14], [13, 17], [14, 15]] := rfl
  have hn1_8 : isNormCNF [[11, 15], [11, 16], [13, 14], [13, 17], [14, 15]] = true := rfl
  have hr0_11 : restrictCNF [[8, 16], [8, 17], [11, 15], [11, 16], [13, 14], [13, 17], [14, 15]] 11 false = [[15], [16], [8, 17], [13, 14], [13, 17]] := rfl
  have hn0_11 : isNormCNF [[15], [16], [8, 17], [13, 14], [13, 17]] = true := rfl
  have hr1_11 : restrictCNF [[8, 16], [8, 17], [11, 15], [11, 16], [13, 14], [13, 17], [14, 15]] 11 true = [[8, 16], [8, 17], [13, 14], [13, 17], [14, 15]] := rfl
  have hn1_11 : isNormCNF [[8, 16], [8, 17], [13, 14], [13, 17], [14, 15]] = true := rfl
  have hr0_13 : restrictCNF [[8, 16], [8, 17], [11, 15], [11, 16], [13, 14], [13, 17], [14, 15]] 13 false = [[14], [17], [8, 16], [11, 15], [11, 16]] := rfl
  have hn0_13 : isNormCNF [[14], [17], [8, 16], [11, 15], [11, 16]] = true := rfl
  have hr1_13 : restrictCNF [[8, 16], [8, 17], [11, 15], [11, 16], [13, 14], [13, 17], [14, 15]] 13 true = [[8, 16], [8, 17], [11, 15], [11, 16], [14, 15]] := rfl
  have hn1_13 : isNormCNF [[8, 16], [8, 17], [11, 15], [11, 16], [14, 15]] = true := rfl
  have hr0_14 : restrictCNF [[8, 16], [8, 17], [11, 15], [11, 16], [13, 14], [13, 17], [14, 15]] 14 false = [[13], [15], [8, 16], [8, 17], [11, 16]] := rfl
  have hn0_14 : isNormCNF [[13], [15], [8, 16], [8, 17], [11, 16]] = true := rfl
  have hr1_14 : restrictCNF [[8, 16], [8, 17], [11, 15], [11, 16], [13, 14], [13, 17], [14, 15]] 14 true = [[8, 16], [8, 17], [11, 15], [11, 16], [13, 17]] := rfl
  have hn1_14 : isNormCNF [[8, 16], [8, 17], [11, 15], [11, 16], [13, 17]] = true := rfl
  have hr0_15 : restrictCNF [[8, 16], [8, 17], [11, 15], [11, 16], [13, 14], [13, 17], [14, 15]] 15 false = [[11], [14], [8, 16], [8, 17], [13, 17]] := rfl
  have hn0_15 : isNormCNF [[11], [14], [8, 16], [8, 17], [13, 17]] = true := rfl
  have hr1_15 : restrictCNF [[8, 16], [8, 17], [11, 15], [11, 16], [13, 14], [13, 17], [14, 15]] 15 true = [[8, 16], [8, 17], [11, 16], [13, 14], [13, 17]] := rfl
  have hn1_15 : isNormCNF [[8, 16], [8, 17], [11, 16], [13, 14], [13, 17]] = true := rfl
  have hr0_16 : restrictCNF [[8, 16], [8, 17], [11, 15], [11, 16], [13, 14], [13, 17], [14, 15]] 16 false = [[8], [11], [13, 14], [13, 17], [14, 15]] := rfl
  have hn0_16 : isNormCNF [[8], [11], [13, 14], [13, 17], [14, 15]] = true := rfl
  have hr1_16 : restrictCNF [[8, 16], [8, 17], [11, 15], [11, 16], [13, 14], [13, 17], [14, 15]] 16 true = [[8, 17], [11, 15], [13, 14], [13, 17], [14, 15]] := rfl
  have hr0_17 : restrictCNF [[8, 16], [8, 17], [11, 15], [11, 16], [13, 14], [13, 17], [14, 15]] 17 false = [[8], [13], [11, 15], [11, 16], [14, 15]] := rfl
  have hn0_17 : isNormCNF [[8], [13], [11, 15], [11, 16], [14, 15]] = true := rfl
  have hr1_17 : restrictCNF [[8, 16], [8, 17], [11, 15], [11, 16], [13, 14], [13, 17], [14, 15]] 17 true = [[8, 16], [11, 15], [11, 16], [13, 14], [14, 15]] := rfl
  have hn1_17 : isNormCNF [[8, 16], [11, 15], [11, 16], [13, 14], [14, 15]] = true := rfl
  cnf_first_gate (vs := [8, 11, 13, 14, 15, 16, 17]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4685 rfl (le_of_ble rfl) s_M8_rim_p_4668) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4668) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4495) (fg_km2_d2 hn hn1_8 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4668)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_4679 rfl (le_of_ble rfl) s_M8_rim_p_2748) (fg_km2_d2 hn hn0_8 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2748) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_4495) (fg_km2_d2 hn hn1_8 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2748)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4682 rfl (le_of_ble rfl) s_M8_rim_p_4674) (fg_km2_d2 hn hn0_8 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4674) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4495) (fg_km2_d2 hn hn1_8 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4674)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4680 rfl (le_of_ble rfl) s_M8_rim_p_2190) (fg_km2_d2 hn hn0_8 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2190) (fg_km1_d2 hn hn0_15 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4495) (fg_km2_d2 hn hn1_8 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2190)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4681 rfl (le_of_ble rfl) s_M8_rim_p_4671) (fg_km2_d2 hn hn0_8 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4671) (fg_km1_d2 hn hn0_16 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4495) (fg_km2_d2 hn hn1_8 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4671)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4677 rfl (le_of_ble rfl) s_M8_rim_p_4675) (fg_km2_d2 hn hn0_8 hr0_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4675) (fg_km1_d2 hn hn0_17 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4495) (fg_km2_d2 hn hn1_8 hr1_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4675)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_4679 rfl (le_of_ble rfl) s_M8_rim_p_2748) (fg_km2_d2 hn hn0_11 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2748) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_4668) (fg_km2_d2 hn hn1_11 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2748)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4685 rfl (le_of_ble rfl) s_M8_rim_p_4668) (fg_km2_d2 hn hn0_11 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4674) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4668) (fg_km1_d2 hn hn1_14 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4668)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4680 rfl (le_of_ble rfl) s_M8_rim_p_2190) (fg_km2_d2 hn hn0_11 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2190) (fg_km1_d2 hn hn0_15 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4668) (fg_km2_d2 hn hn1_11 hr1_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2190)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4681 rfl (le_of_ble rfl) s_M8_rim_p_4671) (fg_km2_d2 hn hn0_11 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4671) (fg_km1_d2 hn hn0_16 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4668) (fg_km2_d2 hn hn1_11 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4671)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_11 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4685 rfl (le_of_ble rfl) s_M8_rim_p_4668) (fg_km2_d2 hn hn0_11 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4675) (fg_km1_d2 hn hn0_17 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4668) (fg_km1_d2 hn hn1_17 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4668)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4679 rfl (le_of_ble rfl) s_M8_rim_p_2748) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4674) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2748) (fg_km1_d2 hn hn1_14 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2748)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_13 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4679 rfl (le_of_ble rfl) s_M8_rim_p_2748) (fg_km2_d2 hn hn0_13 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2190) (fg_km1_d2 hn hn0_15 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2748) (fg_km1_d2 hn hn1_15 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2748)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4681 rfl (le_of_ble rfl) s_M8_rim_p_4671) (fg_km2_d2 hn hn0_13 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4671) (fg_km1_d2 hn hn0_16 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2748) (fg_km2_d2 hn hn1_13 hr1_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4671)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_13 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4679 rfl (le_of_ble rfl) s_M8_rim_p_2748) (fg_km2_d2 hn hn0_13 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4675) (fg_km1_d2 hn hn0_17 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2748) (fg_km1_d2 hn hn1_17 hr1_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2748)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_14 hr0_14 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4680 rfl (le_of_ble rfl) s_M8_rim_p_2190) (fg_km2_d2 hn hn0_14 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2190) (fg_km1_d2 hn hn0_15 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4674) (fg_km2_d2 hn hn1_14 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2190)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_14 hr0_14 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4681 rfl (le_of_ble rfl) s_M8_rim_p_4671) (fg_km2_d2 hn hn0_14 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4671) (fg_km1_d2 hn hn0_16 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4674) (fg_km2_d2 hn hn1_14 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4671)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_14 hr0_14 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4677 rfl (le_of_ble rfl) s_M8_rim_p_4675) (fg_km2_d2 hn hn0_14 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4675) (fg_km1_d2 hn hn0_17 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4674) (fg_km2_d2 hn hn1_14 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4675)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_15 hr0_15 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4681 rfl (le_of_ble rfl) s_M8_rim_p_4671) (fg_km2_d2 hn hn0_15 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4671) (fg_km1_d2 hn hn0_16 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2190) (fg_km2_d2 hn hn1_15 hr1_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4671)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_15 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4680 rfl (le_of_ble rfl) s_M8_rim_p_2190) (fg_km2_d2 hn hn0_15 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4675) (fg_km1_d2 hn hn0_17 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2190) (fg_km1_d2 hn hn1_17 hr1_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2190)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_16 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4681 rfl (le_of_ble rfl) s_M8_rim_p_4671) (fg_km2_d2 hn hn0_16 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4675) (fg_km1_d2 hn hn0_17 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4671) (fg_km1_d2 hn hn1_17 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4671)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rim_p_4687 : FcLB (evalCNF [[8, 16], [8, 17], [11, 16], [13, 14], [13, 17], [14, 15], [10, 11, 15]]) 11 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4686

theorem s_M8_rim_p_4688 : FcLB (evalCNF [[8, 16], [8, 17], [11, 16], [13, 14], [13, 17], [0, 14, 15], [10, 11, 15]]) 12 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4687

theorem s_M8_rim_p_4689 : FcLB (evalCNF [[8, 17], [11, 16], [13, 14], [13, 17], [0, 14, 15], [1, 8, 16], [10, 11, 15]]) 13 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4688

theorem s_M8_rim_p_4690 : FcLB (evalCNF [[11, 16], [13, 14], [13, 17], [0, 14, 15], [1, 8, 16], [8, 9, 17], [10, 11, 15]]) 14 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4689

theorem s_M8_rim_p_4691 : FcLB (evalCNF [[11, 16], [13, 17], [0, 14, 15], [1, 8, 16], [8, 9, 17], [10, 11, 15], [13, 14, 18]]) 15 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4690

theorem s_M8_rim_p_4692 : FcLB (evalCNF [[14], [8, 16], [11, 15], [12, 17], [8, 9, 17], [11, 12, 16]]) 10 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2596

theorem s_M8_rim_p_4693 : FcLB (evalCNF [[8, 16], [11, 15], [12, 17], [14, 15], [8, 9, 17], [11, 12, 16]]) 10 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2596

theorem s_M8_rim_p_4694 : FcLB (evalCNF [[8, 16], [11, 15], [12, 17], [14, 15], [14, 18], [8, 9, 17], [11, 12, 16]]) 12 :=
  cnf_split2 (v := 18) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_4692 s_M8_rim_p_4693

theorem s_M8_rim_p_4695 : FcLB (evalCNF [[8, 16], [12, 17], [14, 15], [14, 18], [8, 9, 17], [10, 11, 15], [11, 12, 16]]) 13 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4694

theorem s_M8_rim_p_4696 : FcLB (evalCNF [[12, 17], [14, 15], [14, 18], [1, 8, 16], [8, 9, 17], [10, 11, 15], [11, 12, 16]]) 14 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4695

theorem s_M8_rim_p_4697 : FcLB (evalCNF [[12, 17], [14, 18], [0, 14, 15], [1, 8, 16], [8, 9, 17], [10, 11, 15], [11, 12, 16]]) 15 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4696

theorem s_M8_rim_p_4698 : FcLB (evalCNF [[9, 17], [11, 15], [13, 14], [14, 15], [11, 12, 16], [12, 13, 17]]) 10 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3736

theorem s_M8_rim_p_4699 : FcLB (evalCNF [[1, 16], [9, 17], [11, 15], [13, 14], [14, 15], [11, 12, 16], [12, 13, 17]]) 11 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4698

theorem s_M8_rim_p_4700 : FcLB (evalCNF [[9, 17], [13, 14], [11, 12, 16], [12, 13, 17]]) 8 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3833

theorem s_M8_rim_p_4701 : FcLB (evalCNF [[1, 16], [9, 17], [13, 14], [11, 12, 16], [12, 13, 17]]) 9 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4700

theorem s_M8_rim_p_4702 : FcLB (evalCNF [[9, 17], [13, 14], [11, 12, 16], [12, 13, 17]]) 8 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3769

theorem s_M8_rim_p_4703 : FcLB (evalCNF [[9, 17], [11, 15], [13, 14], [11, 12, 16], [12, 13, 17]]) 9 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4702

theorem s_M8_rim_p_4704 : FcLB (evalCNF [[16], [9, 17], [13, 14], [12, 13, 17]]) 6 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1977

theorem s_M8_rim_p_4705 : FcLB (evalCNF [[1, 16], [9, 17], [13, 14], [12, 13, 17]]) 7 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4704

theorem s_M8_rim_p_4706 : FcLB (evalCNF [[11], [1, 16], [9, 17], [13, 14], [12, 13, 17]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4705

theorem s_M8_rim_p_4707 : FcLB (evalCNF [[15], [9, 17], [13, 14], [12, 13, 17]]) 6 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1977

theorem s_M8_rim_p_4708 : FcLB (evalCNF [[9, 17], [11, 15], [13, 14], [12, 13, 17]]) 7 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4707

theorem s_M8_rim_p_4709 : FcLB (evalCNF [[16], [9, 17], [11, 15], [13, 14], [12, 13, 17]]) 8 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4708

theorem s_M8_rim_p_4710 : FcLB (evalCNF [[11], [9, 17], [13, 14], [12, 13, 17]]) 6 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1248

theorem s_M8_rim_p_4711 : FcLB (evalCNF [[11], [16], [9, 17], [13, 14], [12, 13, 17]]) 7 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4710

theorem s_M8_rim_p_4712 : FcLB (evalCNF [[1, 16], [9, 17], [11, 15], [13, 14], [11, 12, 16], [12, 13, 17]]) 11 :=
  cnf_f1_pair_cc (v1 := 15) (v2 := 1) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_4701 s_M8_rim_p_4703 s_M8_rim_p_4706 s_M8_rim_p_4709 s_M8_rim_p_4711

theorem s_M8_rim_p_4713 : FcLB (evalCNF [[1, 16], [9, 17], [11, 15], [13, 14], [0, 14, 15], [11, 12, 16], [12, 13, 17]]) 13 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_4699 s_M8_rim_p_4712

theorem s_M8_rim_p_4714 : FcLB (evalCNF [[1, 16], [9, 17], [13, 14], [0, 14, 15], [10, 11, 15], [11, 12, 16], [12, 13, 17]]) 14 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4713

theorem s_M8_rim_p_4715 : FcLB (evalCNF [[1, 16], [9, 17], [0, 14, 15], [10, 11, 15], [11, 12, 16], [12, 13, 17], [13, 14, 18]]) 15 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4714

theorem s_M8_rim_p_4716 : FcLB (evalCNF [[8, 16], [10, 11], [8, 9, 17], [11, 12, 16], [12, 13, 17]]) 10 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_526

theorem s_M8_rim_p_4717 : FcLB (evalCNF [[14], [8, 16], [10, 11], [8, 9, 17], [11, 12, 16], [12, 13, 17]]) 11 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4716

theorem s_M8_rim_p_4718 : FcLB (evalCNF [[8, 16], [10, 11], [13, 14], [8, 9, 17], [11, 12, 16], [12, 13, 17]]) 11 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4716

theorem s_M8_rim_p_4719 : FcLB (evalCNF [[0, 14], [8, 16], [10, 11], [13, 14], [8, 9, 17], [11, 12, 16], [12, 13, 17]]) 13 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_4717 s_M8_rim_p_4718

theorem s_M8_rim_p_4720 : FcLB (evalCNF [[0, 14], [8, 16], [10, 11], [8, 9, 17], [11, 12, 16], [12, 13, 17], [13, 14, 18]]) 14 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4719

theorem s_M8_rim_p_4721 : FcLB (evalCNF [[0, 14], [10, 11], [1, 8, 16], [8, 9, 17], [11, 12, 16], [12, 13, 17], [13, 14, 18]]) 15 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4720

theorem s_M8_rim_p_4722 : FcLB (evalCNF [[8, 17], [12, 16], [13, 14], [1, 8, 16], [12, 13, 17]]) 9 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_2223 s_M8_rim_p_3729

theorem s_M8_rim_p_4723 : FcLB (evalCNF [[12, 16], [13, 14], [1, 8, 16], [8, 9, 17], [12, 13, 17]]) 10 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4722

theorem s_M8_rim_p_4724 : FcLB (evalCNF [[13, 14], [1, 8, 16], [8, 9, 17], [11, 12, 16], [12, 13, 17]]) 11 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4723

theorem s_M8_rim_p_4725 : FcLB (evalCNF [[1, 8, 16], [8, 9, 17], [11, 12, 16], [12, 13, 17], [13, 14, 18]]) 12 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4724

theorem s_M8_rim_p_4726 : FcLB (evalCNF [[0, 14], [1, 8, 16], [8, 9, 17], [11, 12, 16], [12, 13, 17], [13, 14, 18]]) 13 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4725

theorem s_M8_rim_p_4727 : FcLB (evalCNF [[0, 14, 15], [1, 8, 16], [8, 9, 17], [11, 12, 16], [12, 13, 17], [13, 14, 18]]) 14 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4726

theorem s_M8_rim_p_4728 : FcLB (evalCNF [[1, 8, 16], [8, 9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17]]) 12 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2835

theorem s_M8_rim_p_4729 : FcLB (evalCNF [[14, 15], [1, 8, 16], [8, 9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17]]) 13 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4728

theorem s_M8_rim_p_4730 : FcLB (evalCNF [[0, 14, 15], [1, 8, 16], [8, 9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4729

theorem s_M8_rim_p_4731 : FcLB (evalCNF [[11, 15], [13, 14], [1, 8, 16], [8, 9, 17], [11, 12, 16], [12, 13, 17]]) 12 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4724

theorem s_M8_rim_p_4732 : FcLB (evalCNF [[11, 15], [1, 8, 16], [8, 9, 17], [11, 12, 16], [12, 13, 17], [13, 14, 18]]) 13 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4731

theorem s_M8_rim_p_4733 : FcLB (evalCNF [[1, 8, 16], [8, 9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17], [13, 14, 18]]) 14 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4732

theorem s_M8_rim_p_4734 : FcLB (evalCNF [[11, 12], [11, 15], [12, 13], [0, 14, 15], [13, 14, 18]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2587

theorem s_M8_rim_p_4735 : FcLB (evalCNF [[11, 15], [12, 13], [0, 14, 15], [11, 12, 16], [13, 14, 18]]) 10 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4734

theorem s_M8_rim_p_4736 : FcLB (evalCNF [[12, 13], [0, 14, 15], [10, 11, 15], [11, 12, 16], [13, 14, 18]]) 11 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4735

theorem s_M8_rim_p_4737 : FcLB (evalCNF [[0, 14, 15], [10, 11, 15], [11, 12, 16], [12, 13, 17], [13, 14, 18]]) 12 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4736

theorem s_M8_rim_p_4738 : FcLB (evalCNF [[1, 16], [0, 14, 15], [10, 11, 15], [11, 12, 16], [12, 13, 17], [13, 14, 18]]) 13 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4737

theorem s_M8_rim_p_4739 : FcLB (evalCNF [[0, 14, 15], [1, 8, 16], [10, 11, 15], [11, 12, 16], [12, 13, 17], [13, 14, 18]]) 14 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4738

theorem s_M8_rim_p_4740 : FcLB (evalCNF [[11, 12], [11, 15], [12, 13], [13, 14], [14, 15]]) 7 :=
  have hn : isNormCNF [[11, 12], [11, 15], [12, 13], [13, 14], [14, 15]] = true := rfl
  have hr0_11 : restrictCNF [[11, 12], [11, 15], [12, 13], [13, 14], [14, 15]] 11 false = [[12], [15], [13, 14]] := rfl
  have hn0_11 : isNormCNF [[12], [15], [13, 14]] = true := rfl
  have hr1_11 : restrictCNF [[11, 12], [11, 15], [12, 13], [13, 14], [14, 15]] 11 true = [[12, 13], [13, 14], [14, 15]] := rfl
  have hr0_12 : restrictCNF [[11, 12], [11, 15], [12, 13], [13, 14], [14, 15]] 12 false = [[11], [13], [14, 15]] := rfl
  have hn0_12 : isNormCNF [[11], [13], [14, 15]] = true := rfl
  have hr1_12 : restrictCNF [[11, 12], [11, 15], [12, 13], [13, 14], [14, 15]] 12 true = [[11, 15], [13, 14], [14, 15]] := rfl
  have hn1_12 : isNormCNF [[11, 15], [13, 14], [14, 15]] = true := rfl
  have hr0_13 : restrictCNF [[11, 12], [11, 15], [12, 13], [13, 14], [14, 15]] 13 false = [[12], [14], [11, 15]] := rfl
  have hn0_13 : isNormCNF [[12], [14], [11, 15]] = true := rfl
  have hr1_13 : restrictCNF [[11, 12], [11, 15], [12, 13], [13, 14], [14, 15]] 13 true = [[11, 12], [11, 15], [14, 15]] := rfl
  have hn1_13 : isNormCNF [[11, 12], [11, 15], [14, 15]] = true := rfl
  have hr0_14 : restrictCNF [[11, 12], [11, 15], [12, 13], [13, 14], [14, 15]] 14 false = [[13], [15], [11, 12]] := rfl
  have hn0_14 : isNormCNF [[13], [15], [11, 12]] = true := rfl
  have hr1_14 : restrictCNF [[11, 12], [11, 15], [12, 13], [13, 14], [14, 15]] 14 true = [[11, 12], [11, 15], [12, 13]] := rfl
  have hn1_14 : isNormCNF [[11, 12], [11, 15], [12, 13]] = true := rfl
  have hr0_15 : restrictCNF [[11, 12], [11, 15], [12, 13], [13, 14], [14, 15]] 15 false = [[11], [14], [12, 13]] := rfl
  have hn0_15 : isNormCNF [[11], [14], [12, 13]] = true := rfl
  have hr1_15 : restrictCNF [[11, 12], [11, 15], [12, 13], [13, 14], [14, 15]] 15 true = [[11, 12], [12, 13], [13, 14]] := rfl
  have hn1_15 : isNormCNF [[11, 12], [12, 13], [13, 14]] = true := rfl
  cnf_first_gate (vs := [11, 12, 13, 14, 15]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1016 rfl (le_of_ble rfl) s_M8_rim_p_25) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1013) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_25) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_25)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1016 rfl (le_of_ble rfl) s_M8_rim_p_25) (fg_km2_d2 hn hn0_11 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_943) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_25) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_25)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1016 rfl (le_of_ble rfl) s_M8_rim_p_25) (fg_km2_d2 hn hn0_11 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1264) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_25) (fg_km1_d2 hn hn1_14 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_25)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_11 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1016 rfl (le_of_ble rfl) s_M8_rim_p_25) (fg_km2_d2 hn hn0_11 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1012) (fg_km1_d2 hn hn0_15 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_25) (fg_km1_d2 hn hn1_15 hr1_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_25)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1019 rfl (le_of_ble rfl) s_M8_rim_p_1013) (fg_km2_d2 hn hn0_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_943) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1013) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1013)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1269 rfl (le_of_ble rfl) s_M8_rim_p_1264) (fg_km2_d2 hn hn0_12 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1264) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1013) (fg_km2_d2 hn hn1_12 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1264)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_12 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1019 rfl (le_of_ble rfl) s_M8_rim_p_1013) (fg_km2_d2 hn hn0_12 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1012) (fg_km1_d2 hn hn0_15 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1013) (fg_km1_d2 hn hn1_15 hr1_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1013)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1269 rfl (le_of_ble rfl) s_M8_rim_p_1264) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1264) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_943) (fg_km2_d2 hn hn1_13 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1264)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_13 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1268 rfl (le_of_ble rfl) s_M8_rim_p_943) (fg_km2_d2 hn hn0_13 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1012) (fg_km1_d2 hn hn0_15 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_943) (fg_km1_d2 hn hn1_15 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_943)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_14 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1269 rfl (le_of_ble rfl) s_M8_rim_p_1264) (fg_km2_d2 hn hn0_14 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1012) (fg_km1_d2 hn hn0_15 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1264) (fg_km1_d2 hn hn1_15 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1264)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_M8_rim_p_4741 : FcLB (evalCNF [[11, 12], [11, 15], [12, 13], [13, 14], [0, 14, 15]]) 8 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4740

theorem s_M8_rim_p_4742 : FcLB (evalCNF [[11, 12], [12, 13], [13, 14], [0, 14, 15], [10, 11, 15]]) 9 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4741

theorem s_M8_rim_p_4743 : FcLB (evalCNF [[11, 12], [13, 14], [0, 14, 15], [10, 11, 15], [12, 13, 17]]) 10 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4742

theorem s_M8_rim_p_4744 : FcLB (evalCNF [[13, 14], [0, 14, 15], [10, 11, 15], [11, 12, 16], [12, 13, 17]]) 11 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4743

theorem s_M8_rim_p_4745 : FcLB (evalCNF [[0, 14, 15], [10, 11, 15], [11, 12, 16], [12, 13, 17], [13, 14, 18]]) 12 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4744

theorem s_M8_rim_p_4746 : FcLB (evalCNF [[9, 17], [0, 14, 15], [10, 11, 15], [11, 12, 16], [12, 13, 17], [13, 14, 18]]) 13 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4745

theorem s_M8_rim_p_4747 : FcLB (evalCNF [[0, 14, 15], [8, 9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17], [13, 14, 18]]) 14 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4746

theorem s_M8_rim_p_4748 : FcLB (evalCNF [[8], [11, 15], [12, 13], [13, 14], [14, 15], [11, 12, 16]]) 9 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2250

theorem s_M8_rim_p_4749 : FcLB (evalCNF [[8, 16], [11, 15], [12, 13], [13, 14], [14, 15], [11, 12, 16]]) 9 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2250

end FcKernel.Certs
