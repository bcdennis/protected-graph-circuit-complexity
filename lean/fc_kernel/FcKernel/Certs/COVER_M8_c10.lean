import FcKernel.CertHelpers
import FcKernel.Certs.COVER_M8_c0
import FcKernel.Certs.COVER_M8_c1
import FcKernel.Certs.COVER_M8_c2
import FcKernel.Certs.COVER_M8_c3
import FcKernel.Certs.COVER_M8_c4
import FcKernel.Certs.COVER_M8_c5
import FcKernel.Certs.COVER_M8_c6
import FcKernel.Certs.COVER_M8_c7
import FcKernel.Certs.COVER_M8_c8
import FcKernel.Certs.COVER_M8_c9

namespace FcKernel.Certs

theorem s_COVER_M8_2500 : FcLB (evalCNF [[0, 1], [1, 2], [2, 3], [4, 5], [5, 6], [6, 7], [0, 7, 8], [3, 4, 8]]) 12 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2499

set_option maxHeartbeats 4000000 in
theorem s_COVER_M8_2501 : FcLB (evalCNF [[1, 2], [2, 3], [5, 6], [6, 7], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]]) 14 :=
  have hn : isNormCNF [[1, 2], [2, 3], [5, 6], [6, 7], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]] = true := rfl
  have hr0_0 : restrictCNF [[1, 2], [2, 3], [5, 6], [6, 7], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]] 0 false = [[1, 2], [1, 9], [2, 3], [5, 6], [6, 7], [7, 8], [3, 4, 8], [4, 5, 9]] := rfl
  have hn0_0 : isNormCNF [[1, 2], [1, 9], [2, 3], [5, 6], [6, 7], [7, 8], [3, 4, 8], [4, 5, 9]] = true := rfl
  have hr1_0 : restrictCNF [[1, 2], [2, 3], [5, 6], [6, 7], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]] 0 true = [[1, 2], [2, 3], [5, 6], [6, 7], [3, 4, 8], [4, 5, 9]] := rfl
  have hn1_0 : isNormCNF [[1, 2], [2, 3], [5, 6], [6, 7], [3, 4, 8], [4, 5, 9]] = true := rfl
  have hr0_1 : restrictCNF [[1, 2], [2, 3], [5, 6], [6, 7], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]] 1 false = [[2], [0, 9], [5, 6], [6, 7], [0, 7, 8], [3, 4, 8], [4, 5, 9]] := rfl
  have hn0_1 : isNormCNF [[2], [0, 9], [5, 6], [6, 7], [0, 7, 8], [3, 4, 8], [4, 5, 9]] = true := rfl
  have hr1_1 : restrictCNF [[1, 2], [2, 3], [5, 6], [6, 7], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]] 1 true = [[2, 3], [5, 6], [6, 7], [0, 7, 8], [3, 4, 8], [4, 5, 9]] := rfl
  have hn1_1 : isNormCNF [[2, 3], [5, 6], [6, 7], [0, 7, 8], [3, 4, 8], [4, 5, 9]] = true := rfl
  have hr0_2 : restrictCNF [[1, 2], [2, 3], [5, 6], [6, 7], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]] 2 false = [[1], [3], [5, 6], [6, 7], [0, 7, 8], [4, 5, 9]] := rfl
  have hn0_2 : isNormCNF [[1], [3], [5, 6], [6, 7], [0, 7, 8], [4, 5, 9]] = true := rfl
  have hr1_2 : restrictCNF [[1, 2], [2, 3], [5, 6], [6, 7], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]] 2 true = [[5, 6], [6, 7], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]] := rfl
  have hn1_2 : isNormCNF [[5, 6], [6, 7], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]] = true := rfl
  have hr0_3 : restrictCNF [[1, 2], [2, 3], [5, 6], [6, 7], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]] 3 false = [[2], [4, 8], [5, 6], [6, 7], [0, 1, 9], [0, 7, 8], [4, 5, 9]] := rfl
  have hn0_3 : isNormCNF [[2], [4, 8], [5, 6], [6, 7], [0, 1, 9], [0, 7, 8], [4, 5, 9]] = true := rfl
  have hr1_3 : restrictCNF [[1, 2], [2, 3], [5, 6], [6, 7], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]] 3 true = [[1, 2], [5, 6], [6, 7], [0, 1, 9], [0, 7, 8], [4, 5, 9]] := rfl
  have hn1_3 : isNormCNF [[1, 2], [5, 6], [6, 7], [0, 1, 9], [0, 7, 8], [4, 5, 9]] = true := rfl
  have hr0_4 : restrictCNF [[1, 2], [2, 3], [5, 6], [6, 7], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]] 4 false = [[1, 2], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [0, 1, 9], [0, 7, 8]] := rfl
  have hn0_4 : isNormCNF [[1, 2], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [0, 1, 9], [0, 7, 8]] = true := rfl
  have hr1_4 : restrictCNF [[1, 2], [2, 3], [5, 6], [6, 7], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]] 4 true = [[1, 2], [2, 3], [5, 6], [6, 7], [0, 1, 9], [0, 7, 8]] := rfl
  have hn1_4 : isNormCNF [[1, 2], [2, 3], [5, 6], [6, 7], [0, 1, 9], [0, 7, 8]] = true := rfl
  have hr0_5 : restrictCNF [[1, 2], [2, 3], [5, 6], [6, 7], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]] 5 false = [[6], [1, 2], [2, 3], [4, 9], [0, 1, 9], [0, 7, 8], [3, 4, 8]] := rfl
  have hn0_5 : isNormCNF [[6], [1, 2], [2, 3], [4, 9], [0, 1, 9], [0, 7, 8], [3, 4, 8]] = true := rfl
  have hr1_5 : restrictCNF [[1, 2], [2, 3], [5, 6], [6, 7], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]] 5 true = [[1, 2], [2, 3], [6, 7], [0, 1, 9], [0, 7, 8], [3, 4, 8]] := rfl
  have hn1_5 : isNormCNF [[1, 2], [2, 3], [6, 7], [0, 1, 9], [0, 7, 8], [3, 4, 8]] = true := rfl
  have hr0_6 : restrictCNF [[1, 2], [2, 3], [5, 6], [6, 7], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]] 6 false = [[5], [7], [1, 2], [2, 3], [0, 1, 9], [3, 4, 8]] := rfl
  have hn0_6 : isNormCNF [[5], [7], [1, 2], [2, 3], [0, 1, 9], [3, 4, 8]] = true := rfl
  have hr1_6 : restrictCNF [[1, 2], [2, 3], [5, 6], [6, 7], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]] 6 true = [[1, 2], [2, 3], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]] := rfl
  have hn1_6 : isNormCNF [[1, 2], [2, 3], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]] = true := rfl
  have hr0_7 : restrictCNF [[1, 2], [2, 3], [5, 6], [6, 7], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]] 7 false = [[6], [0, 8], [1, 2], [2, 3], [0, 1, 9], [3, 4, 8], [4, 5, 9]] := rfl
  have hr1_7 : restrictCNF [[1, 2], [2, 3], [5, 6], [6, 7], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]] 7 true = [[1, 2], [2, 3], [5, 6], [0, 1, 9], [3, 4, 8], [4, 5, 9]] := rfl
  have hr0_8 : restrictCNF [[1, 2], [2, 3], [5, 6], [6, 7], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]] 8 false = [[0, 7], [1, 2], [2, 3], [3, 4], [5, 6], [6, 7], [0, 1, 9], [4, 5, 9]] := rfl
  have hn0_8 : isNormCNF [[0, 7], [1, 2], [2, 3], [3, 4], [5, 6], [6, 7], [0, 1, 9], [4, 5, 9]] = true := rfl
  have hr1_8 : restrictCNF [[1, 2], [2, 3], [5, 6], [6, 7], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]] 8 true = [[1, 2], [2, 3], [5, 6], [6, 7], [0, 1, 9], [4, 5, 9]] := rfl
  have hn1_8 : isNormCNF [[1, 2], [2, 3], [5, 6], [6, 7], [0, 1, 9], [4, 5, 9]] = true := rfl
  have hr0_9 : restrictCNF [[1, 2], [2, 3], [5, 6], [6, 7], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]] 9 false = [[0, 1], [1, 2], [2, 3], [4, 5], [5, 6], [6, 7], [0, 7, 8], [3, 4, 8]] := rfl
  have hn0_9 : isNormCNF [[0, 1], [1, 2], [2, 3], [4, 5], [5, 6], [6, 7], [0, 7, 8], [3, 4, 8]] = true := rfl
  have hr1_9 : restrictCNF [[1, 2], [2, 3], [5, 6], [6, 7], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]] 9 true = [[1, 2], [2, 3], [5, 6], [6, 7], [0, 7, 8], [3, 4, 8]] := rfl
  have hn1_9 : isNormCNF [[1, 2], [2, 3], [5, 6], [6, 7], [0, 7, 8], [3, 4, 8]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_1447) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_1447) (fg_km2_d2 hn hn1_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_2497) (fg_km2_d2 hn hn1_0 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_2477)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1447) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1447) (fg_km3 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1447) (fg_km2_d2 hn hn1_0 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2489)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1447) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1447) (fg_km2_d2 hn hn1_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2498) (fg_km2_d2 hn hn1_0 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2486)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1447) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1447) (fg_km2_d2 hn hn1_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_486) (fg_km3 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1447)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1447) (fg_km1_d2 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1447) (fg_km2_d2 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1679) (fg_km2_d2 hn hn1_0 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2481)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1447) (fg_km1_d2 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1447) (fg_km3 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1447) (fg_km2_d2 hn hn1_0 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2487)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1644) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2479) (fg_km2_d2 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1644) (fg_km2_d2 hn hn1_0 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2479)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1447) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1447) (fg_km2_d2 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2495) (fg_km3 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1447)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1447) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1447) (fg_km2_d2 hn hn1_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2500) (fg_km3 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1447)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2497) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2497) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2477) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2477)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2497) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2497) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2477) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2477)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2497) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2497) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2477) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2477)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2497) (fg_km1_d2 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2497) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2477) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2477)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2497) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2497) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2477) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2477)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1644) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2479) (fg_km2_d2 hn hn1_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1644) (fg_km2_d2 hn hn1_1 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2479)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2495) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2497) (fg_km2_d2 hn hn1_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2495) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2477)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2497) (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2497) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2477) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2477)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2498) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2486) (fg_km2_d2 hn hn1_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2498) (fg_km2_d2 hn hn1_2 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2486)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_486) (fg_km4 hn hn0_2 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_486) (fg_km2_d2 hn hn1_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_486) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2489)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1679) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2481) (fg_km2_d2 hn hn1_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1679) (fg_km2_d2 hn hn1_2 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2481)) (forall_mem_cons (forall_bool2 (fg_km4 hn hn0_2 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2487) (fg_km2_d2 hn hn0_2 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2487) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2489) (fg_km2_d2 hn hn1_2 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2487)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1644) (fg_km2_d2 hn hn0_2 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2479) (fg_km2_d2 hn hn1_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1644) (fg_km2_d2 hn hn1_2 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2479)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2495) (fg_km4 hn hn0_2 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2495) (fg_km2_d2 hn hn1_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2495) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2489)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2500) (fg_km3 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2489) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2489) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2489)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_486) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2498) (fg_km2_d2 hn hn1_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_486) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2486)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1679) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2481) (fg_km2_d2 hn hn1_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1679) (fg_km2_d2 hn hn1_3 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2481)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2498) (fg_km2_d2 hn hn0_3 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2487) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2486) (fg_km2_d2 hn hn1_3 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2487)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1644) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2479) (fg_km2_d2 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1644) (fg_km2_d2 hn hn1_3 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2479)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2495) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2498) (fg_km2_d2 hn hn1_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2495) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2486)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2498) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2498) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2486) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2486)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_486) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_486) (fg_km2_d2 hn hn1_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1679) (fg_km2_d2 hn hn1_4 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2481)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_486) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_486) (fg_km3 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_486) (fg_km2_d2 hn hn1_4 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2487)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1644) (fg_km2_d2 hn hn0_4 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2479) (fg_km2_d2 hn hn1_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1644) (fg_km2_d2 hn hn1_4 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2479)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2495) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_486) (fg_km2_d2 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2495) (fg_km4 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2495)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_486) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_486) (fg_km2_d2 hn hn1_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2500) (fg_km3 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_486)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1679) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1679) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2481) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2481)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1644) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2479) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1644) (fg_km2_d2 hn hn1_5 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2479)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2495) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1679) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2495) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2481)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1679) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1679) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2481) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2481)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1644) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2479) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1644) (fg_km2_d2 hn hn1_6 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2479)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2495) (fg_km4 hn hn0_6 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2495) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2495) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2487)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2500) (fg_km3 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2487) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2487) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2487)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1644) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1644) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2479) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2479)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1644) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1644) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2479) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2479)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2495) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2495) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2500) (fg_km3 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2495)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_2502 : FcLB (evalCNF [[1, 2], [1, 9], [2, 3], [3, 4], [4, 9]]) 7 :=
  have hn : isNormCNF [[1, 2], [1, 9], [2, 3], [3, 4], [4, 9]] = true := rfl
  have hr0_1 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 4], [4, 9]] 1 false = [[2], [9], [3, 4]] := rfl
  have hn0_1 : isNormCNF [[2], [9], [3, 4]] = true := rfl
  have hr1_1 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 4], [4, 9]] 1 true = [[2, 3], [3, 4], [4, 9]] := rfl
  have hn1_1 : isNormCNF [[2, 3], [3, 4], [4, 9]] = true := rfl
  have hr0_2 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 4], [4, 9]] 2 false = [[1], [3], [4, 9]] := rfl
  have hn0_2 : isNormCNF [[1], [3], [4, 9]] = true := rfl
  have hr1_2 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 4], [4, 9]] 2 true = [[1, 9], [3, 4], [4, 9]] := rfl
  have hn1_2 : isNormCNF [[1, 9], [3, 4], [4, 9]] = true := rfl
  have hr0_3 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 4], [4, 9]] 3 false = [[2], [4], [1, 9]] := rfl
  have hn0_3 : isNormCNF [[2], [4], [1, 9]] = true := rfl
  have hr1_3 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 4], [4, 9]] 3 true = [[1, 2], [1, 9], [4, 9]] := rfl
  have hn1_3 : isNormCNF [[1, 2], [1, 9], [4, 9]] = true := rfl
  have hr0_4 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 4], [4, 9]] 4 false = [[3], [9], [1, 2]] := rfl
  have hn0_4 : isNormCNF [[3], [9], [1, 2]] = true := rfl
  have hr1_4 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 4], [4, 9]] 4 true = [[1, 2], [1, 9], [2, 3]] := rfl
  have hn1_4 : isNormCNF [[1, 2], [1, 9], [2, 3]] = true := rfl
  have hr0_9 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 4], [4, 9]] 9 false = [[1], [4], [2, 3]] := rfl
  have hn0_9 : isNormCNF [[1], [4], [2, 3]] = true := rfl
  have hr1_9 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 4], [4, 9]] 9 true = [[1, 2], [2, 3], [3, 4]] := rfl
  cnf_first_gate (vs := [1, 2, 3, 4, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_2 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1436 rfl (le_of_ble rfl) s_COVER_M8_1430) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1430) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1407) (fg_km2_d2 hn hn1_1 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1430)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_3 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1435 rfl (le_of_ble rfl) s_COVER_M8_1431) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1431) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1407) (fg_km2_d2 hn hn1_1 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1431)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_4 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1416 rfl (le_of_ble rfl) s_COVER_M8_464) (fg_km2_d2 hn hn0_1 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_464) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1407) (fg_km2_d2 hn hn1_1 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_464)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1417 rfl (le_of_ble rfl) s_COVER_M8_1405) (fg_km2_d2 hn hn0_1 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1405) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1407) (fg_km2_d2 hn hn1_1 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1405)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1436 rfl (le_of_ble rfl) s_COVER_M8_1430) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1431) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1430) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1430)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1436 rfl (le_of_ble rfl) s_COVER_M8_1430) (fg_km2_d2 hn hn0_2 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_464) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1430) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1430)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1417 rfl (le_of_ble rfl) s_COVER_M8_1405) (fg_km2_d2 hn hn0_2 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1405) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1430) (fg_km2_d2 hn hn1_2 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1405)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_4 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1416 rfl (le_of_ble rfl) s_COVER_M8_464) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_464) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1431) (fg_km2_d2 hn hn1_3 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_464)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1417 rfl (le_of_ble rfl) s_COVER_M8_1405) (fg_km2_d2 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1405) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1431) (fg_km2_d2 hn hn1_3 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1405)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1417 rfl (le_of_ble rfl) s_COVER_M8_1405) (fg_km2_d2 hn hn0_4 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1405) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_464) (fg_km2_d2 hn hn1_4 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1405)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_COVER_M8_2503 : FcLB (evalCNF [[1, 9], [2, 3], [3, 4], [4, 9], [1, 2, 10]]) 8 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2502

theorem s_COVER_M8_2504 : FcLB (evalCNF [[2, 3], [3, 4], [4, 9], [0, 1, 9], [1, 2, 10]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2503

theorem s_COVER_M8_2505 : FcLB (evalCNF [[2, 3], [4, 9], [0, 1, 9], [1, 2, 10], [3, 4, 8]]) 10 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2504

theorem s_COVER_M8_2506 : FcLB (evalCNF [[2, 3], [4, 9], [6, 10], [0, 1, 9], [1, 2, 10], [3, 4, 8]]) 11 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2505

theorem s_COVER_M8_2507 : FcLB (evalCNF [[2, 3], [7, 8], [3, 4, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_2508 : FcLB (evalCNF [[3], [7, 8]]) 2 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1452

theorem s_COVER_M8_2509 : FcLB (evalCNF [[2, 3], [7, 8]]) 3 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2508

theorem s_COVER_M8_2510 : FcLB (evalCNF [[4], [2, 3], [7, 8]]) 4 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2509

theorem s_COVER_M8_2511 : FcLB (evalCNF [[2, 3], [4, 9], [7, 8], [3, 4, 8]]) 7 :=
  cnf_f1_pair_cc (v1 := 9) (v2 := 7) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_2507 s_COVER_M8_1371 s_COVER_M8_2510 s_COVER_M8_1377 s_COVER_M8_1378

theorem s_COVER_M8_2512 : FcLB (evalCNF [[6], [2, 3], [4, 9], [7, 8], [3, 4, 8]]) 8 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2511

theorem s_COVER_M8_2513 : FcLB (evalCNF [[2, 3], [4, 9], [6, 7], [7, 8], [3, 4, 8]]) 8 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2511

theorem s_COVER_M8_2514 : FcLB (evalCNF [[2, 3], [4, 9], [6, 7], [6, 10], [7, 8], [3, 4, 8]]) 10 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_2512 s_COVER_M8_2513

theorem s_COVER_M8_2515 : FcLB (evalCNF [[2, 3], [4, 9], [6, 7], [6, 10], [0, 7, 8], [3, 4, 8]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2514

theorem s_COVER_M8_2516 : FcLB (evalCNF [[3], [0, 8], [0, 9], [4, 9]]) 5 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1827

theorem s_COVER_M8_2517 : FcLB (evalCNF [[0, 8], [0, 9], [2, 3], [4, 9], [3, 4, 8]]) 7 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_2516 s_COVER_M8_1385

theorem s_COVER_M8_2518 : FcLB (evalCNF [[0, 8], [2, 3], [4, 9], [0, 1, 9], [3, 4, 8]]) 9 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_2517 s_COVER_M8_1710

theorem s_COVER_M8_2519 : FcLB (evalCNF [[0, 8], [2, 3], [4, 9], [0, 1, 9], [1, 2, 10], [3, 4, 8]]) 11 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_1404 s_COVER_M8_2518

theorem s_COVER_M8_2520 : FcLB (evalCNF [[2, 3], [4, 9], [0, 1, 9], [0, 7, 8], [1, 2, 10], [3, 4, 8]]) 12 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2519

theorem s_COVER_M8_2521 : FcLB (evalCNF [[2, 3], [2, 10], [3, 8], [6, 7], [6, 10], [7, 8]]) 8 :=
  have hn : isNormCNF [[2, 3], [2, 10], [3, 8], [6, 7], [6, 10], [7, 8]] = true := rfl
  have hr0_2 : restrictCNF [[2, 3], [2, 10], [3, 8], [6, 7], [6, 10], [7, 8]] 2 false = [[3], [10], [6, 7], [7, 8]] := rfl
  have hn0_2 : isNormCNF [[3], [10], [6, 7], [7, 8]] = true := rfl
  have hr1_2 : restrictCNF [[2, 3], [2, 10], [3, 8], [6, 7], [6, 10], [7, 8]] 2 true = [[3, 8], [6, 7], [6, 10], [7, 8]] := rfl
  have hn1_2 : isNormCNF [[3, 8], [6, 7], [6, 10], [7, 8]] = true := rfl
  have hr0_3 : restrictCNF [[2, 3], [2, 10], [3, 8], [6, 7], [6, 10], [7, 8]] 3 false = [[2], [8], [6, 7], [6, 10]] := rfl
  have hn0_3 : isNormCNF [[2], [8], [6, 7], [6, 10]] = true := rfl
  have hr1_3 : restrictCNF [[2, 3], [2, 10], [3, 8], [6, 7], [6, 10], [7, 8]] 3 true = [[2, 10], [6, 7], [6, 10], [7, 8]] := rfl
  have hn1_3 : isNormCNF [[2, 10], [6, 7], [6, 10], [7, 8]] = true := rfl
  have hr0_6 : restrictCNF [[2, 3], [2, 10], [3, 8], [6, 7], [6, 10], [7, 8]] 6 false = [[7], [10], [2, 3], [3, 8]] := rfl
  have hn0_6 : isNormCNF [[7], [10], [2, 3], [3, 8]] = true := rfl
  have hr1_6 : restrictCNF [[2, 3], [2, 10], [3, 8], [6, 7], [6, 10], [7, 8]] 6 true = [[2, 3], [2, 10], [3, 8], [7, 8]] := rfl
  have hr0_7 : restrictCNF [[2, 3], [2, 10], [3, 8], [6, 7], [6, 10], [7, 8]] 7 false = [[6], [8], [2, 3], [2, 10]] := rfl
  have hn0_7 : isNormCNF [[6], [8], [2, 3], [2, 10]] = true := rfl
  have hr1_7 : restrictCNF [[2, 3], [2, 10], [3, 8], [6, 7], [6, 10], [7, 8]] 7 true = [[2, 3], [2, 10], [3, 8], [6, 10]] := rfl
  have hn1_7 : isNormCNF [[2, 3], [2, 10], [3, 8], [6, 10]] = true := rfl
  have hr0_8 : restrictCNF [[2, 3], [2, 10], [3, 8], [6, 7], [6, 10], [7, 8]] 8 false = [[3], [7], [2, 10], [6, 10]] := rfl
  have hn0_8 : isNormCNF [[3], [7], [2, 10], [6, 10]] = true := rfl
  have hr1_8 : restrictCNF [[2, 3], [2, 10], [3, 8], [6, 7], [6, 10], [7, 8]] 8 true = [[2, 3], [2, 10], [6, 7], [6, 10]] := rfl
  have hn1_8 : isNormCNF [[2, 3], [2, 10], [6, 7], [6, 10]] = true := rfl
  have hr0_10 : restrictCNF [[2, 3], [2, 10], [3, 8], [6, 7], [6, 10], [7, 8]] 10 false = [[2], [6], [3, 8], [7, 8]] := rfl
  have hn0_10 : isNormCNF [[2], [6], [3, 8], [7, 8]] = true := rfl
  have hr1_10 : restrictCNF [[2, 3], [2, 10], [3, 8], [6, 7], [6, 10], [7, 8]] 10 true = [[2, 3], [3, 8], [6, 7], [7, 8]] := rfl
  have hn1_10 : isNormCNF [[2, 3], [3, 8], [6, 7], [7, 8]] = true := rfl
  cnf_first_gate (vs := [2, 3, 6, 7, 8, 10]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_3 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_360 rfl (le_of_ble rfl) s_COVER_M8_349) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_349) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_353) (fg_km2_d2 hn hn1_2 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_349)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_363 rfl (le_of_ble rfl) s_COVER_M8_350) (fg_km2_d2 hn hn0_2 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_350) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_353) (fg_km2_d2 hn hn1_2 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_350)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_366 rfl (le_of_ble rfl) s_COVER_M8_353) (fg_km2_d2 hn hn0_2 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_351) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_353) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_353)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_366 rfl (le_of_ble rfl) s_COVER_M8_353) (fg_km2_d2 hn hn0_2 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_354) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_353) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_353)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_2 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_366 rfl (le_of_ble rfl) s_COVER_M8_353) (fg_km2_d2 hn hn0_2 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_352) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_353) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_353)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_363 rfl (le_of_ble rfl) s_COVER_M8_350) (fg_km2_d2 hn hn0_3 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_350) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_349) (fg_km2_d2 hn hn1_3 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_350)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_360 rfl (le_of_ble rfl) s_COVER_M8_349) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_351) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_349) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_349)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_360 rfl (le_of_ble rfl) s_COVER_M8_349) (fg_km2_d2 hn hn0_3 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_354) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_349) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_349)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_360 rfl (le_of_ble rfl) s_COVER_M8_349) (fg_km2_d2 hn hn0_3 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_352) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_349) (fg_km1_d2 hn hn1_10 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_349)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_363 rfl (le_of_ble rfl) s_COVER_M8_350) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_351) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_350) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_350)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_363 rfl (le_of_ble rfl) s_COVER_M8_350) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_354) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_350) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_350)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_363 rfl (le_of_ble rfl) s_COVER_M8_350) (fg_km2_d2 hn hn0_6 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_352) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_350) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_350)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_7 hr0_7 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_597 rfl (le_of_ble rfl) s_COVER_M8_354) (fg_km2_d2 hn hn0_7 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_354) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_351) (fg_km2_d2 hn hn1_7 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_354)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_357 rfl (le_of_ble rfl) s_COVER_M8_351) (fg_km2_d2 hn hn0_7 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_352) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_351) (fg_km1_d2 hn hn1_10 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_351)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_597 rfl (le_of_ble rfl) s_COVER_M8_354) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_352) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_354) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_354)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_2522 : FcLB (evalCNF [[2, 3], [3, 8], [6, 7], [6, 10], [7, 8], [1, 2, 10]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2521

theorem s_COVER_M8_2523 : FcLB (evalCNF [[2, 3], [3, 8], [6, 7], [6, 10], [0, 7, 8], [1, 2, 10]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2522

theorem s_COVER_M8_2524 : FcLB (evalCNF [[2, 3], [6, 7], [6, 10], [0, 7, 8], [1, 2, 10], [3, 4, 8]]) 11 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2523

theorem s_COVER_M8_2525 : FcLB (evalCNF [[1, 10], [6, 7], [6, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_2526 : FcLB (evalCNF [[0, 1], [0, 7], [1, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_2527 : FcLB (evalCNF [[0, 7], [6, 7], [6, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_2528 : FcLB (evalCNF [[0, 1], [1, 10], [6, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_2529 : FcLB (evalCNF [[0], [6], [1, 10]]) 3 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_503

theorem s_COVER_M8_2530 : FcLB (evalCNF [[10], [0, 1]]) 2 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_410

theorem s_COVER_M8_2531 : FcLB (evalCNF [[7], [10], [0, 1]]) 3 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2530

theorem s_COVER_M8_2532 : FcLB (evalCNF [[0], [10], [6, 7]]) 3 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_291

theorem s_COVER_M8_2533 : FcLB (evalCNF [[6, 10]]) 1 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_289

theorem s_COVER_M8_2534 : FcLB (evalCNF [[7], [6, 10]]) 2 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2533

theorem s_COVER_M8_2535 : FcLB (evalCNF [[1], [7], [6, 10]]) 3 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2534

theorem s_COVER_M8_2536 : FcLB (evalCNF [[0, 1], [0, 7], [1, 10], [6, 7], [6, 10]]) 7 :=
  have hn : isNormCNF [[0, 1], [0, 7], [1, 10], [6, 7], [6, 10]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [0, 7], [1, 10], [6, 7], [6, 10]] 0 false = [[1], [7], [6, 10]] := rfl
  have hn0_0 : isNormCNF [[1], [7], [6, 10]] = true := rfl
  have hr1_0 : restrictCNF [[0, 1], [0, 7], [1, 10], [6, 7], [6, 10]] 0 true = [[1, 10], [6, 7], [6, 10]] := rfl
  have hn1_0 : isNormCNF [[1, 10], [6, 7], [6, 10]] = true := rfl
  have hr0_1 : restrictCNF [[0, 1], [0, 7], [1, 10], [6, 7], [6, 10]] 1 false = [[0], [10], [6, 7]] := rfl
  have hn0_1 : isNormCNF [[0], [10], [6, 7]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [0, 7], [1, 10], [6, 7], [6, 10]] 1 true = [[0, 7], [6, 7], [6, 10]] := rfl
  have hn1_1 : isNormCNF [[0, 7], [6, 7], [6, 10]] = true := rfl
  have hr0_6 : restrictCNF [[0, 1], [0, 7], [1, 10], [6, 7], [6, 10]] 6 false = [[7], [10], [0, 1]] := rfl
  have hn0_6 : isNormCNF [[7], [10], [0, 1]] = true := rfl
  have hr1_6 : restrictCNF [[0, 1], [0, 7], [1, 10], [6, 7], [6, 10]] 6 true = [[0, 1], [0, 7], [1, 10]] := rfl
  have hr0_7 : restrictCNF [[0, 1], [0, 7], [1, 10], [6, 7], [6, 10]] 7 false = [[0], [6], [1, 10]] := rfl
  have hn0_7 : isNormCNF [[0], [6], [1, 10]] = true := rfl
  have hr1_7 : restrictCNF [[0, 1], [0, 7], [1, 10], [6, 7], [6, 10]] 7 true = [[0, 1], [1, 10], [6, 10]] := rfl
  have hn1_7 : isNormCNF [[0, 1], [1, 10], [6, 10]] = true := rfl
  have hr0_10 : restrictCNF [[0, 1], [0, 7], [1, 10], [6, 7], [6, 10]] 10 false = [[1], [6], [0, 7]] := rfl
  have hn0_10 : isNormCNF [[1], [6], [0, 7]] = true := rfl
  have hr1_10 : restrictCNF [[0, 1], [0, 7], [1, 10], [6, 7], [6, 10]] 10 true = [[0, 1], [0, 7], [6, 7]] := rfl
  have hn1_10 : isNormCNF [[0, 1], [0, 7], [6, 7]] = true := rfl
  cnf_first_gate (vs := [0, 1, 6, 7, 10]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_1 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_2532 rfl (le_of_ble rfl) s_COVER_M8_2527) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_2527) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_2525) (fg_km2_d2 hn hn1_0 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_2527)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2531 rfl (le_of_ble rfl) s_COVER_M8_2526) (fg_km2_d2 hn hn0_0 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2526) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2525) (fg_km2_d2 hn hn1_0 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2526)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2529 rfl (le_of_ble rfl) s_COVER_M8_2528) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2528) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2525) (fg_km2_d2 hn hn1_0 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2528)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_0 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2535 rfl (le_of_ble rfl) s_COVER_M8_2525) (fg_km2_d2 hn hn0_0 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1663) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2525) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2525)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2531 rfl (le_of_ble rfl) s_COVER_M8_2526) (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2526) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2527) (fg_km2_d2 hn hn1_1 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2526)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2532 rfl (le_of_ble rfl) s_COVER_M8_2527) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2528) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2527) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2527)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2532 rfl (le_of_ble rfl) s_COVER_M8_2527) (fg_km2_d2 hn hn0_1 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1663) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2527) (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2527)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2531 rfl (le_of_ble rfl) s_COVER_M8_2526) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2528) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2526) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2526)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2531 rfl (le_of_ble rfl) s_COVER_M8_2526) (fg_km2_d2 hn hn0_6 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1663) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2526) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2526)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2529 rfl (le_of_ble rfl) s_COVER_M8_2528) (fg_km2_d2 hn hn0_7 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1663) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2528) (fg_km1_d2 hn hn1_10 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2528)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_COVER_M8_2537 : FcLB (evalCNF [[0, 1], [0, 7], [6, 7], [6, 10], [1, 2, 10]]) 8 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2536

theorem s_COVER_M8_2538 : FcLB (evalCNF [[0, 1], [6, 7], [6, 10], [0, 7, 8], [1, 2, 10]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2537

theorem s_COVER_M8_2539 : FcLB (evalCNF [[6, 7], [6, 10], [0, 1, 9], [0, 7, 8], [1, 2, 10]]) 10 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2538

theorem s_COVER_M8_2540 : FcLB (evalCNF [[2, 3], [6, 7], [6, 10], [0, 1, 9], [0, 7, 8], [1, 2, 10]]) 11 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2539

theorem s_COVER_M8_2541 : FcLB (evalCNF [[0, 8], [0, 9], [4, 9]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_2542 : FcLB (evalCNF [[0, 9], [4, 9], [0, 7, 8]]) 5 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2541

theorem s_COVER_M8_2543 : FcLB (evalCNF [[0, 9], [4, 9], [0, 7, 8], [3, 4, 8]]) 7 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_1517 s_COVER_M8_2542

theorem s_COVER_M8_2544 : FcLB (evalCNF [[6], [0, 9], [4, 9], [0, 7, 8], [3, 4, 8]]) 8 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2543

theorem s_COVER_M8_2545 : FcLB (evalCNF [[0, 9], [4, 8], [4, 9]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_2546 : FcLB (evalCNF [[0, 9], [4, 9], [3, 4, 8]]) 5 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2545

theorem s_COVER_M8_2547 : FcLB (evalCNF [[0, 9], [4, 9], [0, 7, 8], [3, 4, 8]]) 7 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_1385 s_COVER_M8_2546

theorem s_COVER_M8_2548 : FcLB (evalCNF [[0, 9], [4, 9], [6, 7], [0, 7, 8], [3, 4, 8]]) 8 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2547

theorem s_COVER_M8_2549 : FcLB (evalCNF [[0, 9], [4, 9], [6, 7], [6, 10], [0, 7, 8], [3, 4, 8]]) 10 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_2544 s_COVER_M8_2548

theorem s_COVER_M8_2550 : FcLB (evalCNF [[4, 9], [6, 7], [6, 10], [0, 1, 9], [0, 7, 8], [3, 4, 8]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2549

theorem s_COVER_M8_2551 : FcLB (evalCNF [[0, 1], [0, 7], [1, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_2552 : FcLB (evalCNF [[0, 1], [1, 10], [6, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_2553 : FcLB (evalCNF [[1], [6], [0, 7]]) 3 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_511

theorem s_COVER_M8_2554 : FcLB (evalCNF [[7], [10], [0, 1]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_80

theorem s_COVER_M8_2555 : FcLB (evalCNF [[0, 1], [0, 7], [1, 10], [6, 7], [6, 10]]) 7 :=
  have hn : isNormCNF [[0, 1], [0, 7], [1, 10], [6, 7], [6, 10]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [0, 7], [1, 10], [6, 7], [6, 10]] 0 false = [[1], [7], [6, 10]] := rfl
  have hn0_0 : isNormCNF [[1], [7], [6, 10]] = true := rfl
  have hr1_0 : restrictCNF [[0, 1], [0, 7], [1, 10], [6, 7], [6, 10]] 0 true = [[1, 10], [6, 7], [6, 10]] := rfl
  have hn1_0 : isNormCNF [[1, 10], [6, 7], [6, 10]] = true := rfl
  have hr0_1 : restrictCNF [[0, 1], [0, 7], [1, 10], [6, 7], [6, 10]] 1 false = [[0], [10], [6, 7]] := rfl
  have hn0_1 : isNormCNF [[0], [10], [6, 7]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [0, 7], [1, 10], [6, 7], [6, 10]] 1 true = [[0, 7], [6, 7], [6, 10]] := rfl
  have hn1_1 : isNormCNF [[0, 7], [6, 7], [6, 10]] = true := rfl
  have hr0_6 : restrictCNF [[0, 1], [0, 7], [1, 10], [6, 7], [6, 10]] 6 false = [[7], [10], [0, 1]] := rfl
  have hn0_6 : isNormCNF [[7], [10], [0, 1]] = true := rfl
  have hr1_6 : restrictCNF [[0, 1], [0, 7], [1, 10], [6, 7], [6, 10]] 6 true = [[0, 1], [0, 7], [1, 10]] := rfl
  have hr0_7 : restrictCNF [[0, 1], [0, 7], [1, 10], [6, 7], [6, 10]] 7 false = [[0], [6], [1, 10]] := rfl
  have hn0_7 : isNormCNF [[0], [6], [1, 10]] = true := rfl
  have hr1_7 : restrictCNF [[0, 1], [0, 7], [1, 10], [6, 7], [6, 10]] 7 true = [[0, 1], [1, 10], [6, 10]] := rfl
  have hn1_7 : isNormCNF [[0, 1], [1, 10], [6, 10]] = true := rfl
  have hr0_10 : restrictCNF [[0, 1], [0, 7], [1, 10], [6, 7], [6, 10]] 10 false = [[1], [6], [0, 7]] := rfl
  have hn0_10 : isNormCNF [[1], [6], [0, 7]] = true := rfl
  have hr1_10 : restrictCNF [[0, 1], [0, 7], [1, 10], [6, 7], [6, 10]] 10 true = [[0, 1], [0, 7], [6, 7]] := rfl
  have hn1_10 : isNormCNF [[0, 1], [0, 7], [6, 7]] = true := rfl
  cnf_first_gate (vs := [0, 1, 6, 7, 10]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_1 hr0_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_2535 rfl (le_of_ble rfl) s_COVER_M8_2525) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_2527) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_2525) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_2525)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2554 rfl (le_of_ble rfl) s_COVER_M8_2551) (fg_km2_d2 hn hn0_0 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2551) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2525) (fg_km2_d2 hn hn1_0 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2551)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2535 rfl (le_of_ble rfl) s_COVER_M8_2525) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2552) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2525) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2525)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_0 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2535 rfl (le_of_ble rfl) s_COVER_M8_2525) (fg_km2_d2 hn hn0_0 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1564) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2525) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2525)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2554 rfl (le_of_ble rfl) s_COVER_M8_2551) (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2551) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2527) (fg_km2_d2 hn hn1_1 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2551)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2532 rfl (le_of_ble rfl) s_COVER_M8_2527) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2552) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2527) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2527)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2553 rfl (le_of_ble rfl) s_COVER_M8_1564) (fg_km2_d2 hn hn0_1 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1564) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2527) (fg_km2_d2 hn hn1_1 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1564)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2554 rfl (le_of_ble rfl) s_COVER_M8_2551) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2552) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2551) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2551)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2554 rfl (le_of_ble rfl) s_COVER_M8_2551) (fg_km2_d2 hn hn0_6 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1564) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2551) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2551)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_7 hr0_7 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2553 rfl (le_of_ble rfl) s_COVER_M8_1564) (fg_km2_d2 hn hn0_7 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1564) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2552) (fg_km2_d2 hn hn1_7 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1564)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_COVER_M8_2556 : FcLB (evalCNF [[0, 1], [1, 10], [6, 7], [6, 10], [0, 7, 8]]) 8 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2555

theorem s_COVER_M8_2557 : FcLB (evalCNF [[0, 1], [6, 7], [6, 10], [0, 7, 8], [1, 2, 10]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2556

theorem s_COVER_M8_2558 : FcLB (evalCNF [[6, 7], [6, 10], [0, 1, 9], [0, 7, 8], [1, 2, 10]]) 10 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2557

theorem s_COVER_M8_2559 : FcLB (evalCNF [[4, 9], [6, 7], [6, 10], [0, 1, 9], [0, 7, 8], [1, 2, 10]]) 11 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2558

theorem s_COVER_M8_2560 : FcLB (evalCNF [[2, 3], [4, 9], [0, 1, 9], [0, 7, 8], [3, 4, 8]]) 10 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2518

theorem s_COVER_M8_2561 : FcLB (evalCNF [[2, 3], [4, 9], [6, 7], [0, 1, 9], [0, 7, 8], [3, 4, 8]]) 11 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2560

theorem s_COVER_M8_2562 : FcLB (evalCNF [[9], [2, 3], [3, 8], [6, 7], [6, 10], [7, 8], [1, 2, 10]]) 10 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2522

theorem s_COVER_M8_2563 : FcLB (evalCNF [[1, 9], [6, 10], [1, 2, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_2564 : FcLB (evalCNF [[1, 9], [2, 3], [1, 2, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_2565 : FcLB (evalCNF [[6, 10]]) 1 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_281

theorem s_COVER_M8_2566 : FcLB (evalCNF [[1], [6, 10]]) 2 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2565

theorem s_COVER_M8_2567 : FcLB (evalCNF [[1, 9], [6, 10]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2566

theorem s_COVER_M8_2568 : FcLB (evalCNF [[2], [1, 9], [6, 10]]) 4 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2567

theorem s_COVER_M8_2569 : FcLB (evalCNF [[1], [2, 3]]) 2 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_384

theorem s_COVER_M8_2570 : FcLB (evalCNF [[1, 9], [2, 3]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2569

theorem s_COVER_M8_2571 : FcLB (evalCNF [[10], [1, 9], [2, 3]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2570

theorem s_COVER_M8_2572 : FcLB (evalCNF [[10], [1, 9]]) 2 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1976

theorem s_COVER_M8_2573 : FcLB (evalCNF [[2], [10], [1, 9]]) 3 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2572

theorem s_COVER_M8_2574 : FcLB (evalCNF [[1, 9], [2, 3], [6, 10], [1, 2, 10]]) 7 :=
  cnf_f1_pair_cc (v1 := 3) (v2 := 6) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_2563 s_COVER_M8_2564 s_COVER_M8_2568 s_COVER_M8_2571 s_COVER_M8_2573

theorem s_COVER_M8_2575 : FcLB (evalCNF [[7], [1, 9], [2, 3], [6, 10], [1, 2, 10]]) 8 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2574

theorem s_COVER_M8_2576 : FcLB (evalCNF [[1, 9], [2, 3], [6, 7], [6, 10], [1, 2, 10]]) 8 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2574

theorem s_COVER_M8_2577 : FcLB (evalCNF [[1, 9], [2, 3], [6, 7], [6, 10], [7, 8], [1, 2, 10]]) 10 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_2575 s_COVER_M8_2576

theorem s_COVER_M8_2578 : FcLB (evalCNF [[1, 9], [2, 3], [4, 9], [6, 7], [6, 10], [7, 8], [1, 2, 10], [3, 4, 8]]) 12 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_2562 s_COVER_M8_2577

theorem s_COVER_M8_2579 : FcLB (evalCNF [[10], [0, 7], [0, 9], [6, 7]]) 5 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_986

theorem s_COVER_M8_2580 : FcLB (evalCNF [[0, 7], [0, 9], [6, 7], [6, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_2581 : FcLB (evalCNF [[0, 7], [0, 9], [2, 10], [6, 7], [6, 10]]) 7 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_2579 s_COVER_M8_2580

theorem s_COVER_M8_2582 : FcLB (evalCNF [[0, 7], [0, 9], [2, 3], [2, 10], [6, 7], [6, 10]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2581

theorem s_COVER_M8_2583 : FcLB (evalCNF [[0, 7], [0, 9], [4, 9]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_2584 : FcLB (evalCNF [[3], [0, 7], [0, 9], [4, 9]]) 5 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2583

theorem s_COVER_M8_2585 : FcLB (evalCNF [[0, 7], [0, 9], [3, 4], [4, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_2586 : FcLB (evalCNF [[0, 7], [0, 9], [2, 3], [3, 4], [4, 9]]) 7 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_2584 s_COVER_M8_2585

theorem s_COVER_M8_2587 : FcLB (evalCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2586

theorem s_COVER_M8_2588 : FcLB (evalCNF [[9], [0, 7], [6, 7], [6, 10]]) 5 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2527

theorem s_COVER_M8_2589 : FcLB (evalCNF [[0, 7], [0, 9], [6, 7], [6, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_2590 : FcLB (evalCNF [[0, 7], [0, 9], [4, 9], [6, 7], [6, 10]]) 7 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_2588 s_COVER_M8_2589

theorem s_COVER_M8_2591 : FcLB (evalCNF [[0, 7], [0, 9], [3, 4], [4, 9], [6, 7], [6, 10]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2590

theorem s_COVER_M8_2592 : FcLB (evalCNF [[0, 7], [6, 7], [6, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_2593 : FcLB (evalCNF [[2], [0, 7], [6, 7], [6, 10]]) 5 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2592

theorem s_COVER_M8_2594 : FcLB (evalCNF [[0, 7], [2, 10], [6, 7], [6, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_2595 : FcLB (evalCNF [[0, 7], [2, 3], [2, 10], [6, 7], [6, 10]]) 7 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_2593 s_COVER_M8_2594

theorem s_COVER_M8_2596 : FcLB (evalCNF [[0, 7], [2, 3], [2, 10], [3, 4], [6, 7], [6, 10]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2595

theorem s_COVER_M8_2597 : FcLB (evalCNF [[2, 10], [6, 7], [6, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_2598 : FcLB (evalCNF [[3], [2, 10], [6, 7], [6, 10]]) 5 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2597

theorem s_COVER_M8_2599 : FcLB (evalCNF [[2, 3], [2, 10], [3, 4], [6, 7], [6, 10]]) 7 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_2598 s_COVER_M8_605

theorem s_COVER_M8_2600 : FcLB (evalCNF [[2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2599

theorem s_COVER_M8_2601 : FcLB (evalCNF [[2, 10], [6, 7], [6, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_2602 : FcLB (evalCNF [[0], [2, 10], [6, 7], [6, 10]]) 5 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2601

theorem s_COVER_M8_2603 : FcLB (evalCNF [[0, 7], [2, 10], [6, 7], [6, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_2604 : FcLB (evalCNF [[0, 7], [0, 9], [2, 10], [6, 7], [6, 10]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_2602 s_COVER_M8_2603

theorem s_COVER_M8_2605 : FcLB (evalCNF [[0, 7], [0, 9], [2, 10], [4, 9], [6, 7], [6, 10]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2604

theorem s_COVER_M8_2606 : FcLB (evalCNF [[2, 3], [2, 10], [6, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_2607 : FcLB (evalCNF [[4], [2, 3], [2, 10], [6, 10]]) 5 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2606

theorem s_COVER_M8_2608 : FcLB (evalCNF [[2, 3], [2, 10], [3, 4], [6, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_2609 : FcLB (evalCNF [[2, 3], [2, 10], [3, 4], [4, 9], [6, 10]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_2607 s_COVER_M8_2608

theorem s_COVER_M8_2610 : FcLB (evalCNF [[0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 10]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2609

theorem s_COVER_M8_2611 : FcLB (evalCNF [[4], [0, 7], [0, 9], [6, 7]]) 5 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_259

theorem s_COVER_M8_2612 : FcLB (evalCNF [[0, 7], [0, 9], [4, 9], [6, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_2613 : FcLB (evalCNF [[0, 7], [0, 9], [3, 4], [4, 9], [6, 7]]) 7 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_2611 s_COVER_M8_2612

theorem s_COVER_M8_2614 : FcLB (evalCNF [[0, 7], [0, 9], [2, 3], [3, 4], [4, 9], [6, 7]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2613

theorem s_COVER_M8_2615 : FcLB (evalCNF [[9], [0, 7], [2, 10], [6, 7], [6, 10]]) 6 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2603

theorem s_COVER_M8_2616 : FcLB (evalCNF [[3], [9], [0, 7], [2, 10], [6, 7], [6, 10]]) 7 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2615

theorem s_COVER_M8_2617 : FcLB (evalCNF [[4], [0, 7], [0, 9], [6, 7], [6, 10]]) 6 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2580

theorem s_COVER_M8_2618 : FcLB (evalCNF [[2], [4], [0, 7], [0, 9], [6, 7], [6, 10]]) 7 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2617

theorem s_COVER_M8_2619 : FcLB (evalCNF [[2, 3], [2, 10], [3, 4], [4, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_2620 : FcLB (evalCNF [[6], [2, 3], [2, 10], [3, 4], [4, 9]]) 6 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2619

theorem s_COVER_M8_2621 : FcLB (evalCNF [[0], [6], [2, 3], [2, 10], [3, 4], [4, 9]]) 7 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2620

theorem s_COVER_M8_2622 : FcLB (evalCNF [[9], [2, 3], [2, 10], [3, 4], [6, 10]]) 6 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2608

theorem s_COVER_M8_2623 : FcLB (evalCNF [[7], [9], [2, 3], [2, 10], [3, 4], [6, 10]]) 7 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2622

theorem s_COVER_M8_2624 : FcLB (evalCNF [[4], [2, 3], [2, 10], [6, 7], [6, 10]]) 6 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_605

theorem s_COVER_M8_2625 : FcLB (evalCNF [[0], [4], [2, 3], [2, 10], [6, 7], [6, 10]]) 7 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2624

theorem s_COVER_M8_2626 : FcLB (evalCNF [[0, 9], [2, 3], [3, 4], [4, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_2627 : FcLB (evalCNF [[7], [0, 9], [2, 3], [3, 4], [4, 9]]) 6 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2626

theorem s_COVER_M8_2628 : FcLB (evalCNF [[7], [10], [0, 9], [2, 3], [3, 4], [4, 9]]) 7 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2627

theorem s_COVER_M8_2629 : FcLB (evalCNF [[3], [0, 7], [0, 9], [4, 9], [6, 7]]) 6 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2612

theorem s_COVER_M8_2630 : FcLB (evalCNF [[3], [10], [0, 7], [0, 9], [4, 9], [6, 7]]) 7 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2629

theorem s_COVER_M8_2631 : FcLB (evalCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]]) 11 :=
  have hn : isNormCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]] = true := rfl
  have hr0_0 : restrictCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]] 0 false = [[7], [9], [2, 3], [2, 10], [3, 4], [6, 10]] := rfl
  have hn0_0 : isNormCNF [[7], [9], [2, 3], [2, 10], [3, 4], [6, 10]] = true := rfl
  have hr1_0 : restrictCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]] 0 true = [[2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]] := rfl
  have hn1_0 : isNormCNF [[2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]] = true := rfl
  have hr0_2 : restrictCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]] 2 false = [[3], [10], [0, 7], [0, 9], [4, 9], [6, 7]] := rfl
  have hn0_2 : isNormCNF [[3], [10], [0, 7], [0, 9], [4, 9], [6, 7]] = true := rfl
  have hr1_2 : restrictCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]] 2 true = [[0, 7], [0, 9], [3, 4], [4, 9], [6, 7], [6, 10]] := rfl
  have hn1_2 : isNormCNF [[0, 7], [0, 9], [3, 4], [4, 9], [6, 7], [6, 10]] = true := rfl
  have hr0_3 : restrictCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]] 3 false = [[2], [4], [0, 7], [0, 9], [6, 7], [6, 10]] := rfl
  have hn0_3 : isNormCNF [[2], [4], [0, 7], [0, 9], [6, 7], [6, 10]] = true := rfl
  have hr1_3 : restrictCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]] 3 true = [[0, 7], [0, 9], [2, 10], [4, 9], [6, 7], [6, 10]] := rfl
  have hn1_3 : isNormCNF [[0, 7], [0, 9], [2, 10], [4, 9], [6, 7], [6, 10]] = true := rfl
  have hr0_4 : restrictCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]] 4 false = [[3], [9], [0, 7], [2, 10], [6, 7], [6, 10]] := rfl
  have hn0_4 : isNormCNF [[3], [9], [0, 7], [2, 10], [6, 7], [6, 10]] = true := rfl
  have hr1_4 : restrictCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]] 4 true = [[0, 7], [0, 9], [2, 3], [2, 10], [6, 7], [6, 10]] := rfl
  have hr0_6 : restrictCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]] 6 false = [[7], [10], [0, 9], [2, 3], [3, 4], [4, 9]] := rfl
  have hn0_6 : isNormCNF [[7], [10], [0, 9], [2, 3], [3, 4], [4, 9]] = true := rfl
  have hr1_6 : restrictCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]] 6 true = [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9]] := rfl
  have hn1_6 : isNormCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9]] = true := rfl
  have hr0_7 : restrictCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]] 7 false = [[0], [6], [2, 3], [2, 10], [3, 4], [4, 9]] := rfl
  have hn0_7 : isNormCNF [[0], [6], [2, 3], [2, 10], [3, 4], [4, 9]] = true := rfl
  have hr1_7 : restrictCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]] 7 true = [[0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 10]] := rfl
  have hn1_7 : isNormCNF [[0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 10]] = true := rfl
  have hr0_9 : restrictCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]] 9 false = [[0], [4], [2, 3], [2, 10], [6, 7], [6, 10]] := rfl
  have hn0_9 : isNormCNF [[0], [4], [2, 3], [2, 10], [6, 7], [6, 10]] = true := rfl
  have hr1_9 : restrictCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]] 9 true = [[0, 7], [2, 3], [2, 10], [3, 4], [6, 7], [6, 10]] := rfl
  have hn1_9 : isNormCNF [[0, 7], [2, 3], [2, 10], [3, 4], [6, 7], [6, 10]] = true := rfl
  have hr0_10 : restrictCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]] 10 false = [[2], [6], [0, 7], [0, 9], [3, 4], [4, 9]] := rfl
  have hn0_10 : isNormCNF [[2], [6], [0, 7], [0, 9], [3, 4], [4, 9]] = true := rfl
  have hr1_10 : restrictCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]] 10 true = [[0, 7], [0, 9], [2, 3], [3, 4], [4, 9], [6, 7]] := rfl
  have hn1_10 : isNormCNF [[0, 7], [0, 9], [2, 3], [3, 4], [4, 9], [6, 7]] = true := rfl
  cnf_first_gate (vs := [0, 2, 3, 4, 6, 7, 9, 10]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_2 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2630 rfl (le_of_ble rfl) s_COVER_M8_2591) (fg_km2_d2 hn hn0_0 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2591) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2600) (fg_km2_d2 hn hn1_0 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2591)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2623 rfl (le_of_ble rfl) s_COVER_M8_2600) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2605) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2600) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2600)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_4 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2616 rfl (le_of_ble rfl) s_COVER_M8_2582) (fg_km2_d2 hn hn0_0 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2582) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2600) (fg_km2_d2 hn hn1_0 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2582)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2628 rfl (le_of_ble rfl) s_COVER_M8_2587) (fg_km2_d2 hn hn0_0 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2587) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2600) (fg_km2_d2 hn hn1_0 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2587)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2623 rfl (le_of_ble rfl) s_COVER_M8_2600) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2610) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2600) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2600)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2625 rfl (le_of_ble rfl) s_COVER_M8_2596) (fg_km2_d2 hn hn0_0 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2596) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2600) (fg_km2_d2 hn hn1_0 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2596)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_0 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2623 rfl (le_of_ble rfl) s_COVER_M8_2600) (fg_km2_d2 hn hn0_0 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2614) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2600) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2600)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2630 rfl (le_of_ble rfl) s_COVER_M8_2591) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2605) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2591) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2591)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_4 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2616 rfl (le_of_ble rfl) s_COVER_M8_2582) (fg_km2_d2 hn hn0_2 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2582) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2591) (fg_km2_d2 hn hn1_2 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2582)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2630 rfl (le_of_ble rfl) s_COVER_M8_2591) (fg_km2_d2 hn hn0_2 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2587) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2591) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2591)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2630 rfl (le_of_ble rfl) s_COVER_M8_2591) (fg_km2_d2 hn hn0_2 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2610) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2591) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2591)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2630 rfl (le_of_ble rfl) s_COVER_M8_2591) (fg_km2_d2 hn hn0_2 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2596) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2591) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2591)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_2 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2630 rfl (le_of_ble rfl) s_COVER_M8_2591) (fg_km2_d2 hn hn0_2 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2614) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2591) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2591)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_4 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2616 rfl (le_of_ble rfl) s_COVER_M8_2582) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2582) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2605) (fg_km2_d2 hn hn1_3 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2582)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2628 rfl (le_of_ble rfl) s_COVER_M8_2587) (fg_km2_d2 hn hn0_3 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2587) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2605) (fg_km2_d2 hn hn1_3 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2587)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2618 rfl (le_of_ble rfl) s_COVER_M8_2605) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2610) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2605) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2605)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2625 rfl (le_of_ble rfl) s_COVER_M8_2596) (fg_km2_d2 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2596) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2605) (fg_km2_d2 hn hn1_3 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2596)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2618 rfl (le_of_ble rfl) s_COVER_M8_2605) (fg_km2_d2 hn hn0_3 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2614) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2605) (fg_km1_d2 hn hn1_10 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2605)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2616 rfl (le_of_ble rfl) s_COVER_M8_2582) (fg_km2_d2 hn hn0_4 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2587) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2582) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2582)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2616 rfl (le_of_ble rfl) s_COVER_M8_2582) (fg_km2_d2 hn hn0_4 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2610) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2582) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2582)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2616 rfl (le_of_ble rfl) s_COVER_M8_2582) (fg_km2_d2 hn hn0_4 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2596) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2582) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2582)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_4 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2616 rfl (le_of_ble rfl) s_COVER_M8_2582) (fg_km2_d2 hn hn0_4 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2614) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2582) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2582)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2628 rfl (le_of_ble rfl) s_COVER_M8_2587) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2610) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2587) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2587)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2625 rfl (le_of_ble rfl) s_COVER_M8_2596) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2596) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2587) (fg_km2_d2 hn hn1_6 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2596)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2628 rfl (le_of_ble rfl) s_COVER_M8_2587) (fg_km2_d2 hn hn0_6 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2614) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2587) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2587)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_7 hr0_7 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2625 rfl (le_of_ble rfl) s_COVER_M8_2596) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2596) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2610) (fg_km2_d2 hn hn1_7 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2596)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2621 rfl (le_of_ble rfl) s_COVER_M8_2610) (fg_km2_d2 hn hn0_7 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2614) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2610) (fg_km1_d2 hn hn1_10 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2610)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2625 rfl (le_of_ble rfl) s_COVER_M8_2596) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2614) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2596) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2596)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_2632 : FcLB (evalCNF [[0, 7], [2, 3], [3, 4], [4, 9], [6, 7], [6, 10], [0, 1, 9], [1, 2, 10]]) 12 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2631

theorem s_COVER_M8_2633 : FcLB (evalCNF [[0, 1], [2, 3], [6, 7], [6, 10], [0, 7, 8], [1, 2, 10]]) 10 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2538

theorem s_COVER_M8_2634 : FcLB (evalCNF [[4], [0, 1], [2, 3], [6, 7], [6, 10], [0, 7, 8], [1, 2, 10]]) 11 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2633

theorem s_COVER_M8_2635 : FcLB (evalCNF [[6], [4, 8], [4, 9], [0, 1, 9], [0, 7, 8]]) 8 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2369

theorem s_COVER_M8_2636 : FcLB (evalCNF [[4, 8], [4, 9], [6, 7], [0, 1, 9], [0, 7, 8]]) 8 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2366

theorem s_COVER_M8_2637 : FcLB (evalCNF [[4, 8], [4, 9], [6, 7], [6, 10], [0, 1, 9], [0, 7, 8]]) 10 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_2635 s_COVER_M8_2636

theorem s_COVER_M8_2638 : FcLB (evalCNF [[2], [4, 8], [4, 9], [6, 7], [6, 10], [0, 1, 9], [0, 7, 8]]) 11 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2637

theorem s_COVER_M8_2639 : FcLB (evalCNF [[0], [10], [6, 7]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_265

theorem s_COVER_M8_2640 : FcLB (evalCNF [[1], [6], [0, 7]]) 3 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_262

theorem s_COVER_M8_2641 : FcLB (evalCNF [[0, 1], [0, 7], [1, 10], [6, 7], [6, 10]]) 7 :=
  have hn : isNormCNF [[0, 1], [0, 7], [1, 10], [6, 7], [6, 10]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [0, 7], [1, 10], [6, 7], [6, 10]] 0 false = [[1], [7], [6, 10]] := rfl
  have hn0_0 : isNormCNF [[1], [7], [6, 10]] = true := rfl
  have hr1_0 : restrictCNF [[0, 1], [0, 7], [1, 10], [6, 7], [6, 10]] 0 true = [[1, 10], [6, 7], [6, 10]] := rfl
  have hn1_0 : isNormCNF [[1, 10], [6, 7], [6, 10]] = true := rfl
  have hr0_1 : restrictCNF [[0, 1], [0, 7], [1, 10], [6, 7], [6, 10]] 1 false = [[0], [10], [6, 7]] := rfl
  have hn0_1 : isNormCNF [[0], [10], [6, 7]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [0, 7], [1, 10], [6, 7], [6, 10]] 1 true = [[0, 7], [6, 7], [6, 10]] := rfl
  have hn1_1 : isNormCNF [[0, 7], [6, 7], [6, 10]] = true := rfl
  have hr0_6 : restrictCNF [[0, 1], [0, 7], [1, 10], [6, 7], [6, 10]] 6 false = [[7], [10], [0, 1]] := rfl
  have hn0_6 : isNormCNF [[7], [10], [0, 1]] = true := rfl
  have hr1_6 : restrictCNF [[0, 1], [0, 7], [1, 10], [6, 7], [6, 10]] 6 true = [[0, 1], [0, 7], [1, 10]] := rfl
  have hn1_6 : isNormCNF [[0, 1], [0, 7], [1, 10]] = true := rfl
  have hr0_7 : restrictCNF [[0, 1], [0, 7], [1, 10], [6, 7], [6, 10]] 7 false = [[0], [6], [1, 10]] := rfl
  have hn0_7 : isNormCNF [[0], [6], [1, 10]] = true := rfl
  have hr1_7 : restrictCNF [[0, 1], [0, 7], [1, 10], [6, 7], [6, 10]] 7 true = [[0, 1], [1, 10], [6, 10]] := rfl
  have hr0_10 : restrictCNF [[0, 1], [0, 7], [1, 10], [6, 7], [6, 10]] 10 false = [[1], [6], [0, 7]] := rfl
  have hn0_10 : isNormCNF [[1], [6], [0, 7]] = true := rfl
  have hr1_10 : restrictCNF [[0, 1], [0, 7], [1, 10], [6, 7], [6, 10]] 10 true = [[0, 1], [0, 7], [6, 7]] := rfl
  have hn1_10 : isNormCNF [[0, 1], [0, 7], [6, 7]] = true := rfl
  cnf_first_gate (vs := [0, 1, 6, 7, 10]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_1 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_2639 rfl (le_of_ble rfl) s_COVER_M8_2592) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_2592) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_2525) (fg_km2_d2 hn hn1_0 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_2592)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2531 rfl (le_of_ble rfl) s_COVER_M8_2526) (fg_km2_d2 hn hn0_0 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2526) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2525) (fg_km2_d2 hn hn1_0 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2526)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2529 rfl (le_of_ble rfl) s_COVER_M8_2528) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2528) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2525) (fg_km2_d2 hn hn1_0 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2528)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2640 rfl (le_of_ble rfl) s_COVER_M8_1663) (fg_km2_d2 hn hn0_0 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1663) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2525) (fg_km2_d2 hn hn1_0 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1663)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2639 rfl (le_of_ble rfl) s_COVER_M8_2592) (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2526) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2592) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2592)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2529 rfl (le_of_ble rfl) s_COVER_M8_2528) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2528) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2592) (fg_km2_d2 hn hn1_1 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2528)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2639 rfl (le_of_ble rfl) s_COVER_M8_2592) (fg_km2_d2 hn hn0_1 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1663) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2592) (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2592)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2529 rfl (le_of_ble rfl) s_COVER_M8_2528) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2528) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2526) (fg_km2_d2 hn hn1_6 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2528)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2531 rfl (le_of_ble rfl) s_COVER_M8_2526) (fg_km2_d2 hn hn0_6 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1663) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2526) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2526)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2529 rfl (le_of_ble rfl) s_COVER_M8_2528) (fg_km2_d2 hn hn0_7 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1663) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2528) (fg_km1_d2 hn hn1_10 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2528)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_COVER_M8_2642 : FcLB (evalCNF [[0, 7], [1, 10], [6, 7], [6, 10], [0, 1, 9]]) 8 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2641

theorem s_COVER_M8_2643 : FcLB (evalCNF [[1, 10], [6, 7], [6, 10], [0, 1, 9], [0, 7, 8]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2642

theorem s_COVER_M8_2644 : FcLB (evalCNF [[1, 10], [4, 9], [6, 7], [6, 10], [0, 1, 9], [0, 7, 8]]) 10 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2643

theorem s_COVER_M8_2645 : FcLB (evalCNF [[3], [1, 10], [4, 9], [6, 7], [6, 10], [0, 1, 9], [0, 7, 8]]) 11 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2644

theorem s_COVER_M8_2646 : FcLB (evalCNF [[3], [1, 10], [4, 9], [6, 7], [6, 10], [0, 1, 9], [0, 7, 8]]) 11 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2644

theorem s_COVER_M8_2647 : FcLB (evalCNF [[3], [0, 8], [0, 9], [4, 9]]) 5 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2541

theorem s_COVER_M8_2648 : FcLB (evalCNF [[0, 8], [0, 9], [2, 3], [4, 9], [3, 4, 8]]) 7 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_2647 s_COVER_M8_1365

theorem s_COVER_M8_2649 : FcLB (evalCNF [[0, 8], [2, 3], [4, 9], [0, 1, 9], [3, 4, 8]]) 9 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_2648 s_COVER_M8_1491

theorem s_COVER_M8_2650 : FcLB (evalCNF [[0, 8], [2, 3], [4, 9], [0, 1, 9], [1, 2, 10], [3, 4, 8]]) 11 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_1639 s_COVER_M8_2649

theorem s_COVER_M8_2651 : FcLB (evalCNF [[6], [0, 8], [2, 3], [4, 9], [0, 1, 9], [1, 2, 10], [3, 4, 8]]) 12 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2650

theorem s_COVER_M8_2652 : FcLB (evalCNF [[0, 7], [0, 9], [4, 9]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_2653 : FcLB (evalCNF [[6], [0, 7], [0, 9], [4, 9]]) 5 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2652

theorem s_COVER_M8_2654 : FcLB (evalCNF [[0, 7], [0, 9], [4, 9], [6, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_2655 : FcLB (evalCNF [[0, 7], [0, 9], [4, 9], [6, 7], [6, 10]]) 7 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_2653 s_COVER_M8_2654

theorem s_COVER_M8_2656 : FcLB (evalCNF [[0, 7], [0, 9], [2, 10], [4, 9], [6, 7], [6, 10]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2655

theorem s_COVER_M8_2657 : FcLB (evalCNF [[0, 9], [3, 4], [4, 9]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_2658 : FcLB (evalCNF [[2], [0, 9], [3, 4], [4, 9]]) 5 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2657

theorem s_COVER_M8_2659 : FcLB (evalCNF [[0, 9], [2, 3], [3, 4], [4, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_2660 : FcLB (evalCNF [[0, 9], [2, 3], [2, 10], [3, 4], [4, 9]]) 7 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_2658 s_COVER_M8_2659

theorem s_COVER_M8_2661 : FcLB (evalCNF [[0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 10]]) 8 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2660

theorem s_COVER_M8_2662 : FcLB (evalCNF [[4], [0, 7], [0, 9], [6, 7], [6, 10]]) 6 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2589

theorem s_COVER_M8_2663 : FcLB (evalCNF [[2], [4], [0, 7], [0, 9], [6, 7], [6, 10]]) 7 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2662

theorem s_COVER_M8_2664 : FcLB (evalCNF [[3], [0, 7], [0, 9], [4, 9], [6, 7]]) 6 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2654

theorem s_COVER_M8_2665 : FcLB (evalCNF [[3], [10], [0, 7], [0, 9], [4, 9], [6, 7]]) 7 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2664

theorem s_COVER_M8_2666 : FcLB (evalCNF [[7], [2, 3], [2, 10], [3, 4], [6, 10]]) 6 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2608

theorem s_COVER_M8_2667 : FcLB (evalCNF [[7], [9], [2, 3], [2, 10], [3, 4], [6, 10]]) 7 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2666

theorem s_COVER_M8_2668 : FcLB (evalCNF [[3], [0, 7], [2, 10], [6, 7], [6, 10]]) 6 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2594

theorem s_COVER_M8_2669 : FcLB (evalCNF [[3], [9], [0, 7], [2, 10], [6, 7], [6, 10]]) 7 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2668

theorem s_COVER_M8_2670 : FcLB (evalCNF [[0], [2, 3], [2, 10], [3, 4], [4, 9]]) 6 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2619

theorem s_COVER_M8_2671 : FcLB (evalCNF [[0], [6], [2, 3], [2, 10], [3, 4], [4, 9]]) 7 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2670

theorem s_COVER_M8_2672 : FcLB (evalCNF [[2], [0, 7], [0, 9], [3, 4], [4, 9]]) 6 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2585

theorem s_COVER_M8_2673 : FcLB (evalCNF [[2], [6], [0, 7], [0, 9], [3, 4], [4, 9]]) 7 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2672

theorem s_COVER_M8_2674 : FcLB (evalCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]]) 11 :=
  have hn : isNormCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]] = true := rfl
  have hr0_0 : restrictCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]] 0 false = [[7], [9], [2, 3], [2, 10], [3, 4], [6, 10]] := rfl
  have hn0_0 : isNormCNF [[7], [9], [2, 3], [2, 10], [3, 4], [6, 10]] = true := rfl
  have hr1_0 : restrictCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]] 0 true = [[2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]] := rfl
  have hn1_0 : isNormCNF [[2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]] = true := rfl
  have hr0_2 : restrictCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]] 2 false = [[3], [10], [0, 7], [0, 9], [4, 9], [6, 7]] := rfl
  have hn0_2 : isNormCNF [[3], [10], [0, 7], [0, 9], [4, 9], [6, 7]] = true := rfl
  have hr1_2 : restrictCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]] 2 true = [[0, 7], [0, 9], [3, 4], [4, 9], [6, 7], [6, 10]] := rfl
  have hn1_2 : isNormCNF [[0, 7], [0, 9], [3, 4], [4, 9], [6, 7], [6, 10]] = true := rfl
  have hr0_3 : restrictCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]] 3 false = [[2], [4], [0, 7], [0, 9], [6, 7], [6, 10]] := rfl
  have hn0_3 : isNormCNF [[2], [4], [0, 7], [0, 9], [6, 7], [6, 10]] = true := rfl
  have hr1_3 : restrictCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]] 3 true = [[0, 7], [0, 9], [2, 10], [4, 9], [6, 7], [6, 10]] := rfl
  have hr0_4 : restrictCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]] 4 false = [[3], [9], [0, 7], [2, 10], [6, 7], [6, 10]] := rfl
  have hn0_4 : isNormCNF [[3], [9], [0, 7], [2, 10], [6, 7], [6, 10]] = true := rfl
  have hr1_4 : restrictCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]] 4 true = [[0, 7], [0, 9], [2, 3], [2, 10], [6, 7], [6, 10]] := rfl
  have hn1_4 : isNormCNF [[0, 7], [0, 9], [2, 3], [2, 10], [6, 7], [6, 10]] = true := rfl
  have hr0_6 : restrictCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]] 6 false = [[7], [10], [0, 9], [2, 3], [3, 4], [4, 9]] := rfl
  have hn0_6 : isNormCNF [[7], [10], [0, 9], [2, 3], [3, 4], [4, 9]] = true := rfl
  have hr1_6 : restrictCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]] 6 true = [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9]] := rfl
  have hn1_6 : isNormCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9]] = true := rfl
  have hr0_7 : restrictCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]] 7 false = [[0], [6], [2, 3], [2, 10], [3, 4], [4, 9]] := rfl
  have hn0_7 : isNormCNF [[0], [6], [2, 3], [2, 10], [3, 4], [4, 9]] = true := rfl
  have hr1_7 : restrictCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]] 7 true = [[0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 10]] := rfl
  have hn1_7 : isNormCNF [[0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 10]] = true := rfl
  have hr0_9 : restrictCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]] 9 false = [[0], [4], [2, 3], [2, 10], [6, 7], [6, 10]] := rfl
  have hn0_9 : isNormCNF [[0], [4], [2, 3], [2, 10], [6, 7], [6, 10]] = true := rfl
  have hr1_9 : restrictCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]] 9 true = [[0, 7], [2, 3], [2, 10], [3, 4], [6, 7], [6, 10]] := rfl
  have hn1_9 : isNormCNF [[0, 7], [2, 3], [2, 10], [3, 4], [6, 7], [6, 10]] = true := rfl
  have hr0_10 : restrictCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]] 10 false = [[2], [6], [0, 7], [0, 9], [3, 4], [4, 9]] := rfl
  have hn0_10 : isNormCNF [[2], [6], [0, 7], [0, 9], [3, 4], [4, 9]] = true := rfl
  have hr1_10 : restrictCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]] 10 true = [[0, 7], [0, 9], [2, 3], [3, 4], [4, 9], [6, 7]] := rfl
  have hn1_10 : isNormCNF [[0, 7], [0, 9], [2, 3], [3, 4], [4, 9], [6, 7]] = true := rfl
  cnf_first_gate (vs := [0, 2, 3, 4, 6, 7, 9, 10]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_2 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2665 rfl (le_of_ble rfl) s_COVER_M8_2591) (fg_km2_d2 hn hn0_0 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2591) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2600) (fg_km2_d2 hn hn1_0 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2591)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_3 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2663 rfl (le_of_ble rfl) s_COVER_M8_2656) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2656) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2600) (fg_km2_d2 hn hn1_0 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2656)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_4 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2669 rfl (le_of_ble rfl) s_COVER_M8_2582) (fg_km2_d2 hn hn0_0 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2582) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2600) (fg_km2_d2 hn hn1_0 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2582)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2667 rfl (le_of_ble rfl) s_COVER_M8_2600) (fg_km2_d2 hn hn0_0 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2587) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2600) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2600)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2671 rfl (le_of_ble rfl) s_COVER_M8_2661) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2661) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2600) (fg_km2_d2 hn hn1_0 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2661)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2625 rfl (le_of_ble rfl) s_COVER_M8_2596) (fg_km2_d2 hn hn0_0 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2596) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2600) (fg_km2_d2 hn hn1_0 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2596)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2673 rfl (le_of_ble rfl) s_COVER_M8_2614) (fg_km2_d2 hn hn0_0 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2614) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2600) (fg_km2_d2 hn hn1_0 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2614)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_3 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2663 rfl (le_of_ble rfl) s_COVER_M8_2656) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2656) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2591) (fg_km2_d2 hn hn1_2 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2656)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_4 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2669 rfl (le_of_ble rfl) s_COVER_M8_2582) (fg_km2_d2 hn hn0_2 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2582) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2591) (fg_km2_d2 hn hn1_2 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2582)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2665 rfl (le_of_ble rfl) s_COVER_M8_2591) (fg_km2_d2 hn hn0_2 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2587) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2591) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2591)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2671 rfl (le_of_ble rfl) s_COVER_M8_2661) (fg_km2_d2 hn hn0_2 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2661) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2591) (fg_km2_d2 hn hn1_2 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2661)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2625 rfl (le_of_ble rfl) s_COVER_M8_2596) (fg_km2_d2 hn hn0_2 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2596) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2591) (fg_km2_d2 hn hn1_2 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2596)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2673 rfl (le_of_ble rfl) s_COVER_M8_2614) (fg_km2_d2 hn hn0_2 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2614) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2591) (fg_km2_d2 hn hn1_2 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2614)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2663 rfl (le_of_ble rfl) s_COVER_M8_2656) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2582) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2656) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2656)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2663 rfl (le_of_ble rfl) s_COVER_M8_2656) (fg_km2_d2 hn hn0_3 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2587) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2656) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2656)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2663 rfl (le_of_ble rfl) s_COVER_M8_2656) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2661) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2656) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2656)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2663 rfl (le_of_ble rfl) s_COVER_M8_2656) (fg_km2_d2 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2596) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2656) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2656)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2663 rfl (le_of_ble rfl) s_COVER_M8_2656) (fg_km2_d2 hn hn0_3 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2614) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2656) (fg_km1_d2 hn hn1_10 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2656)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2669 rfl (le_of_ble rfl) s_COVER_M8_2582) (fg_km2_d2 hn hn0_4 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2587) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2582) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2582)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2669 rfl (le_of_ble rfl) s_COVER_M8_2582) (fg_km2_d2 hn hn0_4 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2661) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2582) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2582)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2669 rfl (le_of_ble rfl) s_COVER_M8_2582) (fg_km2_d2 hn hn0_4 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2596) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2582) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2582)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2673 rfl (le_of_ble rfl) s_COVER_M8_2614) (fg_km2_d2 hn hn0_4 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2614) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2582) (fg_km2_d2 hn hn1_4 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2614)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2671 rfl (le_of_ble rfl) s_COVER_M8_2661) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2661) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2587) (fg_km2_d2 hn hn1_6 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2661)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2625 rfl (le_of_ble rfl) s_COVER_M8_2596) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2596) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2587) (fg_km2_d2 hn hn1_6 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2596)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2673 rfl (le_of_ble rfl) s_COVER_M8_2614) (fg_km2_d2 hn hn0_6 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2614) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2587) (fg_km2_d2 hn hn1_6 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2614)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2671 rfl (le_of_ble rfl) s_COVER_M8_2661) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2596) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2661) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2661)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_7 hr0_7 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2673 rfl (le_of_ble rfl) s_COVER_M8_2614) (fg_km2_d2 hn hn0_7 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2614) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2661) (fg_km2_d2 hn hn1_7 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2614)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2673 rfl (le_of_ble rfl) s_COVER_M8_2614) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2614) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2596) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2614)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_2675 : FcLB (evalCNF [[0, 9], [2, 3], [2, 10], [4, 9], [6, 7], [6, 10], [0, 7, 8], [3, 4, 8]]) 12 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2674

theorem s_COVER_M8_2676 : FcLB (evalCNF [[2, 3], [2, 10], [3, 8], [6, 7], [6, 10], [0, 7, 8]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1256

theorem s_COVER_M8_2677 : FcLB (evalCNF [[2, 3], [3, 8], [6, 7], [6, 10], [0, 7, 8], [1, 2, 10]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2676

theorem s_COVER_M8_2678 : FcLB (evalCNF [[9], [2, 3], [3, 8], [6, 7], [6, 10], [0, 7, 8], [1, 2, 10]]) 11 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2677

set_option maxHeartbeats 4000000 in
theorem s_COVER_M8_2679 : FcLB (evalCNF [[2, 3], [4, 9], [6, 7], [6, 10], [0, 1, 9], [0, 7, 8], [1, 2, 10], [3, 4, 8]]) 14 :=
  have hn : isNormCNF [[2, 3], [4, 9], [6, 7], [6, 10], [0, 1, 9], [0, 7, 8], [1, 2, 10], [3, 4, 8]] = true := rfl
  have hr0_0 : restrictCNF [[2, 3], [4, 9], [6, 7], [6, 10], [0, 1, 9], [0, 7, 8], [1, 2, 10], [3, 4, 8]] 0 false = [[1, 9], [2, 3], [4, 9], [6, 7], [6, 10], [7, 8], [1, 2, 10], [3, 4, 8]] := rfl
  have hn0_0 : isNormCNF [[1, 9], [2, 3], [4, 9], [6, 7], [6, 10], [7, 8], [1, 2, 10], [3, 4, 8]] = true := rfl
  have hr1_0 : restrictCNF [[2, 3], [4, 9], [6, 7], [6, 10], [0, 1, 9], [0, 7, 8], [1, 2, 10], [3, 4, 8]] 0 true = [[2, 3], [4, 9], [6, 7], [6, 10], [1, 2, 10], [3, 4, 8]] := rfl
  have hn1_0 : isNormCNF [[2, 3], [4, 9], [6, 7], [6, 10], [1, 2, 10], [3, 4, 8]] = true := rfl
  have hr0_1 : restrictCNF [[2, 3], [4, 9], [6, 7], [6, 10], [0, 1, 9], [0, 7, 8], [1, 2, 10], [3, 4, 8]] 1 false = [[0, 9], [2, 3], [2, 10], [4, 9], [6, 7], [6, 10], [0, 7, 8], [3, 4, 8]] := rfl
  have hr1_1 : restrictCNF [[2, 3], [4, 9], [6, 7], [6, 10], [0, 1, 9], [0, 7, 8], [1, 2, 10], [3, 4, 8]] 1 true = [[2, 3], [4, 9], [6, 7], [6, 10], [0, 7, 8], [3, 4, 8]] := rfl
  have hr0_2 : restrictCNF [[2, 3], [4, 9], [6, 7], [6, 10], [0, 1, 9], [0, 7, 8], [1, 2, 10], [3, 4, 8]] 2 false = [[3], [1, 10], [4, 9], [6, 7], [6, 10], [0, 1, 9], [0, 7, 8]] := rfl
  have hn0_2 : isNormCNF [[3], [1, 10], [4, 9], [6, 7], [6, 10], [0, 1, 9], [0, 7, 8]] = true := rfl
  have hr1_2 : restrictCNF [[2, 3], [4, 9], [6, 7], [6, 10], [0, 1, 9], [0, 7, 8], [1, 2, 10], [3, 4, 8]] 2 true = [[4, 9], [6, 7], [6, 10], [0, 1, 9], [0, 7, 8], [3, 4, 8]] := rfl
  have hn1_2 : isNormCNF [[4, 9], [6, 7], [6, 10], [0, 1, 9], [0, 7, 8], [3, 4, 8]] = true := rfl
  have hr0_3 : restrictCNF [[2, 3], [4, 9], [6, 7], [6, 10], [0, 1, 9], [0, 7, 8], [1, 2, 10], [3, 4, 8]] 3 false = [[2], [4, 8], [4, 9], [6, 7], [6, 10], [0, 1, 9], [0, 7, 8]] := rfl
  have hn0_3 : isNormCNF [[2], [4, 8], [4, 9], [6, 7], [6, 10], [0, 1, 9], [0, 7, 8]] = true := rfl
  have hr1_3 : restrictCNF [[2, 3], [4, 9], [6, 7], [6, 10], [0, 1, 9], [0, 7, 8], [1, 2, 10], [3, 4, 8]] 3 true = [[4, 9], [6, 7], [6, 10], [0, 1, 9], [0, 7, 8], [1, 2, 10]] := rfl
  have hn1_3 : isNormCNF [[4, 9], [6, 7], [6, 10], [0, 1, 9], [0, 7, 8], [1, 2, 10]] = true := rfl
  have hr0_4 : restrictCNF [[2, 3], [4, 9], [6, 7], [6, 10], [0, 1, 9], [0, 7, 8], [1, 2, 10], [3, 4, 8]] 4 false = [[9], [2, 3], [3, 8], [6, 7], [6, 10], [0, 7, 8], [1, 2, 10]] := rfl
  have hn0_4 : isNormCNF [[9], [2, 3], [3, 8], [6, 7], [6, 10], [0, 7, 8], [1, 2, 10]] = true := rfl
  have hr1_4 : restrictCNF [[2, 3], [4, 9], [6, 7], [6, 10], [0, 1, 9], [0, 7, 8], [1, 2, 10], [3, 4, 8]] 4 true = [[2, 3], [6, 7], [6, 10], [0, 1, 9], [0, 7, 8], [1, 2, 10]] := rfl
  have hn1_4 : isNormCNF [[2, 3], [6, 7], [6, 10], [0, 1, 9], [0, 7, 8], [1, 2, 10]] = true := rfl
  have hr0_6 : restrictCNF [[2, 3], [4, 9], [6, 7], [6, 10], [0, 1, 9], [0, 7, 8], [1, 2, 10], [3, 4, 8]] 6 false = [[7], [10], [2, 3], [4, 9], [0, 1, 9], [3, 4, 8]] := rfl
  have hn0_6 : isNormCNF [[7], [10], [2, 3], [4, 9], [0, 1, 9], [3, 4, 8]] = true := rfl
  have hr1_6 : restrictCNF [[2, 3], [4, 9], [6, 7], [6, 10], [0, 1, 9], [0, 7, 8], [1, 2, 10], [3, 4, 8]] 6 true = [[2, 3], [4, 9], [0, 1, 9], [0, 7, 8], [1, 2, 10], [3, 4, 8]] := rfl
  have hn1_6 : isNormCNF [[2, 3], [4, 9], [0, 1, 9], [0, 7, 8], [1, 2, 10], [3, 4, 8]] = true := rfl
  have hr0_7 : restrictCNF [[2, 3], [4, 9], [6, 7], [6, 10], [0, 1, 9], [0, 7, 8], [1, 2, 10], [3, 4, 8]] 7 false = [[6], [0, 8], [2, 3], [4, 9], [0, 1, 9], [1, 2, 10], [3, 4, 8]] := rfl
  have hn0_7 : isNormCNF [[6], [0, 8], [2, 3], [4, 9], [0, 1, 9], [1, 2, 10], [3, 4, 8]] = true := rfl
  have hr1_7 : restrictCNF [[2, 3], [4, 9], [6, 7], [6, 10], [0, 1, 9], [0, 7, 8], [1, 2, 10], [3, 4, 8]] 7 true = [[2, 3], [4, 9], [6, 10], [0, 1, 9], [1, 2, 10], [3, 4, 8]] := rfl
  have hn1_7 : isNormCNF [[2, 3], [4, 9], [6, 10], [0, 1, 9], [1, 2, 10], [3, 4, 8]] = true := rfl
  have hr0_8 : restrictCNF [[2, 3], [4, 9], [6, 7], [6, 10], [0, 1, 9], [0, 7, 8], [1, 2, 10], [3, 4, 8]] 8 false = [[0, 7], [2, 3], [3, 4], [4, 9], [6, 7], [6, 10], [0, 1, 9], [1, 2, 10]] := rfl
  have hn0_8 : isNormCNF [[0, 7], [2, 3], [3, 4], [4, 9], [6, 7], [6, 10], [0, 1, 9], [1, 2, 10]] = true := rfl
  have hr1_8 : restrictCNF [[2, 3], [4, 9], [6, 7], [6, 10], [0, 1, 9], [0, 7, 8], [1, 2, 10], [3, 4, 8]] 8 true = [[2, 3], [4, 9], [6, 7], [6, 10], [0, 1, 9], [1, 2, 10]] := rfl
  have hn1_8 : isNormCNF [[2, 3], [4, 9], [6, 7], [6, 10], [0, 1, 9], [1, 2, 10]] = true := rfl
  have hr0_9 : restrictCNF [[2, 3], [4, 9], [6, 7], [6, 10], [0, 1, 9], [0, 7, 8], [1, 2, 10], [3, 4, 8]] 9 false = [[4], [0, 1], [2, 3], [6, 7], [6, 10], [0, 7, 8], [1, 2, 10]] := rfl
  have hn0_9 : isNormCNF [[4], [0, 1], [2, 3], [6, 7], [6, 10], [0, 7, 8], [1, 2, 10]] = true := rfl
  have hr1_9 : restrictCNF [[2, 3], [4, 9], [6, 7], [6, 10], [0, 1, 9], [0, 7, 8], [1, 2, 10], [3, 4, 8]] 9 true = [[2, 3], [6, 7], [6, 10], [0, 7, 8], [1, 2, 10], [3, 4, 8]] := rfl
  have hn1_9 : isNormCNF [[2, 3], [6, 7], [6, 10], [0, 7, 8], [1, 2, 10], [3, 4, 8]] = true := rfl
  have hr0_10 : restrictCNF [[2, 3], [4, 9], [6, 7], [6, 10], [0, 1, 9], [0, 7, 8], [1, 2, 10], [3, 4, 8]] 10 false = [[6], [1, 2], [2, 3], [4, 9], [0, 1, 9], [0, 7, 8], [3, 4, 8]] := rfl
  have hn0_10 : isNormCNF [[6], [1, 2], [2, 3], [4, 9], [0, 1, 9], [0, 7, 8], [3, 4, 8]] = true := rfl
  have hr1_10 : restrictCNF [[2, 3], [4, 9], [6, 7], [6, 10], [0, 1, 9], [0, 7, 8], [1, 2, 10], [3, 4, 8]] 10 true = [[2, 3], [4, 9], [6, 7], [0, 1, 9], [0, 7, 8], [3, 4, 8]] := rfl
  have hn1_10 : isNormCNF [[2, 3], [4, 9], [6, 7], [0, 1, 9], [0, 7, 8], [3, 4, 8]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 4, 6, 7, 8, 9, 10]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_2675) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_2515) (fg_km2_d2 hn hn1_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_2675) (fg_km2_d2 hn hn1_0 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_2515)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2578) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2578) (fg_km2_d2 hn hn1_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2645) (fg_km2_d2 hn hn1_0 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2550)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2578) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2578) (fg_km2_d2 hn hn1_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2638) (fg_km2_d2 hn hn1_0 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2559)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2678) (fg_km2_d2 hn hn0_0 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2540) (fg_km2_d2 hn hn1_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2678) (fg_km2_d2 hn hn1_0 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2540)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2578) (fg_km1_d2 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2578) (fg_km3 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2578) (fg_km2_d2 hn hn1_0 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2520)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2578) (fg_km1_d2 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2578) (fg_km2_d2 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2651) (fg_km2_d2 hn hn1_0 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2506)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2578) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2578) (fg_km2_d2 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2632) (fg_km3 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2578)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2578) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2578) (fg_km2_d2 hn hn1_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2634) (fg_km2_d2 hn hn1_0 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2524)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1679) (fg_km2_d2 hn hn0_0 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2561) (fg_km2_d2 hn hn1_0 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1679) (fg_km2_d2 hn hn1_0 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2561)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2675) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2675) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2515) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2515)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2675) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2675) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2515) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2515)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2675) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2675) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2515) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2515)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2675) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2675) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2515) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2515)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2675) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2675) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2515) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2515)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2675) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2675) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2515) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2515)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2675) (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2675) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2515) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2515)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2675) (fg_km1_d2 hn hn1_10 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2675) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2515) (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2515)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2646) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2646) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2550) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2550)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2678) (fg_km2_d2 hn hn0_2 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2540) (fg_km2_d2 hn hn1_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2678) (fg_km2_d2 hn hn1_2 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2540)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2646) (fg_km1_d2 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2646) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2550) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2550)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2646) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2646) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2550) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2550)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2646) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2646) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2550) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2550)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2646) (fg_km1_d2 hn hn1_9 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2646) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2550) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2550)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1679) (fg_km2_d2 hn hn0_2 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2561) (fg_km2_d2 hn hn1_2 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1679) (fg_km2_d2 hn hn1_2 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2561)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2678) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2540) (fg_km2_d2 hn hn1_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2678) (fg_km2_d2 hn hn1_3 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2540)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2638) (fg_km2_d2 hn hn0_3 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2520) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2559) (fg_km2_d2 hn hn1_3 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2520)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2638) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2638) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2559) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2559)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2632) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2638) (fg_km2_d2 hn hn1_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2632) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2559)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2634) (fg_km2_d2 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2524) (fg_km2_d2 hn hn1_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2634) (fg_km2_d2 hn hn1_3 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2524)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1679) (fg_km2_d2 hn hn0_3 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2561) (fg_km2_d2 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1679) (fg_km2_d2 hn hn1_3 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2561)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2678) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2678) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2540) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2540)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2678) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2678) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2540) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2540)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2678) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2678) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2540) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2540)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2678) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2678) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2540) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2540)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2678) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2678) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2540) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2540)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2651) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2506) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2520) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2520)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2632) (fg_km4 hn hn0_6 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2632) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2632) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2520)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2634) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2524) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2634) (fg_km2_d2 hn hn1_6 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2524)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1679) (fg_km2_d2 hn hn0_6 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2561) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1679) (fg_km2_d2 hn hn1_6 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2561)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2632) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2651) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2632) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2506)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2634) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2524) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2634) (fg_km2_d2 hn hn1_7 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2524)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1679) (fg_km2_d2 hn hn0_7 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2561) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1679) (fg_km2_d2 hn hn1_7 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2561)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2632) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2632) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2634) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2524)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1679) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2561) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1679) (fg_km2_d2 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2561)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1679) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2561) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1679) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2561)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_2680 : FcLB (evalCNF [[6, 7], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9], [5, 6, 10]]) 13 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2489

theorem s_COVER_M8_2681 : FcLB (evalCNF [[1, 10], [5, 9], [0, 1, 9], [5, 6, 10]]) 7 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_0 s_COVER_M8_322

theorem s_COVER_M8_2682 : FcLB (evalCNF [[0, 7], [5, 9]]) 3 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_269

theorem s_COVER_M8_2683 : FcLB (evalCNF [[1], [0, 7], [5, 9]]) 4 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2682

theorem s_COVER_M8_2684 : FcLB (evalCNF [[0], [1, 10]]) 2 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_305

theorem s_COVER_M8_2685 : FcLB (evalCNF [[0, 7], [1, 10]]) 3 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2684

theorem s_COVER_M8_2686 : FcLB (evalCNF [[9], [0, 7], [1, 10]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2685

theorem s_COVER_M8_2687 : FcLB (evalCNF [[1], [9], [0, 7]]) 3 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_324

theorem s_COVER_M8_2688 : FcLB (evalCNF [[0, 7], [1, 10], [5, 9], [0, 1, 9]]) 7 :=
  cnf_f1_pair_cc (v1 := 10) (v2 := 5) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_501 s_COVER_M8_500 s_COVER_M8_2683 s_COVER_M8_2686 s_COVER_M8_2687

theorem s_COVER_M8_2689 : FcLB (evalCNF [[0, 1], [0, 7], [1, 10], [6, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_2690 : FcLB (evalCNF [[5], [0, 1], [0, 7], [1, 10], [6, 7]]) 6 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2689

theorem s_COVER_M8_2691 : FcLB (evalCNF [[0, 7], [1, 10], [5, 9], [6, 7], [0, 1, 9], [5, 6, 10]]) 9 :=
  have hn : isNormCNF [[0, 7], [1, 10], [5, 9], [6, 7], [0, 1, 9], [5, 6, 10]] = true := rfl
  have hr0_0 : restrictCNF [[0, 7], [1, 10], [5, 9], [6, 7], [0, 1, 9], [5, 6, 10]] 0 false = [[7], [1, 9], [1, 10], [5, 9], [5, 6, 10]] := rfl
  have hn0_0 : isNormCNF [[7], [1, 9], [1, 10], [5, 9], [5, 6, 10]] = true := rfl
  have hr1_0 : restrictCNF [[0, 7], [1, 10], [5, 9], [6, 7], [0, 1, 9], [5, 6, 10]] 0 true = [[1, 10], [5, 9], [6, 7], [5, 6, 10]] := rfl
  have hn1_0 : isNormCNF [[1, 10], [5, 9], [6, 7], [5, 6, 10]] = true := rfl
  have hr0_1 : restrictCNF [[0, 7], [1, 10], [5, 9], [6, 7], [0, 1, 9], [5, 6, 10]] 1 false = [[10], [0, 7], [0, 9], [5, 9], [6, 7]] := rfl
  have hr1_1 : restrictCNF [[0, 7], [1, 10], [5, 9], [6, 7], [0, 1, 9], [5, 6, 10]] 1 true = [[0, 7], [5, 9], [6, 7], [5, 6, 10]] := rfl
  have hr0_5 : restrictCNF [[0, 7], [1, 10], [5, 9], [6, 7], [0, 1, 9], [5, 6, 10]] 5 false = [[9], [0, 7], [1, 10], [6, 7], [6, 10]] := rfl
  have hn0_5 : isNormCNF [[9], [0, 7], [1, 10], [6, 7], [6, 10]] = true := rfl
  have hr1_5 : restrictCNF [[0, 7], [1, 10], [5, 9], [6, 7], [0, 1, 9], [5, 6, 10]] 5 true = [[0, 7], [1, 10], [6, 7], [0, 1, 9]] := rfl
  have hn1_5 : isNormCNF [[0, 7], [1, 10], [6, 7], [0, 1, 9]] = true := rfl
  have hr0_6 : restrictCNF [[0, 7], [1, 10], [5, 9], [6, 7], [0, 1, 9], [5, 6, 10]] 6 false = [[7], [1, 10], [5, 9], [5, 10], [0, 1, 9]] := rfl
  have hn0_6 : isNormCNF [[7], [1, 10], [5, 9], [5, 10], [0, 1, 9]] = true := rfl
  have hr1_6 : restrictCNF [[0, 7], [1, 10], [5, 9], [6, 7], [0, 1, 9], [5, 6, 10]] 6 true = [[0, 7], [1, 10], [5, 9], [0, 1, 9]] := rfl
  have hn1_6 : isNormCNF [[0, 7], [1, 10], [5, 9], [0, 1, 9]] = true := rfl
  have hr0_7 : restrictCNF [[0, 7], [1, 10], [5, 9], [6, 7], [0, 1, 9], [5, 6, 10]] 7 false = [[0], [6], [1, 10], [5, 9]] := rfl
  have hn0_7 : isNormCNF [[0], [6], [1, 10], [5, 9]] = true := rfl
  have hr1_7 : restrictCNF [[0, 7], [1, 10], [5, 9], [6, 7], [0, 1, 9], [5, 6, 10]] 7 true = [[1, 10], [5, 9], [0, 1, 9], [5, 6, 10]] := rfl
  have hn1_7 : isNormCNF [[1, 10], [5, 9], [0, 1, 9], [5, 6, 10]] = true := rfl
  have hr0_9 : restrictCNF [[0, 7], [1, 10], [5, 9], [6, 7], [0, 1, 9], [5, 6, 10]] 9 false = [[5], [0, 1], [0, 7], [1, 10], [6, 7]] := rfl
  have hn0_9 : isNormCNF [[5], [0, 1], [0, 7], [1, 10], [6, 7]] = true := rfl
  have hr1_9 : restrictCNF [[0, 7], [1, 10], [5, 9], [6, 7], [0, 1, 9], [5, 6, 10]] 9 true = [[0, 7], [1, 10], [6, 7], [5, 6, 10]] := rfl
  have hn1_9 : isNormCNF [[0, 7], [1, 10], [6, 7], [5, 6, 10]] = true := rfl
  have hr0_10 : restrictCNF [[0, 7], [1, 10], [5, 9], [6, 7], [0, 1, 9], [5, 6, 10]] 10 false = [[1], [0, 7], [5, 6], [5, 9], [6, 7]] := rfl
  have hn0_10 : isNormCNF [[1], [0, 7], [5, 6], [5, 9], [6, 7]] = true := rfl
  have hr1_10 : restrictCNF [[0, 7], [1, 10], [5, 9], [6, 7], [0, 1, 9], [5, 6, 10]] 10 true = [[0, 7], [5, 9], [6, 7], [0, 1, 9]] := rfl
  have hn1_10 : isNormCNF [[0, 7], [5, 9], [6, 7], [0, 1, 9]] = true := rfl
  cnf_first_gate (vs := [0, 1, 5, 6, 7, 9, 10]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_312) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_302) (fg_km2_d2 hn hn1_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_312) (fg_km2_d2 hn hn1_0 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_302)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_320) (fg_km2_d2 hn hn0_0 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_303) (fg_km2_d2 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_320) (fg_km2_d2 hn hn1_0 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_303)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_333) (fg_km2_d2 hn hn0_0 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2688) (fg_km2_d2 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_333) (fg_km2_d2 hn hn1_0 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2688)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_316) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2681) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_345) (fg_km2_d2 hn hn1_0 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2681)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2690) (fg_km2_d2 hn hn0_0 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_298) (fg_km2_d2 hn hn1_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2690) (fg_km2_d2 hn hn1_0 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_298)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_515) (fg_km2_d2 hn hn0_0 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_310) (fg_km2_d2 hn hn1_0 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_515) (fg_km2_d2 hn hn1_0 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_310)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_312) (fg_km1_d2 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_312) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_302) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_302)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_312) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_312) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_302) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_302)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_312) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_312) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_302) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_302)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_312) (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_312) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_302) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_302)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_312) (fg_km1_d2 hn hn1_10 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_312) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_302) (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_302)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_320) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_320) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_303) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_303)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_320) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2681) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_303) (fg_km2_d2 hn hn1_5 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2681)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_320) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_320) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_303) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_303)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_320) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_320) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_303) (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_303)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_333) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2681) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2688) (fg_km2_d2 hn hn1_6 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2681)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2690) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_298) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2690) (fg_km2_d2 hn hn1_6 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_298)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_515) (fg_km2_d2 hn hn0_6 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_310) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_515) (fg_km2_d2 hn hn1_6 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_310)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2690) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_298) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2681) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2681)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_515) (fg_km2_d2 hn hn0_7 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_310) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2681) (fg_km1_d2 hn hn1_10 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2681)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_515) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_310) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_515) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_310)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_2692 : FcLB (evalCNF [[0, 7], [1, 10], [6, 7], [0, 1, 9], [5, 6, 10]]) 9 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2642

theorem s_COVER_M8_2693 : FcLB (evalCNF [[0, 7], [1, 10], [6, 7], [0, 1, 9], [4, 5, 9], [5, 6, 10]]) 11 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_2691 s_COVER_M8_2692

theorem s_COVER_M8_2694 : FcLB (evalCNF [[0, 7], [6, 7], [0, 1, 9], [1, 2, 10], [4, 5, 9], [5, 6, 10]]) 12 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2693

theorem s_COVER_M8_2695 : FcLB (evalCNF [[6, 7], [0, 1, 9], [0, 7, 8], [1, 2, 10], [4, 5, 9], [5, 6, 10]]) 13 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2694

theorem s_COVER_M8_2696 : FcLB (evalCNF [[4, 5], [4, 8], [5, 6], [6, 7], [7, 8]]) 7 :=
  have hn : isNormCNF [[4, 5], [4, 8], [5, 6], [6, 7], [7, 8]] = true := rfl
  have hr0_4 : restrictCNF [[4, 5], [4, 8], [5, 6], [6, 7], [7, 8]] 4 false = [[5], [8], [6, 7]] := rfl
  have hn0_4 : isNormCNF [[5], [8], [6, 7]] = true := rfl
  have hr1_4 : restrictCNF [[4, 5], [4, 8], [5, 6], [6, 7], [7, 8]] 4 true = [[5, 6], [6, 7], [7, 8]] := rfl
  have hn1_4 : isNormCNF [[5, 6], [6, 7], [7, 8]] = true := rfl
  have hr0_5 : restrictCNF [[4, 5], [4, 8], [5, 6], [6, 7], [7, 8]] 5 false = [[4], [6], [7, 8]] := rfl
  have hn0_5 : isNormCNF [[4], [6], [7, 8]] = true := rfl
  have hr1_5 : restrictCNF [[4, 5], [4, 8], [5, 6], [6, 7], [7, 8]] 5 true = [[4, 8], [6, 7], [7, 8]] := rfl
  have hn1_5 : isNormCNF [[4, 8], [6, 7], [7, 8]] = true := rfl
  have hr0_6 : restrictCNF [[4, 5], [4, 8], [5, 6], [6, 7], [7, 8]] 6 false = [[5], [7], [4, 8]] := rfl
  have hn0_6 : isNormCNF [[5], [7], [4, 8]] = true := rfl
  have hr1_6 : restrictCNF [[4, 5], [4, 8], [5, 6], [6, 7], [7, 8]] 6 true = [[4, 5], [4, 8], [7, 8]] := rfl
  have hn1_6 : isNormCNF [[4, 5], [4, 8], [7, 8]] = true := rfl
  have hr0_7 : restrictCNF [[4, 5], [4, 8], [5, 6], [6, 7], [7, 8]] 7 false = [[6], [8], [4, 5]] := rfl
  have hn0_7 : isNormCNF [[6], [8], [4, 5]] = true := rfl
  have hr1_7 : restrictCNF [[4, 5], [4, 8], [5, 6], [6, 7], [7, 8]] 7 true = [[4, 5], [4, 8], [5, 6]] := rfl
  have hr0_8 : restrictCNF [[4, 5], [4, 8], [5, 6], [6, 7], [7, 8]] 8 false = [[4], [7], [5, 6]] := rfl
  have hn0_8 : isNormCNF [[4], [7], [5, 6]] = true := rfl
  have hr1_8 : restrictCNF [[4, 5], [4, 8], [5, 6], [6, 7], [7, 8]] 8 true = [[4, 5], [5, 6], [6, 7]] := rfl
  have hn1_8 : isNormCNF [[4, 5], [5, 6], [6, 7]] = true := rfl
  cnf_first_gate (vs := [4, 5, 6, 7, 8]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2248 rfl (le_of_ble rfl) s_COVER_M8_1031) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2246) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1031) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1031)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2248 rfl (le_of_ble rfl) s_COVER_M8_1031) (fg_km2_d2 hn hn0_4 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2247) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1031) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1031)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2471 rfl (le_of_ble rfl) s_COVER_M8_1770) (fg_km2_d2 hn hn0_4 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1770) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1031) (fg_km2_d2 hn hn1_4 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1770)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2248 rfl (le_of_ble rfl) s_COVER_M8_1031) (fg_km2_d2 hn hn0_4 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1449) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1031) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1031)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2472 rfl (le_of_ble rfl) s_COVER_M8_2247) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2247) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2246) (fg_km2_d2 hn hn1_5 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2247)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2471 rfl (le_of_ble rfl) s_COVER_M8_1770) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1770) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2246) (fg_km2_d2 hn hn1_5 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1770)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2249 rfl (le_of_ble rfl) s_COVER_M8_2246) (fg_km2_d2 hn hn0_5 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1449) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2246) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2246)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2471 rfl (le_of_ble rfl) s_COVER_M8_1770) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1770) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2247) (fg_km2_d2 hn hn1_6 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1770)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2472 rfl (le_of_ble rfl) s_COVER_M8_2247) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1449) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2247) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2247)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2471 rfl (le_of_ble rfl) s_COVER_M8_1770) (fg_km2_d2 hn hn0_7 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1449) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1770) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1770)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_COVER_M8_2697 : FcLB (evalCNF [[4, 5], [5, 6], [6, 7], [7, 8], [3, 4, 8]]) 8 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2696

theorem s_COVER_M8_2698 : FcLB (evalCNF [[4, 5], [5, 6], [6, 7], [0, 7, 8], [3, 4, 8]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2697

theorem s_COVER_M8_2699 : FcLB (evalCNF [[4, 5], [6, 7], [0, 7, 8], [3, 4, 8], [5, 6, 10]]) 10 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2698

theorem s_COVER_M8_2700 : FcLB (evalCNF [[2, 3], [4, 5], [6, 7], [0, 7, 8], [3, 4, 8], [5, 6, 10]]) 11 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2699

theorem s_COVER_M8_2701 : FcLB (evalCNF [[2, 3], [2, 10], [3, 4]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_2702 : FcLB (evalCNF [[4], [10], [2, 3]]) 3 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2440

theorem s_COVER_M8_2703 : FcLB (evalCNF [[3], [5], [2, 10]]) 3 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_203

theorem s_COVER_M8_2704 : FcLB (evalCNF [[2, 3], [2, 10], [3, 4], [4, 5], [5, 10]]) 7 :=
  have hn : isNormCNF [[2, 3], [2, 10], [3, 4], [4, 5], [5, 10]] = true := rfl
  have hr0_2 : restrictCNF [[2, 3], [2, 10], [3, 4], [4, 5], [5, 10]] 2 false = [[3], [10], [4, 5]] := rfl
  have hn0_2 : isNormCNF [[3], [10], [4, 5]] = true := rfl
  have hr1_2 : restrictCNF [[2, 3], [2, 10], [3, 4], [4, 5], [5, 10]] 2 true = [[3, 4], [4, 5], [5, 10]] := rfl
  have hr0_3 : restrictCNF [[2, 3], [2, 10], [3, 4], [4, 5], [5, 10]] 3 false = [[2], [4], [5, 10]] := rfl
  have hn0_3 : isNormCNF [[2], [4], [5, 10]] = true := rfl
  have hr1_3 : restrictCNF [[2, 3], [2, 10], [3, 4], [4, 5], [5, 10]] 3 true = [[2, 10], [4, 5], [5, 10]] := rfl
  have hn1_3 : isNormCNF [[2, 10], [4, 5], [5, 10]] = true := rfl
  have hr0_4 : restrictCNF [[2, 3], [2, 10], [3, 4], [4, 5], [5, 10]] 4 false = [[3], [5], [2, 10]] := rfl
  have hn0_4 : isNormCNF [[3], [5], [2, 10]] = true := rfl
  have hr1_4 : restrictCNF [[2, 3], [2, 10], [3, 4], [4, 5], [5, 10]] 4 true = [[2, 3], [2, 10], [5, 10]] := rfl
  have hn1_4 : isNormCNF [[2, 3], [2, 10], [5, 10]] = true := rfl
  have hr0_5 : restrictCNF [[2, 3], [2, 10], [3, 4], [4, 5], [5, 10]] 5 false = [[4], [10], [2, 3]] := rfl
  have hn0_5 : isNormCNF [[4], [10], [2, 3]] = true := rfl
  have hr1_5 : restrictCNF [[2, 3], [2, 10], [3, 4], [4, 5], [5, 10]] 5 true = [[2, 3], [2, 10], [3, 4]] := rfl
  have hn1_5 : isNormCNF [[2, 3], [2, 10], [3, 4]] = true := rfl
  have hr0_10 : restrictCNF [[2, 3], [2, 10], [3, 4], [4, 5], [5, 10]] 10 false = [[2], [5], [3, 4]] := rfl
  have hn0_10 : isNormCNF [[2], [5], [3, 4]] = true := rfl
  have hr1_10 : restrictCNF [[2, 3], [2, 10], [3, 4], [4, 5], [5, 10]] 10 true = [[2, 3], [3, 4], [4, 5]] := rfl
  have hn1_10 : isNormCNF [[2, 3], [3, 4], [4, 5]] = true := rfl
  cnf_first_gate (vs := [2, 3, 4, 5, 10]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2456 rfl (le_of_ble rfl) s_COVER_M8_2453) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2451) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2453) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2453)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2456 rfl (le_of_ble rfl) s_COVER_M8_2453) (fg_km2_d2 hn hn0_2 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2454) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2453) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2453)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2456 rfl (le_of_ble rfl) s_COVER_M8_2453) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2701) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2453) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2453)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_2 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2456 rfl (le_of_ble rfl) s_COVER_M8_2453) (fg_km2_d2 hn hn0_2 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1542) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2453) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2453)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2459 rfl (le_of_ble rfl) s_COVER_M8_2451) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2454) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2451) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2451)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2702 rfl (le_of_ble rfl) s_COVER_M8_2701) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2701) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2451) (fg_km2_d2 hn hn1_3 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2701)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2459 rfl (le_of_ble rfl) s_COVER_M8_2451) (fg_km2_d2 hn hn0_3 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1542) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2451) (fg_km1_d2 hn hn1_10 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2451)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2702 rfl (le_of_ble rfl) s_COVER_M8_2701) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2701) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2454) (fg_km2_d2 hn hn1_4 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2701)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_4 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2703 rfl (le_of_ble rfl) s_COVER_M8_2454) (fg_km2_d2 hn hn0_4 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1542) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2454) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2454)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2702 rfl (le_of_ble rfl) s_COVER_M8_2701) (fg_km2_d2 hn hn0_5 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1542) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2701) (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2701)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_COVER_M8_2705 : FcLB (evalCNF [[2, 3], [2, 10], [3, 4], [4, 5], [5, 6, 10]]) 8 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2704

theorem s_COVER_M8_2706 : FcLB (evalCNF [[2, 3], [3, 4], [4, 5], [1, 2, 10], [5, 6, 10]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2705

theorem s_COVER_M8_2707 : FcLB (evalCNF [[2, 3], [4, 5], [1, 2, 10], [3, 4, 8], [5, 6, 10]]) 10 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2706

theorem s_COVER_M8_2708 : FcLB (evalCNF [[2, 3], [4, 5], [6, 7], [1, 2, 10], [3, 4, 8], [5, 6, 10]]) 11 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2707

theorem s_COVER_M8_2709 : FcLB (evalCNF [[0, 1], [0, 7], [6, 7], [1, 2, 10], [5, 6, 10]]) 9 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2537

theorem s_COVER_M8_2710 : FcLB (evalCNF [[0, 1], [6, 7], [0, 7, 8], [1, 2, 10], [5, 6, 10]]) 10 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2709

theorem s_COVER_M8_2711 : FcLB (evalCNF [[0, 1], [2, 3], [6, 7], [0, 7, 8], [1, 2, 10], [5, 6, 10]]) 11 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2710

theorem s_COVER_M8_2712 : FcLB (evalCNF [[0, 1], [6, 7], [0, 7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_2713 : FcLB (evalCNF [[3, 8], [6, 7], [0, 7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_2714 : FcLB (evalCNF [[0, 1], [6, 7]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_80

theorem s_COVER_M8_2715 : FcLB (evalCNF [[8], [0, 1], [6, 7]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2714

theorem s_COVER_M8_2716 : FcLB (evalCNF [[3, 8], [6, 7]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_83

theorem s_COVER_M8_2717 : FcLB (evalCNF [[0], [3, 8], [6, 7]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2716

theorem s_COVER_M8_2718 : FcLB (evalCNF [[0, 1], [3, 8], [6, 7], [0, 7, 8]]) 7 :=
  cnf_f1_pair_cc (v1 := 3) (v2 := 1) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_2712 s_COVER_M8_2713 s_COVER_M8_2715 s_COVER_M8_2717 s_COVER_M8_1599

theorem s_COVER_M8_2719 : FcLB (evalCNF [[0, 1], [6, 7], [0, 7, 8], [3, 4, 8]]) 8 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2718

theorem s_COVER_M8_2720 : FcLB (evalCNF [[0, 1], [4, 5], [6, 7], [0, 7, 8], [3, 4, 8]]) 9 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2719

theorem s_COVER_M8_2721 : FcLB (evalCNF [[0, 1], [4, 8], [6, 7], [0, 7, 8]]) 7 :=
  cnf_f1_pair_cc (v1 := 4) (v2 := 1) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_2712 s_COVER_M8_1502 s_COVER_M8_2715 s_COVER_M8_1598 s_COVER_M8_1599

theorem s_COVER_M8_2722 : FcLB (evalCNF [[0, 1], [6, 7], [0, 7, 8], [3, 4, 8]]) 8 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2721

theorem s_COVER_M8_2723 : FcLB (evalCNF [[0, 1], [2, 3], [6, 7], [0, 7, 8], [3, 4, 8]]) 9 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2722

theorem s_COVER_M8_2724 : FcLB (evalCNF [[4], [0, 1], [6, 7], [0, 7, 8]]) 6 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2712

theorem s_COVER_M8_2725 : FcLB (evalCNF [[0, 1], [4, 5], [6, 7], [0, 7, 8]]) 7 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2724

theorem s_COVER_M8_2726 : FcLB (evalCNF [[3], [0, 1], [4, 5], [6, 7], [0, 7, 8]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2725

theorem s_COVER_M8_2727 : FcLB (evalCNF [[2], [0, 1], [6, 7], [0, 7, 8]]) 6 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2712

theorem s_COVER_M8_2728 : FcLB (evalCNF [[0, 1], [2, 3], [6, 7], [0, 7, 8]]) 7 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2727

theorem s_COVER_M8_2729 : FcLB (evalCNF [[4], [0, 1], [2, 3], [6, 7], [0, 7, 8]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2728

theorem s_COVER_M8_2730 : FcLB (evalCNF [[0, 1], [6, 7], [0, 7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_2731 : FcLB (evalCNF [[3], [0, 1], [6, 7], [0, 7, 8]]) 6 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2730

theorem s_COVER_M8_2732 : FcLB (evalCNF [[3], [4], [0, 1], [6, 7], [0, 7, 8]]) 7 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2731

theorem s_COVER_M8_2733 : FcLB (evalCNF [[0, 1], [2, 3], [4, 5], [6, 7], [0, 7, 8], [3, 4, 8]]) 11 :=
  cnf_f1_pair_cc (v1 := 2) (v2 := 5) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_2720 s_COVER_M8_2723 s_COVER_M8_2726 s_COVER_M8_2729 s_COVER_M8_2732

theorem s_COVER_M8_2734 : FcLB (evalCNF [[4, 5], [4, 8], [5, 6], [6, 7], [7, 8]]) 7 :=
  have hn : isNormCNF [[4, 5], [4, 8], [5, 6], [6, 7], [7, 8]] = true := rfl
  have hr0_4 : restrictCNF [[4, 5], [4, 8], [5, 6], [6, 7], [7, 8]] 4 false = [[5], [8], [6, 7]] := rfl
  have hn0_4 : isNormCNF [[5], [8], [6, 7]] = true := rfl
  have hr1_4 : restrictCNF [[4, 5], [4, 8], [5, 6], [6, 7], [7, 8]] 4 true = [[5, 6], [6, 7], [7, 8]] := rfl
  have hr0_5 : restrictCNF [[4, 5], [4, 8], [5, 6], [6, 7], [7, 8]] 5 false = [[4], [6], [7, 8]] := rfl
  have hn0_5 : isNormCNF [[4], [6], [7, 8]] = true := rfl
  have hr1_5 : restrictCNF [[4, 5], [4, 8], [5, 6], [6, 7], [7, 8]] 5 true = [[4, 8], [6, 7], [7, 8]] := rfl
  have hn1_5 : isNormCNF [[4, 8], [6, 7], [7, 8]] = true := rfl
  have hr0_6 : restrictCNF [[4, 5], [4, 8], [5, 6], [6, 7], [7, 8]] 6 false = [[5], [7], [4, 8]] := rfl
  have hn0_6 : isNormCNF [[5], [7], [4, 8]] = true := rfl
  have hr1_6 : restrictCNF [[4, 5], [4, 8], [5, 6], [6, 7], [7, 8]] 6 true = [[4, 5], [4, 8], [7, 8]] := rfl
  have hn1_6 : isNormCNF [[4, 5], [4, 8], [7, 8]] = true := rfl
  have hr0_7 : restrictCNF [[4, 5], [4, 8], [5, 6], [6, 7], [7, 8]] 7 false = [[6], [8], [4, 5]] := rfl
  have hn0_7 : isNormCNF [[6], [8], [4, 5]] = true := rfl
  have hr1_7 : restrictCNF [[4, 5], [4, 8], [5, 6], [6, 7], [7, 8]] 7 true = [[4, 5], [4, 8], [5, 6]] := rfl
  have hn1_7 : isNormCNF [[4, 5], [4, 8], [5, 6]] = true := rfl
  have hr0_8 : restrictCNF [[4, 5], [4, 8], [5, 6], [6, 7], [7, 8]] 8 false = [[4], [7], [5, 6]] := rfl
  have hn0_8 : isNormCNF [[4], [7], [5, 6]] = true := rfl
  have hr1_8 : restrictCNF [[4, 5], [4, 8], [5, 6], [6, 7], [7, 8]] 8 true = [[4, 5], [5, 6], [6, 7]] := rfl
  have hn1_8 : isNormCNF [[4, 5], [5, 6], [6, 7]] = true := rfl
  cnf_first_gate (vs := [4, 5, 6, 7, 8]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2248 rfl (le_of_ble rfl) s_COVER_M8_1031) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2246) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1031) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1031)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2248 rfl (le_of_ble rfl) s_COVER_M8_1031) (fg_km2_d2 hn hn0_4 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2247) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1031) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1031)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2248 rfl (le_of_ble rfl) s_COVER_M8_1031) (fg_km2_d2 hn hn0_4 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1770) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1031) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1031)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2248 rfl (le_of_ble rfl) s_COVER_M8_1031) (fg_km2_d2 hn hn0_4 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1646) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1031) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1031)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2249 rfl (le_of_ble rfl) s_COVER_M8_2246) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2247) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2246) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2246)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2471 rfl (le_of_ble rfl) s_COVER_M8_1770) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1770) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2246) (fg_km2_d2 hn hn1_5 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1770)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2249 rfl (le_of_ble rfl) s_COVER_M8_2246) (fg_km2_d2 hn hn0_5 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1646) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2246) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2246)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2471 rfl (le_of_ble rfl) s_COVER_M8_1770) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1770) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2247) (fg_km2_d2 hn hn1_6 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1770)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2472 rfl (le_of_ble rfl) s_COVER_M8_2247) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1646) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2247) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2247)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2471 rfl (le_of_ble rfl) s_COVER_M8_1770) (fg_km2_d2 hn hn0_7 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1646) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1770) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1770)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_COVER_M8_2735 : FcLB (evalCNF [[4, 5], [4, 8], [5, 6], [6, 7], [0, 7, 8]]) 8 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2734

theorem s_COVER_M8_2736 : FcLB (evalCNF [[4, 5], [5, 6], [6, 7], [0, 7, 8], [3, 4, 8]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2735

theorem s_COVER_M8_2737 : FcLB (evalCNF [[4, 5], [6, 7], [0, 7, 8], [3, 4, 8], [5, 6, 10]]) 10 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2736

theorem s_COVER_M8_2738 : FcLB (evalCNF [[0, 1], [4, 5], [6, 7], [0, 7, 8], [3, 4, 8], [5, 6, 10]]) 11 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2737

theorem s_COVER_M8_2739 : FcLB (evalCNF [[2, 3], [2, 10], [3, 4], [4, 5], [5, 10]]) 7 :=
  have hn : isNormCNF [[2, 3], [2, 10], [3, 4], [4, 5], [5, 10]] = true := rfl
  have hr0_2 : restrictCNF [[2, 3], [2, 10], [3, 4], [4, 5], [5, 10]] 2 false = [[3], [10], [4, 5]] := rfl
  have hn0_2 : isNormCNF [[3], [10], [4, 5]] = true := rfl
  have hr1_2 : restrictCNF [[2, 3], [2, 10], [3, 4], [4, 5], [5, 10]] 2 true = [[3, 4], [4, 5], [5, 10]] := rfl
  have hn1_2 : isNormCNF [[3, 4], [4, 5], [5, 10]] = true := rfl
  have hr0_3 : restrictCNF [[2, 3], [2, 10], [3, 4], [4, 5], [5, 10]] 3 false = [[2], [4], [5, 10]] := rfl
  have hn0_3 : isNormCNF [[2], [4], [5, 10]] = true := rfl
  have hr1_3 : restrictCNF [[2, 3], [2, 10], [3, 4], [4, 5], [5, 10]] 3 true = [[2, 10], [4, 5], [5, 10]] := rfl
  have hn1_3 : isNormCNF [[2, 10], [4, 5], [5, 10]] = true := rfl
  have hr0_4 : restrictCNF [[2, 3], [2, 10], [3, 4], [4, 5], [5, 10]] 4 false = [[3], [5], [2, 10]] := rfl
  have hn0_4 : isNormCNF [[3], [5], [2, 10]] = true := rfl
  have hr1_4 : restrictCNF [[2, 3], [2, 10], [3, 4], [4, 5], [5, 10]] 4 true = [[2, 3], [2, 10], [5, 10]] := rfl
  have hn1_4 : isNormCNF [[2, 3], [2, 10], [5, 10]] = true := rfl
  have hr0_5 : restrictCNF [[2, 3], [2, 10], [3, 4], [4, 5], [5, 10]] 5 false = [[4], [10], [2, 3]] := rfl
  have hn0_5 : isNormCNF [[4], [10], [2, 3]] = true := rfl
  have hr1_5 : restrictCNF [[2, 3], [2, 10], [3, 4], [4, 5], [5, 10]] 5 true = [[2, 3], [2, 10], [3, 4]] := rfl
  have hr0_10 : restrictCNF [[2, 3], [2, 10], [3, 4], [4, 5], [5, 10]] 10 false = [[2], [5], [3, 4]] := rfl
  have hn0_10 : isNormCNF [[2], [5], [3, 4]] = true := rfl
  have hr1_10 : restrictCNF [[2, 3], [2, 10], [3, 4], [4, 5], [5, 10]] 10 true = [[2, 3], [3, 4], [4, 5]] := rfl
  have hn1_10 : isNormCNF [[2, 3], [3, 4], [4, 5]] = true := rfl
  cnf_first_gate (vs := [2, 3, 4, 5, 10]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2456 rfl (le_of_ble rfl) s_COVER_M8_2453) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2451) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2453) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2453)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2456 rfl (le_of_ble rfl) s_COVER_M8_2453) (fg_km2_d2 hn hn0_2 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2454) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2453) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2453)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2702 rfl (le_of_ble rfl) s_COVER_M8_2701) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2701) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2453) (fg_km2_d2 hn hn1_2 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2701)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_2 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2456 rfl (le_of_ble rfl) s_COVER_M8_2453) (fg_km2_d2 hn hn0_2 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2205) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2453) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2453)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_4 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2703 rfl (le_of_ble rfl) s_COVER_M8_2454) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2454) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2451) (fg_km2_d2 hn hn1_3 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2454)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2702 rfl (le_of_ble rfl) s_COVER_M8_2701) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2701) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2451) (fg_km2_d2 hn hn1_3 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2701)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2459 rfl (le_of_ble rfl) s_COVER_M8_2451) (fg_km2_d2 hn hn0_3 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2205) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2451) (fg_km1_d2 hn hn1_10 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2451)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2702 rfl (le_of_ble rfl) s_COVER_M8_2701) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2701) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2454) (fg_km2_d2 hn hn1_4 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2701)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_4 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2703 rfl (le_of_ble rfl) s_COVER_M8_2454) (fg_km2_d2 hn hn0_4 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2205) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2454) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2454)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2702 rfl (le_of_ble rfl) s_COVER_M8_2701) (fg_km2_d2 hn hn0_5 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2205) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2701) (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2701)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_COVER_M8_2740 : FcLB (evalCNF [[2, 3], [3, 4], [4, 5], [5, 10], [1, 2, 10]]) 8 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2739

theorem s_COVER_M8_2741 : FcLB (evalCNF [[2, 3], [3, 4], [4, 5], [1, 2, 10], [5, 6, 10]]) 9 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2740

theorem s_COVER_M8_2742 : FcLB (evalCNF [[2, 3], [4, 5], [1, 2, 10], [3, 4, 8], [5, 6, 10]]) 10 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2741

theorem s_COVER_M8_2743 : FcLB (evalCNF [[0, 1], [2, 3], [4, 5], [1, 2, 10], [3, 4, 8], [5, 6, 10]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2742

theorem s_COVER_M8_2744 : FcLB (evalCNF [[0, 1], [0, 8], [1, 2], [2, 3], [3, 8]]) 7 :=
  have hn : isNormCNF [[0, 1], [0, 8], [1, 2], [2, 3], [3, 8]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 3], [3, 8]] 0 false = [[1], [8], [2, 3]] := rfl
  have hn0_0 : isNormCNF [[1], [8], [2, 3]] = true := rfl
  have hr1_0 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 3], [3, 8]] 0 true = [[1, 2], [2, 3], [3, 8]] := rfl
  have hr0_1 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 3], [3, 8]] 1 false = [[0], [2], [3, 8]] := rfl
  have hn0_1 : isNormCNF [[0], [2], [3, 8]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 3], [3, 8]] 1 true = [[0, 8], [2, 3], [3, 8]] := rfl
  have hn1_1 : isNormCNF [[0, 8], [2, 3], [3, 8]] = true := rfl
  have hr0_2 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 3], [3, 8]] 2 false = [[1], [3], [0, 8]] := rfl
  have hn0_2 : isNormCNF [[1], [3], [0, 8]] = true := rfl
  have hr1_2 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 3], [3, 8]] 2 true = [[0, 1], [0, 8], [3, 8]] := rfl
  have hn1_2 : isNormCNF [[0, 1], [0, 8], [3, 8]] = true := rfl
  have hr0_3 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 3], [3, 8]] 3 false = [[2], [8], [0, 1]] := rfl
  have hn0_3 : isNormCNF [[2], [8], [0, 1]] = true := rfl
  have hr1_3 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 3], [3, 8]] 3 true = [[0, 1], [0, 8], [1, 2]] := rfl
  have hn1_3 : isNormCNF [[0, 1], [0, 8], [1, 2]] = true := rfl
  have hr0_8 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 3], [3, 8]] 8 false = [[0], [3], [1, 2]] := rfl
  have hn0_8 : isNormCNF [[0], [3], [1, 2]] = true := rfl
  have hr1_8 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 3], [3, 8]] 8 true = [[0, 1], [1, 2], [2, 3]] := rfl
  have hn1_8 : isNormCNF [[0, 1], [1, 2], [2, 3]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 8]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_1 hr0_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_386 rfl (le_of_ble rfl) s_COVER_M8_376) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_374) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_376) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_376)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_2 hr0_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_386 rfl (le_of_ble rfl) s_COVER_M8_376) (fg_km2_d2 hn hn0_0 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_377) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_376) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_376)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_386 rfl (le_of_ble rfl) s_COVER_M8_376) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_375) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_376) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_376)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_386 rfl (le_of_ble rfl) s_COVER_M8_376) (fg_km2_d2 hn hn0_0 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_404) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_376) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_376)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_2 hr0_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_387 rfl (le_of_ble rfl) s_COVER_M8_374) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_377) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_374) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_374)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_3 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_383 rfl (le_of_ble rfl) s_COVER_M8_375) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_375) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_374) (fg_km2_d2 hn hn1_1 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_375)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_387 rfl (le_of_ble rfl) s_COVER_M8_374) (fg_km2_d2 hn hn0_1 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_404) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_374) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_374)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_3 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_383 rfl (le_of_ble rfl) s_COVER_M8_375) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_375) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_377) (fg_km2_d2 hn hn1_2 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_375)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_381 rfl (le_of_ble rfl) s_COVER_M8_377) (fg_km2_d2 hn hn0_2 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_404) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_377) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_377)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_383 rfl (le_of_ble rfl) s_COVER_M8_375) (fg_km2_d2 hn hn0_3 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_404) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_375) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_375)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_COVER_M8_2745 : FcLB (evalCNF [[0, 1], [0, 8], [1, 2], [2, 3], [3, 4, 8]]) 8 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2744

theorem s_COVER_M8_2746 : FcLB (evalCNF [[0, 1], [1, 2], [2, 3], [0, 7, 8], [3, 4, 8]]) 9 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2745

theorem s_COVER_M8_2747 : FcLB (evalCNF [[0, 1], [2, 3], [0, 7, 8], [1, 2, 10], [3, 4, 8]]) 10 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2746

theorem s_COVER_M8_2748 : FcLB (evalCNF [[0, 1], [2, 3], [4, 5], [0, 7, 8], [1, 2, 10], [3, 4, 8]]) 11 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2747

theorem s_COVER_M8_2749 : FcLB (evalCNF [[0, 1], [2, 3], [1, 2, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

end FcKernel.Certs
