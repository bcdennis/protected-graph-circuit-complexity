import FcKernel.CertHelpers
import FcKernel.Certs.COVER_M8_c0
import FcKernel.Certs.COVER_M8_c1
import FcKernel.Certs.COVER_M8_c2
import FcKernel.Certs.COVER_M8_c3
import FcKernel.Certs.COVER_M8_c4

namespace FcKernel.Certs

set_option maxHeartbeats 4000000 in
theorem s_COVER_M8_1250 : FcLB (evalCNF [[0, 8], [0, 9], [2, 10], [3, 8], [5, 9], [6, 11], [2, 3, 11], [5, 6, 10]]) 12 :=
  have hn : isNormCNF [[0, 8], [0, 9], [2, 10], [3, 8], [5, 9], [6, 11], [2, 3, 11], [5, 6, 10]] = true := rfl
  have hr0_0 : restrictCNF [[0, 8], [0, 9], [2, 10], [3, 8], [5, 9], [6, 11], [2, 3, 11], [5, 6, 10]] 0 false = [[8], [9], [2, 10], [6, 11], [2, 3, 11], [5, 6, 10]] := rfl
  have hn0_0 : isNormCNF [[8], [9], [2, 10], [6, 11], [2, 3, 11], [5, 6, 10]] = true := rfl
  have hr1_0 : restrictCNF [[0, 8], [0, 9], [2, 10], [3, 8], [5, 9], [6, 11], [2, 3, 11], [5, 6, 10]] 0 true = [[2, 10], [3, 8], [5, 9], [6, 11], [2, 3, 11], [5, 6, 10]] := rfl
  have hn1_0 : isNormCNF [[2, 10], [3, 8], [5, 9], [6, 11], [2, 3, 11], [5, 6, 10]] = true := rfl
  have hr0_2 : restrictCNF [[0, 8], [0, 9], [2, 10], [3, 8], [5, 9], [6, 11], [2, 3, 11], [5, 6, 10]] 2 false = [[10], [0, 8], [0, 9], [3, 8], [3, 11], [5, 9], [6, 11]] := rfl
  have hn0_2 : isNormCNF [[10], [0, 8], [0, 9], [3, 8], [3, 11], [5, 9], [6, 11]] = true := rfl
  have hr1_2 : restrictCNF [[0, 8], [0, 9], [2, 10], [3, 8], [5, 9], [6, 11], [2, 3, 11], [5, 6, 10]] 2 true = [[0, 8], [0, 9], [3, 8], [5, 9], [6, 11], [5, 6, 10]] := rfl
  have hn1_2 : isNormCNF [[0, 8], [0, 9], [3, 8], [5, 9], [6, 11], [5, 6, 10]] = true := rfl
  have hr0_3 : restrictCNF [[0, 8], [0, 9], [2, 10], [3, 8], [5, 9], [6, 11], [2, 3, 11], [5, 6, 10]] 3 false = [[8], [0, 9], [2, 10], [2, 11], [5, 9], [6, 11], [5, 6, 10]] := rfl
  have hn0_3 : isNormCNF [[8], [0, 9], [2, 10], [2, 11], [5, 9], [6, 11], [5, 6, 10]] = true := rfl
  have hr1_3 : restrictCNF [[0, 8], [0, 9], [2, 10], [3, 8], [5, 9], [6, 11], [2, 3, 11], [5, 6, 10]] 3 true = [[0, 8], [0, 9], [2, 10], [5, 9], [6, 11], [5, 6, 10]] := rfl
  have hn1_3 : isNormCNF [[0, 8], [0, 9], [2, 10], [5, 9], [6, 11], [5, 6, 10]] = true := rfl
  have hr0_5 : restrictCNF [[0, 8], [0, 9], [2, 10], [3, 8], [5, 9], [6, 11], [2, 3, 11], [5, 6, 10]] 5 false = [[9], [0, 8], [2, 10], [3, 8], [6, 10], [6, 11], [2, 3, 11]] := rfl
  have hn0_5 : isNormCNF [[9], [0, 8], [2, 10], [3, 8], [6, 10], [6, 11], [2, 3, 11]] = true := rfl
  have hr1_5 : restrictCNF [[0, 8], [0, 9], [2, 10], [3, 8], [5, 9], [6, 11], [2, 3, 11], [5, 6, 10]] 5 true = [[0, 8], [0, 9], [2, 10], [3, 8], [6, 11], [2, 3, 11]] := rfl
  have hn1_5 : isNormCNF [[0, 8], [0, 9], [2, 10], [3, 8], [6, 11], [2, 3, 11]] = true := rfl
  have hr0_6 : restrictCNF [[0, 8], [0, 9], [2, 10], [3, 8], [5, 9], [6, 11], [2, 3, 11], [5, 6, 10]] 6 false = [[11], [0, 8], [0, 9], [2, 10], [3, 8], [5, 9], [5, 10]] := rfl
  have hn0_6 : isNormCNF [[11], [0, 8], [0, 9], [2, 10], [3, 8], [5, 9], [5, 10]] = true := rfl
  have hr1_6 : restrictCNF [[0, 8], [0, 9], [2, 10], [3, 8], [5, 9], [6, 11], [2, 3, 11], [5, 6, 10]] 6 true = [[0, 8], [0, 9], [2, 10], [3, 8], [5, 9], [2, 3, 11]] := rfl
  have hn1_6 : isNormCNF [[0, 8], [0, 9], [2, 10], [3, 8], [5, 9], [2, 3, 11]] = true := rfl
  have hr0_8 : restrictCNF [[0, 8], [0, 9], [2, 10], [3, 8], [5, 9], [6, 11], [2, 3, 11], [5, 6, 10]] 8 false = [[0], [3], [2, 10], [5, 9], [6, 11], [5, 6, 10]] := rfl
  have hr1_8 : restrictCNF [[0, 8], [0, 9], [2, 10], [3, 8], [5, 9], [6, 11], [2, 3, 11], [5, 6, 10]] 8 true = [[0, 9], [2, 10], [5, 9], [6, 11], [2, 3, 11], [5, 6, 10]] := rfl
  have hr0_9 : restrictCNF [[0, 8], [0, 9], [2, 10], [3, 8], [5, 9], [6, 11], [2, 3, 11], [5, 6, 10]] 9 false = [[0], [5], [2, 10], [3, 8], [6, 11], [2, 3, 11]] := rfl
  have hn0_9 : isNormCNF [[0], [5], [2, 10], [3, 8], [6, 11], [2, 3, 11]] = true := rfl
  have hr1_9 : restrictCNF [[0, 8], [0, 9], [2, 10], [3, 8], [5, 9], [6, 11], [2, 3, 11], [5, 6, 10]] 9 true = [[0, 8], [2, 10], [3, 8], [6, 11], [2, 3, 11], [5, 6, 10]] := rfl
  have hn1_9 : isNormCNF [[0, 8], [2, 10], [3, 8], [6, 11], [2, 3, 11], [5, 6, 10]] = true := rfl
  have hr0_10 : restrictCNF [[0, 8], [0, 9], [2, 10], [3, 8], [5, 9], [6, 11], [2, 3, 11], [5, 6, 10]] 10 false = [[2], [0, 8], [0, 9], [3, 8], [5, 6], [5, 9], [6, 11]] := rfl
  have hn0_10 : isNormCNF [[2], [0, 8], [0, 9], [3, 8], [5, 6], [5, 9], [6, 11]] = true := rfl
  have hr1_10 : restrictCNF [[0, 8], [0, 9], [2, 10], [3, 8], [5, 9], [6, 11], [2, 3, 11], [5, 6, 10]] 10 true = [[0, 8], [0, 9], [3, 8], [5, 9], [6, 11], [2, 3, 11]] := rfl
  have hn1_10 : isNormCNF [[0, 8], [0, 9], [3, 8], [5, 9], [6, 11], [2, 3, 11]] = true := rfl
  have hr0_11 : restrictCNF [[0, 8], [0, 9], [2, 10], [3, 8], [5, 9], [6, 11], [2, 3, 11], [5, 6, 10]] 11 false = [[6], [0, 8], [0, 9], [2, 3], [2, 10], [3, 8], [5, 9]] := rfl
  have hn0_11 : isNormCNF [[6], [0, 8], [0, 9], [2, 3], [2, 10], [3, 8], [5, 9]] = true := rfl
  have hr1_11 : restrictCNF [[0, 8], [0, 9], [2, 10], [3, 8], [5, 9], [6, 11], [2, 3, 11], [5, 6, 10]] 11 true = [[0, 8], [0, 9], [2, 10], [3, 8], [5, 9], [5, 6, 10]] := rfl
  have hn1_11 : isNormCNF [[0, 8], [0, 9], [2, 10], [3, 8], [5, 9], [5, 6, 10]] = true := rfl
  cnf_first_gate (vs := [0, 2, 3, 5, 6, 8, 9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1249) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1249) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1218) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1218)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1249) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1249) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1218) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1218)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1249) (fg_km1_d2 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1249) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1218) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1218)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1249) (fg_km1_d2 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1249) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1218) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1218)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1240) (fg_km2_d2 hn hn0_0 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1219) (fg_km2_d2 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1240) (fg_km2_d2 hn hn1_0 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1219)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1249) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1249) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1218) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1218)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1249) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1249) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1218) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1218)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1249) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1249) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1218) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1218)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1242) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1228) (fg_km2_d2 hn hn1_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1242) (fg_km2_d2 hn hn1_2 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1228)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1244) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1231) (fg_km2_d2 hn hn1_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1244) (fg_km2_d2 hn hn1_2 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1231)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1234) (fg_km2_d2 hn hn0_2 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1225) (fg_km2_d2 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1234) (fg_km2_d2 hn hn1_2 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1225)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1240) (fg_km2_d2 hn hn0_2 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1219) (fg_km2_d2 hn hn1_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1240) (fg_km2_d2 hn hn1_2 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1219)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1246) (fg_km2_d2 hn hn0_2 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1220) (fg_km2_d2 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1246) (fg_km2_d2 hn hn1_2 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1220)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1173) (fg_km2_d2 hn hn0_2 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1120) (fg_km2_d2 hn hn1_2 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1173) (fg_km2_d2 hn hn1_2 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1120)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1176) (fg_km2_d2 hn hn0_2 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1150) (fg_km2_d2 hn hn1_2 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1176) (fg_km2_d2 hn hn1_2 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1150)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1242) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1242) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1228) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1228)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1242) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1242) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1228) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1228)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1240) (fg_km2_d2 hn hn0_3 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1219) (fg_km2_d2 hn hn1_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1240) (fg_km2_d2 hn hn1_3 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1219)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1242) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1242) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1228) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1228)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1242) (fg_km1_d2 hn hn1_10 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1242) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1228) (fg_km1_d2 hn hn1_10 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1228)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1242) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1242) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1228) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1228)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1234) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1225) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1234) (fg_km2_d2 hn hn1_5 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1225)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1240) (fg_km2_d2 hn hn0_5 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1219) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1240) (fg_km2_d2 hn hn1_5 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1219)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1246) (fg_km2_d2 hn hn0_5 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1220) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1246) (fg_km2_d2 hn hn1_5 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1220)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1244) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1244) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1231) (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1231)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1176) (fg_km2_d2 hn hn0_5 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1150) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1176) (fg_km2_d2 hn hn1_5 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1150)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1240) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1219) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1240) (fg_km2_d2 hn hn1_6 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1219)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1234) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1234) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1225) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1225)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1234) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1234) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1225) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1225)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1234) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1234) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1225) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1225)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1240) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1240) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1219) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1219)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1240) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1240) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1219) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1219)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1240) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1240) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1219) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1219)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1246) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1246) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1220) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1220)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1246) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1246) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1220) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1220)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1176) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1150) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1176) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1150)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_1251 : FcLB (evalCNF [[0, 7], [0, 9], [5, 6], [5, 9], [6, 7]]) 7 :=
  have hn : isNormCNF [[0, 7], [0, 9], [5, 6], [5, 9], [6, 7]] = true := rfl
  have hr0_0 : restrictCNF [[0, 7], [0, 9], [5, 6], [5, 9], [6, 7]] 0 false = [[7], [9], [5, 6]] := rfl
  have hn0_0 : isNormCNF [[7], [9], [5, 6]] = true := rfl
  have hr1_0 : restrictCNF [[0, 7], [0, 9], [5, 6], [5, 9], [6, 7]] 0 true = [[5, 6], [5, 9], [6, 7]] := rfl
  have hn1_0 : isNormCNF [[5, 6], [5, 9], [6, 7]] = true := rfl
  have hr0_5 : restrictCNF [[0, 7], [0, 9], [5, 6], [5, 9], [6, 7]] 5 false = [[6], [9], [0, 7]] := rfl
  have hn0_5 : isNormCNF [[6], [9], [0, 7]] = true := rfl
  have hr1_5 : restrictCNF [[0, 7], [0, 9], [5, 6], [5, 9], [6, 7]] 5 true = [[0, 7], [0, 9], [6, 7]] := rfl
  have hn1_5 : isNormCNF [[0, 7], [0, 9], [6, 7]] = true := rfl
  have hr0_6 : restrictCNF [[0, 7], [0, 9], [5, 6], [5, 9], [6, 7]] 6 false = [[5], [7], [0, 9]] := rfl
  have hn0_6 : isNormCNF [[5], [7], [0, 9]] = true := rfl
  have hr1_6 : restrictCNF [[0, 7], [0, 9], [5, 6], [5, 9], [6, 7]] 6 true = [[0, 7], [0, 9], [5, 9]] := rfl
  have hn1_6 : isNormCNF [[0, 7], [0, 9], [5, 9]] = true := rfl
  have hr0_7 : restrictCNF [[0, 7], [0, 9], [5, 6], [5, 9], [6, 7]] 7 false = [[0], [6], [5, 9]] := rfl
  have hn0_7 : isNormCNF [[0], [6], [5, 9]] = true := rfl
  have hr1_7 : restrictCNF [[0, 7], [0, 9], [5, 6], [5, 9], [6, 7]] 7 true = [[0, 9], [5, 6], [5, 9]] := rfl
  have hn1_7 : isNormCNF [[0, 9], [5, 6], [5, 9]] = true := rfl
  have hr0_9 : restrictCNF [[0, 7], [0, 9], [5, 6], [5, 9], [6, 7]] 9 false = [[0], [5], [6, 7]] := rfl
  have hn0_9 : isNormCNF [[0], [5], [6, 7]] = true := rfl
  have hr1_9 : restrictCNF [[0, 7], [0, 9], [5, 6], [5, 9], [6, 7]] 9 true = [[0, 7], [5, 6], [6, 7]] := rfl
  cnf_first_gate (vs := [0, 5, 6, 7, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1069 rfl (le_of_ble rfl) s_COVER_M8_532) (fg_km2_d2 hn hn0_0 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_986) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_532) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_532)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_273 rfl (le_of_ble rfl) s_COVER_M8_256) (fg_km2_d2 hn hn0_0 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_256) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_532) (fg_km2_d2 hn hn1_0 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_256)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1069 rfl (le_of_ble rfl) s_COVER_M8_532) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_258) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_532) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_532)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1070 rfl (le_of_ble rfl) s_COVER_M8_988) (fg_km2_d2 hn hn0_0 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_988) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_532) (fg_km2_d2 hn hn1_0 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_988)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_273 rfl (le_of_ble rfl) s_COVER_M8_256) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_256) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_986) (fg_km2_d2 hn hn1_5 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_256)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_270 rfl (le_of_ble rfl) s_COVER_M8_258) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_258) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_986) (fg_km2_d2 hn hn1_5 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_258)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1070 rfl (le_of_ble rfl) s_COVER_M8_988) (fg_km2_d2 hn hn0_5 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_988) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_986) (fg_km2_d2 hn hn1_5 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_988)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_273 rfl (le_of_ble rfl) s_COVER_M8_256) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_258) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_256) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_256)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1070 rfl (le_of_ble rfl) s_COVER_M8_988) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_988) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_256) (fg_km2_d2 hn hn1_6 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_988)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_7 hr0_7 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1070 rfl (le_of_ble rfl) s_COVER_M8_988) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_988) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_258) (fg_km2_d2 hn hn1_7 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_988)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_COVER_M8_1252 : FcLB (evalCNF [[0, 7], [0, 9], [5, 9], [6, 7], [5, 6, 10]]) 8 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1251

theorem s_COVER_M8_1253 : FcLB (evalCNF [[0, 9], [5, 9], [6, 7], [0, 7, 8], [5, 6, 10]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1252

theorem s_COVER_M8_1254 : FcLB (evalCNF [[0, 9], [5, 9], [0, 7, 8], [5, 6, 10], [6, 7, 11]]) 10 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1253

theorem s_COVER_M8_1255 : FcLB (evalCNF [[0, 9], [2, 10], [5, 9], [0, 7, 8], [5, 6, 10], [6, 7, 11]]) 11 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1254

theorem s_COVER_M8_1256 : FcLB (evalCNF [[2, 3], [2, 10], [3, 8], [6, 7], [6, 10], [7, 8]]) 8 :=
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
  cnf_first_gate (vs := [2, 3, 6, 7, 8, 10]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_3 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_591 rfl (le_of_ble rfl) s_COVER_M8_587) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_587) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_353) (fg_km2_d2 hn hn1_2 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_587)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_594 rfl (le_of_ble rfl) s_COVER_M8_588) (fg_km2_d2 hn hn0_2 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_588) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_353) (fg_km2_d2 hn hn1_2 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_588)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_366 rfl (le_of_ble rfl) s_COVER_M8_353) (fg_km2_d2 hn hn0_2 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_351) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_353) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_353)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_597 rfl (le_of_ble rfl) s_COVER_M8_354) (fg_km2_d2 hn hn0_2 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_354) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_353) (fg_km2_d2 hn hn1_2 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_354)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_2 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_366 rfl (le_of_ble rfl) s_COVER_M8_353) (fg_km2_d2 hn hn0_2 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_352) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_353) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_353)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_594 rfl (le_of_ble rfl) s_COVER_M8_588) (fg_km2_d2 hn hn0_3 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_588) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_587) (fg_km2_d2 hn hn1_3 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_588)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_591 rfl (le_of_ble rfl) s_COVER_M8_587) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_351) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_587) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_587)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_591 rfl (le_of_ble rfl) s_COVER_M8_587) (fg_km2_d2 hn hn0_3 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_354) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_587) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_587)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_591 rfl (le_of_ble rfl) s_COVER_M8_587) (fg_km2_d2 hn hn0_3 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_352) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_587) (fg_km1_d2 hn hn1_10 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_587)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_594 rfl (le_of_ble rfl) s_COVER_M8_588) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_351) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_588) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_588)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_594 rfl (le_of_ble rfl) s_COVER_M8_588) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_354) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_588) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_588)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_594 rfl (le_of_ble rfl) s_COVER_M8_588) (fg_km2_d2 hn hn0_6 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_352) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_588) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_588)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_7 hr0_7 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_597 rfl (le_of_ble rfl) s_COVER_M8_354) (fg_km2_d2 hn hn0_7 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_354) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_351) (fg_km2_d2 hn hn1_7 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_354)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_7 hr0_7 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_369 rfl (le_of_ble rfl) s_COVER_M8_352) (fg_km2_d2 hn hn0_7 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_352) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_351) (fg_km2_d2 hn hn1_7 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_352)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_597 rfl (le_of_ble rfl) s_COVER_M8_354) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_352) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_354) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_354)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_1257 : FcLB (evalCNF [[2, 10], [3, 8], [6, 10], [7, 8], [2, 3, 11], [6, 7, 11]]) 9 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1256

theorem s_COVER_M8_1258 : FcLB (evalCNF [[2, 10], [3, 8], [7, 8], [2, 3, 11], [5, 6, 10], [6, 7, 11]]) 10 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1257

theorem s_COVER_M8_1259 : FcLB (evalCNF [[9], [2, 10], [3, 8], [7, 8], [2, 3, 11], [5, 6, 10], [6, 7, 11]]) 11 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1258

theorem s_COVER_M8_1260 : FcLB (evalCNF [[0, 9], [3, 8], [7, 11], [0, 7, 8], [2, 3, 11]]) 9 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_187 s_COVER_M8_68

theorem s_COVER_M8_1261 : FcLB (evalCNF [[0, 9], [2, 10], [3, 8], [7, 11], [0, 7, 8], [2, 3, 11]]) 10 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1260

theorem s_COVER_M8_1262 : FcLB (evalCNF [[2, 10], [3, 8], [7, 11], [0, 7, 8], [2, 3, 11]]) 9 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_199 s_COVER_M8_206

theorem s_COVER_M8_1263 : FcLB (evalCNF [[2, 10], [3, 8], [5, 10], [7, 11], [0, 7, 8], [2, 3, 11]]) 10 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1262

theorem s_COVER_M8_1264 : FcLB (evalCNF [[0, 9], [3, 8], [5, 9], [7, 11], [0, 7, 8], [2, 3, 11]]) 10 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1260

theorem s_COVER_M8_1265 : FcLB (evalCNF [[8], [0, 9], [5, 9], [5, 10]]) 5 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_139

theorem s_COVER_M8_1266 : FcLB (evalCNF [[0, 8], [0, 9], [5, 9], [5, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1267 : FcLB (evalCNF [[0, 8], [0, 9], [3, 8], [5, 9], [5, 10]]) 7 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_1265 s_COVER_M8_1266

theorem s_COVER_M8_1268 : FcLB (evalCNF [[0, 9], [3, 8], [5, 9], [5, 10], [0, 7, 8]]) 8 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1267

theorem s_COVER_M8_1269 : FcLB (evalCNF [[0, 9], [2, 10], [3, 8], [5, 9], [5, 10], [0, 7, 8]]) 9 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1268

theorem s_COVER_M8_1270 : FcLB (evalCNF [[0, 9], [2, 3], [2, 10], [5, 9], [5, 10]]) 7 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_191 s_COVER_M8_192

theorem s_COVER_M8_1271 : FcLB (evalCNF [[0, 9], [2, 3], [2, 10], [3, 8], [5, 9], [5, 10]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1270

theorem s_COVER_M8_1272 : FcLB (evalCNF [[7], [0, 9], [2, 3], [2, 10], [3, 8], [5, 9], [5, 10]]) 9 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1271

theorem s_COVER_M8_1273 : FcLB (evalCNF [[2, 10], [7, 11], [2, 3, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1274 : FcLB (evalCNF [[2, 10], [7, 11]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_26

theorem s_COVER_M8_1275 : FcLB (evalCNF [[3], [2, 10], [7, 11]]) 4 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1274

theorem s_COVER_M8_1276 : FcLB (evalCNF [[2, 10], [3, 8]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_807

theorem s_COVER_M8_1277 : FcLB (evalCNF [[11], [2, 10], [3, 8]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1276

theorem s_COVER_M8_1278 : FcLB (evalCNF [[3], [11], [2, 10]]) 3 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_16

theorem s_COVER_M8_1279 : FcLB (evalCNF [[2, 10], [3, 8], [7, 11], [2, 3, 11]]) 7 :=
  cnf_f1_pair_cc (v1 := 8) (v2 := 7) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_1273 s_COVER_M8_878 s_COVER_M8_1275 s_COVER_M8_1277 s_COVER_M8_1278

theorem s_COVER_M8_1280 : FcLB (evalCNF [[0], [2, 10], [3, 8], [7, 11], [2, 3, 11]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1279

theorem s_COVER_M8_1281 : FcLB (evalCNF [[0], [5], [2, 10], [3, 8], [7, 11], [2, 3, 11]]) 9 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1280

theorem s_COVER_M8_1282 : FcLB (evalCNF [[2, 10], [3, 8], [5, 10], [7, 8], [7, 11], [2, 3, 11]]) 8 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_136

theorem s_COVER_M8_1283 : FcLB (evalCNF [[9], [2, 10], [3, 8], [5, 10], [7, 8], [7, 11], [2, 3, 11]]) 9 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1282

theorem s_COVER_M8_1284 : FcLB (evalCNF [[2], [0, 9], [3, 8], [7, 11], [0, 7, 8]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_150

theorem s_COVER_M8_1285 : FcLB (evalCNF [[2], [5], [0, 9], [3, 8], [7, 11], [0, 7, 8]]) 9 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1284

theorem s_COVER_M8_1286 : FcLB (evalCNF [[9], [3, 8], [7, 11], [0, 7, 8], [2, 3, 11]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_106

theorem s_COVER_M8_1287 : FcLB (evalCNF [[9], [10], [3, 8], [7, 11], [0, 7, 8], [2, 3, 11]]) 9 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1286

set_option maxHeartbeats 4000000 in
theorem s_COVER_M8_1288 : FcLB (evalCNF [[0, 9], [2, 10], [3, 8], [5, 9], [5, 10], [7, 11], [0, 7, 8], [2, 3, 11]]) 12 :=
  have hn : isNormCNF [[0, 9], [2, 10], [3, 8], [5, 9], [5, 10], [7, 11], [0, 7, 8], [2, 3, 11]] = true := rfl
  have hr0_0 : restrictCNF [[0, 9], [2, 10], [3, 8], [5, 9], [5, 10], [7, 11], [0, 7, 8], [2, 3, 11]] 0 false = [[9], [2, 10], [3, 8], [5, 10], [7, 8], [7, 11], [2, 3, 11]] := rfl
  have hn0_0 : isNormCNF [[9], [2, 10], [3, 8], [5, 10], [7, 8], [7, 11], [2, 3, 11]] = true := rfl
  have hr1_0 : restrictCNF [[0, 9], [2, 10], [3, 8], [5, 9], [5, 10], [7, 11], [0, 7, 8], [2, 3, 11]] 0 true = [[2, 10], [3, 8], [5, 9], [5, 10], [7, 11], [2, 3, 11]] := rfl
  have hn1_0 : isNormCNF [[2, 10], [3, 8], [5, 9], [5, 10], [7, 11], [2, 3, 11]] = true := rfl
  have hr0_2 : restrictCNF [[0, 9], [2, 10], [3, 8], [5, 9], [5, 10], [7, 11], [0, 7, 8], [2, 3, 11]] 2 false = [[10], [0, 9], [3, 8], [3, 11], [5, 9], [7, 11], [0, 7, 8]] := rfl
  have hn0_2 : isNormCNF [[10], [0, 9], [3, 8], [3, 11], [5, 9], [7, 11], [0, 7, 8]] = true := rfl
  have hr1_2 : restrictCNF [[0, 9], [2, 10], [3, 8], [5, 9], [5, 10], [7, 11], [0, 7, 8], [2, 3, 11]] 2 true = [[0, 9], [3, 8], [5, 9], [5, 10], [7, 11], [0, 7, 8]] := rfl
  have hn1_2 : isNormCNF [[0, 9], [3, 8], [5, 9], [5, 10], [7, 11], [0, 7, 8]] = true := rfl
  have hr0_3 : restrictCNF [[0, 9], [2, 10], [3, 8], [5, 9], [5, 10], [7, 11], [0, 7, 8], [2, 3, 11]] 3 false = [[8], [0, 9], [2, 10], [2, 11], [5, 9], [5, 10], [7, 11]] := rfl
  have hn0_3 : isNormCNF [[8], [0, 9], [2, 10], [2, 11], [5, 9], [5, 10], [7, 11]] = true := rfl
  have hr1_3 : restrictCNF [[0, 9], [2, 10], [3, 8], [5, 9], [5, 10], [7, 11], [0, 7, 8], [2, 3, 11]] 3 true = [[0, 9], [2, 10], [5, 9], [5, 10], [7, 11], [0, 7, 8]] := rfl
  have hn1_3 : isNormCNF [[0, 9], [2, 10], [5, 9], [5, 10], [7, 11], [0, 7, 8]] = true := rfl
  have hr0_5 : restrictCNF [[0, 9], [2, 10], [3, 8], [5, 9], [5, 10], [7, 11], [0, 7, 8], [2, 3, 11]] 5 false = [[9], [10], [3, 8], [7, 11], [0, 7, 8], [2, 3, 11]] := rfl
  have hn0_5 : isNormCNF [[9], [10], [3, 8], [7, 11], [0, 7, 8], [2, 3, 11]] = true := rfl
  have hr1_5 : restrictCNF [[0, 9], [2, 10], [3, 8], [5, 9], [5, 10], [7, 11], [0, 7, 8], [2, 3, 11]] 5 true = [[0, 9], [2, 10], [3, 8], [7, 11], [0, 7, 8], [2, 3, 11]] := rfl
  have hn1_5 : isNormCNF [[0, 9], [2, 10], [3, 8], [7, 11], [0, 7, 8], [2, 3, 11]] = true := rfl
  have hr0_7 : restrictCNF [[0, 9], [2, 10], [3, 8], [5, 9], [5, 10], [7, 11], [0, 7, 8], [2, 3, 11]] 7 false = [[11], [0, 8], [0, 9], [2, 10], [3, 8], [5, 9], [5, 10]] := rfl
  have hn0_7 : isNormCNF [[11], [0, 8], [0, 9], [2, 10], [3, 8], [5, 9], [5, 10]] = true := rfl
  have hr1_7 : restrictCNF [[0, 9], [2, 10], [3, 8], [5, 9], [5, 10], [7, 11], [0, 7, 8], [2, 3, 11]] 7 true = [[0, 9], [2, 10], [3, 8], [5, 9], [5, 10], [2, 3, 11]] := rfl
  have hn1_7 : isNormCNF [[0, 9], [2, 10], [3, 8], [5, 9], [5, 10], [2, 3, 11]] = true := rfl
  have hr0_8 : restrictCNF [[0, 9], [2, 10], [3, 8], [5, 9], [5, 10], [7, 11], [0, 7, 8], [2, 3, 11]] 8 false = [[3], [0, 7], [0, 9], [2, 10], [5, 9], [5, 10], [7, 11]] := rfl
  have hn0_8 : isNormCNF [[3], [0, 7], [0, 9], [2, 10], [5, 9], [5, 10], [7, 11]] = true := rfl
  have hr1_8 : restrictCNF [[0, 9], [2, 10], [3, 8], [5, 9], [5, 10], [7, 11], [0, 7, 8], [2, 3, 11]] 8 true = [[0, 9], [2, 10], [5, 9], [5, 10], [7, 11], [2, 3, 11]] := rfl
  have hn1_8 : isNormCNF [[0, 9], [2, 10], [5, 9], [5, 10], [7, 11], [2, 3, 11]] = true := rfl
  have hr0_9 : restrictCNF [[0, 9], [2, 10], [3, 8], [5, 9], [5, 10], [7, 11], [0, 7, 8], [2, 3, 11]] 9 false = [[0], [5], [2, 10], [3, 8], [7, 11], [2, 3, 11]] := rfl
  have hr1_9 : restrictCNF [[0, 9], [2, 10], [3, 8], [5, 9], [5, 10], [7, 11], [0, 7, 8], [2, 3, 11]] 9 true = [[2, 10], [3, 8], [5, 10], [7, 11], [0, 7, 8], [2, 3, 11]] := rfl
  have hr0_10 : restrictCNF [[0, 9], [2, 10], [3, 8], [5, 9], [5, 10], [7, 11], [0, 7, 8], [2, 3, 11]] 10 false = [[2], [5], [0, 9], [3, 8], [7, 11], [0, 7, 8]] := rfl
  have hn0_10 : isNormCNF [[2], [5], [0, 9], [3, 8], [7, 11], [0, 7, 8]] = true := rfl
  have hr1_10 : restrictCNF [[0, 9], [2, 10], [3, 8], [5, 9], [5, 10], [7, 11], [0, 7, 8], [2, 3, 11]] 10 true = [[0, 9], [3, 8], [5, 9], [7, 11], [0, 7, 8], [2, 3, 11]] := rfl
  have hn1_10 : isNormCNF [[0, 9], [3, 8], [5, 9], [7, 11], [0, 7, 8], [2, 3, 11]] = true := rfl
  have hr0_11 : restrictCNF [[0, 9], [2, 10], [3, 8], [5, 9], [5, 10], [7, 11], [0, 7, 8], [2, 3, 11]] 11 false = [[7], [0, 9], [2, 3], [2, 10], [3, 8], [5, 9], [5, 10]] := rfl
  have hn0_11 : isNormCNF [[7], [0, 9], [2, 3], [2, 10], [3, 8], [5, 9], [5, 10]] = true := rfl
  have hr1_11 : restrictCNF [[0, 9], [2, 10], [3, 8], [5, 9], [5, 10], [7, 11], [0, 7, 8], [2, 3, 11]] 11 true = [[0, 9], [2, 10], [3, 8], [5, 9], [5, 10], [0, 7, 8]] := rfl
  have hn1_11 : isNormCNF [[0, 9], [2, 10], [3, 8], [5, 9], [5, 10], [0, 7, 8]] = true := rfl
  cnf_first_gate (vs := [0, 2, 3, 5, 7, 8, 9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1283) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1283) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_819) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_819)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1283) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1283) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_819) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_819)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1287) (fg_km2_d2 hn hn0_0 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1261) (fg_km2_d2 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1287) (fg_km2_d2 hn hn1_0 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1261)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1283) (fg_km1_d2 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1283) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_819) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_819)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1283) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1283) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_819) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_819)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1281) (fg_km2_d2 hn hn0_0 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1263) (fg_km2_d2 hn hn1_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1281) (fg_km2_d2 hn hn1_0 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1263)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1283) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1283) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_819) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_819)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1283) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1283) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_819) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_819)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_218) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_218) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_71) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_71)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1287) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1261) (fg_km2_d2 hn hn1_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1287) (fg_km2_d2 hn hn1_2 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1261)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_198) (fg_km2_d2 hn hn0_2 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_167) (fg_km2_d2 hn hn1_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_198) (fg_km2_d2 hn hn1_2 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_167)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_218) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_218) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_71) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_71)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1281) (fg_km2_d2 hn hn0_2 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1263) (fg_km2_d2 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1281) (fg_km2_d2 hn hn1_2 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1263)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1285) (fg_km2_d2 hn hn0_2 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1264) (fg_km2_d2 hn hn1_2 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1285) (fg_km2_d2 hn hn1_2 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1264)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1272) (fg_km2_d2 hn hn0_2 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1269) (fg_km2_d2 hn hn1_2 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1272) (fg_km2_d2 hn hn1_2 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1269)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1287) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1261) (fg_km2_d2 hn hn1_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1287) (fg_km2_d2 hn hn1_3 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1261)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_198) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_167) (fg_km2_d2 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_198) (fg_km2_d2 hn hn1_3 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_167)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_195) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_195) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_144) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_144)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1281) (fg_km2_d2 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1263) (fg_km2_d2 hn hn1_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1281) (fg_km2_d2 hn hn1_3 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1263)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1285) (fg_km2_d2 hn hn0_3 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1264) (fg_km2_d2 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1285) (fg_km2_d2 hn hn1_3 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1264)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1272) (fg_km2_d2 hn hn0_3 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1269) (fg_km2_d2 hn hn1_3 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1272) (fg_km2_d2 hn hn1_3 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1269)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1287) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1287) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1261) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1261)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1287) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1287) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1261) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1261)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1281) (fg_km2_d2 hn hn0_5 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1263) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1281) (fg_km2_d2 hn hn1_5 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1263)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1287) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1287) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1261) (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1261)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1287) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1287) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1261) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1261)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_198) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_198) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_167) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_167)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1281) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1263) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1281) (fg_km2_d2 hn hn1_7 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1263)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1285) (fg_km2_d2 hn hn0_7 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1264) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1285) (fg_km2_d2 hn hn1_7 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1264)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1272) (fg_km2_d2 hn hn0_7 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1269) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1272) (fg_km2_d2 hn hn1_7 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1269)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1281) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1263) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1281) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1263)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1285) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1264) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1285) (fg_km2_d2 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1264)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1272) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1269) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1272) (fg_km2_d2 hn hn1_8 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1269)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1281) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1281) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1263) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1263)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1281) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1281) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1263) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1263)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1272) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1269) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1272) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1269)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_1289 : FcLB (evalCNF [[9], [2, 10], [3, 8], [6, 10], [0, 7, 8], [2, 3, 11], [6, 7, 11]]) 11 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_620

theorem s_COVER_M8_1290 : FcLB (evalCNF [[2, 10], [2, 11], [6, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1291 : FcLB (evalCNF [[2, 10], [2, 11], [5, 6, 10]]) 5 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1290

theorem s_COVER_M8_1292 : FcLB (evalCNF [[2, 10], [2, 11], [5, 6, 10], [6, 7, 11]]) 7 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_919 s_COVER_M8_1291

theorem s_COVER_M8_1293 : FcLB (evalCNF [[9], [2, 10], [2, 11], [5, 6, 10], [6, 7, 11]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1292

theorem s_COVER_M8_1294 : FcLB (evalCNF [[2, 10], [2, 11], [6, 7, 11]]) 5 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_851

theorem s_COVER_M8_1295 : FcLB (evalCNF [[2, 10], [2, 11], [5, 6, 10], [6, 7, 11]]) 7 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_838 s_COVER_M8_1294

theorem s_COVER_M8_1296 : FcLB (evalCNF [[2, 10], [2, 11], [5, 9], [5, 6, 10], [6, 7, 11]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1295

theorem s_COVER_M8_1297 : FcLB (evalCNF [[0, 9], [2, 10], [2, 11], [5, 9], [5, 6, 10], [6, 7, 11]]) 10 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_1293 s_COVER_M8_1296

theorem s_COVER_M8_1298 : FcLB (evalCNF [[8], [0, 9], [2, 10], [2, 11], [5, 9], [5, 6, 10], [6, 7, 11]]) 11 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1297

theorem s_COVER_M8_1299 : FcLB (evalCNF [[0, 7], [0, 9], [5, 6], [5, 9], [6, 7]]) 7 :=
  have hn : isNormCNF [[0, 7], [0, 9], [5, 6], [5, 9], [6, 7]] = true := rfl
  have hr0_0 : restrictCNF [[0, 7], [0, 9], [5, 6], [5, 9], [6, 7]] 0 false = [[7], [9], [5, 6]] := rfl
  have hn0_0 : isNormCNF [[7], [9], [5, 6]] = true := rfl
  have hr1_0 : restrictCNF [[0, 7], [0, 9], [5, 6], [5, 9], [6, 7]] 0 true = [[5, 6], [5, 9], [6, 7]] := rfl
  have hn1_0 : isNormCNF [[5, 6], [5, 9], [6, 7]] = true := rfl
  have hr0_5 : restrictCNF [[0, 7], [0, 9], [5, 6], [5, 9], [6, 7]] 5 false = [[6], [9], [0, 7]] := rfl
  have hn0_5 : isNormCNF [[6], [9], [0, 7]] = true := rfl
  have hr1_5 : restrictCNF [[0, 7], [0, 9], [5, 6], [5, 9], [6, 7]] 5 true = [[0, 7], [0, 9], [6, 7]] := rfl
  have hn1_5 : isNormCNF [[0, 7], [0, 9], [6, 7]] = true := rfl
  have hr0_6 : restrictCNF [[0, 7], [0, 9], [5, 6], [5, 9], [6, 7]] 6 false = [[5], [7], [0, 9]] := rfl
  have hn0_6 : isNormCNF [[5], [7], [0, 9]] = true := rfl
  have hr1_6 : restrictCNF [[0, 7], [0, 9], [5, 6], [5, 9], [6, 7]] 6 true = [[0, 7], [0, 9], [5, 9]] := rfl
  have hn1_6 : isNormCNF [[0, 7], [0, 9], [5, 9]] = true := rfl
  have hr0_7 : restrictCNF [[0, 7], [0, 9], [5, 6], [5, 9], [6, 7]] 7 false = [[0], [6], [5, 9]] := rfl
  have hn0_7 : isNormCNF [[0], [6], [5, 9]] = true := rfl
  have hr1_7 : restrictCNF [[0, 7], [0, 9], [5, 6], [5, 9], [6, 7]] 7 true = [[0, 9], [5, 6], [5, 9]] := rfl
  have hr0_9 : restrictCNF [[0, 7], [0, 9], [5, 6], [5, 9], [6, 7]] 9 false = [[0], [5], [6, 7]] := rfl
  have hn0_9 : isNormCNF [[0], [5], [6, 7]] = true := rfl
  have hr1_9 : restrictCNF [[0, 7], [0, 9], [5, 6], [5, 9], [6, 7]] 9 true = [[0, 7], [5, 6], [6, 7]] := rfl
  have hn1_9 : isNormCNF [[0, 7], [5, 6], [6, 7]] = true := rfl
  cnf_first_gate (vs := [0, 5, 6, 7, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_263 rfl (le_of_ble rfl) s_COVER_M8_259) (fg_km2_d2 hn hn0_0 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_259) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_260) (fg_km2_d2 hn hn1_0 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_259)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_993 rfl (le_of_ble rfl) s_COVER_M8_260) (fg_km2_d2 hn hn0_0 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_987) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_260) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_260)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_994 rfl (le_of_ble rfl) s_COVER_M8_985) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_985) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_260) (fg_km2_d2 hn hn1_0 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_985)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_993 rfl (le_of_ble rfl) s_COVER_M8_260) (fg_km2_d2 hn hn0_0 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_257) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_260) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_260)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_263 rfl (le_of_ble rfl) s_COVER_M8_259) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_987) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_259) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_259)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_994 rfl (le_of_ble rfl) s_COVER_M8_985) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_985) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_259) (fg_km2_d2 hn hn1_5 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_985)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_263 rfl (le_of_ble rfl) s_COVER_M8_259) (fg_km2_d2 hn hn0_5 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_257) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_259) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_259)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_994 rfl (le_of_ble rfl) s_COVER_M8_985) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_985) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_987) (fg_km2_d2 hn hn1_6 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_985)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_266 rfl (le_of_ble rfl) s_COVER_M8_257) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_257) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_987) (fg_km2_d2 hn hn1_6 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_257)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_994 rfl (le_of_ble rfl) s_COVER_M8_985) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_257) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_985) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_985)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_COVER_M8_1300 : FcLB (evalCNF [[0, 7], [0, 9], [5, 9], [6, 7], [5, 6, 10]]) 8 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1299

theorem s_COVER_M8_1301 : FcLB (evalCNF [[0, 7], [0, 9], [5, 9], [5, 6, 10], [6, 7, 11]]) 9 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1300

theorem s_COVER_M8_1302 : FcLB (evalCNF [[0, 7], [0, 9], [2, 10], [5, 9], [5, 6, 10], [6, 7, 11]]) 10 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1301

theorem s_COVER_M8_1303 : FcLB (evalCNF [[3], [0, 7], [0, 9], [2, 10], [5, 9], [5, 6, 10], [6, 7, 11]]) 11 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1302

set_option maxHeartbeats 4000000 in
theorem s_COVER_M8_1304 : FcLB (evalCNF [[0, 9], [2, 10], [3, 8], [5, 9], [0, 7, 8], [2, 3, 11], [5, 6, 10], [6, 7, 11]]) 14 :=
  have hn : isNormCNF [[0, 9], [2, 10], [3, 8], [5, 9], [0, 7, 8], [2, 3, 11], [5, 6, 10], [6, 7, 11]] = true := rfl
  have hr0_0 : restrictCNF [[0, 9], [2, 10], [3, 8], [5, 9], [0, 7, 8], [2, 3, 11], [5, 6, 10], [6, 7, 11]] 0 false = [[9], [2, 10], [3, 8], [7, 8], [2, 3, 11], [5, 6, 10], [6, 7, 11]] := rfl
  have hn0_0 : isNormCNF [[9], [2, 10], [3, 8], [7, 8], [2, 3, 11], [5, 6, 10], [6, 7, 11]] = true := rfl
  have hr1_0 : restrictCNF [[0, 9], [2, 10], [3, 8], [5, 9], [0, 7, 8], [2, 3, 11], [5, 6, 10], [6, 7, 11]] 0 true = [[2, 10], [3, 8], [5, 9], [2, 3, 11], [5, 6, 10], [6, 7, 11]] := rfl
  have hn1_0 : isNormCNF [[2, 10], [3, 8], [5, 9], [2, 3, 11], [5, 6, 10], [6, 7, 11]] = true := rfl
  have hr0_2 : restrictCNF [[0, 9], [2, 10], [3, 8], [5, 9], [0, 7, 8], [2, 3, 11], [5, 6, 10], [6, 7, 11]] 2 false = [[10], [0, 9], [3, 8], [3, 11], [5, 9], [0, 7, 8], [6, 7, 11]] := rfl
  have hr1_2 : restrictCNF [[0, 9], [2, 10], [3, 8], [5, 9], [0, 7, 8], [2, 3, 11], [5, 6, 10], [6, 7, 11]] 2 true = [[0, 9], [3, 8], [5, 9], [0, 7, 8], [5, 6, 10], [6, 7, 11]] := rfl
  have hr0_3 : restrictCNF [[0, 9], [2, 10], [3, 8], [5, 9], [0, 7, 8], [2, 3, 11], [5, 6, 10], [6, 7, 11]] 3 false = [[8], [0, 9], [2, 10], [2, 11], [5, 9], [5, 6, 10], [6, 7, 11]] := rfl
  have hn0_3 : isNormCNF [[8], [0, 9], [2, 10], [2, 11], [5, 9], [5, 6, 10], [6, 7, 11]] = true := rfl
  have hr1_3 : restrictCNF [[0, 9], [2, 10], [3, 8], [5, 9], [0, 7, 8], [2, 3, 11], [5, 6, 10], [6, 7, 11]] 3 true = [[0, 9], [2, 10], [5, 9], [0, 7, 8], [5, 6, 10], [6, 7, 11]] := rfl
  have hn1_3 : isNormCNF [[0, 9], [2, 10], [5, 9], [0, 7, 8], [5, 6, 10], [6, 7, 11]] = true := rfl
  have hr0_5 : restrictCNF [[0, 9], [2, 10], [3, 8], [5, 9], [0, 7, 8], [2, 3, 11], [5, 6, 10], [6, 7, 11]] 5 false = [[9], [2, 10], [3, 8], [6, 10], [0, 7, 8], [2, 3, 11], [6, 7, 11]] := rfl
  have hn0_5 : isNormCNF [[9], [2, 10], [3, 8], [6, 10], [0, 7, 8], [2, 3, 11], [6, 7, 11]] = true := rfl
  have hr1_5 : restrictCNF [[0, 9], [2, 10], [3, 8], [5, 9], [0, 7, 8], [2, 3, 11], [5, 6, 10], [6, 7, 11]] 5 true = [[0, 9], [2, 10], [3, 8], [0, 7, 8], [2, 3, 11], [6, 7, 11]] := rfl
  have hn1_5 : isNormCNF [[0, 9], [2, 10], [3, 8], [0, 7, 8], [2, 3, 11], [6, 7, 11]] = true := rfl
  have hr0_6 : restrictCNF [[0, 9], [2, 10], [3, 8], [5, 9], [0, 7, 8], [2, 3, 11], [5, 6, 10], [6, 7, 11]] 6 false = [[0, 9], [2, 10], [3, 8], [5, 9], [5, 10], [7, 11], [0, 7, 8], [2, 3, 11]] := rfl
  have hn0_6 : isNormCNF [[0, 9], [2, 10], [3, 8], [5, 9], [5, 10], [7, 11], [0, 7, 8], [2, 3, 11]] = true := rfl
  have hr1_6 : restrictCNF [[0, 9], [2, 10], [3, 8], [5, 9], [0, 7, 8], [2, 3, 11], [5, 6, 10], [6, 7, 11]] 6 true = [[0, 9], [2, 10], [3, 8], [5, 9], [0, 7, 8], [2, 3, 11]] := rfl
  have hn1_6 : isNormCNF [[0, 9], [2, 10], [3, 8], [5, 9], [0, 7, 8], [2, 3, 11]] = true := rfl
  have hr0_7 : restrictCNF [[0, 9], [2, 10], [3, 8], [5, 9], [0, 7, 8], [2, 3, 11], [5, 6, 10], [6, 7, 11]] 7 false = [[0, 8], [0, 9], [2, 10], [3, 8], [5, 9], [6, 11], [2, 3, 11], [5, 6, 10]] := rfl
  have hn0_7 : isNormCNF [[0, 8], [0, 9], [2, 10], [3, 8], [5, 9], [6, 11], [2, 3, 11], [5, 6, 10]] = true := rfl
  have hr1_7 : restrictCNF [[0, 9], [2, 10], [3, 8], [5, 9], [0, 7, 8], [2, 3, 11], [5, 6, 10], [6, 7, 11]] 7 true = [[0, 9], [2, 10], [3, 8], [5, 9], [2, 3, 11], [5, 6, 10]] := rfl
  have hn1_7 : isNormCNF [[0, 9], [2, 10], [3, 8], [5, 9], [2, 3, 11], [5, 6, 10]] = true := rfl
  have hr0_8 : restrictCNF [[0, 9], [2, 10], [3, 8], [5, 9], [0, 7, 8], [2, 3, 11], [5, 6, 10], [6, 7, 11]] 8 false = [[3], [0, 7], [0, 9], [2, 10], [5, 9], [5, 6, 10], [6, 7, 11]] := rfl
  have hn0_8 : isNormCNF [[3], [0, 7], [0, 9], [2, 10], [5, 9], [5, 6, 10], [6, 7, 11]] = true := rfl
  have hr1_8 : restrictCNF [[0, 9], [2, 10], [3, 8], [5, 9], [0, 7, 8], [2, 3, 11], [5, 6, 10], [6, 7, 11]] 8 true = [[0, 9], [2, 10], [5, 9], [2, 3, 11], [5, 6, 10], [6, 7, 11]] := rfl
  have hn1_8 : isNormCNF [[0, 9], [2, 10], [5, 9], [2, 3, 11], [5, 6, 10], [6, 7, 11]] = true := rfl
  have hr0_9 : restrictCNF [[0, 9], [2, 10], [3, 8], [5, 9], [0, 7, 8], [2, 3, 11], [5, 6, 10], [6, 7, 11]] 9 false = [[0], [5], [2, 10], [3, 8], [2, 3, 11], [6, 7, 11]] := rfl
  have hn0_9 : isNormCNF [[0], [5], [2, 10], [3, 8], [2, 3, 11], [6, 7, 11]] = true := rfl
  have hr1_9 : restrictCNF [[0, 9], [2, 10], [3, 8], [5, 9], [0, 7, 8], [2, 3, 11], [5, 6, 10], [6, 7, 11]] 9 true = [[2, 10], [3, 8], [0, 7, 8], [2, 3, 11], [5, 6, 10], [6, 7, 11]] := rfl
  have hn1_9 : isNormCNF [[2, 10], [3, 8], [0, 7, 8], [2, 3, 11], [5, 6, 10], [6, 7, 11]] = true := rfl
  have hr0_10 : restrictCNF [[0, 9], [2, 10], [3, 8], [5, 9], [0, 7, 8], [2, 3, 11], [5, 6, 10], [6, 7, 11]] 10 false = [[2], [0, 9], [3, 8], [5, 6], [5, 9], [0, 7, 8], [6, 7, 11]] := rfl
  have hn0_10 : isNormCNF [[2], [0, 9], [3, 8], [5, 6], [5, 9], [0, 7, 8], [6, 7, 11]] = true := rfl
  have hr1_10 : restrictCNF [[0, 9], [2, 10], [3, 8], [5, 9], [0, 7, 8], [2, 3, 11], [5, 6, 10], [6, 7, 11]] 10 true = [[0, 9], [3, 8], [5, 9], [0, 7, 8], [2, 3, 11], [6, 7, 11]] := rfl
  have hn1_10 : isNormCNF [[0, 9], [3, 8], [5, 9], [0, 7, 8], [2, 3, 11], [6, 7, 11]] = true := rfl
  have hr0_11 : restrictCNF [[0, 9], [2, 10], [3, 8], [5, 9], [0, 7, 8], [2, 3, 11], [5, 6, 10], [6, 7, 11]] 11 false = [[0, 9], [2, 3], [2, 10], [3, 8], [5, 9], [6, 7], [0, 7, 8], [5, 6, 10]] := rfl
  have hn0_11 : isNormCNF [[0, 9], [2, 3], [2, 10], [3, 8], [5, 9], [6, 7], [0, 7, 8], [5, 6, 10]] = true := rfl
  have hr1_11 : restrictCNF [[0, 9], [2, 10], [3, 8], [5, 9], [0, 7, 8], [2, 3, 11], [5, 6, 10], [6, 7, 11]] 11 true = [[0, 9], [2, 10], [3, 8], [5, 9], [0, 7, 8], [5, 6, 10]] := rfl
  have hn1_11 : isNormCNF [[0, 9], [2, 10], [3, 8], [5, 9], [0, 7, 8], [5, 6, 10]] = true := rfl
  cnf_first_gate (vs := [0, 2, 3, 5, 6, 7, 8, 9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_704) (fg_km2_d2 hn hn0_0 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1214) (fg_km2_d2 hn hn1_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_704) (fg_km2_d2 hn hn1_0 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1214)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1298) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1255) (fg_km2_d2 hn hn1_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1298) (fg_km2_d2 hn hn1_0 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1255)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1259) (fg_km1_d2 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1259) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_931) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_931)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1259) (fg_km1_d2 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1259) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_931) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_931)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1250) (fg_km1_d2 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1259) (fg_km2_d2 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1250) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_931)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1303) (fg_km2_d2 hn hn0_0 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1217) (fg_km2_d2 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1303) (fg_km2_d2 hn hn1_0 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1217)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1259) (fg_km2_d2 hn hn0_0 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_622) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_931) (fg_km2_d2 hn hn1_0 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_622)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1259) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1259) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_931) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_931)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_429) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1259) (fg_km2_d2 hn hn1_0 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_429) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_931)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_704) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_704) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1214) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1214)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_704) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_704) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1214) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1214)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_704) (fg_km1_d2 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_704) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1214) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1214)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_704) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_704) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1214) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1214)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_704) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_704) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1214) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1214)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_704) (fg_km1_d2 hn hn1_9 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_704) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1214) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1214)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_704) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_704) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1214) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1214)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_704) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_704) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1214) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1214)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1298) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1298) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1255) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1255)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1298) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1298) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1255) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1255)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1298) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1298) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1255) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1255)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1303) (fg_km2_d2 hn hn0_3 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1217) (fg_km2_d2 hn hn1_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1303) (fg_km2_d2 hn hn1_3 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1217)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1298) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1298) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1255) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1255)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1298) (fg_km1_d2 hn hn1_10 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1298) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1255) (fg_km1_d2 hn hn1_10 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1255)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1298) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1298) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1255) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1255)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1288) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1289) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1288) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1211)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1250) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1289) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1250) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1211)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1303) (fg_km2_d2 hn hn0_5 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1217) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1303) (fg_km2_d2 hn hn1_5 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1217)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1289) (fg_km2_d2 hn hn0_5 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_622) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1211) (fg_km2_d2 hn hn1_5 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_622)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1081) (fg_km2_d2 hn hn0_5 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1216) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1081) (fg_km2_d2 hn hn1_5 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1216)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_429) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1289) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_429) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1211)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1250) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1288) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1250) (fg_km4 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1250)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1303) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1217) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1303) (fg_km2_d2 hn hn1_6 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1217)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1288) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_622) (fg_km4 hn hn1_6 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_622) (fg_km2_d2 hn hn1_6 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_622)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1081) (fg_km2_d2 hn hn0_6 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1216) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1081) (fg_km2_d2 hn hn1_6 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1216)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_429) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1288) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_429) (fg_km4 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_429)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1303) (fg_km2_d2 hn hn0_7 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1217) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1303) (fg_km2_d2 hn hn1_7 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1217)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1250) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1250) (fg_km3 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1250) (fg_km2_d2 hn hn1_7 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_622)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1250) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1250) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1081) (fg_km2_d2 hn hn1_7 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1216)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1250) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1250) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_429) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1250)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1303) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1303) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1217) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1217)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1303) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1303) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1217) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1217)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1303) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1303) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1217) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1217)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1081) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1216) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_622) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_622)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_429) (fg_km3 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_622) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_622) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_622)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_429) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1081) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_429) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1216)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_1305 : FcLB (evalCNF [[0, 7], [5, 9], [0, 1, 9], [1, 2, 10], [5, 6, 10], [6, 7, 11]]) 12 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_797

theorem s_COVER_M8_1306 : FcLB (evalCNF [[3], [0, 7], [5, 9], [0, 1, 9], [1, 2, 10], [5, 6, 10], [6, 7, 11]]) 13 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1305

theorem s_COVER_M8_1307 : FcLB (evalCNF [[0, 1], [3, 8], [0, 7, 8], [1, 2, 10], [2, 3, 11], [6, 7, 11]]) 12 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_130

theorem s_COVER_M8_1308 : FcLB (evalCNF [[5], [0, 1], [3, 8], [0, 7, 8], [1, 2, 10], [2, 3, 11], [6, 7, 11]]) 13 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1307

theorem s_COVER_M8_1309 : FcLB (evalCNF [[6], [1, 2], [2, 3], [3, 8], [7, 8]]) 6 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_456

theorem s_COVER_M8_1310 : FcLB (evalCNF [[6], [9], [1, 2], [2, 3], [3, 8], [7, 8]]) 7 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1309

theorem s_COVER_M8_1311 : FcLB (evalCNF [[2], [1, 9], [5, 6], [5, 9], [6, 7]]) 6 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_570

theorem s_COVER_M8_1312 : FcLB (evalCNF [[2], [8], [1, 9], [5, 6], [5, 9], [6, 7]]) 7 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1311

theorem s_COVER_M8_1313 : FcLB (evalCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]]) 11 :=
  have hn : isNormCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] = true := rfl
  have hr0_1 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] 1 false = [[2], [9], [3, 8], [5, 6], [6, 7], [7, 8]] := rfl
  have hn0_1 : isNormCNF [[2], [9], [3, 8], [5, 6], [6, 7], [7, 8]] = true := rfl
  have hr1_1 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] 1 true = [[2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] := rfl
  have hn1_1 : isNormCNF [[2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] = true := rfl
  have hr0_2 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] 2 false = [[1], [3], [5, 6], [5, 9], [6, 7], [7, 8]] := rfl
  have hn0_2 : isNormCNF [[1], [3], [5, 6], [5, 9], [6, 7], [7, 8]] = true := rfl
  have hr1_2 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] 2 true = [[1, 9], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] := rfl
  have hn1_2 : isNormCNF [[1, 9], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] = true := rfl
  have hr0_3 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] 3 false = [[2], [8], [1, 9], [5, 6], [5, 9], [6, 7]] := rfl
  have hn0_3 : isNormCNF [[2], [8], [1, 9], [5, 6], [5, 9], [6, 7]] = true := rfl
  have hr1_3 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] 3 true = [[1, 2], [1, 9], [5, 6], [5, 9], [6, 7], [7, 8]] := rfl
  have hn1_3 : isNormCNF [[1, 2], [1, 9], [5, 6], [5, 9], [6, 7], [7, 8]] = true := rfl
  have hr0_5 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] 5 false = [[6], [9], [1, 2], [2, 3], [3, 8], [7, 8]] := rfl
  have hn0_5 : isNormCNF [[6], [9], [1, 2], [2, 3], [3, 8], [7, 8]] = true := rfl
  have hr1_5 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] 5 true = [[1, 2], [1, 9], [2, 3], [3, 8], [6, 7], [7, 8]] := rfl
  have hn1_5 : isNormCNF [[1, 2], [1, 9], [2, 3], [3, 8], [6, 7], [7, 8]] = true := rfl
  have hr0_6 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] 6 false = [[5], [7], [1, 2], [1, 9], [2, 3], [3, 8]] := rfl
  have hn0_6 : isNormCNF [[5], [7], [1, 2], [1, 9], [2, 3], [3, 8]] = true := rfl
  have hr1_6 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] 6 true = [[1, 2], [1, 9], [2, 3], [3, 8], [5, 9], [7, 8]] := rfl
  have hr0_7 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] 7 false = [[6], [8], [1, 2], [1, 9], [2, 3], [5, 9]] := rfl
  have hn0_7 : isNormCNF [[6], [8], [1, 2], [1, 9], [2, 3], [5, 9]] = true := rfl
  have hr1_7 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] 7 true = [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9]] := rfl
  have hn1_7 : isNormCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9]] = true := rfl
  have hr0_8 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] 8 false = [[3], [7], [1, 2], [1, 9], [5, 6], [5, 9]] := rfl
  have hn0_8 : isNormCNF [[3], [7], [1, 2], [1, 9], [5, 6], [5, 9]] = true := rfl
  have hr1_8 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] 8 true = [[1, 2], [1, 9], [2, 3], [5, 6], [5, 9], [6, 7]] := rfl
  have hn1_8 : isNormCNF [[1, 2], [1, 9], [2, 3], [5, 6], [5, 9], [6, 7]] = true := rfl
  have hr0_9 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] 9 false = [[1], [5], [2, 3], [3, 8], [6, 7], [7, 8]] := rfl
  have hn0_9 : isNormCNF [[1], [5], [2, 3], [3, 8], [6, 7], [7, 8]] = true := rfl
  have hr1_9 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] 9 true = [[1, 2], [2, 3], [3, 8], [5, 6], [6, 7], [7, 8]] := rfl
  have hn1_9 : isNormCNF [[1, 2], [2, 3], [3, 8], [5, 6], [6, 7], [7, 8]] = true := rfl
  cnf_first_gate (vs := [1, 2, 3, 5, 6, 7, 8, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_2 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1083 rfl (le_of_ble rfl) s_COVER_M8_463) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_463) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_453) (fg_km2_d2 hn hn1_1 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_463)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_3 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1312 rfl (le_of_ble rfl) s_COVER_M8_439) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_439) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_453) (fg_km2_d2 hn hn1_1 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_439)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1310 rfl (le_of_ble rfl) s_COVER_M8_434) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_434) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_453) (fg_km2_d2 hn hn1_1 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_434)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1085 rfl (le_of_ble rfl) s_COVER_M8_458) (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_458) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_453) (fg_km2_d2 hn hn1_1 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_458)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_484 rfl (le_of_ble rfl) s_COVER_M8_443) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_443) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_453) (fg_km2_d2 hn hn1_1 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_443)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_584 rfl (le_of_ble rfl) s_COVER_M8_468) (fg_km2_d2 hn hn0_1 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_468) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_453) (fg_km2_d2 hn hn1_1 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_468)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_479 rfl (le_of_ble rfl) s_COVER_M8_448) (fg_km2_d2 hn hn0_1 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_448) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_453) (fg_km2_d2 hn hn1_1 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_448)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1083 rfl (le_of_ble rfl) s_COVER_M8_463) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_439) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_463) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_463)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1083 rfl (le_of_ble rfl) s_COVER_M8_463) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_434) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_463) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_463)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1085 rfl (le_of_ble rfl) s_COVER_M8_458) (fg_km2_d2 hn hn0_2 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_458) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_463) (fg_km2_d2 hn hn1_2 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_458)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_484 rfl (le_of_ble rfl) s_COVER_M8_443) (fg_km2_d2 hn hn0_2 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_443) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_463) (fg_km2_d2 hn hn1_2 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_443)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1083 rfl (le_of_ble rfl) s_COVER_M8_463) (fg_km2_d2 hn hn0_2 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_468) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_463) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_463)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_479 rfl (le_of_ble rfl) s_COVER_M8_448) (fg_km2_d2 hn hn0_2 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_448) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_463) (fg_km2_d2 hn hn1_2 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_448)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1310 rfl (le_of_ble rfl) s_COVER_M8_434) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_434) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_439) (fg_km2_d2 hn hn1_3 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_434)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1085 rfl (le_of_ble rfl) s_COVER_M8_458) (fg_km2_d2 hn hn0_3 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_458) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_439) (fg_km2_d2 hn hn1_3 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_458)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_484 rfl (le_of_ble rfl) s_COVER_M8_443) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_443) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_439) (fg_km2_d2 hn hn1_3 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_443)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_584 rfl (le_of_ble rfl) s_COVER_M8_468) (fg_km2_d2 hn hn0_3 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_468) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_439) (fg_km2_d2 hn hn1_3 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_468)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_479 rfl (le_of_ble rfl) s_COVER_M8_448) (fg_km2_d2 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_448) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_439) (fg_km2_d2 hn hn1_3 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_448)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1085 rfl (le_of_ble rfl) s_COVER_M8_458) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_458) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_434) (fg_km2_d2 hn hn1_5 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_458)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_484 rfl (le_of_ble rfl) s_COVER_M8_443) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_443) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_434) (fg_km2_d2 hn hn1_5 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_443)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_584 rfl (le_of_ble rfl) s_COVER_M8_468) (fg_km2_d2 hn hn0_5 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_468) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_434) (fg_km2_d2 hn hn1_5 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_468)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_479 rfl (le_of_ble rfl) s_COVER_M8_448) (fg_km2_d2 hn hn0_5 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_448) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_434) (fg_km2_d2 hn hn1_5 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_448)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1085 rfl (le_of_ble rfl) s_COVER_M8_458) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_443) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_458) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_458)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1085 rfl (le_of_ble rfl) s_COVER_M8_458) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_468) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_458) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_458)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1085 rfl (le_of_ble rfl) s_COVER_M8_458) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_448) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_458) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_458)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_484 rfl (le_of_ble rfl) s_COVER_M8_443) (fg_km2_d2 hn hn0_7 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_468) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_443) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_443)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_7 hr0_7 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_479 rfl (le_of_ble rfl) s_COVER_M8_448) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_448) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_443) (fg_km2_d2 hn hn1_7 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_448)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_479 rfl (le_of_ble rfl) s_COVER_M8_448) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_448) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_468) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_448)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_1314 : FcLB (evalCNF [[1, 2], [1, 9], [3, 8], [5, 6], [5, 9], [7, 8], [2, 3, 11], [6, 7, 11]]) 12 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1313

theorem s_COVER_M8_1315 : FcLB (evalCNF [[1, 9], [3, 8], [5, 9], [7, 8], [1, 2, 10], [2, 3, 11], [5, 6, 10], [6, 7, 11]]) 13 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1314

theorem s_COVER_M8_1316 : FcLB (evalCNF [[1, 9], [3, 8], [5, 9], [7, 8], [1, 2, 10], [2, 3, 11], [5, 6, 10], [6, 7, 11]]) 13 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1314

theorem s_COVER_M8_1317 : FcLB (evalCNF [[1, 9], [3, 8], [5, 9], [7, 8], [1, 2, 10], [2, 3, 11], [5, 6, 10], [6, 7, 11]]) 13 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1314

theorem s_COVER_M8_1318 : FcLB (evalCNF [[1, 9], [3, 8], [5, 9], [7, 8], [1, 2, 10], [2, 3, 11], [5, 6, 10], [6, 7, 11]]) 13 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1314

theorem s_COVER_M8_1319 : FcLB (evalCNF [[1, 9], [3, 8], [5, 9], [7, 8], [1, 2, 10], [2, 3, 11], [5, 6, 10], [6, 7, 11]]) 13 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1314

theorem s_COVER_M8_1320 : FcLB (evalCNF [[1, 9], [3, 8], [5, 9], [7, 8], [1, 2, 10], [2, 3, 11], [5, 6, 10], [6, 7, 11]]) 13 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1314

theorem s_COVER_M8_1321 : FcLB (evalCNF [[1, 9], [3, 8], [5, 9], [7, 8], [1, 2, 10], [2, 3, 11], [5, 6, 10], [6, 7, 11]]) 13 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1314

theorem s_COVER_M8_1322 : FcLB (evalCNF [[1, 9], [3, 8], [5, 9], [7, 8], [1, 2, 10], [2, 3, 11], [5, 6, 10], [6, 7, 11]]) 13 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1314

theorem s_COVER_M8_1323 : FcLB (evalCNF [[1, 9], [3, 8], [5, 9], [7, 8], [1, 2, 10], [2, 3, 11], [5, 6, 10], [6, 7, 11]]) 13 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1314

theorem s_COVER_M8_1324 : FcLB (evalCNF [[1, 9], [3, 8], [5, 9], [7, 8], [1, 2, 10], [2, 3, 11], [5, 6, 10], [6, 7, 11]]) 13 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1314

theorem s_COVER_M8_1325 : FcLB (evalCNF [[1, 9], [3, 8], [5, 9], [7, 8], [1, 2, 10], [2, 3, 11], [5, 6, 10], [6, 7, 11]]) 13 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1314

theorem s_COVER_M8_1326 : FcLB (evalCNF [[1, 9], [3, 8], [5, 9], [7, 8], [1, 2, 10], [2, 3, 11], [5, 6, 10], [6, 7, 11]]) 13 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1314

theorem s_COVER_M8_1327 : FcLB (evalCNF [[1, 9], [3, 8], [5, 9], [7, 8], [1, 2, 10], [2, 3, 11], [5, 6, 10], [6, 7, 11]]) 13 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1314

theorem s_COVER_M8_1328 : FcLB (evalCNF [[1, 9], [3, 8], [5, 9], [7, 8], [1, 2, 10], [2, 3, 11], [5, 6, 10], [6, 7, 11]]) 13 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1314

theorem s_COVER_M8_1329 : FcLB (evalCNF [[1, 9], [3, 8], [5, 9], [7, 8], [1, 2, 10], [2, 3, 11], [5, 6, 10], [6, 7, 11]]) 13 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1314

theorem s_COVER_M8_1330 : FcLB (evalCNF [[1, 9], [3, 8], [5, 9], [7, 8], [1, 2, 10], [2, 3, 11], [5, 6, 10], [6, 7, 11]]) 13 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1314

theorem s_COVER_M8_1331 : FcLB (evalCNF [[1, 9], [3, 8], [5, 9], [7, 8], [1, 2, 10], [2, 3, 11], [5, 6, 10], [6, 7, 11]]) 13 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1314

theorem s_COVER_M8_1332 : FcLB (evalCNF [[2, 3], [2, 10], [3, 8], [6, 7], [6, 10], [7, 8]]) 8 :=
  have hn : isNormCNF [[2, 3], [2, 10], [3, 8], [6, 7], [6, 10], [7, 8]] = true := rfl
  have hr0_2 : restrictCNF [[2, 3], [2, 10], [3, 8], [6, 7], [6, 10], [7, 8]] 2 false = [[3], [10], [6, 7], [7, 8]] := rfl
  have hn0_2 : isNormCNF [[3], [10], [6, 7], [7, 8]] = true := rfl
  have hr1_2 : restrictCNF [[2, 3], [2, 10], [3, 8], [6, 7], [6, 10], [7, 8]] 2 true = [[3, 8], [6, 7], [6, 10], [7, 8]] := rfl
  have hr0_3 : restrictCNF [[2, 3], [2, 10], [3, 8], [6, 7], [6, 10], [7, 8]] 3 false = [[2], [8], [6, 7], [6, 10]] := rfl
  have hn0_3 : isNormCNF [[2], [8], [6, 7], [6, 10]] = true := rfl
  have hr1_3 : restrictCNF [[2, 3], [2, 10], [3, 8], [6, 7], [6, 10], [7, 8]] 3 true = [[2, 10], [6, 7], [6, 10], [7, 8]] := rfl
  have hn1_3 : isNormCNF [[2, 10], [6, 7], [6, 10], [7, 8]] = true := rfl
  have hr0_6 : restrictCNF [[2, 3], [2, 10], [3, 8], [6, 7], [6, 10], [7, 8]] 6 false = [[7], [10], [2, 3], [3, 8]] := rfl
  have hn0_6 : isNormCNF [[7], [10], [2, 3], [3, 8]] = true := rfl
  have hr1_6 : restrictCNF [[2, 3], [2, 10], [3, 8], [6, 7], [6, 10], [7, 8]] 6 true = [[2, 3], [2, 10], [3, 8], [7, 8]] := rfl
  have hn1_6 : isNormCNF [[2, 3], [2, 10], [3, 8], [7, 8]] = true := rfl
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
  cnf_first_gate (vs := [2, 3, 6, 7, 8, 10]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_614 rfl (le_of_ble rfl) s_COVER_M8_604) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_349) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_604) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_604)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_614 rfl (le_of_ble rfl) s_COVER_M8_604) (fg_km2_d2 hn hn0_2 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_350) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_604) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_604)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_614 rfl (le_of_ble rfl) s_COVER_M8_604) (fg_km2_d2 hn hn0_2 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_603) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_604) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_604)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_614 rfl (le_of_ble rfl) s_COVER_M8_604) (fg_km2_d2 hn hn0_2 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_605) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_604) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_604)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_2 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_614 rfl (le_of_ble rfl) s_COVER_M8_604) (fg_km2_d2 hn hn0_2 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_451) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_604) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_604)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_363 rfl (le_of_ble rfl) s_COVER_M8_350) (fg_km2_d2 hn hn0_3 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_350) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_349) (fg_km2_d2 hn hn1_3 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_350)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_611 rfl (le_of_ble rfl) s_COVER_M8_603) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_603) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_349) (fg_km2_d2 hn hn1_3 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_603)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_617 rfl (le_of_ble rfl) s_COVER_M8_605) (fg_km2_d2 hn hn0_3 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_605) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_349) (fg_km2_d2 hn hn1_3 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_605)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_608 rfl (le_of_ble rfl) s_COVER_M8_451) (fg_km2_d2 hn hn0_3 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_451) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_349) (fg_km2_d2 hn hn1_3 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_451)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_611 rfl (le_of_ble rfl) s_COVER_M8_603) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_603) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_350) (fg_km2_d2 hn hn1_6 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_603)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_617 rfl (le_of_ble rfl) s_COVER_M8_605) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_605) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_350) (fg_km2_d2 hn hn1_6 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_605)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_363 rfl (le_of_ble rfl) s_COVER_M8_350) (fg_km2_d2 hn hn0_6 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_451) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_350) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_350)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_611 rfl (le_of_ble rfl) s_COVER_M8_603) (fg_km2_d2 hn hn0_7 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_605) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_603) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_603)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_611 rfl (le_of_ble rfl) s_COVER_M8_603) (fg_km2_d2 hn hn0_7 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_451) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_603) (fg_km1_d2 hn hn1_10 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_603)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_617 rfl (le_of_ble rfl) s_COVER_M8_605) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_451) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_605) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_605)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_1333 : FcLB (evalCNF [[2, 10], [3, 8], [6, 10], [7, 8], [2, 3, 11], [6, 7, 11]]) 9 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1332

theorem s_COVER_M8_1334 : FcLB (evalCNF [[3, 8], [6, 10], [7, 8], [1, 2, 10], [2, 3, 11], [6, 7, 11]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1333

theorem s_COVER_M8_1335 : FcLB (evalCNF [[3, 8], [6, 10], [0, 7, 8], [1, 2, 10], [2, 3, 11], [6, 7, 11]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1334

theorem s_COVER_M8_1336 : FcLB (evalCNF [[9], [3, 8], [6, 10], [0, 7, 8], [1, 2, 10], [2, 3, 11], [6, 7, 11]]) 12 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1335

set_option maxHeartbeats 4000000 in
theorem s_COVER_M8_1337 : FcLB (evalCNF [[3, 8], [5, 9], [0, 1, 9], [0, 7, 8], [1, 2, 10], [2, 3, 11], [5, 6, 10], [6, 7, 11]]) 16 :=
  have hn : isNormCNF [[3, 8], [5, 9], [0, 1, 9], [0, 7, 8], [1, 2, 10], [2, 3, 11], [5, 6, 10], [6, 7, 11]] = true := rfl
  have hr0_0 : restrictCNF [[3, 8], [5, 9], [0, 1, 9], [0, 7, 8], [1, 2, 10], [2, 3, 11], [5, 6, 10], [6, 7, 11]] 0 false = [[1, 9], [3, 8], [5, 9], [7, 8], [1, 2, 10], [2, 3, 11], [5, 6, 10], [6, 7, 11]] := rfl
  have hn0_0 : isNormCNF [[1, 9], [3, 8], [5, 9], [7, 8], [1, 2, 10], [2, 3, 11], [5, 6, 10], [6, 7, 11]] = true := rfl
  have hr1_0 : restrictCNF [[3, 8], [5, 9], [0, 1, 9], [0, 7, 8], [1, 2, 10], [2, 3, 11], [5, 6, 10], [6, 7, 11]] 0 true = [[3, 8], [5, 9], [1, 2, 10], [2, 3, 11], [5, 6, 10], [6, 7, 11]] := rfl
  have hn1_0 : isNormCNF [[3, 8], [5, 9], [1, 2, 10], [2, 3, 11], [5, 6, 10], [6, 7, 11]] = true := rfl
  have hr0_1 : restrictCNF [[3, 8], [5, 9], [0, 1, 9], [0, 7, 8], [1, 2, 10], [2, 3, 11], [5, 6, 10], [6, 7, 11]] 1 false = [[0, 9], [2, 10], [3, 8], [5, 9], [0, 7, 8], [2, 3, 11], [5, 6, 10], [6, 7, 11]] := rfl
  have hn0_1 : isNormCNF [[0, 9], [2, 10], [3, 8], [5, 9], [0, 7, 8], [2, 3, 11], [5, 6, 10], [6, 7, 11]] = true := rfl
  have hr1_1 : restrictCNF [[3, 8], [5, 9], [0, 1, 9], [0, 7, 8], [1, 2, 10], [2, 3, 11], [5, 6, 10], [6, 7, 11]] 1 true = [[3, 8], [5, 9], [0, 7, 8], [2, 3, 11], [5, 6, 10], [6, 7, 11]] := rfl
  have hn1_1 : isNormCNF [[3, 8], [5, 9], [0, 7, 8], [2, 3, 11], [5, 6, 10], [6, 7, 11]] = true := rfl
  have hr0_2 : restrictCNF [[3, 8], [5, 9], [0, 1, 9], [0, 7, 8], [1, 2, 10], [2, 3, 11], [5, 6, 10], [6, 7, 11]] 2 false = [[1, 10], [3, 8], [3, 11], [5, 9], [0, 1, 9], [0, 7, 8], [5, 6, 10], [6, 7, 11]] := rfl
  have hr1_2 : restrictCNF [[3, 8], [5, 9], [0, 1, 9], [0, 7, 8], [1, 2, 10], [2, 3, 11], [5, 6, 10], [6, 7, 11]] 2 true = [[3, 8], [5, 9], [0, 1, 9], [0, 7, 8], [5, 6, 10], [6, 7, 11]] := rfl
  have hn1_2 : isNormCNF [[3, 8], [5, 9], [0, 1, 9], [0, 7, 8], [5, 6, 10], [6, 7, 11]] = true := rfl
  have hr0_3 : restrictCNF [[3, 8], [5, 9], [0, 1, 9], [0, 7, 8], [1, 2, 10], [2, 3, 11], [5, 6, 10], [6, 7, 11]] 3 false = [[8], [2, 11], [5, 9], [0, 1, 9], [1, 2, 10], [5, 6, 10], [6, 7, 11]] := rfl
  have hn0_3 : isNormCNF [[8], [2, 11], [5, 9], [0, 1, 9], [1, 2, 10], [5, 6, 10], [6, 7, 11]] = true := rfl
  have hr1_3 : restrictCNF [[3, 8], [5, 9], [0, 1, 9], [0, 7, 8], [1, 2, 10], [2, 3, 11], [5, 6, 10], [6, 7, 11]] 3 true = [[5, 9], [0, 1, 9], [0, 7, 8], [1, 2, 10], [5, 6, 10], [6, 7, 11]] := rfl
  have hn1_3 : isNormCNF [[5, 9], [0, 1, 9], [0, 7, 8], [1, 2, 10], [5, 6, 10], [6, 7, 11]] = true := rfl
  have hr0_5 : restrictCNF [[3, 8], [5, 9], [0, 1, 9], [0, 7, 8], [1, 2, 10], [2, 3, 11], [5, 6, 10], [6, 7, 11]] 5 false = [[9], [3, 8], [6, 10], [0, 7, 8], [1, 2, 10], [2, 3, 11], [6, 7, 11]] := rfl
  have hn0_5 : isNormCNF [[9], [3, 8], [6, 10], [0, 7, 8], [1, 2, 10], [2, 3, 11], [6, 7, 11]] = true := rfl
  have hr1_5 : restrictCNF [[3, 8], [5, 9], [0, 1, 9], [0, 7, 8], [1, 2, 10], [2, 3, 11], [5, 6, 10], [6, 7, 11]] 5 true = [[3, 8], [0, 1, 9], [0, 7, 8], [1, 2, 10], [2, 3, 11], [6, 7, 11]] := rfl
  have hn1_5 : isNormCNF [[3, 8], [0, 1, 9], [0, 7, 8], [1, 2, 10], [2, 3, 11], [6, 7, 11]] = true := rfl
  have hr0_6 : restrictCNF [[3, 8], [5, 9], [0, 1, 9], [0, 7, 8], [1, 2, 10], [2, 3, 11], [5, 6, 10], [6, 7, 11]] 6 false = [[3, 8], [5, 9], [5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [1, 2, 10], [2, 3, 11]] := rfl
  have hn0_6 : isNormCNF [[3, 8], [5, 9], [5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [1, 2, 10], [2, 3, 11]] = true := rfl
  have hr1_6 : restrictCNF [[3, 8], [5, 9], [0, 1, 9], [0, 7, 8], [1, 2, 10], [2, 3, 11], [5, 6, 10], [6, 7, 11]] 6 true = [[3, 8], [5, 9], [0, 1, 9], [0, 7, 8], [1, 2, 10], [2, 3, 11]] := rfl
  have hn1_6 : isNormCNF [[3, 8], [5, 9], [0, 1, 9], [0, 7, 8], [1, 2, 10], [2, 3, 11]] = true := rfl
  have hr0_7 : restrictCNF [[3, 8], [5, 9], [0, 1, 9], [0, 7, 8], [1, 2, 10], [2, 3, 11], [5, 6, 10], [6, 7, 11]] 7 false = [[0, 8], [3, 8], [5, 9], [6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [5, 6, 10]] := rfl
  have hn0_7 : isNormCNF [[0, 8], [3, 8], [5, 9], [6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [5, 6, 10]] = true := rfl
  have hr1_7 : restrictCNF [[3, 8], [5, 9], [0, 1, 9], [0, 7, 8], [1, 2, 10], [2, 3, 11], [5, 6, 10], [6, 7, 11]] 7 true = [[3, 8], [5, 9], [0, 1, 9], [1, 2, 10], [2, 3, 11], [5, 6, 10]] := rfl
  have hn1_7 : isNormCNF [[3, 8], [5, 9], [0, 1, 9], [1, 2, 10], [2, 3, 11], [5, 6, 10]] = true := rfl
  have hr0_8 : restrictCNF [[3, 8], [5, 9], [0, 1, 9], [0, 7, 8], [1, 2, 10], [2, 3, 11], [5, 6, 10], [6, 7, 11]] 8 false = [[3], [0, 7], [5, 9], [0, 1, 9], [1, 2, 10], [5, 6, 10], [6, 7, 11]] := rfl
  have hn0_8 : isNormCNF [[3], [0, 7], [5, 9], [0, 1, 9], [1, 2, 10], [5, 6, 10], [6, 7, 11]] = true := rfl
  have hr1_8 : restrictCNF [[3, 8], [5, 9], [0, 1, 9], [0, 7, 8], [1, 2, 10], [2, 3, 11], [5, 6, 10], [6, 7, 11]] 8 true = [[5, 9], [0, 1, 9], [1, 2, 10], [2, 3, 11], [5, 6, 10], [6, 7, 11]] := rfl
  have hn1_8 : isNormCNF [[5, 9], [0, 1, 9], [1, 2, 10], [2, 3, 11], [5, 6, 10], [6, 7, 11]] = true := rfl
  have hr0_9 : restrictCNF [[3, 8], [5, 9], [0, 1, 9], [0, 7, 8], [1, 2, 10], [2, 3, 11], [5, 6, 10], [6, 7, 11]] 9 false = [[5], [0, 1], [3, 8], [0, 7, 8], [1, 2, 10], [2, 3, 11], [6, 7, 11]] := rfl
  have hn0_9 : isNormCNF [[5], [0, 1], [3, 8], [0, 7, 8], [1, 2, 10], [2, 3, 11], [6, 7, 11]] = true := rfl
  have hr1_9 : restrictCNF [[3, 8], [5, 9], [0, 1, 9], [0, 7, 8], [1, 2, 10], [2, 3, 11], [5, 6, 10], [6, 7, 11]] 9 true = [[3, 8], [0, 7, 8], [1, 2, 10], [2, 3, 11], [5, 6, 10], [6, 7, 11]] := rfl
  have hn1_9 : isNormCNF [[3, 8], [0, 7, 8], [1, 2, 10], [2, 3, 11], [5, 6, 10], [6, 7, 11]] = true := rfl
  have hr0_10 : restrictCNF [[3, 8], [5, 9], [0, 1, 9], [0, 7, 8], [1, 2, 10], [2, 3, 11], [5, 6, 10], [6, 7, 11]] 10 false = [[1, 2], [3, 8], [5, 6], [5, 9], [0, 1, 9], [0, 7, 8], [2, 3, 11], [6, 7, 11]] := rfl
  have hn0_10 : isNormCNF [[1, 2], [3, 8], [5, 6], [5, 9], [0, 1, 9], [0, 7, 8], [2, 3, 11], [6, 7, 11]] = true := rfl
  have hr1_10 : restrictCNF [[3, 8], [5, 9], [0, 1, 9], [0, 7, 8], [1, 2, 10], [2, 3, 11], [5, 6, 10], [6, 7, 11]] 10 true = [[3, 8], [5, 9], [0, 1, 9], [0, 7, 8], [2, 3, 11], [6, 7, 11]] := rfl
  have hn1_10 : isNormCNF [[3, 8], [5, 9], [0, 1, 9], [0, 7, 8], [2, 3, 11], [6, 7, 11]] = true := rfl
  have hr0_11 : restrictCNF [[3, 8], [5, 9], [0, 1, 9], [0, 7, 8], [1, 2, 10], [2, 3, 11], [5, 6, 10], [6, 7, 11]] 11 false = [[2, 3], [3, 8], [5, 9], [6, 7], [0, 1, 9], [0, 7, 8], [1, 2, 10], [5, 6, 10]] := rfl
  have hn0_11 : isNormCNF [[2, 3], [3, 8], [5, 9], [6, 7], [0, 1, 9], [0, 7, 8], [1, 2, 10], [5, 6, 10]] = true := rfl
  have hr1_11 : restrictCNF [[3, 8], [5, 9], [0, 1, 9], [0, 7, 8], [1, 2, 10], [2, 3, 11], [5, 6, 10], [6, 7, 11]] 11 true = [[3, 8], [5, 9], [0, 1, 9], [0, 7, 8], [1, 2, 10], [5, 6, 10]] := rfl
  have hn1_11 : isNormCNF [[3, 8], [5, 9], [0, 1, 9], [0, 7, 8], [1, 2, 10], [5, 6, 10]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_1327) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_1321) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_934) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_934)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_799) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1315) (fg_km2_d2 hn hn1_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_799) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_934)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1325) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1317) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_934) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_934)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1328) (fg_km1_d2 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1322) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_934) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_934)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1330) (fg_km1_d2 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1316) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_934) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_934)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1326) (fg_km1_d2 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1323) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_934) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_934)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1331) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1319) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_934) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_934)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1308) (fg_km2_d2 hn hn0_0 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_623) (fg_km2_d2 hn hn1_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1308) (fg_km2_d2 hn hn1_0 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_623)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1324) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1320) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_934) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_934)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1329) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1318) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_934) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_934)) forall_mem_nil)))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_799) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1304) (fg_km2_d2 hn hn1_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_799) (fg_km4 hn hn1_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_799)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1304) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_625) (fg_km3 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1304) (fg_km2_d2 hn hn1_1 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_625)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1304) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_801) (fg_km3 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1304) (fg_km2_d2 hn hn1_1 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_801)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_255) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1304) (fg_km2_d2 hn hn1_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_255) (fg_km4 hn hn1_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_255)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1210) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1304) (fg_km2_d2 hn hn1_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1210) (fg_km4 hn hn1_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1210)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1306) (fg_km2_d2 hn hn0_1 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_660) (fg_km2_d2 hn hn1_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1306) (fg_km2_d2 hn hn1_1 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_660)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1308) (fg_km2_d2 hn hn0_1 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_623) (fg_km2_d2 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1308) (fg_km2_d2 hn hn1_1 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_623)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1105) (fg_km1_d2 hn hn1_10 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1304) (fg_km2_d2 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1105) (fg_km4 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1105)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_602) (fg_km1_d2 hn hn1_11 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1304) (fg_km2_d2 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_602) (fg_km4 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_602)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_799) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_799) (fg_km3 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_799) (fg_km2_d2 hn hn1_2 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_625)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_799) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_799) (fg_km3 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_799) (fg_km2_d2 hn hn1_2 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_801)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_799) (fg_km1_d2 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_799) (fg_km2_d2 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_255) (fg_km3 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_799)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_799) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_799) (fg_km2_d2 hn hn1_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1210) (fg_km3 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_799)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_799) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_799) (fg_km2_d2 hn hn1_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1306) (fg_km2_d2 hn hn1_2 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_660)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_799) (fg_km1_d2 hn hn1_9 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_799) (fg_km2_d2 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1308) (fg_km2_d2 hn hn1_2 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_623)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_799) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_799) (fg_km2_d2 hn hn1_2 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1105) (fg_km3 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_799)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_799) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_799) (fg_km2_d2 hn hn1_2 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_602) (fg_km3 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_799)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1336 rfl (le_of_ble rfl) s_COVER_M8_801) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_801) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_625) (fg_km2_d2 hn hn1_3 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_801)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_255) (fg_km4 hn hn0_3 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_255) (fg_km2_d2 hn hn1_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_255) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_625)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1210) (fg_km4 hn hn0_3 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1210) (fg_km2_d2 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1210) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_625)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1306) (fg_km2_d2 hn hn0_3 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_660) (fg_km2_d2 hn hn1_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1306) (fg_km2_d2 hn hn1_3 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_660)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1308) (fg_km2_d2 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_623) (fg_km2_d2 hn hn1_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1308) (fg_km2_d2 hn hn1_3 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_623)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1105) (fg_km4 hn hn0_3 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1105) (fg_km2_d2 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1105) (fg_km1_d2 hn hn1_10 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_625)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_602) (fg_km4 hn hn0_3 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_602) (fg_km2_d2 hn hn1_3 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_602) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_625)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_255) (fg_km4 hn hn0_5 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_255) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_801) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_801)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1210) (fg_km4 hn hn0_5 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1210) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_801) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_801)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1306) (fg_km2_d2 hn hn0_5 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_660) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_801) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_801)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1308) (fg_km2_d2 hn hn0_5 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_623) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1308) (fg_km2_d2 hn hn1_5 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_623)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1105) (fg_km4 hn hn0_5 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1105) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_801) (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_801)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_602) (fg_km4 hn hn0_5 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_602) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_801) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_801)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_255) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_255) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1210) (fg_km3 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_255)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_255) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_255) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1306) (fg_km2_d2 hn hn1_6 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_660)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1308) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_623) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1308) (fg_km2_d2 hn hn1_6 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_623)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_255) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_255) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1105) (fg_km3 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_255)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_602) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_255) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_602) (fg_km4 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_602)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1306) (fg_km2_d2 hn hn0_7 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_660) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1306) (fg_km2_d2 hn hn1_7 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_660)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1308) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_623) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1308) (fg_km2_d2 hn hn1_7 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_623)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1210) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1210) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1105) (fg_km3 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1210)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_602) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1210) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_602) (fg_km4 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_602)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1308) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_623) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1308) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_623)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1306) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1306) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_660) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_660)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_602) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1306) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_602) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_660)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1308) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1308) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_623) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_623)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1308) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1308) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_623) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_623)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_602) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1105) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_602) (fg_km4 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_602)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_1338 : FcLB (evalCNF [[3, 8], [7, 11], [0, 7, 8], [2, 3, 11]]) 7 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_75 s_COVER_M8_57

theorem s_COVER_M8_1339 : FcLB (evalCNF [[0, 1], [3, 8]]) 3 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_66

theorem s_COVER_M8_1340 : FcLB (evalCNF [[7], [0, 1], [3, 8]]) 4 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1339

theorem s_COVER_M8_1341 : FcLB (evalCNF [[0, 1], [7, 11]]) 3 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_178

theorem s_COVER_M8_1342 : FcLB (evalCNF [[8], [0, 1], [7, 11]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1341

theorem s_COVER_M8_1343 : FcLB (evalCNF [[7], [8], [0, 1]]) 3 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_382

theorem s_COVER_M8_1344 : FcLB (evalCNF [[0, 1], [3, 8], [7, 11], [0, 7, 8]]) 7 :=
  cnf_f1_pair_cc (v1 := 11) (v2 := 3) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_110 s_COVER_M8_109 s_COVER_M8_1340 s_COVER_M8_1342 s_COVER_M8_1343

theorem s_COVER_M8_1345 : FcLB (evalCNF [[0, 1], [0, 7], [1, 2], [7, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1346 : FcLB (evalCNF [[3], [0, 1], [0, 7], [1, 2], [7, 11]]) 6 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1345

theorem s_COVER_M8_1347 : FcLB (evalCNF [[0, 1], [1, 2], [3, 8], [7, 11], [0, 7, 8], [2, 3, 11]]) 9 :=
  have hn : isNormCNF [[0, 1], [1, 2], [3, 8], [7, 11], [0, 7, 8], [2, 3, 11]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [1, 2], [3, 8], [7, 11], [0, 7, 8], [2, 3, 11]] 0 false = [[1], [3, 8], [7, 8], [7, 11], [2, 3, 11]] := rfl
  have hn0_0 : isNormCNF [[1], [3, 8], [7, 8], [7, 11], [2, 3, 11]] = true := rfl
  have hr1_0 : restrictCNF [[0, 1], [1, 2], [3, 8], [7, 11], [0, 7, 8], [2, 3, 11]] 0 true = [[1, 2], [3, 8], [7, 11], [2, 3, 11]] := rfl
  have hn1_0 : isNormCNF [[1, 2], [3, 8], [7, 11], [2, 3, 11]] = true := rfl
  have hr0_1 : restrictCNF [[0, 1], [1, 2], [3, 8], [7, 11], [0, 7, 8], [2, 3, 11]] 1 false = [[0], [2], [3, 8], [7, 11]] := rfl
  have hn0_1 : isNormCNF [[0], [2], [3, 8], [7, 11]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [1, 2], [3, 8], [7, 11], [0, 7, 8], [2, 3, 11]] 1 true = [[3, 8], [7, 11], [0, 7, 8], [2, 3, 11]] := rfl
  have hn1_1 : isNormCNF [[3, 8], [7, 11], [0, 7, 8], [2, 3, 11]] = true := rfl
  have hr0_2 : restrictCNF [[0, 1], [1, 2], [3, 8], [7, 11], [0, 7, 8], [2, 3, 11]] 2 false = [[1], [3, 8], [3, 11], [7, 11], [0, 7, 8]] := rfl
  have hn0_2 : isNormCNF [[1], [3, 8], [3, 11], [7, 11], [0, 7, 8]] = true := rfl
  have hr1_2 : restrictCNF [[0, 1], [1, 2], [3, 8], [7, 11], [0, 7, 8], [2, 3, 11]] 2 true = [[0, 1], [3, 8], [7, 11], [0, 7, 8]] := rfl
  have hn1_2 : isNormCNF [[0, 1], [3, 8], [7, 11], [0, 7, 8]] = true := rfl
  have hr0_3 : restrictCNF [[0, 1], [1, 2], [3, 8], [7, 11], [0, 7, 8], [2, 3, 11]] 3 false = [[8], [0, 1], [1, 2], [2, 11], [7, 11]] := rfl
  have hn0_3 : isNormCNF [[8], [0, 1], [1, 2], [2, 11], [7, 11]] = true := rfl
  have hr1_3 : restrictCNF [[0, 1], [1, 2], [3, 8], [7, 11], [0, 7, 8], [2, 3, 11]] 3 true = [[0, 1], [1, 2], [7, 11], [0, 7, 8]] := rfl
  have hn1_3 : isNormCNF [[0, 1], [1, 2], [7, 11], [0, 7, 8]] = true := rfl
  have hr0_7 : restrictCNF [[0, 1], [1, 2], [3, 8], [7, 11], [0, 7, 8], [2, 3, 11]] 7 false = [[11], [0, 1], [0, 8], [1, 2], [3, 8]] := rfl
  have hr1_7 : restrictCNF [[0, 1], [1, 2], [3, 8], [7, 11], [0, 7, 8], [2, 3, 11]] 7 true = [[0, 1], [1, 2], [3, 8], [2, 3, 11]] := rfl
  have hr0_8 : restrictCNF [[0, 1], [1, 2], [3, 8], [7, 11], [0, 7, 8], [2, 3, 11]] 8 false = [[3], [0, 1], [0, 7], [1, 2], [7, 11]] := rfl
  have hn0_8 : isNormCNF [[3], [0, 1], [0, 7], [1, 2], [7, 11]] = true := rfl
  have hr1_8 : restrictCNF [[0, 1], [1, 2], [3, 8], [7, 11], [0, 7, 8], [2, 3, 11]] 8 true = [[0, 1], [1, 2], [7, 11], [2, 3, 11]] := rfl
  have hn1_8 : isNormCNF [[0, 1], [1, 2], [7, 11], [2, 3, 11]] = true := rfl
  have hr0_11 : restrictCNF [[0, 1], [1, 2], [3, 8], [7, 11], [0, 7, 8], [2, 3, 11]] 11 false = [[7], [0, 1], [1, 2], [2, 3], [3, 8]] := rfl
  have hn0_11 : isNormCNF [[7], [0, 1], [1, 2], [2, 3], [3, 8]] = true := rfl
  have hr1_11 : restrictCNF [[0, 1], [1, 2], [3, 8], [7, 11], [0, 7, 8], [2, 3, 11]] 11 true = [[0, 1], [1, 2], [3, 8], [0, 7, 8]] := rfl
  have hn1_11 : isNormCNF [[0, 1], [1, 2], [3, 8], [0, 7, 8]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 7, 8, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_949) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_1338) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_962) (fg_km2_d2 hn hn1_0 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_1338)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_956) (fg_km2_d2 hn hn0_0 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1344) (fg_km2_d2 hn hn1_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_956) (fg_km2_d2 hn hn1_0 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1344)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_122) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_104) (fg_km2_d2 hn hn1_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_122) (fg_km2_d2 hn hn1_0 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_104)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_249) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_118) (fg_km2_d2 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_249) (fg_km2_d2 hn hn1_0 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_118)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1346) (fg_km2_d2 hn hn0_0 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_108) (fg_km2_d2 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1346) (fg_km2_d2 hn hn1_0 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_108)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_120) (fg_km2_d2 hn hn0_0 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_107) (fg_km2_d2 hn hn1_0 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_120) (fg_km2_d2 hn hn1_0 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_107)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_956) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1344) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1338) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1338)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_122) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_104) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1338) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1338)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_249) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_118) (fg_km2_d2 hn hn1_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_249) (fg_km2_d2 hn hn1_1 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_118)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1346) (fg_km2_d2 hn hn0_1 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_108) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1338) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1338)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_120) (fg_km2_d2 hn hn0_1 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_107) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1338) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1338)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_122) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_104) (fg_km2_d2 hn hn1_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_122) (fg_km2_d2 hn hn1_2 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_104)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_249) (fg_km2_d2 hn hn0_2 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_118) (fg_km2_d2 hn hn1_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_249) (fg_km2_d2 hn hn1_2 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_118)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1346) (fg_km2_d2 hn hn0_2 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_108) (fg_km2_d2 hn hn1_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1346) (fg_km2_d2 hn hn1_2 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_108)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_120) (fg_km2_d2 hn hn0_2 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_107) (fg_km2_d2 hn hn1_2 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_120) (fg_km2_d2 hn hn1_2 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_107)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_249) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_118) (fg_km2_d2 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_249) (fg_km2_d2 hn hn1_3 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_118)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_122) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_122) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_104) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_104)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_122) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_122) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_104) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_104)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_249) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_249) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_118) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_118)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_249) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_249) (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_118) (fg_km1_d2 hn hn1_11 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_118)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_120) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_107) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_120) (fg_km2_d2 hn hn1_8 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_107)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_1348 : FcLB (evalCNF [[0, 1], [0, 7], [1, 2]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1349 : FcLB (evalCNF [[0, 7], [2, 11], [7, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1350 : FcLB (evalCNF [[0, 1], [1, 2], [2, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1351 : FcLB (evalCNF [[0, 1], [0, 7], [7, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1352 : FcLB (evalCNF [[1, 2], [2, 11], [7, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1353 : FcLB (evalCNF [[11], [0, 7]]) 2 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_261

theorem s_COVER_M8_1354 : FcLB (evalCNF [[1], [11], [0, 7]]) 3 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1353

theorem s_COVER_M8_1355 : FcLB (evalCNF [[0], [2], [7, 11]]) 3 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_86

theorem s_COVER_M8_1356 : FcLB (evalCNF [[0], [11], [1, 2]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_408

theorem s_COVER_M8_1357 : FcLB (evalCNF [[2], [7], [0, 1]]) 3 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_411

theorem s_COVER_M8_1358 : FcLB (evalCNF [[0, 1], [0, 7], [1, 2], [2, 11], [7, 11]]) 7 :=
  have hn : isNormCNF [[0, 1], [0, 7], [1, 2], [2, 11], [7, 11]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 11], [7, 11]] 0 false = [[1], [7], [2, 11]] := rfl
  have hn0_0 : isNormCNF [[1], [7], [2, 11]] = true := rfl
  have hr1_0 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 11], [7, 11]] 0 true = [[1, 2], [2, 11], [7, 11]] := rfl
  have hn1_0 : isNormCNF [[1, 2], [2, 11], [7, 11]] = true := rfl
  have hr0_1 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 11], [7, 11]] 1 false = [[0], [2], [7, 11]] := rfl
  have hn0_1 : isNormCNF [[0], [2], [7, 11]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 11], [7, 11]] 1 true = [[0, 7], [2, 11], [7, 11]] := rfl
  have hr0_2 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 11], [7, 11]] 2 false = [[1], [11], [0, 7]] := rfl
  have hn0_2 : isNormCNF [[1], [11], [0, 7]] = true := rfl
  have hr1_2 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 11], [7, 11]] 2 true = [[0, 1], [0, 7], [7, 11]] := rfl
  have hn1_2 : isNormCNF [[0, 1], [0, 7], [7, 11]] = true := rfl
  have hr0_7 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 11], [7, 11]] 7 false = [[0], [11], [1, 2]] := rfl
  have hn0_7 : isNormCNF [[0], [11], [1, 2]] = true := rfl
  have hr1_7 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 11], [7, 11]] 7 true = [[0, 1], [1, 2], [2, 11]] := rfl
  have hn1_7 : isNormCNF [[0, 1], [1, 2], [2, 11]] = true := rfl
  have hr0_11 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 11], [7, 11]] 11 false = [[2], [7], [0, 1]] := rfl
  have hn0_11 : isNormCNF [[2], [7], [0, 1]] = true := rfl
  have hr1_11 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 11], [7, 11]] 11 true = [[0, 1], [0, 7], [1, 2]] := rfl
  have hn1_11 : isNormCNF [[0, 1], [0, 7], [1, 2]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 7, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_1 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_1355 rfl (le_of_ble rfl) s_COVER_M8_1349) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_1349) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_1352) (fg_km2_d2 hn hn1_0 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_1349)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_2 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1354 rfl (le_of_ble rfl) s_COVER_M8_1351) (fg_km2_d2 hn hn0_0 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1351) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1352) (fg_km2_d2 hn hn1_0 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1351)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1356 rfl (le_of_ble rfl) s_COVER_M8_1350) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1350) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1352) (fg_km2_d2 hn hn1_0 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1350)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1357 rfl (le_of_ble rfl) s_COVER_M8_1348) (fg_km2_d2 hn hn0_0 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1348) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1352) (fg_km2_d2 hn hn1_0 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1348)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_2 hr0_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1355 rfl (le_of_ble rfl) s_COVER_M8_1349) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1351) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1349) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1349)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1355 rfl (le_of_ble rfl) s_COVER_M8_1349) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1350) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1349) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1349)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1355 rfl (le_of_ble rfl) s_COVER_M8_1349) (fg_km2_d2 hn hn0_1 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1348) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1349) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1349)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1356 rfl (le_of_ble rfl) s_COVER_M8_1350) (fg_km2_d2 hn hn0_2 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1350) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1351) (fg_km2_d2 hn hn1_2 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1350)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_2 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1354 rfl (le_of_ble rfl) s_COVER_M8_1351) (fg_km2_d2 hn hn0_2 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1348) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1351) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1351)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1356 rfl (le_of_ble rfl) s_COVER_M8_1350) (fg_km2_d2 hn hn0_7 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1348) (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1350) (fg_km1_d2 hn hn1_11 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1350)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_COVER_M8_1359 : FcLB (evalCNF [[0, 1], [1, 2], [2, 11], [7, 11], [0, 7, 8]]) 8 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1358

theorem s_COVER_M8_1360 : FcLB (evalCNF [[0, 1], [1, 2], [7, 11], [0, 7, 8], [2, 3, 11]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1359

theorem s_COVER_M8_1361 : FcLB (evalCNF [[0, 1], [1, 2], [7, 11], [0, 7, 8], [2, 3, 11], [3, 4, 8]]) 11 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_1347 s_COVER_M8_1360

theorem s_COVER_M8_1362 : FcLB (evalCNF [[0, 1], [1, 2], [0, 7, 8], [2, 3, 11], [3, 4, 8], [6, 7, 11]]) 12 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1361

theorem s_COVER_M8_1363 : FcLB (evalCNF [[1, 2], [0, 1, 9], [0, 7, 8], [2, 3, 11], [3, 4, 8], [6, 7, 11]]) 13 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1362

theorem s_COVER_M8_1364 : FcLB (evalCNF [[0, 8], [1, 2], [2, 3], [3, 4, 8]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1365 : FcLB (evalCNF [[0, 8], [0, 9], [4, 9], [3, 4, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1366 : FcLB (evalCNF [[0, 8], [4, 9], [3, 4, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1367 : FcLB (evalCNF [[0, 8], [4, 9], [0, 1, 9], [3, 4, 8]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_1365 s_COVER_M8_1366

theorem s_COVER_M8_1368 : FcLB (evalCNF [[1, 2], [2, 3], [4, 9], [3, 4, 8]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1369 : FcLB (evalCNF [[0, 8], [1, 2], [2, 3], [0, 1, 9]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1370 : FcLB (evalCNF [[0, 8], [2, 3], [3, 4, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1371 : FcLB (evalCNF [[2, 3], [4, 9], [3, 4, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1372 : FcLB (evalCNF [[0, 8], [2, 3]]) 3 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_938

theorem s_COVER_M8_1373 : FcLB (evalCNF [[4], [0, 8], [2, 3]]) 4 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1372

theorem s_COVER_M8_1374 : FcLB (evalCNF [[4, 9]]) 1 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_267

theorem s_COVER_M8_1375 : FcLB (evalCNF [[3], [4, 9]]) 2 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1374

theorem s_COVER_M8_1376 : FcLB (evalCNF [[2, 3], [4, 9]]) 3 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1375

theorem s_COVER_M8_1377 : FcLB (evalCNF [[8], [2, 3], [4, 9]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1376

theorem s_COVER_M8_1378 : FcLB (evalCNF [[4], [8], [2, 3]]) 3 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_385

theorem s_COVER_M8_1379 : FcLB (evalCNF [[0, 8], [2, 3], [4, 9], [3, 4, 8]]) 7 :=
  cnf_f1_pair_cc (v1 := 9) (v2 := 0) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_1370 s_COVER_M8_1371 s_COVER_M8_1373 s_COVER_M8_1377 s_COVER_M8_1378

theorem s_COVER_M8_1380 : FcLB (evalCNF [[1, 2], [2, 3], [4, 9], [0, 1, 9]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1381 : FcLB (evalCNF [[1, 2], [1, 9], [2, 3], [4, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1382 : FcLB (evalCNF [[8], [1, 2], [1, 9], [2, 3], [4, 9]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1381

theorem s_COVER_M8_1383 : FcLB (evalCNF [[0, 1], [0, 8], [1, 2], [2, 3]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1384 : FcLB (evalCNF [[4], [0, 1], [0, 8], [1, 2], [2, 3]]) 6 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1383

theorem s_COVER_M8_1385 : FcLB (evalCNF [[0, 8], [0, 9], [4, 9], [3, 4, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1386 : FcLB (evalCNF [[2], [0, 8], [0, 9], [4, 9], [3, 4, 8]]) 6 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1385

theorem s_COVER_M8_1387 : FcLB (evalCNF [[1, 2], [2, 3], [3, 4], [4, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1388 : FcLB (evalCNF [[0], [1, 2], [2, 3], [3, 4], [4, 9]]) 6 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1387

theorem s_COVER_M8_1389 : FcLB (evalCNF [[0, 8], [1, 2], [2, 3], [3, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1390 : FcLB (evalCNF [[9], [0, 8], [1, 2], [2, 3], [3, 8]]) 6 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1389

theorem s_COVER_M8_1391 : FcLB (evalCNF [[1, 2], [4, 9], [0, 1, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1392 : FcLB (evalCNF [[0, 8], [4, 9], [0, 1, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1393 : FcLB (evalCNF [[9], [1, 2]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_407

theorem s_COVER_M8_1394 : FcLB (evalCNF [[1, 2], [4, 9]]) 3 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1393

theorem s_COVER_M8_1395 : FcLB (evalCNF [[0], [1, 2], [4, 9]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1394

theorem s_COVER_M8_1396 : FcLB (evalCNF [[9], [0, 8]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_937

theorem s_COVER_M8_1397 : FcLB (evalCNF [[0, 8], [4, 9]]) 3 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1396

theorem s_COVER_M8_1398 : FcLB (evalCNF [[1], [0, 8], [4, 9]]) 4 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1397

theorem s_COVER_M8_1399 : FcLB (evalCNF [[1], [4, 9]]) 2 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1374

theorem s_COVER_M8_1400 : FcLB (evalCNF [[0], [1], [4, 9]]) 3 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1399

theorem s_COVER_M8_1401 : FcLB (evalCNF [[0, 8], [1, 2], [4, 9], [0, 1, 9]]) 7 :=
  cnf_f1_pair_cc (v1 := 8) (v2 := 2) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_1391 s_COVER_M8_1392 s_COVER_M8_1395 s_COVER_M8_1398 s_COVER_M8_1400

theorem s_COVER_M8_1402 : FcLB (evalCNF [[0, 8], [4, 8], [4, 9], [0, 1, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1403 : FcLB (evalCNF [[2], [0, 8], [4, 8], [4, 9], [0, 1, 9]]) 6 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1402

theorem s_COVER_M8_1404 : FcLB (evalCNF [[0, 8], [1, 2], [2, 3], [4, 9], [0, 1, 9], [3, 4, 8]]) 9 :=
  have hn : isNormCNF [[0, 8], [1, 2], [2, 3], [4, 9], [0, 1, 9], [3, 4, 8]] = true := rfl
  have hr0_0 : restrictCNF [[0, 8], [1, 2], [2, 3], [4, 9], [0, 1, 9], [3, 4, 8]] 0 false = [[8], [1, 2], [1, 9], [2, 3], [4, 9]] := rfl
  have hn0_0 : isNormCNF [[8], [1, 2], [1, 9], [2, 3], [4, 9]] = true := rfl
  have hr1_0 : restrictCNF [[0, 8], [1, 2], [2, 3], [4, 9], [0, 1, 9], [3, 4, 8]] 0 true = [[1, 2], [2, 3], [4, 9], [3, 4, 8]] := rfl
  have hn1_0 : isNormCNF [[1, 2], [2, 3], [4, 9], [3, 4, 8]] = true := rfl
  have hr0_1 : restrictCNF [[0, 8], [1, 2], [2, 3], [4, 9], [0, 1, 9], [3, 4, 8]] 1 false = [[2], [0, 8], [0, 9], [4, 9], [3, 4, 8]] := rfl
  have hn0_1 : isNormCNF [[2], [0, 8], [0, 9], [4, 9], [3, 4, 8]] = true := rfl
  have hr1_1 : restrictCNF [[0, 8], [1, 2], [2, 3], [4, 9], [0, 1, 9], [3, 4, 8]] 1 true = [[0, 8], [2, 3], [4, 9], [3, 4, 8]] := rfl
  have hn1_1 : isNormCNF [[0, 8], [2, 3], [4, 9], [3, 4, 8]] = true := rfl
  have hr0_2 : restrictCNF [[0, 8], [1, 2], [2, 3], [4, 9], [0, 1, 9], [3, 4, 8]] 2 false = [[1], [3], [0, 8], [4, 9]] := rfl
  have hn0_2 : isNormCNF [[1], [3], [0, 8], [4, 9]] = true := rfl
  have hr1_2 : restrictCNF [[0, 8], [1, 2], [2, 3], [4, 9], [0, 1, 9], [3, 4, 8]] 2 true = [[0, 8], [4, 9], [0, 1, 9], [3, 4, 8]] := rfl
  have hn1_2 : isNormCNF [[0, 8], [4, 9], [0, 1, 9], [3, 4, 8]] = true := rfl
  have hr0_3 : restrictCNF [[0, 8], [1, 2], [2, 3], [4, 9], [0, 1, 9], [3, 4, 8]] 3 false = [[2], [0, 8], [4, 8], [4, 9], [0, 1, 9]] := rfl
  have hn0_3 : isNormCNF [[2], [0, 8], [4, 8], [4, 9], [0, 1, 9]] = true := rfl
  have hr1_3 : restrictCNF [[0, 8], [1, 2], [2, 3], [4, 9], [0, 1, 9], [3, 4, 8]] 3 true = [[0, 8], [1, 2], [4, 9], [0, 1, 9]] := rfl
  have hn1_3 : isNormCNF [[0, 8], [1, 2], [4, 9], [0, 1, 9]] = true := rfl
  have hr0_4 : restrictCNF [[0, 8], [1, 2], [2, 3], [4, 9], [0, 1, 9], [3, 4, 8]] 4 false = [[9], [0, 8], [1, 2], [2, 3], [3, 8]] := rfl
  have hr1_4 : restrictCNF [[0, 8], [1, 2], [2, 3], [4, 9], [0, 1, 9], [3, 4, 8]] 4 true = [[0, 8], [1, 2], [2, 3], [0, 1, 9]] := rfl
  have hr0_8 : restrictCNF [[0, 8], [1, 2], [2, 3], [4, 9], [0, 1, 9], [3, 4, 8]] 8 false = [[0], [1, 2], [2, 3], [3, 4], [4, 9]] := rfl
  have hn0_8 : isNormCNF [[0], [1, 2], [2, 3], [3, 4], [4, 9]] = true := rfl
  have hr1_8 : restrictCNF [[0, 8], [1, 2], [2, 3], [4, 9], [0, 1, 9], [3, 4, 8]] 8 true = [[1, 2], [2, 3], [4, 9], [0, 1, 9]] := rfl
  have hn1_8 : isNormCNF [[1, 2], [2, 3], [4, 9], [0, 1, 9]] = true := rfl
  have hr0_9 : restrictCNF [[0, 8], [1, 2], [2, 3], [4, 9], [0, 1, 9], [3, 4, 8]] 9 false = [[4], [0, 1], [0, 8], [1, 2], [2, 3]] := rfl
  have hn0_9 : isNormCNF [[4], [0, 1], [0, 8], [1, 2], [2, 3]] = true := rfl
  have hr1_9 : restrictCNF [[0, 8], [1, 2], [2, 3], [4, 9], [0, 1, 9], [3, 4, 8]] 9 true = [[0, 8], [1, 2], [2, 3], [3, 4, 8]] := rfl
  have hn1_9 : isNormCNF [[0, 8], [1, 2], [2, 3], [3, 4, 8]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 4, 8, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_1382) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_1382) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_1368) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_1368)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1382) (fg_km2_d2 hn hn0_0 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1367) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1368) (fg_km2_d2 hn hn1_0 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1367)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1382) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1382) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1368) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1368)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1390) (fg_km2_d2 hn hn0_0 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1369) (fg_km2_d2 hn hn1_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1390) (fg_km2_d2 hn hn1_0 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1369)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1382) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1382) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1368) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1368)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1382) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1382) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1368) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1368)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1386) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1367) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1379) (fg_km2_d2 hn hn1_1 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1367)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1386) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1386) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1379) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1379)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1390) (fg_km2_d2 hn hn0_1 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1369) (fg_km2_d2 hn hn1_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1390) (fg_km2_d2 hn hn1_1 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1369)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1388) (fg_km2_d2 hn hn0_1 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1380) (fg_km2_d2 hn hn1_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1388) (fg_km2_d2 hn hn1_1 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1380)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1384) (fg_km2_d2 hn hn0_1 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1364) (fg_km2_d2 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1384) (fg_km2_d2 hn hn1_1 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1364)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1403) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1401) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1367) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1367)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1390) (fg_km2_d2 hn hn0_2 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1369) (fg_km2_d2 hn hn1_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1390) (fg_km2_d2 hn hn1_2 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1369)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1388) (fg_km2_d2 hn hn0_2 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1380) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1367) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1367)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1384) (fg_km2_d2 hn hn0_2 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1364) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1367) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1367)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1390) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1369) (fg_km2_d2 hn hn1_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1390) (fg_km2_d2 hn hn1_3 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1369)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1388) (fg_km2_d2 hn hn0_3 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1380) (fg_km2_d2 hn hn1_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1388) (fg_km2_d2 hn hn1_3 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1380)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1384) (fg_km2_d2 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1364) (fg_km2_d2 hn hn1_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1384) (fg_km2_d2 hn hn1_3 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1364)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1390) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1390) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1369) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1369)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1390) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1390) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1369) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1369)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1384) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1364) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1384) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1364)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_1405 : FcLB (evalCNF [[1, 2], [2, 3], [3, 4]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1406 : FcLB (evalCNF [[1, 9], [3, 4], [4, 9]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1407 : FcLB (evalCNF [[2, 3], [3, 4], [4, 9]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1408 : FcLB (evalCNF [[1, 2], [1, 9], [4, 9]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1409 : FcLB (evalCNF [[4]]) 0 :=
  cnf_triv [[4]]

theorem s_COVER_M8_1410 : FcLB (evalCNF [[3, 4]]) 1 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1409

theorem s_COVER_M8_1411 : FcLB (evalCNF [[9], [3, 4]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1410

theorem s_COVER_M8_1412 : FcLB (evalCNF [[2], [9], [3, 4]]) 3 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1411

theorem s_COVER_M8_1413 : FcLB (evalCNF [[4, 9]]) 1 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1409

theorem s_COVER_M8_1414 : FcLB (evalCNF [[3], [4, 9]]) 2 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1413

theorem s_COVER_M8_1415 : FcLB (evalCNF [[1], [3], [4, 9]]) 3 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1414

theorem s_COVER_M8_1416 : FcLB (evalCNF [[3], [9], [1, 2]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_40

theorem s_COVER_M8_1417 : FcLB (evalCNF [[1], [4], [2, 3]]) 3 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_490

theorem s_COVER_M8_1418 : FcLB (evalCNF [[1, 2], [1, 9], [2, 3], [3, 4], [4, 9]]) 7 :=
  have hn : isNormCNF [[1, 2], [1, 9], [2, 3], [3, 4], [4, 9]] = true := rfl
  have hr0_1 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 4], [4, 9]] 1 false = [[2], [9], [3, 4]] := rfl
  have hn0_1 : isNormCNF [[2], [9], [3, 4]] = true := rfl
  have hr1_1 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 4], [4, 9]] 1 true = [[2, 3], [3, 4], [4, 9]] := rfl
  have hn1_1 : isNormCNF [[2, 3], [3, 4], [4, 9]] = true := rfl
  have hr0_2 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 4], [4, 9]] 2 false = [[1], [3], [4, 9]] := rfl
  have hn0_2 : isNormCNF [[1], [3], [4, 9]] = true := rfl
  have hr1_2 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 4], [4, 9]] 2 true = [[1, 9], [3, 4], [4, 9]] := rfl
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
  have hn1_9 : isNormCNF [[1, 2], [2, 3], [3, 4]] = true := rfl
  cnf_first_gate (vs := [1, 2, 3, 4, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_2 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1415 rfl (le_of_ble rfl) s_COVER_M8_1406) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1406) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1407) (fg_km2_d2 hn hn1_1 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1406)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1412 rfl (le_of_ble rfl) s_COVER_M8_1407) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1408) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1407) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1407)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_4 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1416 rfl (le_of_ble rfl) s_COVER_M8_464) (fg_km2_d2 hn hn0_1 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_464) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1407) (fg_km2_d2 hn hn1_1 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_464)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1412 rfl (le_of_ble rfl) s_COVER_M8_1407) (fg_km2_d2 hn hn0_1 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1405) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1407) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1407)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1415 rfl (le_of_ble rfl) s_COVER_M8_1406) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1408) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1406) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1406)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1415 rfl (le_of_ble rfl) s_COVER_M8_1406) (fg_km2_d2 hn hn0_2 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_464) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1406) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1406)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1415 rfl (le_of_ble rfl) s_COVER_M8_1406) (fg_km2_d2 hn hn0_2 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1405) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1406) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1406)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_4 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1416 rfl (le_of_ble rfl) s_COVER_M8_464) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_464) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1408) (fg_km2_d2 hn hn1_3 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_464)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1417 rfl (le_of_ble rfl) s_COVER_M8_1405) (fg_km2_d2 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1405) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1408) (fg_km2_d2 hn hn1_3 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1405)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1416 rfl (le_of_ble rfl) s_COVER_M8_464) (fg_km2_d2 hn hn0_4 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1405) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_464) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_464)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_COVER_M8_1419 : FcLB (evalCNF [[1, 2], [1, 9], [2, 3], [4, 9], [3, 4, 8]]) 8 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1418

theorem s_COVER_M8_1420 : FcLB (evalCNF [[1, 2], [2, 3], [4, 9], [0, 1, 9], [3, 4, 8]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1419

theorem s_COVER_M8_1421 : FcLB (evalCNF [[1, 2], [2, 3], [4, 9], [0, 1, 9], [0, 7, 8], [3, 4, 8]]) 11 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_1404 s_COVER_M8_1420

theorem s_COVER_M8_1422 : FcLB (evalCNF [[1, 2], [2, 3], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]]) 12 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1421

theorem s_COVER_M8_1423 : FcLB (evalCNF [[1, 2], [0, 1, 9], [0, 7, 8], [2, 3, 11], [3, 4, 8], [4, 5, 9]]) 13 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1422

theorem s_COVER_M8_1424 : FcLB (evalCNF [[0, 9], [5, 6], [6, 7], [0, 7, 8], [4, 5, 9]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1072

theorem s_COVER_M8_1425 : FcLB (evalCNF [[5, 6], [6, 7], [0, 1, 9], [0, 7, 8], [4, 5, 9]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1424

theorem s_COVER_M8_1426 : FcLB (evalCNF [[1, 2], [5, 6], [6, 7], [0, 1, 9], [0, 7, 8], [4, 5, 9]]) 11 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1425

theorem s_COVER_M8_1427 : FcLB (evalCNF [[0, 8], [1, 2], [2, 3], [0, 1, 9], [3, 4, 8]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_494

theorem s_COVER_M8_1428 : FcLB (evalCNF [[1, 2], [2, 3], [0, 1, 9], [0, 7, 8], [3, 4, 8]]) 10 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1427

theorem s_COVER_M8_1429 : FcLB (evalCNF [[1, 2], [2, 3], [6, 7], [0, 1, 9], [0, 7, 8], [3, 4, 8]]) 11 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1428

theorem s_COVER_M8_1430 : FcLB (evalCNF [[1, 9], [3, 4], [4, 9]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1431 : FcLB (evalCNF [[1, 2], [1, 9], [4, 9]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1432 : FcLB (evalCNF [[2, 3], [3, 4], [4, 9]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1433 : FcLB (evalCNF [[1, 9]]) 1 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_267

theorem s_COVER_M8_1434 : FcLB (evalCNF [[4], [1, 9]]) 2 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1433

theorem s_COVER_M8_1435 : FcLB (evalCNF [[2], [4], [1, 9]]) 3 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1434

theorem s_COVER_M8_1436 : FcLB (evalCNF [[1], [3], [4, 9]]) 3 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1399

theorem s_COVER_M8_1437 : FcLB (evalCNF [[1, 2], [1, 9], [2, 3], [3, 4], [4, 9]]) 7 :=
  have hn : isNormCNF [[1, 2], [1, 9], [2, 3], [3, 4], [4, 9]] = true := rfl
  have hr0_1 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 4], [4, 9]] 1 false = [[2], [9], [3, 4]] := rfl
  have hn0_1 : isNormCNF [[2], [9], [3, 4]] = true := rfl
  have hr1_1 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 4], [4, 9]] 1 true = [[2, 3], [3, 4], [4, 9]] := rfl
  have hn1_1 : isNormCNF [[2, 3], [3, 4], [4, 9]] = true := rfl
  have hr0_2 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 4], [4, 9]] 2 false = [[1], [3], [4, 9]] := rfl
  have hn0_2 : isNormCNF [[1], [3], [4, 9]] = true := rfl
  have hr1_2 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 4], [4, 9]] 2 true = [[1, 9], [3, 4], [4, 9]] := rfl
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
  have hn1_9 : isNormCNF [[1, 2], [2, 3], [3, 4]] = true := rfl
  cnf_first_gate (vs := [1, 2, 3, 4, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_2 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1436 rfl (le_of_ble rfl) s_COVER_M8_1430) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1430) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1432) (fg_km2_d2 hn hn1_1 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1430)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_3 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1435 rfl (le_of_ble rfl) s_COVER_M8_1431) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1431) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1432) (fg_km2_d2 hn hn1_1 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1431)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_4 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1416 rfl (le_of_ble rfl) s_COVER_M8_464) (fg_km2_d2 hn hn0_1 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_464) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1432) (fg_km2_d2 hn hn1_1 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_464)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1417 rfl (le_of_ble rfl) s_COVER_M8_1405) (fg_km2_d2 hn hn0_1 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1405) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1432) (fg_km2_d2 hn hn1_1 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1405)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1436 rfl (le_of_ble rfl) s_COVER_M8_1430) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1431) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1430) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1430)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1436 rfl (le_of_ble rfl) s_COVER_M8_1430) (fg_km2_d2 hn hn0_2 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_464) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1430) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1430)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1436 rfl (le_of_ble rfl) s_COVER_M8_1430) (fg_km2_d2 hn hn0_2 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1405) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1430) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1430)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1435 rfl (le_of_ble rfl) s_COVER_M8_1431) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_464) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1431) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1431)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1417 rfl (le_of_ble rfl) s_COVER_M8_1405) (fg_km2_d2 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1405) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1431) (fg_km2_d2 hn hn1_3 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1405)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1417 rfl (le_of_ble rfl) s_COVER_M8_1405) (fg_km2_d2 hn hn0_4 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1405) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_464) (fg_km2_d2 hn hn1_4 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1405)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_COVER_M8_1438 : FcLB (evalCNF [[1, 2], [2, 3], [3, 4], [4, 9], [0, 1, 9]]) 8 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1437

theorem s_COVER_M8_1439 : FcLB (evalCNF [[1, 2], [2, 3], [4, 9], [0, 1, 9], [3, 4, 8]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1438

theorem s_COVER_M8_1440 : FcLB (evalCNF [[1, 2], [2, 3], [0, 1, 9], [3, 4, 8], [4, 5, 9]]) 10 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1439

theorem s_COVER_M8_1441 : FcLB (evalCNF [[1, 2], [2, 3], [5, 6], [0, 1, 9], [3, 4, 8], [4, 5, 9]]) 11 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1440

theorem s_COVER_M8_1442 : FcLB (evalCNF [[7], [1, 2], [1, 9], [2, 3], [3, 8]]) 6 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_441

theorem s_COVER_M8_1443 : FcLB (evalCNF [[5], [7], [1, 2], [1, 9], [2, 3], [3, 8]]) 7 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1442

theorem s_COVER_M8_1444 : FcLB (evalCNF [[1], [5, 6], [5, 9], [6, 7], [7, 8]]) 6 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1040

theorem s_COVER_M8_1445 : FcLB (evalCNF [[1], [3], [5, 6], [5, 9], [6, 7], [7, 8]]) 7 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1444

theorem s_COVER_M8_1446 : FcLB (evalCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]]) 11 :=
  have hn : isNormCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] = true := rfl
  have hr0_1 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] 1 false = [[2], [9], [3, 8], [5, 6], [6, 7], [7, 8]] := rfl
  have hn0_1 : isNormCNF [[2], [9], [3, 8], [5, 6], [6, 7], [7, 8]] = true := rfl
  have hr1_1 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] 1 true = [[2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] := rfl
  have hn1_1 : isNormCNF [[2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] = true := rfl
  have hr0_2 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] 2 false = [[1], [3], [5, 6], [5, 9], [6, 7], [7, 8]] := rfl
  have hn0_2 : isNormCNF [[1], [3], [5, 6], [5, 9], [6, 7], [7, 8]] = true := rfl
  have hr1_2 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] 2 true = [[1, 9], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] := rfl
  have hn1_2 : isNormCNF [[1, 9], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] = true := rfl
  have hr0_3 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] 3 false = [[2], [8], [1, 9], [5, 6], [5, 9], [6, 7]] := rfl
  have hn0_3 : isNormCNF [[2], [8], [1, 9], [5, 6], [5, 9], [6, 7]] = true := rfl
  have hr1_3 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] 3 true = [[1, 2], [1, 9], [5, 6], [5, 9], [6, 7], [7, 8]] := rfl
  have hn1_3 : isNormCNF [[1, 2], [1, 9], [5, 6], [5, 9], [6, 7], [7, 8]] = true := rfl
  have hr0_5 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] 5 false = [[6], [9], [1, 2], [2, 3], [3, 8], [7, 8]] := rfl
  have hn0_5 : isNormCNF [[6], [9], [1, 2], [2, 3], [3, 8], [7, 8]] = true := rfl
  have hr1_5 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] 5 true = [[1, 2], [1, 9], [2, 3], [3, 8], [6, 7], [7, 8]] := rfl
  have hn1_5 : isNormCNF [[1, 2], [1, 9], [2, 3], [3, 8], [6, 7], [7, 8]] = true := rfl
  have hr0_6 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] 6 false = [[5], [7], [1, 2], [1, 9], [2, 3], [3, 8]] := rfl
  have hn0_6 : isNormCNF [[5], [7], [1, 2], [1, 9], [2, 3], [3, 8]] = true := rfl
  have hr1_6 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] 6 true = [[1, 2], [1, 9], [2, 3], [3, 8], [5, 9], [7, 8]] := rfl
  have hn1_6 : isNormCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 9], [7, 8]] = true := rfl
  have hr0_7 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] 7 false = [[6], [8], [1, 2], [1, 9], [2, 3], [5, 9]] := rfl
  have hn0_7 : isNormCNF [[6], [8], [1, 2], [1, 9], [2, 3], [5, 9]] = true := rfl
  have hr1_7 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] 7 true = [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9]] := rfl
  have hr0_8 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] 8 false = [[3], [7], [1, 2], [1, 9], [5, 6], [5, 9]] := rfl
  have hn0_8 : isNormCNF [[3], [7], [1, 2], [1, 9], [5, 6], [5, 9]] = true := rfl
  have hr1_8 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] 8 true = [[1, 2], [1, 9], [2, 3], [5, 6], [5, 9], [6, 7]] := rfl
  have hn1_8 : isNormCNF [[1, 2], [1, 9], [2, 3], [5, 6], [5, 9], [6, 7]] = true := rfl
  have hr0_9 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] 9 false = [[1], [5], [2, 3], [3, 8], [6, 7], [7, 8]] := rfl
  have hn0_9 : isNormCNF [[1], [5], [2, 3], [3, 8], [6, 7], [7, 8]] = true := rfl
  have hr1_9 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] 9 true = [[1, 2], [2, 3], [3, 8], [5, 6], [6, 7], [7, 8]] := rfl
  have hn1_9 : isNormCNF [[1, 2], [2, 3], [3, 8], [5, 6], [6, 7], [7, 8]] = true := rfl
  cnf_first_gate (vs := [1, 2, 3, 5, 6, 7, 8, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_2 hr0_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1062 rfl (le_of_ble rfl) s_COVER_M8_453) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_572) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_453) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_453)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1062 rfl (le_of_ble rfl) s_COVER_M8_453) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_439) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_453) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_453)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_580 rfl (le_of_ble rfl) s_COVER_M8_434) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_434) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_453) (fg_km2_d2 hn hn1_1 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_434)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1062 rfl (le_of_ble rfl) s_COVER_M8_453) (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_567) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_453) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_453)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1058 rfl (le_of_ble rfl) s_COVER_M8_443) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_443) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_453) (fg_km2_d2 hn hn1_1 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_443)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_584 rfl (le_of_ble rfl) s_COVER_M8_468) (fg_km2_d2 hn hn0_1 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_468) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_453) (fg_km2_d2 hn hn1_1 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_468)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1062 rfl (le_of_ble rfl) s_COVER_M8_453) (fg_km2_d2 hn hn0_1 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_448) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_453) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_453)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_3 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1056 rfl (le_of_ble rfl) s_COVER_M8_439) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_439) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_572) (fg_km2_d2 hn hn1_2 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_439)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_580 rfl (le_of_ble rfl) s_COVER_M8_434) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_434) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_572) (fg_km2_d2 hn hn1_2 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_434)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1443 rfl (le_of_ble rfl) s_COVER_M8_567) (fg_km2_d2 hn hn0_2 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_567) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_572) (fg_km2_d2 hn hn1_2 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_567)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1058 rfl (le_of_ble rfl) s_COVER_M8_443) (fg_km2_d2 hn hn0_2 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_443) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_572) (fg_km2_d2 hn hn1_2 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_443)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_584 rfl (le_of_ble rfl) s_COVER_M8_468) (fg_km2_d2 hn hn0_2 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_468) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_572) (fg_km2_d2 hn hn1_2 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_468)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1445 rfl (le_of_ble rfl) s_COVER_M8_572) (fg_km2_d2 hn hn0_2 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_448) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_572) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_572)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_580 rfl (le_of_ble rfl) s_COVER_M8_434) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_434) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_439) (fg_km2_d2 hn hn1_3 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_434)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1056 rfl (le_of_ble rfl) s_COVER_M8_439) (fg_km2_d2 hn hn0_3 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_567) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_439) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_439)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1058 rfl (le_of_ble rfl) s_COVER_M8_443) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_443) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_439) (fg_km2_d2 hn hn1_3 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_443)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_584 rfl (le_of_ble rfl) s_COVER_M8_468) (fg_km2_d2 hn hn0_3 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_468) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_439) (fg_km2_d2 hn hn1_3 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_468)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1056 rfl (le_of_ble rfl) s_COVER_M8_439) (fg_km2_d2 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_448) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_439) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_439)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_580 rfl (le_of_ble rfl) s_COVER_M8_434) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_567) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_434) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_434)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1058 rfl (le_of_ble rfl) s_COVER_M8_443) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_443) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_434) (fg_km2_d2 hn hn1_5 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_443)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_580 rfl (le_of_ble rfl) s_COVER_M8_434) (fg_km2_d2 hn hn0_5 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_468) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_434) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_434)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_580 rfl (le_of_ble rfl) s_COVER_M8_434) (fg_km2_d2 hn hn0_5 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_448) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_434) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_434)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1058 rfl (le_of_ble rfl) s_COVER_M8_443) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_443) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_567) (fg_km2_d2 hn hn1_6 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_443)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_584 rfl (le_of_ble rfl) s_COVER_M8_468) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_468) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_567) (fg_km2_d2 hn hn1_6 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_468)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1443 rfl (le_of_ble rfl) s_COVER_M8_567) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_448) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_567) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_567)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1058 rfl (le_of_ble rfl) s_COVER_M8_443) (fg_km2_d2 hn hn0_7 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_468) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_443) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_443)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1058 rfl (le_of_ble rfl) s_COVER_M8_443) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_448) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_443) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_443)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_584 rfl (le_of_ble rfl) s_COVER_M8_468) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_448) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_468) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_468)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_1447 : FcLB (evalCNF [[1, 2], [1, 9], [2, 3], [5, 6], [6, 7], [7, 8], [3, 4, 8], [4, 5, 9]]) 12 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1446

theorem s_COVER_M8_1448 : FcLB (evalCNF [[4, 5], [4, 8], [7, 8]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1449 : FcLB (evalCNF [[4, 5], [5, 6], [6, 7]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1450 : FcLB (evalCNF [[4, 8], [6, 7], [7, 8]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1451 : FcLB (evalCNF [[4, 5], [4, 8], [5, 6]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1452 : FcLB (evalCNF [[7, 8]]) 1 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_19

theorem s_COVER_M8_1453 : FcLB (evalCNF [[4], [7, 8]]) 2 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1452

theorem s_COVER_M8_1454 : FcLB (evalCNF [[4], [6], [7, 8]]) 3 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1453

theorem s_COVER_M8_1455 : FcLB (evalCNF [[4, 8]]) 1 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_19

theorem s_COVER_M8_1456 : FcLB (evalCNF [[7], [4, 8]]) 2 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1455

theorem s_COVER_M8_1457 : FcLB (evalCNF [[5], [7], [4, 8]]) 3 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1456

theorem s_COVER_M8_1458 : FcLB (evalCNF [[4], [7], [5, 6]]) 3 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1068

theorem s_COVER_M8_1459 : FcLB (evalCNF [[5], [8], [6, 7]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_521

theorem s_COVER_M8_1460 : FcLB (evalCNF [[4, 5], [4, 8], [5, 6], [6, 7], [7, 8]]) 7 :=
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
  have hr0_7 : restrictCNF [[4, 5], [4, 8], [5, 6], [6, 7], [7, 8]] 7 false = [[6], [8], [4, 5]] := rfl
  have hn0_7 : isNormCNF [[6], [8], [4, 5]] = true := rfl
  have hr1_7 : restrictCNF [[4, 5], [4, 8], [5, 6], [6, 7], [7, 8]] 7 true = [[4, 5], [4, 8], [5, 6]] := rfl
  have hn1_7 : isNormCNF [[4, 5], [4, 8], [5, 6]] = true := rfl
  have hr0_8 : restrictCNF [[4, 5], [4, 8], [5, 6], [6, 7], [7, 8]] 8 false = [[4], [7], [5, 6]] := rfl
  have hn0_8 : isNormCNF [[4], [7], [5, 6]] = true := rfl
  have hr1_8 : restrictCNF [[4, 5], [4, 8], [5, 6], [6, 7], [7, 8]] 8 true = [[4, 5], [5, 6], [6, 7]] := rfl
  have hn1_8 : isNormCNF [[4, 5], [5, 6], [6, 7]] = true := rfl
  cnf_first_gate (vs := [4, 5, 6, 7, 8]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1454 rfl (le_of_ble rfl) s_COVER_M8_1450) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1450) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1050) (fg_km2_d2 hn hn1_4 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1450)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1457 rfl (le_of_ble rfl) s_COVER_M8_1448) (fg_km2_d2 hn hn0_4 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1448) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1050) (fg_km2_d2 hn hn1_4 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1448)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1459 rfl (le_of_ble rfl) s_COVER_M8_1050) (fg_km2_d2 hn hn0_4 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1451) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1050) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1050)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1458 rfl (le_of_ble rfl) s_COVER_M8_1449) (fg_km2_d2 hn hn0_4 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1449) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1050) (fg_km2_d2 hn hn1_4 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1449)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1457 rfl (le_of_ble rfl) s_COVER_M8_1448) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1448) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1450) (fg_km2_d2 hn hn1_5 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1448)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1454 rfl (le_of_ble rfl) s_COVER_M8_1450) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1451) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1450) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1450)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1458 rfl (le_of_ble rfl) s_COVER_M8_1449) (fg_km2_d2 hn hn0_5 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1449) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1450) (fg_km2_d2 hn hn1_5 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1449)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1457 rfl (le_of_ble rfl) s_COVER_M8_1448) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1451) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1448) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1448)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1457 rfl (le_of_ble rfl) s_COVER_M8_1448) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1449) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1448) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1448)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_7 hr0_7 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1458 rfl (le_of_ble rfl) s_COVER_M8_1449) (fg_km2_d2 hn hn0_7 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1449) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1451) (fg_km2_d2 hn hn1_7 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1449)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_COVER_M8_1461 : FcLB (evalCNF [[4, 5], [4, 8], [5, 6], [6, 7], [0, 7, 8]]) 8 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1460

theorem s_COVER_M8_1462 : FcLB (evalCNF [[4, 8], [5, 6], [6, 7], [0, 7, 8], [4, 5, 9]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1461

theorem s_COVER_M8_1463 : FcLB (evalCNF [[5, 6], [6, 7], [0, 7, 8], [3, 4, 8], [4, 5, 9]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1462

theorem s_COVER_M8_1464 : FcLB (evalCNF [[2, 3], [5, 6], [6, 7], [0, 7, 8], [3, 4, 8], [4, 5, 9]]) 11 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1463

theorem s_COVER_M8_1465 : FcLB (evalCNF [[0, 8], [4, 9], [0, 1, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1466 : FcLB (evalCNF [[0, 8], [4, 9], [0, 1, 9], [3, 4, 8]]) 7 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_1402 s_COVER_M8_1465

theorem s_COVER_M8_1467 : FcLB (evalCNF [[0, 8], [1, 2], [0, 1, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1468 : FcLB (evalCNF [[1, 2], [4, 9], [0, 1, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1469 : FcLB (evalCNF [[0, 8], [1, 2]]) 3 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_380

theorem s_COVER_M8_1470 : FcLB (evalCNF [[9], [0, 8], [1, 2]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1469

theorem s_COVER_M8_1471 : FcLB (evalCNF [[1], [4, 9]]) 2 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1413

theorem s_COVER_M8_1472 : FcLB (evalCNF [[1, 2], [4, 9]]) 3 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1471

theorem s_COVER_M8_1473 : FcLB (evalCNF [[0], [1, 2], [4, 9]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1472

theorem s_COVER_M8_1474 : FcLB (evalCNF [[0], [9], [1, 2]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_408

theorem s_COVER_M8_1475 : FcLB (evalCNF [[0, 8], [1, 2], [4, 9], [0, 1, 9]]) 7 :=
  cnf_f1_pair_cc (v1 := 4) (v2 := 8) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_1467 s_COVER_M8_1468 s_COVER_M8_1470 s_COVER_M8_1473 s_COVER_M8_1474

theorem s_COVER_M8_1476 : FcLB (evalCNF [[1, 2], [2, 3], [3, 4], [4, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1477 : FcLB (evalCNF [[0], [1, 2], [2, 3], [3, 4], [4, 9]]) 6 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1476

theorem s_COVER_M8_1478 : FcLB (evalCNF [[0, 8], [4, 8], [4, 9], [0, 1, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1479 : FcLB (evalCNF [[2], [0, 8], [4, 8], [4, 9], [0, 1, 9]]) 6 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1478

theorem s_COVER_M8_1480 : FcLB (evalCNF [[1, 2], [1, 9], [2, 3], [4, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1481 : FcLB (evalCNF [[8], [1, 2], [1, 9], [2, 3], [4, 9]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1480

theorem s_COVER_M8_1482 : FcLB (evalCNF [[2, 3], [4, 9], [3, 4, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1483 : FcLB (evalCNF [[0, 8], [4, 9], [3, 4, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1484 : FcLB (evalCNF [[4], [2, 3]]) 2 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_384

theorem s_COVER_M8_1485 : FcLB (evalCNF [[2, 3], [4, 9]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1484

theorem s_COVER_M8_1486 : FcLB (evalCNF [[8], [2, 3], [4, 9]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1485

theorem s_COVER_M8_1487 : FcLB (evalCNF [[4], [0, 8]]) 2 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_379

theorem s_COVER_M8_1488 : FcLB (evalCNF [[0, 8], [4, 9]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1487

theorem s_COVER_M8_1489 : FcLB (evalCNF [[3], [0, 8], [4, 9]]) 4 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1488

theorem s_COVER_M8_1490 : FcLB (evalCNF [[3], [8], [4, 9]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1414

theorem s_COVER_M8_1491 : FcLB (evalCNF [[0, 8], [2, 3], [4, 9], [3, 4, 8]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 2) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_1482 s_COVER_M8_1483 s_COVER_M8_1486 s_COVER_M8_1489 s_COVER_M8_1490

theorem s_COVER_M8_1492 : FcLB (evalCNF [[2], [0, 8], [0, 9], [4, 9], [3, 4, 8]]) 6 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1365

theorem s_COVER_M8_1493 : FcLB (evalCNF [[0, 8], [1, 2], [2, 3], [4, 9], [0, 1, 9], [3, 4, 8]]) 9 :=
  have hn : isNormCNF [[0, 8], [1, 2], [2, 3], [4, 9], [0, 1, 9], [3, 4, 8]] = true := rfl
  have hr0_0 : restrictCNF [[0, 8], [1, 2], [2, 3], [4, 9], [0, 1, 9], [3, 4, 8]] 0 false = [[8], [1, 2], [1, 9], [2, 3], [4, 9]] := rfl
  have hn0_0 : isNormCNF [[8], [1, 2], [1, 9], [2, 3], [4, 9]] = true := rfl
  have hr1_0 : restrictCNF [[0, 8], [1, 2], [2, 3], [4, 9], [0, 1, 9], [3, 4, 8]] 0 true = [[1, 2], [2, 3], [4, 9], [3, 4, 8]] := rfl
  have hn1_0 : isNormCNF [[1, 2], [2, 3], [4, 9], [3, 4, 8]] = true := rfl
  have hr0_1 : restrictCNF [[0, 8], [1, 2], [2, 3], [4, 9], [0, 1, 9], [3, 4, 8]] 1 false = [[2], [0, 8], [0, 9], [4, 9], [3, 4, 8]] := rfl
  have hn0_1 : isNormCNF [[2], [0, 8], [0, 9], [4, 9], [3, 4, 8]] = true := rfl
  have hr1_1 : restrictCNF [[0, 8], [1, 2], [2, 3], [4, 9], [0, 1, 9], [3, 4, 8]] 1 true = [[0, 8], [2, 3], [4, 9], [3, 4, 8]] := rfl
  have hn1_1 : isNormCNF [[0, 8], [2, 3], [4, 9], [3, 4, 8]] = true := rfl
  have hr0_2 : restrictCNF [[0, 8], [1, 2], [2, 3], [4, 9], [0, 1, 9], [3, 4, 8]] 2 false = [[1], [3], [0, 8], [4, 9]] := rfl
  have hn0_2 : isNormCNF [[1], [3], [0, 8], [4, 9]] = true := rfl
  have hr1_2 : restrictCNF [[0, 8], [1, 2], [2, 3], [4, 9], [0, 1, 9], [3, 4, 8]] 2 true = [[0, 8], [4, 9], [0, 1, 9], [3, 4, 8]] := rfl
  have hn1_2 : isNormCNF [[0, 8], [4, 9], [0, 1, 9], [3, 4, 8]] = true := rfl
  have hr0_3 : restrictCNF [[0, 8], [1, 2], [2, 3], [4, 9], [0, 1, 9], [3, 4, 8]] 3 false = [[2], [0, 8], [4, 8], [4, 9], [0, 1, 9]] := rfl
  have hn0_3 : isNormCNF [[2], [0, 8], [4, 8], [4, 9], [0, 1, 9]] = true := rfl
  have hr1_3 : restrictCNF [[0, 8], [1, 2], [2, 3], [4, 9], [0, 1, 9], [3, 4, 8]] 3 true = [[0, 8], [1, 2], [4, 9], [0, 1, 9]] := rfl
  have hn1_3 : isNormCNF [[0, 8], [1, 2], [4, 9], [0, 1, 9]] = true := rfl
  have hr0_4 : restrictCNF [[0, 8], [1, 2], [2, 3], [4, 9], [0, 1, 9], [3, 4, 8]] 4 false = [[9], [0, 8], [1, 2], [2, 3], [3, 8]] := rfl
  have hn0_4 : isNormCNF [[9], [0, 8], [1, 2], [2, 3], [3, 8]] = true := rfl
  have hr1_4 : restrictCNF [[0, 8], [1, 2], [2, 3], [4, 9], [0, 1, 9], [3, 4, 8]] 4 true = [[0, 8], [1, 2], [2, 3], [0, 1, 9]] := rfl
  have hn1_4 : isNormCNF [[0, 8], [1, 2], [2, 3], [0, 1, 9]] = true := rfl
  have hr0_8 : restrictCNF [[0, 8], [1, 2], [2, 3], [4, 9], [0, 1, 9], [3, 4, 8]] 8 false = [[0], [1, 2], [2, 3], [3, 4], [4, 9]] := rfl
  have hn0_8 : isNormCNF [[0], [1, 2], [2, 3], [3, 4], [4, 9]] = true := rfl
  have hr1_8 : restrictCNF [[0, 8], [1, 2], [2, 3], [4, 9], [0, 1, 9], [3, 4, 8]] 8 true = [[1, 2], [2, 3], [4, 9], [0, 1, 9]] := rfl
  have hn1_8 : isNormCNF [[1, 2], [2, 3], [4, 9], [0, 1, 9]] = true := rfl
  have hr0_9 : restrictCNF [[0, 8], [1, 2], [2, 3], [4, 9], [0, 1, 9], [3, 4, 8]] 9 false = [[4], [0, 1], [0, 8], [1, 2], [2, 3]] := rfl
  have hr1_9 : restrictCNF [[0, 8], [1, 2], [2, 3], [4, 9], [0, 1, 9], [3, 4, 8]] 9 true = [[0, 8], [1, 2], [2, 3], [3, 4, 8]] := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 4, 8, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_1481) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_1481) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_1368) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_1368)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1481) (fg_km2_d2 hn hn0_0 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1466) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1368) (fg_km2_d2 hn hn1_0 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1466)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1481) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1481) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1368) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1368)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1390) (fg_km2_d2 hn hn0_0 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1369) (fg_km2_d2 hn hn1_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1390) (fg_km2_d2 hn hn1_0 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1369)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1477) (fg_km2_d2 hn hn0_0 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1380) (fg_km2_d2 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1477) (fg_km2_d2 hn hn1_0 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1380)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1384) (fg_km2_d2 hn hn0_0 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1364) (fg_km2_d2 hn hn1_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1384) (fg_km2_d2 hn hn1_0 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1364)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1492) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1466) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1491) (fg_km2_d2 hn hn1_1 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1466)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1479) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1475) (fg_km2_d2 hn hn1_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1479) (fg_km2_d2 hn hn1_1 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1475)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1390) (fg_km2_d2 hn hn0_1 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1369) (fg_km2_d2 hn hn1_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1390) (fg_km2_d2 hn hn1_1 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1369)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1477) (fg_km2_d2 hn hn0_1 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1380) (fg_km2_d2 hn hn1_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1477) (fg_km2_d2 hn hn1_1 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1380)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1384) (fg_km2_d2 hn hn0_1 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1364) (fg_km2_d2 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1384) (fg_km2_d2 hn hn1_1 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1364)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1479) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1475) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1466) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1466)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1390) (fg_km2_d2 hn hn0_2 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1369) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1466) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1466)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1477) (fg_km2_d2 hn hn0_2 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1380) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1466) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1466)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1384) (fg_km2_d2 hn hn0_2 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1364) (fg_km2_d2 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1384) (fg_km2_d2 hn hn1_2 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1364)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1390) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1369) (fg_km2_d2 hn hn1_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1390) (fg_km2_d2 hn hn1_3 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1369)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1477) (fg_km2_d2 hn hn0_3 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1380) (fg_km2_d2 hn hn1_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1477) (fg_km2_d2 hn hn1_3 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1380)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1384) (fg_km2_d2 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1364) (fg_km2_d2 hn hn1_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1384) (fg_km2_d2 hn hn1_3 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1364)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1477) (fg_km2_d2 hn hn0_4 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1380) (fg_km2_d2 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1477) (fg_km2_d2 hn hn1_4 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1380)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1384) (fg_km2_d2 hn hn0_4 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1364) (fg_km2_d2 hn hn1_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1384) (fg_km2_d2 hn hn1_4 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1364)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1384) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1364) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1384) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1364)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_1494 : FcLB (evalCNF [[1, 2], [2, 3], [4, 9], [0, 1, 9], [0, 7, 8], [3, 4, 8]]) 11 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_1493 s_COVER_M8_1439

theorem s_COVER_M8_1495 : FcLB (evalCNF [[1, 2], [2, 3], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]]) 12 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1494

theorem s_COVER_M8_1496 : FcLB (evalCNF [[4, 8], [5, 6], [6, 7], [0, 7, 8]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1497 : FcLB (evalCNF [[0, 9], [4, 8], [4, 9], [0, 7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1498 : FcLB (evalCNF [[0, 9], [4, 8], [0, 7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1499 : FcLB (evalCNF [[0, 9], [4, 8], [0, 7, 8], [4, 5, 9]]) 7 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_1497 s_COVER_M8_1498

end FcKernel.Certs
