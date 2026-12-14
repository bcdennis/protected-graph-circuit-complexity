import FcKernel.CertHelpers
import FcKernel.Certs.M8_rng_p_c0
import FcKernel.Certs.M8_rng_p_c1
import FcKernel.Certs.M8_rng_p_c2
import FcKernel.Certs.M8_rng_p_c3
import FcKernel.Certs.M8_rng_p_c4

namespace FcKernel.Certs

theorem s_M8_rng_p_1250 : FcLB (evalCNF [[8, 15], [8, 16], [11, 12], [13, 17], [15, 18], [12, 13, 16]]) 10 :=
  cnf_split2 (v := 18) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_1248 s_M8_rng_p_1249

theorem s_M8_rng_p_1251 : FcLB (evalCNF [[8, 15], [11, 12], [13, 17], [15, 18], [8, 9, 16], [12, 13, 16]]) 11 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1250

theorem s_M8_rng_p_1252 : FcLB (evalCNF [[9, 16], [10, 11], [11, 12], [12, 13, 16]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1253 : FcLB (evalCNF [[9, 16], [13, 17], [9, 10, 17], [12, 13, 16]]) 7 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_130 s_M8_rng_p_110

theorem s_M8_rng_p_1254 : FcLB (evalCNF [[10, 11], [11, 12], [13, 17], [12, 13, 16]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1255 : FcLB (evalCNF [[9, 16], [10, 11], [11, 12], [9, 10, 17]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1256 : FcLB (evalCNF [[9, 16], [11, 12], [12, 13, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1257 : FcLB (evalCNF [[9, 16], [11, 12]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_123

theorem s_M8_rng_p_1258 : FcLB (evalCNF [[13], [9, 16], [11, 12]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1257

theorem s_M8_rng_p_1259 : FcLB (evalCNF [[9, 16], [11, 12], [13, 17], [12, 13, 16]]) 7 :=
  cnf_f1_pair_cc (v1 := 17) (v2 := 9) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_1256 s_M8_rng_p_1240 s_M8_rng_p_1258 s_M8_rng_p_1245 s_M8_rng_p_1246

theorem s_M8_rng_p_1260 : FcLB (evalCNF [[10, 11], [11, 12], [13, 17], [9, 10, 17]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1261 : FcLB (evalCNF [[10, 11], [10, 17], [11, 12], [13, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1262 : FcLB (evalCNF [[16], [10, 11], [10, 17], [11, 12], [13, 17]]) 6 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1261

theorem s_M8_rng_p_1263 : FcLB (evalCNF [[9, 10], [9, 16], [10, 11], [11, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1264 : FcLB (evalCNF [[13], [9, 10], [9, 16], [10, 11], [11, 12]]) 6 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1263

theorem s_M8_rng_p_1265 : FcLB (evalCNF [[11], [9, 16], [9, 17], [13, 17], [12, 13, 16]]) 6 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_309

theorem s_M8_rng_p_1266 : FcLB (evalCNF [[10, 11], [11, 12], [12, 13], [13, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1267 : FcLB (evalCNF [[9], [10, 11], [11, 12], [12, 13], [13, 17]]) 6 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1266

theorem s_M8_rng_p_1268 : FcLB (evalCNF [[9, 16], [10, 11], [11, 12], [12, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1269 : FcLB (evalCNF [[17], [9, 16], [10, 11], [11, 12], [12, 16]]) 6 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1268

theorem s_M8_rng_p_1270 : FcLB (evalCNF [[10, 11], [13, 17], [9, 10, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1271 : FcLB (evalCNF [[9, 16], [13, 17], [9, 10, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1272 : FcLB (evalCNF [[10, 11]]) 1 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_56

theorem s_M8_rng_p_1273 : FcLB (evalCNF [[17], [10, 11]]) 2 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1272

theorem s_M8_rng_p_1274 : FcLB (evalCNF [[10, 11], [13, 17]]) 3 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1273

theorem s_M8_rng_p_1275 : FcLB (evalCNF [[9], [10, 11], [13, 17]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1274

theorem s_M8_rng_p_1276 : FcLB (evalCNF [[17], [9, 16]]) 2 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_122

theorem s_M8_rng_p_1277 : FcLB (evalCNF [[9, 16], [13, 17]]) 3 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1276

theorem s_M8_rng_p_1278 : FcLB (evalCNF [[10], [9, 16], [13, 17]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1277

theorem s_M8_rng_p_1279 : FcLB (evalCNF [[9], [10], [13, 17]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_344

theorem s_M8_rng_p_1280 : FcLB (evalCNF [[9, 16], [10, 11], [13, 17], [9, 10, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 16) (v2 := 11) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_1270 s_M8_rng_p_1271 s_M8_rng_p_1275 s_M8_rng_p_1278 s_M8_rng_p_1279

theorem s_M8_rng_p_1281 : FcLB (evalCNF [[11], [9, 16], [13, 16], [13, 17], [9, 10, 17]]) 6 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1054

theorem s_M8_rng_p_1282 : FcLB (evalCNF [[9, 16], [10, 11], [11, 12], [13, 17], [9, 10, 17], [12, 13, 16]]) 9 :=
  have hn : isNormCNF [[9, 16], [10, 11], [11, 12], [13, 17], [9, 10, 17], [12, 13, 16]] = true := rfl
  have hr0_9 : restrictCNF [[9, 16], [10, 11], [11, 12], [13, 17], [9, 10, 17], [12, 13, 16]] 9 false = [[16], [10, 11], [10, 17], [11, 12], [13, 17]] := rfl
  have hn0_9 : isNormCNF [[16], [10, 11], [10, 17], [11, 12], [13, 17]] = true := rfl
  have hr1_9 : restrictCNF [[9, 16], [10, 11], [11, 12], [13, 17], [9, 10, 17], [12, 13, 16]] 9 true = [[10, 11], [11, 12], [13, 17], [12, 13, 16]] := rfl
  have hn1_9 : isNormCNF [[10, 11], [11, 12], [13, 17], [12, 13, 16]] = true := rfl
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
  have hr1_13 : restrictCNF [[9, 16], [10, 11], [11, 12], [13, 17], [9, 10, 17], [12, 13, 16]] 13 true = [[9, 16], [10, 11], [11, 12], [9, 10, 17]] := rfl
  have hr0_16 : restrictCNF [[9, 16], [10, 11], [11, 12], [13, 17], [9, 10, 17], [12, 13, 16]] 16 false = [[9], [10, 11], [11, 12], [12, 13], [13, 17]] := rfl
  have hn0_16 : isNormCNF [[9], [10, 11], [11, 12], [12, 13], [13, 17]] = true := rfl
  have hr1_16 : restrictCNF [[9, 16], [10, 11], [11, 12], [13, 17], [9, 10, 17], [12, 13, 16]] 16 true = [[10, 11], [11, 12], [13, 17], [9, 10, 17]] := rfl
  have hn1_16 : isNormCNF [[10, 11], [11, 12], [13, 17], [9, 10, 17]] = true := rfl
  have hr0_17 : restrictCNF [[9, 16], [10, 11], [11, 12], [13, 17], [9, 10, 17], [12, 13, 16]] 17 false = [[13], [9, 10], [9, 16], [10, 11], [11, 12]] := rfl
  have hn0_17 : isNormCNF [[13], [9, 10], [9, 16], [10, 11], [11, 12]] = true := rfl
  have hr1_17 : restrictCNF [[9, 16], [10, 11], [11, 12], [13, 17], [9, 10, 17], [12, 13, 16]] 17 true = [[9, 16], [10, 11], [11, 12], [12, 13, 16]] := rfl
  have hn1_17 : isNormCNF [[9, 16], [10, 11], [11, 12], [12, 13, 16]] = true := rfl
  cnf_first_gate (vs := [9, 10, 11, 12, 13, 16, 17]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_1262) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_1262) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_1254) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_1254)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1262) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1253) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1254) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1253)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1262) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1262) (fg_km1_d2 hn hn0_12 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1254) (fg_km1_d2 hn hn1_12 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1254)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1269) (fg_km2_d2 hn hn0_9 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1255) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1269) (fg_km2_d2 hn hn1_9 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1255)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1262) (fg_km1_d2 hn hn1_16 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1262) (fg_km1_d2 hn hn0_16 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1254) (fg_km1_d2 hn hn1_16 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1254)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1262) (fg_km1_d2 hn hn1_17 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1262) (fg_km1_d2 hn hn0_17 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1254) (fg_km1_d2 hn hn1_17 hr1_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1254)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1265) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1253) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1259) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1253)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1265) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1265) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1259) (fg_km1_d2 hn hn1_12 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1259)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1269) (fg_km2_d2 hn hn0_10 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1255) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1269) (fg_km2_d2 hn hn1_10 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1255)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1267) (fg_km2_d2 hn hn0_10 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1260) (fg_km2_d2 hn hn1_10 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1267) (fg_km2_d2 hn hn1_10 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1260)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1264) (fg_km2_d2 hn hn0_10 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1252) (fg_km2_d2 hn hn1_10 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1264) (fg_km2_d2 hn hn1_10 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1252)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1281) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1280) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1253) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1253)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1269) (fg_km2_d2 hn hn0_11 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1255) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1269) (fg_km2_d2 hn hn1_11 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1255)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1267) (fg_km2_d2 hn hn0_11 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1260) (fg_km1_d2 hn hn0_16 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1253) (fg_km1_d2 hn hn1_16 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1253)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1264) (fg_km2_d2 hn hn0_11 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1252) (fg_km1_d2 hn hn0_17 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1253) (fg_km1_d2 hn hn1_17 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1253)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1269) (fg_km2_d2 hn hn0_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1255) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1269) (fg_km2_d2 hn hn1_12 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1255)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1267) (fg_km2_d2 hn hn0_12 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1260) (fg_km2_d2 hn hn1_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1267) (fg_km2_d2 hn hn1_12 hr1_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1260)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1264) (fg_km2_d2 hn hn0_12 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1252) (fg_km2_d2 hn hn1_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1264) (fg_km2_d2 hn hn1_12 hr1_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1252)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1269) (fg_km1_d2 hn hn1_16 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1269) (fg_km1_d2 hn hn0_16 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1255) (fg_km1_d2 hn hn1_16 hr1_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1255)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1269) (fg_km1_d2 hn hn1_17 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1269) (fg_km1_d2 hn hn0_17 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1255) (fg_km1_d2 hn hn1_17 hr1_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1255)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_16 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1264) (fg_km2_d2 hn hn0_16 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1252) (fg_km2_d2 hn hn1_16 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1264) (fg_km2_d2 hn hn1_16 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1252)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rng_p_1283 : FcLB (evalCNF [[9, 16], [9, 17], [11, 12], [13, 17], [12, 13, 16]]) 7 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_308 s_M8_rng_p_309

theorem s_M8_rng_p_1284 : FcLB (evalCNF [[9, 16], [11, 12], [12, 13, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1285 : FcLB (evalCNF [[9, 16], [11, 12]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_419

theorem s_M8_rng_p_1286 : FcLB (evalCNF [[13], [9, 16], [11, 12]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1285

theorem s_M8_rng_p_1287 : FcLB (evalCNF [[9, 16], [11, 12], [13, 17], [12, 13, 16]]) 7 :=
  cnf_f1_pair_cc (v1 := 17) (v2 := 11) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_1284 s_M8_rng_p_110 s_M8_rng_p_1286 s_M8_rng_p_120 s_M8_rng_p_124

theorem s_M8_rng_p_1288 : FcLB (evalCNF [[9, 16], [11, 12], [13, 17], [9, 10, 17], [12, 13, 16]]) 9 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_1283 s_M8_rng_p_1287

theorem s_M8_rng_p_1289 : FcLB (evalCNF [[9, 16], [11, 12], [13, 17], [9, 10, 17], [10, 11, 18], [12, 13, 16]]) 11 :=
  cnf_split2 (v := 18) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_1282 s_M8_rng_p_1288

theorem s_M8_rng_p_1290 : FcLB (evalCNF [[11, 12], [13, 17], [8, 9, 16], [9, 10, 17], [10, 11, 18], [12, 13, 16]]) 12 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1289

theorem s_M8_rng_p_1291 : FcLB (evalCNF [[8, 16], [11, 12], [11, 18], [12, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1292 : FcLB (evalCNF [[8, 15], [8, 16], [11, 18], [15, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1293 : FcLB (evalCNF [[8, 15], [8, 16], [12, 16], [15, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1294 : FcLB (evalCNF [[8, 15], [11, 12], [11, 18], [15, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1295 : FcLB (evalCNF [[11, 12], [11, 18], [12, 16], [15, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1296 : FcLB (evalCNF [[8, 15], [8, 16], [11, 12], [12, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1297 : FcLB (evalCNF [[8, 15], [8, 16]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_M8_rng_p_1298 : FcLB (evalCNF [[12], [8, 15], [8, 16]]) 3 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1297

theorem s_M8_rng_p_1299 : FcLB (evalCNF [[12], [18], [8, 15], [8, 16]]) 4 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1298

theorem s_M8_rng_p_1300 : FcLB (evalCNF [[11, 12], [12, 16]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_M8_rng_p_1301 : FcLB (evalCNF [[8], [11, 12], [12, 16]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1300

theorem s_M8_rng_p_1302 : FcLB (evalCNF [[8], [18], [11, 12], [12, 16]]) 4 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1301

theorem s_M8_rng_p_1303 : FcLB (evalCNF [[8, 15], [15, 18]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_M8_rng_p_1304 : FcLB (evalCNF [[11], [8, 15], [15, 18]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1303

theorem s_M8_rng_p_1305 : FcLB (evalCNF [[11], [16], [8, 15], [15, 18]]) 4 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1304

theorem s_M8_rng_p_1306 : FcLB (evalCNF [[11, 12], [11, 18]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_M8_rng_p_1307 : FcLB (evalCNF [[15], [11, 12], [11, 18]]) 3 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1306

theorem s_M8_rng_p_1308 : FcLB (evalCNF [[15], [16], [11, 12], [11, 18]]) 4 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1307

theorem s_M8_rng_p_1309 : FcLB (evalCNF [[11, 18], [15, 18]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_M8_rng_p_1310 : FcLB (evalCNF [[12], [11, 18], [15, 18]]) 3 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1309

theorem s_M8_rng_p_1311 : FcLB (evalCNF [[8], [12], [11, 18], [15, 18]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1310

theorem s_M8_rng_p_1312 : FcLB (evalCNF [[8, 15], [8, 16], [11, 12], [11, 18], [12, 16], [15, 18]]) 8 :=
  have hn : isNormCNF [[8, 15], [8, 16], [11, 12], [11, 18], [12, 16], [15, 18]] = true := rfl
  have hr0_8 : restrictCNF [[8, 15], [8, 16], [11, 12], [11, 18], [12, 16], [15, 18]] 8 false = [[15], [16], [11, 12], [11, 18]] := rfl
  have hn0_8 : isNormCNF [[15], [16], [11, 12], [11, 18]] = true := rfl
  have hr1_8 : restrictCNF [[8, 15], [8, 16], [11, 12], [11, 18], [12, 16], [15, 18]] 8 true = [[11, 12], [11, 18], [12, 16], [15, 18]] := rfl
  have hn1_8 : isNormCNF [[11, 12], [11, 18], [12, 16], [15, 18]] = true := rfl
  have hr0_11 : restrictCNF [[8, 15], [8, 16], [11, 12], [11, 18], [12, 16], [15, 18]] 11 false = [[12], [18], [8, 15], [8, 16]] := rfl
  have hn0_11 : isNormCNF [[12], [18], [8, 15], [8, 16]] = true := rfl
  have hr1_11 : restrictCNF [[8, 15], [8, 16], [11, 12], [11, 18], [12, 16], [15, 18]] 11 true = [[8, 15], [8, 16], [12, 16], [15, 18]] := rfl
  have hn1_11 : isNormCNF [[8, 15], [8, 16], [12, 16], [15, 18]] = true := rfl
  have hr0_12 : restrictCNF [[8, 15], [8, 16], [11, 12], [11, 18], [12, 16], [15, 18]] 12 false = [[11], [16], [8, 15], [15, 18]] := rfl
  have hn0_12 : isNormCNF [[11], [16], [8, 15], [15, 18]] = true := rfl
  have hr1_12 : restrictCNF [[8, 15], [8, 16], [11, 12], [11, 18], [12, 16], [15, 18]] 12 true = [[8, 15], [8, 16], [11, 18], [15, 18]] := rfl
  have hn1_12 : isNormCNF [[8, 15], [8, 16], [11, 18], [15, 18]] = true := rfl
  have hr0_15 : restrictCNF [[8, 15], [8, 16], [11, 12], [11, 18], [12, 16], [15, 18]] 15 false = [[8], [18], [11, 12], [12, 16]] := rfl
  have hn0_15 : isNormCNF [[8], [18], [11, 12], [12, 16]] = true := rfl
  have hr1_15 : restrictCNF [[8, 15], [8, 16], [11, 12], [11, 18], [12, 16], [15, 18]] 15 true = [[8, 16], [11, 12], [11, 18], [12, 16]] := rfl
  have hr0_16 : restrictCNF [[8, 15], [8, 16], [11, 12], [11, 18], [12, 16], [15, 18]] 16 false = [[8], [12], [11, 18], [15, 18]] := rfl
  have hn0_16 : isNormCNF [[8], [12], [11, 18], [15, 18]] = true := rfl
  have hr1_16 : restrictCNF [[8, 15], [8, 16], [11, 12], [11, 18], [12, 16], [15, 18]] 16 true = [[8, 15], [11, 12], [11, 18], [15, 18]] := rfl
  have hn1_16 : isNormCNF [[8, 15], [11, 12], [11, 18], [15, 18]] = true := rfl
  have hr0_18 : restrictCNF [[8, 15], [8, 16], [11, 12], [11, 18], [12, 16], [15, 18]] 18 false = [[11], [15], [8, 16], [12, 16]] := rfl
  have hn0_18 : isNormCNF [[11], [15], [8, 16], [12, 16]] = true := rfl
  have hr1_18 : restrictCNF [[8, 15], [8, 16], [11, 12], [11, 18], [12, 16], [15, 18]] 18 true = [[8, 15], [8, 16], [11, 12], [12, 16]] := rfl
  have hn1_18 : isNormCNF [[8, 15], [8, 16], [11, 12], [12, 16]] = true := rfl
  cnf_first_gate (vs := [8, 11, 12, 15, 16, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1299 rfl (le_of_ble rfl) s_M8_rng_p_1293) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1293) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1295) (fg_km2_d2 hn hn1_8 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1293)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1305 rfl (le_of_ble rfl) s_M8_rng_p_1292) (fg_km2_d2 hn hn0_8 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1292) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1295) (fg_km2_d2 hn hn1_8 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1292)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1302 rfl (le_of_ble rfl) s_M8_rng_p_1291) (fg_km2_d2 hn hn0_8 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1291) (fg_km1_d2 hn hn0_15 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1295) (fg_km2_d2 hn hn1_8 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1291)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1311 rfl (le_of_ble rfl) s_M8_rng_p_1294) (fg_km2_d2 hn hn0_8 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1294) (fg_km1_d2 hn hn0_16 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1295) (fg_km2_d2 hn hn1_8 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1294)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_8 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1308 rfl (le_of_ble rfl) s_M8_rng_p_1295) (fg_km2_d2 hn hn0_8 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1296) (fg_km1_d2 hn hn0_18 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1295) (fg_km1_d2 hn hn1_18 hr1_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1295)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1305 rfl (le_of_ble rfl) s_M8_rng_p_1292) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1292) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1293) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1292)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1302 rfl (le_of_ble rfl) s_M8_rng_p_1291) (fg_km2_d2 hn hn0_11 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1291) (fg_km1_d2 hn hn0_15 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1293) (fg_km2_d2 hn hn1_11 hr1_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1291)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_11 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1299 rfl (le_of_ble rfl) s_M8_rng_p_1293) (fg_km2_d2 hn hn0_11 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1294) (fg_km1_d2 hn hn0_16 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1293) (fg_km1_d2 hn hn1_16 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1293)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_11 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1299 rfl (le_of_ble rfl) s_M8_rng_p_1293) (fg_km2_d2 hn hn0_11 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1296) (fg_km1_d2 hn hn0_18 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1293) (fg_km1_d2 hn hn1_18 hr1_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1293)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1302 rfl (le_of_ble rfl) s_M8_rng_p_1291) (fg_km2_d2 hn hn0_12 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1291) (fg_km1_d2 hn hn0_15 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1292) (fg_km2_d2 hn hn1_12 hr1_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1291)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1305 rfl (le_of_ble rfl) s_M8_rng_p_1292) (fg_km2_d2 hn hn0_12 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1294) (fg_km1_d2 hn hn0_16 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1292) (fg_km1_d2 hn hn1_16 hr1_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1292)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_12 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1305 rfl (le_of_ble rfl) s_M8_rng_p_1292) (fg_km2_d2 hn hn0_12 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1296) (fg_km1_d2 hn hn0_18 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1292) (fg_km1_d2 hn hn1_18 hr1_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1292)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_15 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1302 rfl (le_of_ble rfl) s_M8_rng_p_1291) (fg_km2_d2 hn hn0_15 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1294) (fg_km1_d2 hn hn0_16 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1291) (fg_km1_d2 hn hn1_16 hr1_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1291)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_15 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1302 rfl (le_of_ble rfl) s_M8_rng_p_1291) (fg_km2_d2 hn hn0_15 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1296) (fg_km1_d2 hn hn0_18 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1291) (fg_km1_d2 hn hn1_18 hr1_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1291)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_16 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1311 rfl (le_of_ble rfl) s_M8_rng_p_1294) (fg_km2_d2 hn hn0_16 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1296) (fg_km1_d2 hn hn0_18 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1294) (fg_km1_d2 hn hn1_18 hr1_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1294)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_M8_rng_p_1313 : FcLB (evalCNF [[8, 15], [8, 16], [11, 12], [12, 16], [15, 18], [10, 11, 18]]) 9 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1312

theorem s_M8_rng_p_1314 : FcLB (evalCNF [[8, 15], [11, 12], [12, 16], [15, 18], [8, 9, 16], [10, 11, 18]]) 10 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1313

theorem s_M8_rng_p_1315 : FcLB (evalCNF [[8, 15], [11, 12], [15, 18], [8, 9, 16], [10, 11, 18], [12, 13, 16]]) 11 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1314

theorem s_M8_rng_p_1316 : FcLB (evalCNF [[8, 15], [9, 10], [15, 18], [8, 9, 16], [10, 11, 18]]) 9 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_465

theorem s_M8_rng_p_1317 : FcLB (evalCNF [[8, 15], [15, 18], [8, 9, 16], [9, 10, 17], [10, 11, 18]]) 10 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1316

theorem s_M8_rng_p_1318 : FcLB (evalCNF [[8, 15], [11, 12], [15, 18], [8, 9, 16], [9, 10, 17], [10, 11, 18]]) 11 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1317

theorem s_M8_rng_p_1319 : FcLB (evalCNF [[9, 17], [13, 17], [8, 9, 16]]) 5 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_128

theorem s_M8_rng_p_1320 : FcLB (evalCNF [[9, 17], [13, 17], [8, 9, 16], [12, 13, 16]]) 7 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_965 s_M8_rng_p_1319

theorem s_M8_rng_p_1321 : FcLB (evalCNF [[15], [9, 17], [13, 17], [8, 9, 16], [12, 13, 16]]) 8 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1320

theorem s_M8_rng_p_1322 : FcLB (evalCNF [[9, 17], [13, 17], [12, 13, 16]]) 5 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_997

theorem s_M8_rng_p_1323 : FcLB (evalCNF [[9, 17], [13, 17], [8, 9, 16], [12, 13, 16]]) 7 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_309 s_M8_rng_p_1322

theorem s_M8_rng_p_1324 : FcLB (evalCNF [[8, 15], [9, 17], [13, 17], [8, 9, 16], [12, 13, 16]]) 8 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1323

theorem s_M8_rng_p_1325 : FcLB (evalCNF [[8, 15], [9, 17], [13, 17], [15, 18], [8, 9, 16], [12, 13, 16]]) 10 :=
  cnf_split2 (v := 18) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_1321 s_M8_rng_p_1324

theorem s_M8_rng_p_1326 : FcLB (evalCNF [[8, 15], [13, 17], [15, 18], [8, 9, 16], [9, 10, 17], [12, 13, 16]]) 11 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1325

theorem s_M8_rng_p_1327 : FcLB (evalCNF [[8, 9], [8, 15], [9, 10], [10, 18], [15, 18]]) 7 :=
  have hn : isNormCNF [[8, 9], [8, 15], [9, 10], [10, 18], [15, 18]] = true := rfl
  have hr0_8 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 18], [15, 18]] 8 false = [[9], [15], [10, 18]] := rfl
  have hn0_8 : isNormCNF [[9], [15], [10, 18]] = true := rfl
  have hr1_8 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 18], [15, 18]] 8 true = [[9, 10], [10, 18], [15, 18]] := rfl
  have hn1_8 : isNormCNF [[9, 10], [10, 18], [15, 18]] = true := rfl
  have hr0_9 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 18], [15, 18]] 9 false = [[8], [10], [15, 18]] := rfl
  have hn0_9 : isNormCNF [[8], [10], [15, 18]] = true := rfl
  have hr1_9 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 18], [15, 18]] 9 true = [[8, 15], [10, 18], [15, 18]] := rfl
  have hn1_9 : isNormCNF [[8, 15], [10, 18], [15, 18]] = true := rfl
  have hr0_10 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 18], [15, 18]] 10 false = [[9], [18], [8, 15]] := rfl
  have hn0_10 : isNormCNF [[9], [18], [8, 15]] = true := rfl
  have hr1_10 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 18], [15, 18]] 10 true = [[8, 9], [8, 15], [15, 18]] := rfl
  have hn1_10 : isNormCNF [[8, 9], [8, 15], [15, 18]] = true := rfl
  have hr0_15 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 18], [15, 18]] 15 false = [[8], [18], [9, 10]] := rfl
  have hn0_15 : isNormCNF [[8], [18], [9, 10]] = true := rfl
  have hr1_15 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 18], [15, 18]] 15 true = [[8, 9], [9, 10], [10, 18]] := rfl
  have hr0_18 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 18], [15, 18]] 18 false = [[10], [15], [8, 9]] := rfl
  have hn0_18 : isNormCNF [[10], [15], [8, 9]] = true := rfl
  have hr1_18 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 18], [15, 18]] 18 true = [[8, 9], [8, 15], [9, 10]] := rfl
  have hn1_18 : isNormCNF [[8, 9], [8, 15], [9, 10]] = true := rfl
  cnf_first_gate (vs := [8, 9, 10, 15, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_379 rfl (le_of_ble rfl) s_M8_rng_p_0) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_0) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_637) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_0)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_381 rfl (le_of_ble rfl) s_M8_rng_p_374) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_374) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_637) (fg_km2_d2 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_374)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_860 rfl (le_of_ble rfl) s_M8_rng_p_858) (fg_km2_d2 hn hn0_8 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_858) (fg_km1_d2 hn hn0_15 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_637) (fg_km2_d2 hn hn1_8 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_858)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_861 rfl (le_of_ble rfl) s_M8_rng_p_376) (fg_km2_d2 hn hn0_8 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_376) (fg_km1_d2 hn hn0_18 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_637) (fg_km2_d2 hn hn1_8 hr1_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_376)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_379 rfl (le_of_ble rfl) s_M8_rng_p_0) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_374) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_0) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_0)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_860 rfl (le_of_ble rfl) s_M8_rng_p_858) (fg_km2_d2 hn hn0_9 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_858) (fg_km1_d2 hn hn0_15 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_0) (fg_km2_d2 hn hn1_9 hr1_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_858)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_9 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_379 rfl (le_of_ble rfl) s_M8_rng_p_0) (fg_km2_d2 hn hn0_9 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_376) (fg_km1_d2 hn hn0_18 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_0) (fg_km1_d2 hn hn1_18 hr1_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_0)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_860 rfl (le_of_ble rfl) s_M8_rng_p_858) (fg_km2_d2 hn hn0_10 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_858) (fg_km1_d2 hn hn0_15 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_374) (fg_km2_d2 hn hn1_10 hr1_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_858)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_861 rfl (le_of_ble rfl) s_M8_rng_p_376) (fg_km2_d2 hn hn0_10 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_376) (fg_km1_d2 hn hn0_18 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_374) (fg_km2_d2 hn hn1_10 hr1_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_376)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_15 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_860 rfl (le_of_ble rfl) s_M8_rng_p_858) (fg_km2_d2 hn hn0_15 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_376) (fg_km1_d2 hn hn0_18 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_858) (fg_km1_d2 hn hn1_18 hr1_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_858)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_M8_rng_p_1328 : FcLB (evalCNF [[8, 15], [9, 10], [10, 18], [15, 18], [8, 9, 16]]) 8 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1327

theorem s_M8_rng_p_1329 : FcLB (evalCNF [[8, 15], [9, 10], [15, 18], [8, 9, 16], [10, 11, 18]]) 9 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1328

theorem s_M8_rng_p_1330 : FcLB (evalCNF [[8, 15], [15, 18], [8, 9, 16], [9, 10, 17], [10, 11, 18]]) 10 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1329

theorem s_M8_rng_p_1331 : FcLB (evalCNF [[8, 15], [13, 17], [15, 18], [8, 9, 16], [9, 10, 17], [10, 11, 18]]) 11 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1330

theorem s_M8_rng_p_1332 : FcLB (evalCNF [[11, 12], [13, 17], [8, 9, 16], [9, 10, 17], [12, 13, 16]]) 10 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1288

theorem s_M8_rng_p_1333 : FcLB (evalCNF [[8, 15], [11, 12], [13, 17], [8, 9, 16], [9, 10, 17], [12, 13, 16]]) 11 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1332

theorem s_M8_rng_p_1334 : FcLB (evalCNF [[17], [8, 15], [8, 16], [11, 12], [12, 16], [15, 18], [10, 11, 18]]) 10 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1313

theorem s_M8_rng_p_1335 : FcLB (evalCNF [[10, 17], [15, 18], [10, 11, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1336 : FcLB (evalCNF [[10, 17], [11, 12], [10, 11, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1337 : FcLB (evalCNF [[10, 17], [15, 18]]) 3 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_646

theorem s_M8_rng_p_1338 : FcLB (evalCNF [[11], [10, 17], [15, 18]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1337

theorem s_M8_rng_p_1339 : FcLB (evalCNF [[10], [11, 12]]) 2 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_418

theorem s_M8_rng_p_1340 : FcLB (evalCNF [[10, 17], [11, 12]]) 3 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1339

theorem s_M8_rng_p_1341 : FcLB (evalCNF [[18], [10, 17], [11, 12]]) 4 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1340

theorem s_M8_rng_p_1342 : FcLB (evalCNF [[18], [10, 17]]) 2 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1040

theorem s_M8_rng_p_1343 : FcLB (evalCNF [[11], [18], [10, 17]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1342

theorem s_M8_rng_p_1344 : FcLB (evalCNF [[10, 17], [11, 12], [15, 18], [10, 11, 18]]) 7 :=
  cnf_f1_pair_cc (v1 := 12) (v2 := 15) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_1335 s_M8_rng_p_1336 s_M8_rng_p_1338 s_M8_rng_p_1341 s_M8_rng_p_1343

theorem s_M8_rng_p_1345 : FcLB (evalCNF [[8], [10, 17], [11, 12], [15, 18], [10, 11, 18]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1344

theorem s_M8_rng_p_1346 : FcLB (evalCNF [[8, 15], [10, 17], [11, 12], [15, 18], [10, 11, 18]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1344

theorem s_M8_rng_p_1347 : FcLB (evalCNF [[8, 15], [8, 16], [10, 17], [11, 12], [15, 18], [10, 11, 18]]) 10 :=
  cnf_split2 (v := 16) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_1345 s_M8_rng_p_1346

theorem s_M8_rng_p_1348 : FcLB (evalCNF [[8, 15], [8, 16], [10, 17], [11, 12], [13, 17], [15, 18], [10, 11, 18], [12, 13, 16]]) 12 :=
  cnf_split2 (v := 13) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_1334 s_M8_rng_p_1347

theorem s_M8_rng_p_1349 : FcLB (evalCNF [[8, 9], [8, 15], [9, 17]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1350 : FcLB (evalCNF [[18], [8, 9], [8, 15], [9, 17]]) 5 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1349

theorem s_M8_rng_p_1351 : FcLB (evalCNF [[8, 9], [8, 15], [9, 17], [15, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1352 : FcLB (evalCNF [[8, 9], [8, 15], [9, 17], [11, 18], [15, 18]]) 7 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_1350 s_M8_rng_p_1351

theorem s_M8_rng_p_1353 : FcLB (evalCNF [[8, 9], [8, 15], [9, 17], [11, 12], [11, 18], [15, 18]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1352

theorem s_M8_rng_p_1354 : FcLB (evalCNF [[8, 9], [9, 17], [13, 17]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1355 : FcLB (evalCNF [[12], [8, 9], [9, 17], [13, 17]]) 5 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1354

theorem s_M8_rng_p_1356 : FcLB (evalCNF [[8, 9], [9, 17], [12, 13], [13, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1357 : FcLB (evalCNF [[8, 9], [9, 17], [11, 12], [12, 13], [13, 17]]) 7 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_1355 s_M8_rng_p_1356

theorem s_M8_rng_p_1358 : FcLB (evalCNF [[8, 9], [9, 17], [11, 12], [11, 18], [12, 13], [13, 17]]) 8 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1357

theorem s_M8_rng_p_1359 : FcLB (evalCNF [[17], [8, 9], [8, 15], [15, 18]]) 5 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_374

theorem s_M8_rng_p_1360 : FcLB (evalCNF [[8, 9], [8, 15], [9, 17], [15, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1361 : FcLB (evalCNF [[8, 9], [8, 15], [9, 17], [13, 17], [15, 18]]) 7 :=
  cnf_split2 (v := 13) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_1359 s_M8_rng_p_1360

theorem s_M8_rng_p_1362 : FcLB (evalCNF [[8, 9], [8, 15], [9, 17], [12, 13], [13, 17], [15, 18]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1361

theorem s_M8_rng_p_1363 : FcLB (evalCNF [[11], [8, 9], [8, 15], [15, 18]]) 5 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_638

theorem s_M8_rng_p_1364 : FcLB (evalCNF [[8, 9], [8, 15], [11, 18], [15, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1365 : FcLB (evalCNF [[8, 9], [8, 15], [11, 12], [11, 18], [15, 18]]) 7 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_1363 s_M8_rng_p_1364

theorem s_M8_rng_p_1366 : FcLB (evalCNF [[8, 9], [8, 15], [11, 12], [11, 18], [12, 13], [15, 18]]) 8 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1365

theorem s_M8_rng_p_1367 : FcLB (evalCNF [[8, 15], [11, 18], [15, 18]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1368 : FcLB (evalCNF [[12], [8, 15], [11, 18], [15, 18]]) 5 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1367

theorem s_M8_rng_p_1369 : FcLB (evalCNF [[8, 15], [11, 12], [11, 18], [15, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1370 : FcLB (evalCNF [[8, 15], [11, 12], [11, 18], [12, 13], [15, 18]]) 7 :=
  cnf_split2 (v := 13) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_1368 s_M8_rng_p_1369

theorem s_M8_rng_p_1371 : FcLB (evalCNF [[8, 15], [11, 12], [11, 18], [12, 13], [13, 17], [15, 18]]) 8 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1370

theorem s_M8_rng_p_1372 : FcLB (evalCNF [[8, 9], [8, 15], [9, 17], [11, 18], [15, 18]]) 7 :=
  cnf_split2 (v := 17) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_671 s_M8_rng_p_672

theorem s_M8_rng_p_1373 : FcLB (evalCNF [[8, 9], [8, 15], [9, 17], [11, 18], [13, 17], [15, 18]]) 8 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1372

theorem s_M8_rng_p_1374 : FcLB (evalCNF [[11, 12], [11, 18], [15, 18]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1375 : FcLB (evalCNF [[13], [11, 12], [11, 18], [15, 18]]) 5 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1374

theorem s_M8_rng_p_1376 : FcLB (evalCNF [[11, 12], [11, 18], [12, 13], [15, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1377 : FcLB (evalCNF [[11, 12], [11, 18], [12, 13], [13, 17], [15, 18]]) 7 :=
  cnf_split2 (v := 17) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_1375 s_M8_rng_p_1376

theorem s_M8_rng_p_1378 : FcLB (evalCNF [[9, 17], [11, 12], [11, 18], [12, 13], [13, 17], [15, 18]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1377

theorem s_M8_rng_p_1379 : FcLB (evalCNF [[8, 9], [8, 15], [9, 17]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1380 : FcLB (evalCNF [[13], [8, 9], [8, 15], [9, 17]]) 5 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1379

theorem s_M8_rng_p_1381 : FcLB (evalCNF [[8, 9], [8, 15], [9, 17], [13, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1382 : FcLB (evalCNF [[8, 9], [8, 15], [9, 17], [12, 13], [13, 17]]) 7 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_1380 s_M8_rng_p_1381

theorem s_M8_rng_p_1383 : FcLB (evalCNF [[8, 9], [8, 15], [9, 17], [11, 12], [12, 13], [13, 17]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1382

theorem s_M8_rng_p_1384 : FcLB (evalCNF [[17], [8, 9], [8, 15], [11, 18], [15, 18]]) 6 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_672

theorem s_M8_rng_p_1385 : FcLB (evalCNF [[12], [17], [8, 9], [8, 15], [11, 18], [15, 18]]) 7 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1384

theorem s_M8_rng_p_1386 : FcLB (evalCNF [[13], [8, 9], [8, 15], [9, 17], [15, 18]]) 6 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1351

theorem s_M8_rng_p_1387 : FcLB (evalCNF [[11], [13], [8, 9], [8, 15], [9, 17], [15, 18]]) 7 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1386

theorem s_M8_rng_p_1388 : FcLB (evalCNF [[11, 12], [11, 18], [12, 13], [13, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1389 : FcLB (evalCNF [[15], [11, 12], [11, 18], [12, 13], [13, 17]]) 6 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1388

theorem s_M8_rng_p_1390 : FcLB (evalCNF [[9], [15], [11, 12], [11, 18], [12, 13], [13, 17]]) 7 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1389

theorem s_M8_rng_p_1391 : FcLB (evalCNF [[17], [11, 12], [11, 18], [12, 13], [15, 18]]) 6 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1376

theorem s_M8_rng_p_1392 : FcLB (evalCNF [[8], [17], [11, 12], [11, 18], [12, 13], [15, 18]]) 7 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1391

theorem s_M8_rng_p_1393 : FcLB (evalCNF [[13], [8, 15], [11, 12], [11, 18], [15, 18]]) 6 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1369

theorem s_M8_rng_p_1394 : FcLB (evalCNF [[9], [13], [8, 15], [11, 12], [11, 18], [15, 18]]) 7 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1393

theorem s_M8_rng_p_1395 : FcLB (evalCNF [[9, 17], [11, 12], [12, 13], [13, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1396 : FcLB (evalCNF [[8], [9, 17], [11, 12], [12, 13], [13, 17]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1395

theorem s_M8_rng_p_1397 : FcLB (evalCNF [[8], [18], [9, 17], [11, 12], [12, 13], [13, 17]]) 7 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1396

theorem s_M8_rng_p_1398 : FcLB (evalCNF [[12], [8, 9], [8, 15], [9, 17], [13, 17]]) 6 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1381

theorem s_M8_rng_p_1399 : FcLB (evalCNF [[12], [18], [8, 9], [8, 15], [9, 17], [13, 17]]) 7 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1398

theorem s_M8_rng_p_1400 : FcLB (evalCNF [[8, 9], [8, 15], [9, 17], [11, 12], [11, 18], [12, 13], [13, 17], [15, 18]]) 11 :=
  have hn : isNormCNF [[8, 9], [8, 15], [9, 17], [11, 12], [11, 18], [12, 13], [13, 17], [15, 18]] = true := rfl
  have hr0_8 : restrictCNF [[8, 9], [8, 15], [9, 17], [11, 12], [11, 18], [12, 13], [13, 17], [15, 18]] 8 false = [[9], [15], [11, 12], [11, 18], [12, 13], [13, 17]] := rfl
  have hn0_8 : isNormCNF [[9], [15], [11, 12], [11, 18], [12, 13], [13, 17]] = true := rfl
  have hr1_8 : restrictCNF [[8, 9], [8, 15], [9, 17], [11, 12], [11, 18], [12, 13], [13, 17], [15, 18]] 8 true = [[9, 17], [11, 12], [11, 18], [12, 13], [13, 17], [15, 18]] := rfl
  have hn1_8 : isNormCNF [[9, 17], [11, 12], [11, 18], [12, 13], [13, 17], [15, 18]] = true := rfl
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
  cnf_first_gate (vs := [8, 9, 11, 12, 13, 15, 17, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_1392 rfl (le_of_ble rfl) s_M8_rng_p_1371) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_1371) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_1378) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_1371)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1399 rfl (le_of_ble rfl) s_M8_rng_p_1362) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1362) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1378) (fg_km2_d2 hn hn1_8 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1362)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1387 rfl (le_of_ble rfl) s_M8_rng_p_1373) (fg_km2_d2 hn hn0_8 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1373) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1378) (fg_km2_d2 hn hn1_8 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1373)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1385 rfl (le_of_ble rfl) s_M8_rng_p_1353) (fg_km2_d2 hn hn0_8 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1353) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1378) (fg_km2_d2 hn hn1_8 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1353)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1397 rfl (le_of_ble rfl) s_M8_rng_p_1358) (fg_km2_d2 hn hn0_8 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1358) (fg_km1_d2 hn hn0_15 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1378) (fg_km2_d2 hn hn1_8 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1358)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1394 rfl (le_of_ble rfl) s_M8_rng_p_1366) (fg_km2_d2 hn hn0_8 hr0_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1366) (fg_km1_d2 hn hn0_17 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1378) (fg_km2_d2 hn hn1_8 hr1_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1366)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_8 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1390 rfl (le_of_ble rfl) s_M8_rng_p_1378) (fg_km2_d2 hn hn0_8 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1383) (fg_km1_d2 hn hn0_18 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1378) (fg_km1_d2 hn hn1_18 hr1_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1378)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1399 rfl (le_of_ble rfl) s_M8_rng_p_1362) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1362) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1371) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1362)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1392 rfl (le_of_ble rfl) s_M8_rng_p_1371) (fg_km2_d2 hn hn0_9 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1373) (fg_km1_d2 hn hn0_12 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1371) (fg_km1_d2 hn hn1_12 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1371)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1385 rfl (le_of_ble rfl) s_M8_rng_p_1353) (fg_km2_d2 hn hn0_9 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1353) (fg_km1_d2 hn hn0_13 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1371) (fg_km2_d2 hn hn1_9 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1353)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1397 rfl (le_of_ble rfl) s_M8_rng_p_1358) (fg_km2_d2 hn hn0_9 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1358) (fg_km1_d2 hn hn0_15 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1371) (fg_km2_d2 hn hn1_9 hr1_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1358)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1394 rfl (le_of_ble rfl) s_M8_rng_p_1366) (fg_km2_d2 hn hn0_9 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1366) (fg_km1_d2 hn hn0_17 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1371) (fg_km2_d2 hn hn1_9 hr1_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1366)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_9 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1392 rfl (le_of_ble rfl) s_M8_rng_p_1371) (fg_km2_d2 hn hn0_9 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1383) (fg_km1_d2 hn hn0_18 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1371) (fg_km1_d2 hn hn1_18 hr1_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1371)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1399 rfl (le_of_ble rfl) s_M8_rng_p_1362) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1373) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1362) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1362)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1385 rfl (le_of_ble rfl) s_M8_rng_p_1353) (fg_km2_d2 hn hn0_11 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1353) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1362) (fg_km2_d2 hn hn1_11 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1353)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_11 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1399 rfl (le_of_ble rfl) s_M8_rng_p_1362) (fg_km2_d2 hn hn0_11 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1358) (fg_km1_d2 hn hn0_15 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1362) (fg_km1_d2 hn hn1_15 hr1_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1362)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_11 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1399 rfl (le_of_ble rfl) s_M8_rng_p_1362) (fg_km2_d2 hn hn0_11 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1366) (fg_km1_d2 hn hn0_17 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1362) (fg_km1_d2 hn hn1_17 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1362)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_11 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1399 rfl (le_of_ble rfl) s_M8_rng_p_1362) (fg_km2_d2 hn hn0_11 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1383) (fg_km1_d2 hn hn0_18 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1362) (fg_km1_d2 hn hn1_18 hr1_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1362)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1385 rfl (le_of_ble rfl) s_M8_rng_p_1353) (fg_km2_d2 hn hn0_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1353) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1373) (fg_km2_d2 hn hn1_12 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1353)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1397 rfl (le_of_ble rfl) s_M8_rng_p_1358) (fg_km2_d2 hn hn0_12 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1358) (fg_km1_d2 hn hn0_15 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1373) (fg_km2_d2 hn hn1_12 hr1_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1358)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1394 rfl (le_of_ble rfl) s_M8_rng_p_1366) (fg_km2_d2 hn hn0_12 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1366) (fg_km1_d2 hn hn0_17 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1373) (fg_km2_d2 hn hn1_12 hr1_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1366)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_12 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1387 rfl (le_of_ble rfl) s_M8_rng_p_1373) (fg_km2_d2 hn hn0_12 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1383) (fg_km1_d2 hn hn0_18 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1373) (fg_km1_d2 hn hn1_18 hr1_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1373)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_13 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1385 rfl (le_of_ble rfl) s_M8_rng_p_1353) (fg_km2_d2 hn hn0_13 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1358) (fg_km1_d2 hn hn0_15 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1353) (fg_km1_d2 hn hn1_15 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1353)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_13 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1385 rfl (le_of_ble rfl) s_M8_rng_p_1353) (fg_km2_d2 hn hn0_13 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1366) (fg_km1_d2 hn hn0_17 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1353) (fg_km1_d2 hn hn1_17 hr1_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1353)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_13 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1385 rfl (le_of_ble rfl) s_M8_rng_p_1353) (fg_km2_d2 hn hn0_13 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1383) (fg_km1_d2 hn hn0_18 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1353) (fg_km1_d2 hn hn1_18 hr1_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1353)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_15 hr0_15 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1394 rfl (le_of_ble rfl) s_M8_rng_p_1366) (fg_km2_d2 hn hn0_15 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1366) (fg_km1_d2 hn hn0_17 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1358) (fg_km2_d2 hn hn1_15 hr1_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1366)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_15 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1397 rfl (le_of_ble rfl) s_M8_rng_p_1358) (fg_km2_d2 hn hn0_15 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1383) (fg_km1_d2 hn hn0_18 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1358) (fg_km1_d2 hn hn1_18 hr1_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1358)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_17 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1394 rfl (le_of_ble rfl) s_M8_rng_p_1366) (fg_km2_d2 hn hn0_17 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1383) (fg_km1_d2 hn hn0_18 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1366) (fg_km1_d2 hn hn1_18 hr1_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1366)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rng_p_1401 : FcLB (evalCNF [[8, 9], [8, 15], [11, 12], [12, 13], [13, 17], [15, 18], [9, 10, 17], [10, 11, 18]]) 12 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1400

theorem s_M8_rng_p_1402 : FcLB (evalCNF [[8, 15], [9, 10], [11, 12], [15, 18], [8, 9, 16], [10, 11, 18]]) 10 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1316

theorem s_M8_rng_p_1403 : FcLB (evalCNF [[13], [8, 15], [9, 10], [11, 12], [15, 18], [8, 9, 16], [10, 11, 18]]) 11 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1402

theorem s_M8_rng_p_1404 : FcLB (evalCNF [[9, 16], [13, 16], [13, 17]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1405 : FcLB (evalCNF [[13, 16], [13, 17], [8, 9, 16]]) 5 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1404

theorem s_M8_rng_p_1406 : FcLB (evalCNF [[13, 16], [13, 17], [8, 9, 16], [9, 10, 17]]) 7 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_981 s_M8_rng_p_1405

theorem s_M8_rng_p_1407 : FcLB (evalCNF [[15], [13, 16], [13, 17], [8, 9, 16], [9, 10, 17]]) 8 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1406

theorem s_M8_rng_p_1408 : FcLB (evalCNF [[9, 17], [13, 16], [13, 17]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1409 : FcLB (evalCNF [[13, 16], [13, 17], [9, 10, 17]]) 5 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1408

theorem s_M8_rng_p_1410 : FcLB (evalCNF [[13, 16], [13, 17], [8, 9, 16], [9, 10, 17]]) 7 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_323 s_M8_rng_p_1409

theorem s_M8_rng_p_1411 : FcLB (evalCNF [[8, 15], [13, 16], [13, 17], [8, 9, 16], [9, 10, 17]]) 8 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1410

theorem s_M8_rng_p_1412 : FcLB (evalCNF [[8, 15], [13, 16], [13, 17], [15, 18], [8, 9, 16], [9, 10, 17]]) 10 :=
  cnf_split2 (v := 18) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_1407 s_M8_rng_p_1411

theorem s_M8_rng_p_1413 : FcLB (evalCNF [[11], [8, 15], [13, 16], [13, 17], [15, 18], [8, 9, 16], [9, 10, 17]]) 11 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1412

theorem s_M8_rng_p_1414 : FcLB (evalCNF [[8, 9], [8, 15], [9, 10], [10, 18], [15, 18]]) 7 :=
  have hn : isNormCNF [[8, 9], [8, 15], [9, 10], [10, 18], [15, 18]] = true := rfl
  have hr0_8 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 18], [15, 18]] 8 false = [[9], [15], [10, 18]] := rfl
  have hn0_8 : isNormCNF [[9], [15], [10, 18]] = true := rfl
  have hr1_8 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 18], [15, 18]] 8 true = [[9, 10], [10, 18], [15, 18]] := rfl
  have hr0_9 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 18], [15, 18]] 9 false = [[8], [10], [15, 18]] := rfl
  have hn0_9 : isNormCNF [[8], [10], [15, 18]] = true := rfl
  have hr1_9 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 18], [15, 18]] 9 true = [[8, 15], [10, 18], [15, 18]] := rfl
  have hn1_9 : isNormCNF [[8, 15], [10, 18], [15, 18]] = true := rfl
  have hr0_10 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 18], [15, 18]] 10 false = [[9], [18], [8, 15]] := rfl
  have hn0_10 : isNormCNF [[9], [18], [8, 15]] = true := rfl
  have hr1_10 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 18], [15, 18]] 10 true = [[8, 9], [8, 15], [15, 18]] := rfl
  have hn1_10 : isNormCNF [[8, 9], [8, 15], [15, 18]] = true := rfl
  have hr0_15 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 18], [15, 18]] 15 false = [[8], [18], [9, 10]] := rfl
  have hn0_15 : isNormCNF [[8], [18], [9, 10]] = true := rfl
  have hr1_15 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 18], [15, 18]] 15 true = [[8, 9], [9, 10], [10, 18]] := rfl
  have hn1_15 : isNormCNF [[8, 9], [9, 10], [10, 18]] = true := rfl
  have hr0_18 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 18], [15, 18]] 18 false = [[10], [15], [8, 9]] := rfl
  have hn0_18 : isNormCNF [[10], [15], [8, 9]] = true := rfl
  have hr1_18 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 18], [15, 18]] 18 true = [[8, 9], [8, 15], [9, 10]] := rfl
  have hn1_18 : isNormCNF [[8, 9], [8, 15], [9, 10]] = true := rfl
  cnf_first_gate (vs := [8, 9, 10, 15, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_385 rfl (le_of_ble rfl) s_M8_rng_p_373) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_0) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_373) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_373)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_385 rfl (le_of_ble rfl) s_M8_rng_p_373) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_638) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_373) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_373)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_8 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_385 rfl (le_of_ble rfl) s_M8_rng_p_373) (fg_km2_d2 hn hn0_8 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_375) (fg_km1_d2 hn hn0_15 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_373) (fg_km1_d2 hn hn1_15 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_373)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_8 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_385 rfl (le_of_ble rfl) s_M8_rng_p_373) (fg_km2_d2 hn hn0_8 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_463) (fg_km1_d2 hn hn0_18 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_373) (fg_km1_d2 hn hn1_18 hr1_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_373)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_640 rfl (le_of_ble rfl) s_M8_rng_p_638) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_638) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_0) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_638)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_384 rfl (le_of_ble rfl) s_M8_rng_p_375) (fg_km2_d2 hn hn0_9 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_375) (fg_km1_d2 hn hn0_15 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_0) (fg_km2_d2 hn hn1_9 hr1_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_375)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_642 rfl (le_of_ble rfl) s_M8_rng_p_463) (fg_km2_d2 hn hn0_9 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_463) (fg_km1_d2 hn hn0_18 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_0) (fg_km2_d2 hn hn1_9 hr1_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_463)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_10 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_640 rfl (le_of_ble rfl) s_M8_rng_p_638) (fg_km2_d2 hn hn0_10 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_375) (fg_km1_d2 hn hn0_15 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_638) (fg_km1_d2 hn hn1_15 hr1_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_638)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_10 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_640 rfl (le_of_ble rfl) s_M8_rng_p_638) (fg_km2_d2 hn hn0_10 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_463) (fg_km1_d2 hn hn0_18 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_638) (fg_km1_d2 hn hn1_18 hr1_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_638)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_15 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_384 rfl (le_of_ble rfl) s_M8_rng_p_375) (fg_km2_d2 hn hn0_15 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_463) (fg_km1_d2 hn hn0_18 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_375) (fg_km1_d2 hn hn1_18 hr1_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_375)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_M8_rng_p_1415 : FcLB (evalCNF [[8, 9], [8, 15], [10, 18], [15, 18], [9, 10, 17]]) 8 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1414

theorem s_M8_rng_p_1416 : FcLB (evalCNF [[8, 15], [10, 18], [15, 18], [8, 9, 16], [9, 10, 17]]) 9 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1415

theorem s_M8_rng_p_1417 : FcLB (evalCNF [[8, 15], [10, 18], [13, 17], [15, 18], [8, 9, 16], [9, 10, 17]]) 10 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1416

theorem s_M8_rng_p_1418 : FcLB (evalCNF [[12], [8, 15], [10, 18], [13, 17], [15, 18], [8, 9, 16], [9, 10, 17]]) 11 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1417

theorem s_M8_rng_p_1419 : FcLB (evalCNF [[9, 16], [13, 17], [9, 10, 17], [12, 13, 16]]) 7 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_1054 s_M8_rng_p_326

theorem s_M8_rng_p_1420 : FcLB (evalCNF [[9, 16], [10, 11], [9, 10, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1421 : FcLB (evalCNF [[10, 11], [13, 17], [9, 10, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1422 : FcLB (evalCNF [[9, 16], [10, 11]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_252

theorem s_M8_rng_p_1423 : FcLB (evalCNF [[17], [9, 16], [10, 11]]) 4 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1422

theorem s_M8_rng_p_1424 : FcLB (evalCNF [[10], [13, 17]]) 2 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_142

theorem s_M8_rng_p_1425 : FcLB (evalCNF [[10, 11], [13, 17]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1424

theorem s_M8_rng_p_1426 : FcLB (evalCNF [[9], [10, 11], [13, 17]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1425

theorem s_M8_rng_p_1427 : FcLB (evalCNF [[9], [10, 11]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1272

theorem s_M8_rng_p_1428 : FcLB (evalCNF [[9], [17], [10, 11]]) 3 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1427

theorem s_M8_rng_p_1429 : FcLB (evalCNF [[9, 16], [10, 11], [13, 17], [9, 10, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 13) (v2 := 16) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_1420 s_M8_rng_p_1421 s_M8_rng_p_1423 s_M8_rng_p_1426 s_M8_rng_p_1428

theorem s_M8_rng_p_1430 : FcLB (evalCNF [[10, 11], [11, 12], [12, 13], [13, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1431 : FcLB (evalCNF [[9], [10, 11], [11, 12], [12, 13], [13, 17]]) 6 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1430

theorem s_M8_rng_p_1432 : FcLB (evalCNF [[11], [9, 16], [13, 16], [13, 17], [9, 10, 17]]) 6 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_323

theorem s_M8_rng_p_1433 : FcLB (evalCNF [[10, 11], [10, 17], [11, 12], [13, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1434 : FcLB (evalCNF [[16], [10, 11], [10, 17], [11, 12], [13, 17]]) 6 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1433

theorem s_M8_rng_p_1435 : FcLB (evalCNF [[11, 12], [13, 17], [12, 13, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1436 : FcLB (evalCNF [[11, 12], [13, 17]]) 3 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_496

theorem s_M8_rng_p_1437 : FcLB (evalCNF [[16], [11, 12], [13, 17]]) 4 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1436

theorem s_M8_rng_p_1438 : FcLB (evalCNF [[9, 16], [11, 12], [13, 17], [12, 13, 16]]) 7 :=
  cnf_f1_pair_cc (v1 := 9) (v2 := 11) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_1435 s_M8_rng_p_133 s_M8_rng_p_1437 s_M8_rng_p_140 s_M8_rng_p_144

theorem s_M8_rng_p_1439 : FcLB (evalCNF [[11], [9, 16], [9, 17], [13, 17], [12, 13, 16]]) 6 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_130

theorem s_M8_rng_p_1440 : FcLB (evalCNF [[9, 16], [10, 11], [11, 12], [13, 17], [9, 10, 17], [12, 13, 16]]) 9 :=
  have hn : isNormCNF [[9, 16], [10, 11], [11, 12], [13, 17], [9, 10, 17], [12, 13, 16]] = true := rfl
  have hr0_9 : restrictCNF [[9, 16], [10, 11], [11, 12], [13, 17], [9, 10, 17], [12, 13, 16]] 9 false = [[16], [10, 11], [10, 17], [11, 12], [13, 17]] := rfl
  have hn0_9 : isNormCNF [[16], [10, 11], [10, 17], [11, 12], [13, 17]] = true := rfl
  have hr1_9 : restrictCNF [[9, 16], [10, 11], [11, 12], [13, 17], [9, 10, 17], [12, 13, 16]] 9 true = [[10, 11], [11, 12], [13, 17], [12, 13, 16]] := rfl
  have hn1_9 : isNormCNF [[10, 11], [11, 12], [13, 17], [12, 13, 16]] = true := rfl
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
  have hr1_17 : restrictCNF [[9, 16], [10, 11], [11, 12], [13, 17], [9, 10, 17], [12, 13, 16]] 17 true = [[9, 16], [10, 11], [11, 12], [12, 13, 16]] := rfl
  cnf_first_gate (vs := [9, 10, 11, 12, 13, 16, 17]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_1434) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_1434) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_1254) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_1254)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1434) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1419) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1254) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1419)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1434) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1434) (fg_km1_d2 hn hn0_12 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1254) (fg_km1_d2 hn hn1_12 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1254)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1269) (fg_km2_d2 hn hn0_9 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1255) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1269) (fg_km2_d2 hn hn1_9 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1255)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1431) (fg_km2_d2 hn hn0_9 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1260) (fg_km2_d2 hn hn1_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1431) (fg_km2_d2 hn hn1_9 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1260)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1264) (fg_km2_d2 hn hn0_9 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1252) (fg_km2_d2 hn hn1_9 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1264) (fg_km2_d2 hn hn1_9 hr1_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1252)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1439) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1419) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1438) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1419)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1432) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1429) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1432) (fg_km2_d2 hn hn1_10 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1429)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1269) (fg_km2_d2 hn hn0_10 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1255) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1269) (fg_km2_d2 hn hn1_10 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1255)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1431) (fg_km2_d2 hn hn0_10 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1260) (fg_km2_d2 hn hn1_10 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1431) (fg_km2_d2 hn hn1_10 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1260)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1264) (fg_km2_d2 hn hn0_10 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1252) (fg_km2_d2 hn hn1_10 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1264) (fg_km2_d2 hn hn1_10 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1252)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1432) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1429) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1419) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1419)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1269) (fg_km2_d2 hn hn0_11 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1255) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1419) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1419)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1431) (fg_km2_d2 hn hn0_11 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1260) (fg_km1_d2 hn hn0_16 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1419) (fg_km1_d2 hn hn1_16 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1419)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1264) (fg_km2_d2 hn hn0_11 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1252) (fg_km2_d2 hn hn1_11 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1264) (fg_km2_d2 hn hn1_11 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1252)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1269) (fg_km2_d2 hn hn0_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1255) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1269) (fg_km2_d2 hn hn1_12 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1255)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1431) (fg_km2_d2 hn hn0_12 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1260) (fg_km2_d2 hn hn1_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1431) (fg_km2_d2 hn hn1_12 hr1_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1260)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1264) (fg_km2_d2 hn hn0_12 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1252) (fg_km2_d2 hn hn1_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1264) (fg_km2_d2 hn hn1_12 hr1_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1252)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1431) (fg_km2_d2 hn hn0_13 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1260) (fg_km2_d2 hn hn1_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1431) (fg_km2_d2 hn hn1_13 hr1_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1260)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1264) (fg_km2_d2 hn hn0_13 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1252) (fg_km2_d2 hn hn1_13 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1264) (fg_km2_d2 hn hn1_13 hr1_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1252)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_16 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1264) (fg_km2_d2 hn hn0_16 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1252) (fg_km2_d2 hn hn1_16 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1264) (fg_km2_d2 hn hn1_16 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1252)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rng_p_1441 : FcLB (evalCNF [[11, 12], [12, 13], [13, 17]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1442 : FcLB (evalCNF [[10, 11], [10, 17], [11, 12], [12, 13], [13, 17]]) 7 :=
  have hn : isNormCNF [[10, 11], [10, 17], [11, 12], [12, 13], [13, 17]] = true := rfl
  have hr0_10 : restrictCNF [[10, 11], [10, 17], [11, 12], [12, 13], [13, 17]] 10 false = [[11], [17], [12, 13]] := rfl
  have hn0_10 : isNormCNF [[11], [17], [12, 13]] = true := rfl
  have hr1_10 : restrictCNF [[10, 11], [10, 17], [11, 12], [12, 13], [13, 17]] 10 true = [[11, 12], [12, 13], [13, 17]] := rfl
  have hn1_10 : isNormCNF [[11, 12], [12, 13], [13, 17]] = true := rfl
  have hr0_11 : restrictCNF [[10, 11], [10, 17], [11, 12], [12, 13], [13, 17]] 11 false = [[10], [12], [13, 17]] := rfl
  have hn0_11 : isNormCNF [[10], [12], [13, 17]] = true := rfl
  have hr1_11 : restrictCNF [[10, 11], [10, 17], [11, 12], [12, 13], [13, 17]] 11 true = [[10, 17], [12, 13], [13, 17]] := rfl
  have hr0_12 : restrictCNF [[10, 11], [10, 17], [11, 12], [12, 13], [13, 17]] 12 false = [[11], [13], [10, 17]] := rfl
  have hn0_12 : isNormCNF [[11], [13], [10, 17]] = true := rfl
  have hr1_12 : restrictCNF [[10, 11], [10, 17], [11, 12], [12, 13], [13, 17]] 12 true = [[10, 11], [10, 17], [13, 17]] := rfl
  have hn1_12 : isNormCNF [[10, 11], [10, 17], [13, 17]] = true := rfl
  have hr0_13 : restrictCNF [[10, 11], [10, 17], [11, 12], [12, 13], [13, 17]] 13 false = [[12], [17], [10, 11]] := rfl
  have hn0_13 : isNormCNF [[12], [17], [10, 11]] = true := rfl
  have hr1_13 : restrictCNF [[10, 11], [10, 17], [11, 12], [12, 13], [13, 17]] 13 true = [[10, 11], [10, 17], [11, 12]] := rfl
  have hn1_13 : isNormCNF [[10, 11], [10, 17], [11, 12]] = true := rfl
  have hr0_17 : restrictCNF [[10, 11], [10, 17], [11, 12], [12, 13], [13, 17]] 17 false = [[10], [13], [11, 12]] := rfl
  have hn0_17 : isNormCNF [[10], [13], [11, 12]] = true := rfl
  have hr1_17 : restrictCNF [[10, 11], [10, 17], [11, 12], [12, 13], [13, 17]] 17 true = [[10, 11], [11, 12], [12, 13]] := rfl
  have hn1_17 : isNormCNF [[10, 11], [11, 12], [12, 13]] = true := rfl
  cnf_first_gate (vs := [10, 11, 12, 13, 17]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1232 rfl (le_of_ble rfl) s_M8_rng_p_1225) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1225) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1441) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1225)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1233 rfl (le_of_ble rfl) s_M8_rng_p_1223) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1223) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1441) (fg_km2_d2 hn hn1_10 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1223)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1230 rfl (le_of_ble rfl) s_M8_rng_p_1226) (fg_km2_d2 hn hn0_10 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1226) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1441) (fg_km2_d2 hn hn1_10 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1226)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1231 rfl (le_of_ble rfl) s_M8_rng_p_1224) (fg_km2_d2 hn hn0_10 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1224) (fg_km1_d2 hn hn0_17 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1441) (fg_km2_d2 hn hn1_10 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1224)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1232 rfl (le_of_ble rfl) s_M8_rng_p_1225) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1223) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1225) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1225)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1232 rfl (le_of_ble rfl) s_M8_rng_p_1225) (fg_km2_d2 hn hn0_11 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1226) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1225) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1225)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_11 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1232 rfl (le_of_ble rfl) s_M8_rng_p_1225) (fg_km2_d2 hn hn0_11 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1224) (fg_km1_d2 hn hn0_17 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1225) (fg_km1_d2 hn hn1_17 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1225)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1233 rfl (le_of_ble rfl) s_M8_rng_p_1223) (fg_km2_d2 hn hn0_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1226) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1223) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1223)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1231 rfl (le_of_ble rfl) s_M8_rng_p_1224) (fg_km2_d2 hn hn0_12 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1224) (fg_km1_d2 hn hn0_17 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1223) (fg_km2_d2 hn hn1_12 hr1_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1224)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1231 rfl (le_of_ble rfl) s_M8_rng_p_1224) (fg_km2_d2 hn hn0_13 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1224) (fg_km1_d2 hn hn0_17 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1226) (fg_km2_d2 hn hn1_13 hr1_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1224)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_M8_rng_p_1443 : FcLB (evalCNF [[10, 11], [11, 12], [12, 13], [13, 17], [9, 10, 17]]) 8 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1442

theorem s_M8_rng_p_1444 : FcLB (evalCNF [[10, 11], [11, 12], [13, 17], [9, 10, 17], [12, 13, 16]]) 9 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1443

theorem s_M8_rng_p_1445 : FcLB (evalCNF [[10, 11], [11, 12], [13, 17], [8, 9, 16], [9, 10, 17], [12, 13, 16]]) 11 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_1440 s_M8_rng_p_1444

theorem s_M8_rng_p_1446 : FcLB (evalCNF [[15], [10, 11], [11, 12], [13, 17], [8, 9, 16], [9, 10, 17], [12, 13, 16]]) 12 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1445

theorem s_M8_rng_p_1447 : FcLB (evalCNF [[9, 16], [13, 17], [9, 10, 17], [12, 13, 16]]) 7 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_309 s_M8_rng_p_133

theorem s_M8_rng_p_1448 : FcLB (evalCNF [[11, 12], [13, 17]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_143

theorem s_M8_rng_p_1449 : FcLB (evalCNF [[16], [11, 12], [13, 17]]) 4 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1448

theorem s_M8_rng_p_1450 : FcLB (evalCNF [[12], [9, 16]]) 2 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_137

theorem s_M8_rng_p_1451 : FcLB (evalCNF [[9, 16], [11, 12]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1450

theorem s_M8_rng_p_1452 : FcLB (evalCNF [[13], [9, 16], [11, 12]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1451

theorem s_M8_rng_p_1453 : FcLB (evalCNF [[13], [16], [11, 12]]) 3 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_496

theorem s_M8_rng_p_1454 : FcLB (evalCNF [[9, 16], [11, 12], [13, 17], [12, 13, 16]]) 7 :=
  cnf_f1_pair_cc (v1 := 9) (v2 := 17) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_1240 s_M8_rng_p_1256 s_M8_rng_p_1449 s_M8_rng_p_1452 s_M8_rng_p_1453

theorem s_M8_rng_p_1455 : FcLB (evalCNF [[9, 16], [10, 11], [11, 12], [12, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1456 : FcLB (evalCNF [[17], [9, 16], [10, 11], [11, 12], [12, 16]]) 6 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1455

theorem s_M8_rng_p_1457 : FcLB (evalCNF [[9, 16], [10, 11], [9, 10, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1458 : FcLB (evalCNF [[9, 16], [10, 11]]) 3 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1427

theorem s_M8_rng_p_1459 : FcLB (evalCNF [[17], [9, 16], [10, 11]]) 4 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1458

theorem s_M8_rng_p_1460 : FcLB (evalCNF [[9, 16], [10, 11], [13, 17], [9, 10, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 13) (v2 := 11) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_1457 s_M8_rng_p_326 s_M8_rng_p_1459 s_M8_rng_p_331 s_M8_rng_p_332

theorem s_M8_rng_p_1461 : FcLB (evalCNF [[9, 16], [10, 11], [11, 12], [13, 17], [9, 10, 17], [12, 13, 16]]) 9 :=
  have hn : isNormCNF [[9, 16], [10, 11], [11, 12], [13, 17], [9, 10, 17], [12, 13, 16]] = true := rfl
  have hr0_9 : restrictCNF [[9, 16], [10, 11], [11, 12], [13, 17], [9, 10, 17], [12, 13, 16]] 9 false = [[16], [10, 11], [10, 17], [11, 12], [13, 17]] := rfl
  have hn0_9 : isNormCNF [[16], [10, 11], [10, 17], [11, 12], [13, 17]] = true := rfl
  have hr1_9 : restrictCNF [[9, 16], [10, 11], [11, 12], [13, 17], [9, 10, 17], [12, 13, 16]] 9 true = [[10, 11], [11, 12], [13, 17], [12, 13, 16]] := rfl
  have hn1_9 : isNormCNF [[10, 11], [11, 12], [13, 17], [12, 13, 16]] = true := rfl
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
  have hr1_16 : restrictCNF [[9, 16], [10, 11], [11, 12], [13, 17], [9, 10, 17], [12, 13, 16]] 16 true = [[10, 11], [11, 12], [13, 17], [9, 10, 17]] := rfl
  have hr0_17 : restrictCNF [[9, 16], [10, 11], [11, 12], [13, 17], [9, 10, 17], [12, 13, 16]] 17 false = [[13], [9, 10], [9, 16], [10, 11], [11, 12]] := rfl
  have hn0_17 : isNormCNF [[13], [9, 10], [9, 16], [10, 11], [11, 12]] = true := rfl
  have hr1_17 : restrictCNF [[9, 16], [10, 11], [11, 12], [13, 17], [9, 10, 17], [12, 13, 16]] 17 true = [[9, 16], [10, 11], [11, 12], [12, 13, 16]] := rfl
  have hn1_17 : isNormCNF [[9, 16], [10, 11], [11, 12], [12, 13, 16]] = true := rfl
  cnf_first_gate (vs := [9, 10, 11, 12, 13, 16, 17]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_1262) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_1262) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_1254) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_1254)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1262) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1447) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1254) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1447)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1262) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1262) (fg_km1_d2 hn hn0_12 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1254) (fg_km1_d2 hn hn1_12 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1254)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1262) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1262) (fg_km1_d2 hn hn0_13 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1254) (fg_km1_d2 hn hn1_13 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1254)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1431) (fg_km2_d2 hn hn0_9 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1260) (fg_km2_d2 hn hn1_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1431) (fg_km2_d2 hn hn1_9 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1260)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1264) (fg_km2_d2 hn hn0_9 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1252) (fg_km2_d2 hn hn1_9 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1264) (fg_km2_d2 hn hn1_9 hr1_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1252)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1439) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1447) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1454) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1447)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1439) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1439) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1454) (fg_km1_d2 hn hn1_12 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1454)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1456) (fg_km2_d2 hn hn0_10 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1255) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1456) (fg_km2_d2 hn hn1_10 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1255)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1431) (fg_km2_d2 hn hn0_10 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1260) (fg_km2_d2 hn hn1_10 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1431) (fg_km2_d2 hn hn1_10 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1260)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1264) (fg_km2_d2 hn hn0_10 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1252) (fg_km2_d2 hn hn1_10 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1264) (fg_km2_d2 hn hn1_10 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1252)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1432) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1460) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1447) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1447)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1456) (fg_km2_d2 hn hn0_11 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1255) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1447) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1447)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1431) (fg_km2_d2 hn hn0_11 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1260) (fg_km2_d2 hn hn1_11 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1431) (fg_km2_d2 hn hn1_11 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1260)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1264) (fg_km2_d2 hn hn0_11 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1252) (fg_km1_d2 hn hn0_17 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1447) (fg_km1_d2 hn hn1_17 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1447)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1456) (fg_km2_d2 hn hn0_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1255) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1456) (fg_km2_d2 hn hn1_12 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1255)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1431) (fg_km2_d2 hn hn0_12 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1260) (fg_km2_d2 hn hn1_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1431) (fg_km2_d2 hn hn1_12 hr1_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1260)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1264) (fg_km2_d2 hn hn0_12 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1252) (fg_km2_d2 hn hn1_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1264) (fg_km2_d2 hn hn1_12 hr1_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1252)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1431) (fg_km2_d2 hn hn0_13 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1260) (fg_km2_d2 hn hn1_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1431) (fg_km2_d2 hn hn1_13 hr1_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1260)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1264) (fg_km2_d2 hn hn0_13 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1252) (fg_km2_d2 hn hn1_13 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1264) (fg_km2_d2 hn hn1_13 hr1_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1252)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1431) (fg_km1_d2 hn hn1_17 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1431) (fg_km1_d2 hn hn0_17 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1260) (fg_km1_d2 hn hn1_17 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1260)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rng_p_1462 : FcLB (evalCNF [[9, 16], [9, 17], [11, 12], [13, 17], [12, 13, 16]]) 7 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_129 s_M8_rng_p_130

theorem s_M8_rng_p_1463 : FcLB (evalCNF [[9, 16], [11, 12], [13, 17], [9, 10, 17], [12, 13, 16]]) 9 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_1462 s_M8_rng_p_1438

theorem s_M8_rng_p_1464 : FcLB (evalCNF [[9, 16], [11, 12], [13, 17], [9, 10, 17], [10, 11, 18], [12, 13, 16]]) 11 :=
  cnf_split2 (v := 18) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_1461 s_M8_rng_p_1463

theorem s_M8_rng_p_1465 : FcLB (evalCNF [[15], [9, 16], [11, 12], [13, 17], [9, 10, 17], [10, 11, 18], [12, 13, 16]]) 12 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1464

theorem s_M8_rng_p_1466 : FcLB (evalCNF [[8, 9], [9, 17], [13, 17]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1467 : FcLB (evalCNF [[15], [8, 9], [9, 17], [13, 17]]) 5 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1466

theorem s_M8_rng_p_1468 : FcLB (evalCNF [[8, 9], [8, 15], [9, 17], [13, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1469 : FcLB (evalCNF [[8, 9], [8, 15], [9, 17], [13, 17], [15, 18]]) 7 :=
  cnf_split2 (v := 18) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_1467 s_M8_rng_p_1468

theorem s_M8_rng_p_1470 : FcLB (evalCNF [[8, 9], [8, 15], [9, 17], [11, 18], [13, 17], [15, 18]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1469

theorem s_M8_rng_p_1471 : FcLB (evalCNF [[9, 17], [12, 13], [13, 17]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1472 : FcLB (evalCNF [[11], [9, 17], [12, 13], [13, 17]]) 5 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1471

theorem s_M8_rng_p_1473 : FcLB (evalCNF [[9, 17], [11, 12], [12, 13], [13, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1474 : FcLB (evalCNF [[9, 17], [11, 12], [11, 18], [12, 13], [13, 17]]) 7 :=
  cnf_split2 (v := 18) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_1472 s_M8_rng_p_1473

theorem s_M8_rng_p_1475 : FcLB (evalCNF [[9, 17], [11, 12], [11, 18], [12, 13], [13, 17], [15, 18]]) 8 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1474

theorem s_M8_rng_p_1476 : FcLB (evalCNF [[13], [8, 9], [8, 15], [9, 17], [15, 18]]) 6 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1360

theorem s_M8_rng_p_1477 : FcLB (evalCNF [[11], [13], [8, 9], [8, 15], [9, 17], [15, 18]]) 7 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1476

theorem s_M8_rng_p_1478 : FcLB (evalCNF [[12], [8, 9], [8, 15], [9, 17], [13, 17]]) 6 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1468

theorem s_M8_rng_p_1479 : FcLB (evalCNF [[12], [18], [8, 9], [8, 15], [9, 17], [13, 17]]) 7 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1478

theorem s_M8_rng_p_1480 : FcLB (evalCNF [[8], [11, 12], [11, 18], [12, 13], [15, 18]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1376

theorem s_M8_rng_p_1481 : FcLB (evalCNF [[8], [17], [11, 12], [11, 18], [12, 13], [15, 18]]) 7 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1480

theorem s_M8_rng_p_1482 : FcLB (evalCNF [[12], [8, 9], [8, 15], [11, 18], [15, 18]]) 6 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1364

theorem s_M8_rng_p_1483 : FcLB (evalCNF [[12], [17], [8, 9], [8, 15], [11, 18], [15, 18]]) 7 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1482

theorem s_M8_rng_p_1484 : FcLB (evalCNF [[9], [11, 12], [11, 18], [12, 13], [13, 17]]) 6 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1388

theorem s_M8_rng_p_1485 : FcLB (evalCNF [[9], [15], [11, 12], [11, 18], [12, 13], [13, 17]]) 7 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1484

theorem s_M8_rng_p_1486 : FcLB (evalCNF [[11], [8, 9], [9, 17], [12, 13], [13, 17]]) 6 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1356

theorem s_M8_rng_p_1487 : FcLB (evalCNF [[11], [15], [8, 9], [9, 17], [12, 13], [13, 17]]) 7 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1486

theorem s_M8_rng_p_1488 : FcLB (evalCNF [[8, 9], [8, 15], [9, 17], [11, 12], [11, 18], [12, 13], [13, 17], [15, 18]]) 11 :=
  have hn : isNormCNF [[8, 9], [8, 15], [9, 17], [11, 12], [11, 18], [12, 13], [13, 17], [15, 18]] = true := rfl
  have hr0_8 : restrictCNF [[8, 9], [8, 15], [9, 17], [11, 12], [11, 18], [12, 13], [13, 17], [15, 18]] 8 false = [[9], [15], [11, 12], [11, 18], [12, 13], [13, 17]] := rfl
  have hn0_8 : isNormCNF [[9], [15], [11, 12], [11, 18], [12, 13], [13, 17]] = true := rfl
  have hr1_8 : restrictCNF [[8, 9], [8, 15], [9, 17], [11, 12], [11, 18], [12, 13], [13, 17], [15, 18]] 8 true = [[9, 17], [11, 12], [11, 18], [12, 13], [13, 17], [15, 18]] := rfl
  have hn1_8 : isNormCNF [[9, 17], [11, 12], [11, 18], [12, 13], [13, 17], [15, 18]] = true := rfl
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
  cnf_first_gate (vs := [8, 9, 11, 12, 13, 15, 17, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_1485 rfl (le_of_ble rfl) s_M8_rng_p_1475) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_1371) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_1475) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_1475)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1485 rfl (le_of_ble rfl) s_M8_rng_p_1475) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1362) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1475) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1475)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1477 rfl (le_of_ble rfl) s_M8_rng_p_1470) (fg_km2_d2 hn hn0_8 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1470) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1475) (fg_km2_d2 hn hn1_8 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1470)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1483 rfl (le_of_ble rfl) s_M8_rng_p_1353) (fg_km2_d2 hn hn0_8 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1353) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1475) (fg_km2_d2 hn hn1_8 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1353)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_8 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1485 rfl (le_of_ble rfl) s_M8_rng_p_1475) (fg_km2_d2 hn hn0_8 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1358) (fg_km1_d2 hn hn0_15 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1475) (fg_km1_d2 hn hn1_15 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1475)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_8 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1485 rfl (le_of_ble rfl) s_M8_rng_p_1475) (fg_km2_d2 hn hn0_8 hr0_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1366) (fg_km1_d2 hn hn0_17 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1475) (fg_km1_d2 hn hn1_17 hr1_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1475)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1487 rfl (le_of_ble rfl) s_M8_rng_p_1383) (fg_km2_d2 hn hn0_8 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1383) (fg_km1_d2 hn hn0_18 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1475) (fg_km2_d2 hn hn1_8 hr1_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1383)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1479 rfl (le_of_ble rfl) s_M8_rng_p_1362) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1362) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1371) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1362)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1477 rfl (le_of_ble rfl) s_M8_rng_p_1470) (fg_km2_d2 hn hn0_9 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1470) (fg_km1_d2 hn hn0_12 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1371) (fg_km2_d2 hn hn1_9 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1470)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1483 rfl (le_of_ble rfl) s_M8_rng_p_1353) (fg_km2_d2 hn hn0_9 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1353) (fg_km1_d2 hn hn0_13 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1371) (fg_km2_d2 hn hn1_9 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1353)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_9 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1481 rfl (le_of_ble rfl) s_M8_rng_p_1371) (fg_km2_d2 hn hn0_9 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1358) (fg_km1_d2 hn hn0_15 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1371) (fg_km1_d2 hn hn1_15 hr1_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1371)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1394 rfl (le_of_ble rfl) s_M8_rng_p_1366) (fg_km2_d2 hn hn0_9 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1366) (fg_km1_d2 hn hn0_17 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1371) (fg_km2_d2 hn hn1_9 hr1_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1366)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1487 rfl (le_of_ble rfl) s_M8_rng_p_1383) (fg_km2_d2 hn hn0_9 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1383) (fg_km1_d2 hn hn0_18 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1371) (fg_km2_d2 hn hn1_9 hr1_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1383)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1477 rfl (le_of_ble rfl) s_M8_rng_p_1470) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1470) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1362) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1470)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1483 rfl (le_of_ble rfl) s_M8_rng_p_1353) (fg_km2_d2 hn hn0_11 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1353) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1362) (fg_km2_d2 hn hn1_11 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1353)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_11 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1479 rfl (le_of_ble rfl) s_M8_rng_p_1362) (fg_km2_d2 hn hn0_11 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1358) (fg_km1_d2 hn hn0_15 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1362) (fg_km1_d2 hn hn1_15 hr1_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1362)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1394 rfl (le_of_ble rfl) s_M8_rng_p_1366) (fg_km2_d2 hn hn0_11 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1366) (fg_km1_d2 hn hn0_17 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1362) (fg_km2_d2 hn hn1_11 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1366)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1487 rfl (le_of_ble rfl) s_M8_rng_p_1383) (fg_km2_d2 hn hn0_11 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1383) (fg_km1_d2 hn hn0_18 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1362) (fg_km2_d2 hn hn1_11 hr1_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1383)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1477 rfl (le_of_ble rfl) s_M8_rng_p_1470) (fg_km2_d2 hn hn0_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1353) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1470) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1470)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_12 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1477 rfl (le_of_ble rfl) s_M8_rng_p_1470) (fg_km2_d2 hn hn0_12 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1358) (fg_km1_d2 hn hn0_15 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1470) (fg_km1_d2 hn hn1_15 hr1_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1470)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1477 rfl (le_of_ble rfl) s_M8_rng_p_1470) (fg_km2_d2 hn hn0_12 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1366) (fg_km1_d2 hn hn0_17 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1470) (fg_km1_d2 hn hn1_17 hr1_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1470)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_12 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1477 rfl (le_of_ble rfl) s_M8_rng_p_1470) (fg_km2_d2 hn hn0_12 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1383) (fg_km1_d2 hn hn0_18 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1470) (fg_km1_d2 hn hn1_18 hr1_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1470)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_13 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1483 rfl (le_of_ble rfl) s_M8_rng_p_1353) (fg_km2_d2 hn hn0_13 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1358) (fg_km1_d2 hn hn0_15 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1353) (fg_km1_d2 hn hn1_15 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1353)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_13 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1483 rfl (le_of_ble rfl) s_M8_rng_p_1353) (fg_km2_d2 hn hn0_13 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1366) (fg_km1_d2 hn hn0_17 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1353) (fg_km1_d2 hn hn1_17 hr1_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1353)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1487 rfl (le_of_ble rfl) s_M8_rng_p_1383) (fg_km2_d2 hn hn0_13 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1383) (fg_km1_d2 hn hn0_18 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1353) (fg_km2_d2 hn hn1_13 hr1_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1383)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_15 hr0_15 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1394 rfl (le_of_ble rfl) s_M8_rng_p_1366) (fg_km2_d2 hn hn0_15 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1366) (fg_km1_d2 hn hn0_17 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1358) (fg_km2_d2 hn hn1_15 hr1_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1366)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_15 hr0_15 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1487 rfl (le_of_ble rfl) s_M8_rng_p_1383) (fg_km2_d2 hn hn0_15 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1383) (fg_km1_d2 hn hn0_18 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1358) (fg_km2_d2 hn hn1_15 hr1_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1383)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_17 hr0_17 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1487 rfl (le_of_ble rfl) s_M8_rng_p_1383) (fg_km2_d2 hn hn0_17 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1383) (fg_km1_d2 hn hn0_18 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1366) (fg_km2_d2 hn hn1_17 hr1_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1383)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rng_p_1489 : FcLB (evalCNF [[8, 15], [9, 17], [11, 12], [11, 18], [13, 17], [15, 18], [8, 9, 16], [12, 13, 16]]) 12 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1488

theorem s_M8_rng_p_1490 : FcLB (evalCNF [[8, 16], [11, 12], [11, 18], [12, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1491 : FcLB (evalCNF [[8, 15], [8, 16], [11, 18], [15, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1492 : FcLB (evalCNF [[11, 12], [12, 16]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_M8_rng_p_1493 : FcLB (evalCNF [[18], [11, 12], [12, 16]]) 3 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1492

theorem s_M8_rng_p_1494 : FcLB (evalCNF [[8], [18], [11, 12], [12, 16]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1493

theorem s_M8_rng_p_1495 : FcLB (evalCNF [[8, 15], [15, 18]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_M8_rng_p_1496 : FcLB (evalCNF [[16], [8, 15], [15, 18]]) 3 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1495

theorem s_M8_rng_p_1497 : FcLB (evalCNF [[11], [16], [8, 15], [15, 18]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1496

theorem s_M8_rng_p_1498 : FcLB (evalCNF [[8, 16], [12, 16]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_M8_rng_p_1499 : FcLB (evalCNF [[15], [8, 16], [12, 16]]) 3 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1498

end FcKernel.Certs
