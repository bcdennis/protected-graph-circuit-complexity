import FcKernel.CertHelpers
import FcKernel.Certs.M8_rim_p_c0
import FcKernel.Certs.M8_rim_p_c1
import FcKernel.Certs.M8_rim_p_c2
import FcKernel.Certs.M8_rim_p_c3
import FcKernel.Certs.M8_rim_p_c4

namespace FcKernel.Certs

theorem s_M8_rim_p_1250 : FcLB (evalCNF [[13], [9, 17]]) 2 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_67

theorem s_M8_rim_p_1251 : FcLB (evalCNF [[9, 17], [13, 14]]) 3 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1250

theorem s_M8_rim_p_1252 : FcLB (evalCNF [[12], [9, 17], [13, 14]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1251

theorem s_M8_rim_p_1253 : FcLB (evalCNF [[13], [11, 12]]) 2 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_539

theorem s_M8_rim_p_1254 : FcLB (evalCNF [[11, 12], [13, 14]]) 3 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1253

theorem s_M8_rim_p_1255 : FcLB (evalCNF [[17], [11, 12], [13, 14]]) 4 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1254

theorem s_M8_rim_p_1256 : FcLB (evalCNF [[17], [13, 14]]) 2 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_355

theorem s_M8_rim_p_1257 : FcLB (evalCNF [[12], [17], [13, 14]]) 3 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1256

theorem s_M8_rim_p_1258 : FcLB (evalCNF [[9, 17], [11, 12], [13, 14], [12, 13, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 11) (v2 := 9) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_1248 s_M8_rim_p_1249 s_M8_rim_p_1252 s_M8_rim_p_1255 s_M8_rim_p_1257

theorem s_M8_rim_p_1259 : FcLB (evalCNF [[9, 10], [9, 17], [11, 12], [13, 14], [14, 15], [10, 11, 15], [12, 13, 17]]) 11 :=
  cnf_f1_pair_cc (v1 := 10) (v2 := 15) (a1 := true) (a2 := true)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_1234 s_M8_rim_p_1238 s_M8_rim_p_1240 s_M8_rim_p_1247 s_M8_rim_p_1258

theorem s_M8_rim_p_1260 : FcLB (evalCNF [[1], [9, 10], [9, 17], [11, 12], [13, 14], [14, 15], [10, 11, 15], [12, 13, 17]]) 12 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1259

theorem s_M8_rim_p_1261 : FcLB (evalCNF [[11, 12], [13, 14], [14, 15], [10, 11, 15], [12, 13, 17]]) 9 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1108

theorem s_M8_rim_p_1262 : FcLB (evalCNF [[1], [11, 12], [13, 14], [14, 15], [10, 11, 15], [12, 13, 17]]) 10 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1261

theorem s_M8_rim_p_1263 : FcLB (evalCNF [[1, 8], [11, 12], [13, 14], [14, 15], [10, 11, 15], [12, 13, 17]]) 11 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1262

theorem s_M8_rim_p_1264 : FcLB (evalCNF [[11, 12], [11, 15], [12, 13]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_1265 : FcLB (evalCNF [[11, 12], [12, 13], [13, 14]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_1266 : FcLB (evalCNF [[11, 15]]) 1 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_484

theorem s_M8_rim_p_1267 : FcLB (evalCNF [[12], [11, 15]]) 2 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1266

theorem s_M8_rim_p_1268 : FcLB (evalCNF [[12], [14], [11, 15]]) 3 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1267

theorem s_M8_rim_p_1269 : FcLB (evalCNF [[13], [15], [11, 12]]) 3 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_553

theorem s_M8_rim_p_1270 : FcLB (evalCNF [[11, 12], [11, 15], [12, 13], [13, 14], [14, 15]]) 7 :=
  have hn : isNormCNF [[11, 12], [11, 15], [12, 13], [13, 14], [14, 15]] = true := rfl
  have hr0_11 : restrictCNF [[11, 12], [11, 15], [12, 13], [13, 14], [14, 15]] 11 false = [[12], [15], [13, 14]] := rfl
  have hn0_11 : isNormCNF [[12], [15], [13, 14]] = true := rfl
  have hr1_11 : restrictCNF [[11, 12], [11, 15], [12, 13], [13, 14], [14, 15]] 11 true = [[12, 13], [13, 14], [14, 15]] := rfl
  have hn1_11 : isNormCNF [[12, 13], [13, 14], [14, 15]] = true := rfl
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
  have hr0_15 : restrictCNF [[11, 12], [11, 15], [12, 13], [13, 14], [14, 15]] 15 false = [[11], [14], [12, 13]] := rfl
  have hn0_15 : isNormCNF [[11], [14], [12, 13]] = true := rfl
  have hr1_15 : restrictCNF [[11, 12], [11, 15], [12, 13], [13, 14], [14, 15]] 15 true = [[11, 12], [12, 13], [13, 14]] := rfl
  have hn1_15 : isNormCNF [[11, 12], [12, 13], [13, 14]] = true := rfl
  cnf_first_gate (vs := [11, 12, 13, 14, 15]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1016 rfl (le_of_ble rfl) s_M8_rim_p_25) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1013) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_25) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_25)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1016 rfl (le_of_ble rfl) s_M8_rim_p_25) (fg_km2_d2 hn hn0_11 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_943) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_25) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_25)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1269 rfl (le_of_ble rfl) s_M8_rim_p_1264) (fg_km2_d2 hn hn0_11 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1264) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_25) (fg_km2_d2 hn hn1_11 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1264)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_11 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1016 rfl (le_of_ble rfl) s_M8_rim_p_25) (fg_km2_d2 hn hn0_11 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1265) (fg_km1_d2 hn hn0_15 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_25) (fg_km1_d2 hn hn1_15 hr1_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_25)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1268 rfl (le_of_ble rfl) s_M8_rim_p_943) (fg_km2_d2 hn hn0_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_943) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1013) (fg_km2_d2 hn hn1_12 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_943)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1269 rfl (le_of_ble rfl) s_M8_rim_p_1264) (fg_km2_d2 hn hn0_12 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1264) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1013) (fg_km2_d2 hn hn1_12 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1264)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_12 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1019 rfl (le_of_ble rfl) s_M8_rim_p_1013) (fg_km2_d2 hn hn0_12 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1265) (fg_km1_d2 hn hn0_15 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1013) (fg_km1_d2 hn hn1_15 hr1_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1013)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1269 rfl (le_of_ble rfl) s_M8_rim_p_1264) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1264) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_943) (fg_km2_d2 hn hn1_13 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1264)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_13 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1268 rfl (le_of_ble rfl) s_M8_rim_p_943) (fg_km2_d2 hn hn0_13 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1265) (fg_km1_d2 hn hn0_15 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_943) (fg_km1_d2 hn hn1_15 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_943)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_14 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1269 rfl (le_of_ble rfl) s_M8_rim_p_1264) (fg_km2_d2 hn hn0_14 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1265) (fg_km1_d2 hn hn0_15 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1264) (fg_km1_d2 hn hn1_15 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1264)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_M8_rim_p_1271 : FcLB (evalCNF [[11, 12], [12, 13], [13, 14], [14, 15], [10, 11, 15]]) 8 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1270

theorem s_M8_rim_p_1272 : FcLB (evalCNF [[9], [11, 12], [12, 13], [13, 14], [14, 15], [10, 11, 15]]) 9 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1271

theorem s_M8_rim_p_1273 : FcLB (evalCNF [[9, 10], [11, 12], [12, 13], [13, 14], [14, 15], [10, 11, 15]]) 9 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1271

theorem s_M8_rim_p_1274 : FcLB (evalCNF [[8, 9], [9, 10], [11, 12], [12, 13], [13, 14], [14, 15], [10, 11, 15]]) 11 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_1272 s_M8_rim_p_1273

theorem s_M8_rim_p_1275 : FcLB (evalCNF [[1, 8], [8, 9], [9, 10], [11, 12], [12, 13], [13, 14], [14, 15], [10, 11, 15]]) 12 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1274

theorem s_M8_rim_p_1276 : FcLB (evalCNF [[9], [13, 17]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1040

theorem s_M8_rim_p_1277 : FcLB (evalCNF [[9, 10], [13, 17]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1276

theorem s_M8_rim_p_1278 : FcLB (evalCNF [[8], [9, 10], [13, 17]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1277

theorem s_M8_rim_p_1279 : FcLB (evalCNF [[1]]) 0 :=
  cnf_triv [[1]]

theorem s_M8_rim_p_1280 : FcLB (evalCNF [[1, 8]]) 1 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1279

theorem s_M8_rim_p_1281 : FcLB (evalCNF [[9], [1, 8]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1280

theorem s_M8_rim_p_1282 : FcLB (evalCNF [[1, 8], [9, 10]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1281

theorem s_M8_rim_p_1283 : FcLB (evalCNF [[17], [1, 8], [9, 10]]) 4 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1282

theorem s_M8_rim_p_1284 : FcLB (evalCNF [[8], [17], [9, 10]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_578

theorem s_M8_rim_p_1285 : FcLB (evalCNF [[1, 8], [9, 10], [13, 17], [8, 9, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 13) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_1218 s_M8_rim_p_1207 s_M8_rim_p_1278 s_M8_rim_p_1283 s_M8_rim_p_1284

theorem s_M8_rim_p_1286 : FcLB (evalCNF [[14], [1, 8], [9, 10], [13, 17], [8, 9, 17]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1285

theorem s_M8_rim_p_1287 : FcLB (evalCNF [[1, 8], [9, 10], [13, 14], [13, 17], [8, 9, 17]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1285

theorem s_M8_rim_p_1288 : FcLB (evalCNF [[1, 8], [9, 10], [13, 14], [13, 17], [14, 15], [8, 9, 17]]) 10 :=
  cnf_split2 (v := 15) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_1286 s_M8_rim_p_1287

theorem s_M8_rim_p_1289 : FcLB (evalCNF [[1, 8], [9, 10], [13, 14], [14, 15], [8, 9, 17], [12, 13, 17]]) 11 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1288

theorem s_M8_rim_p_1290 : FcLB (evalCNF [[9, 10], [11, 12], [10, 11, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_1291 : FcLB (evalCNF [[9, 10]]) 1 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_61

theorem s_M8_rim_p_1292 : FcLB (evalCNF [[11], [9, 10]]) 2 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1291

theorem s_M8_rim_p_1293 : FcLB (evalCNF [[9, 10], [11, 12]]) 3 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1292

theorem s_M8_rim_p_1294 : FcLB (evalCNF [[15], [9, 10], [11, 12]]) 4 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1293

theorem s_M8_rim_p_1295 : FcLB (evalCNF [[9, 10], [11, 12], [14, 15], [10, 11, 15]]) 7 :=
  cnf_f1_pair_cc (v1 := 14) (v2 := 9) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_1290 s_M8_rim_p_1146 s_M8_rim_p_1294 s_M8_rim_p_1153 s_M8_rim_p_1154

theorem s_M8_rim_p_1296 : FcLB (evalCNF [[8], [9, 10], [11, 12], [14, 15], [10, 11, 15]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1295

theorem s_M8_rim_p_1297 : FcLB (evalCNF [[8, 9], [9, 10], [11, 12], [14, 15], [10, 11, 15]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1295

theorem s_M8_rim_p_1298 : FcLB (evalCNF [[1, 8], [8, 9], [9, 10], [11, 12], [14, 15], [10, 11, 15]]) 10 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_1296 s_M8_rim_p_1297

theorem s_M8_rim_p_1299 : FcLB (evalCNF [[1, 8], [9, 10], [11, 12], [14, 15], [8, 9, 17], [10, 11, 15]]) 11 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1298

theorem s_M8_rim_p_1300 : FcLB (evalCNF [[1, 8], [9, 10], [11, 12], [8, 9, 17], [10, 11, 15], [12, 13, 17]]) 11 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_874

theorem s_M8_rim_p_1301 : FcLB (evalCNF [[9, 10], [11, 12], [13, 14], [14, 15], [8, 9, 17], [10, 11, 15], [12, 13, 17]]) 12 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1259

theorem s_M8_rim_p_1302 : FcLB (evalCNF [[9, 10], [11, 12], [12, 17], [8, 9, 17], [10, 11, 15]]) 9 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_872

theorem s_M8_rim_p_1303 : FcLB (evalCNF [[1, 8], [9, 10], [11, 12], [12, 17], [8, 9, 17], [10, 11, 15]]) 10 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1302

theorem s_M8_rim_p_1304 : FcLB (evalCNF [[14], [1, 8], [9, 10], [11, 12], [12, 17], [8, 9, 17], [10, 11, 15]]) 11 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1303

theorem s_M8_rim_p_1305 : FcLB (evalCNF [[11], [1, 8], [9, 10], [13, 14], [13, 17], [14, 15], [8, 9, 17]]) 11 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1288

theorem s_M8_rim_p_1306 : FcLB (evalCNF [[1, 8], [9, 10], [10, 11], [11, 12], [8, 9, 17], [12, 13, 17]]) 10 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_873

theorem s_M8_rim_p_1307 : FcLB (evalCNF [[14], [1, 8], [9, 10], [10, 11], [11, 12], [8, 9, 17], [12, 13, 17]]) 11 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1306

theorem s_M8_rim_p_1308 : FcLB (evalCNF [[1, 8], [8, 9], [9, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_1309 : FcLB (evalCNF [[15], [1, 8], [8, 9], [9, 10]]) 5 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1308

theorem s_M8_rim_p_1310 : FcLB (evalCNF [[1, 8], [8, 9], [9, 10], [10, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_1311 : FcLB (evalCNF [[1, 8], [8, 9], [9, 10], [10, 15], [14, 15]]) 7 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_1309 s_M8_rim_p_1310

theorem s_M8_rim_p_1312 : FcLB (evalCNF [[1, 8], [8, 9], [9, 10], [14, 15], [10, 11, 15]]) 8 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1311

theorem s_M8_rim_p_1313 : FcLB (evalCNF [[1, 8], [9, 10], [14, 15], [8, 9, 17], [10, 11, 15]]) 9 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1312

theorem s_M8_rim_p_1314 : FcLB (evalCNF [[1, 8], [9, 10], [13, 14], [14, 15], [8, 9, 17], [10, 11, 15]]) 10 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1313

theorem s_M8_rim_p_1315 : FcLB (evalCNF [[8, 17], [11, 12]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_673

theorem s_M8_rim_p_1316 : FcLB (evalCNF [[13], [8, 17], [11, 12]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1315

theorem s_M8_rim_p_1317 : FcLB (evalCNF [[8, 17], [11, 12], [13, 14], [12, 13, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 14) (v2 := 8) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_1198 s_M8_rim_p_1197 s_M8_rim_p_1316 s_M8_rim_p_1244 s_M8_rim_p_1245

theorem s_M8_rim_p_1318 : FcLB (evalCNF [[1, 8], [8, 17], [11, 12], [13, 14], [12, 13, 17]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1317

theorem s_M8_rim_p_1319 : FcLB (evalCNF [[1, 8], [8, 17], [11, 12], [13, 14], [14, 15], [12, 13, 17]]) 9 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1318

theorem s_M8_rim_p_1320 : FcLB (evalCNF [[10], [1, 8], [8, 17], [11, 12], [13, 14], [14, 15], [12, 13, 17]]) 10 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1319

theorem s_M8_rim_p_1321 : FcLB (evalCNF [[9, 10], [10, 15], [14, 15]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_1322 : FcLB (evalCNF [[8], [9, 10], [10, 15], [14, 15]]) 5 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1321

theorem s_M8_rim_p_1323 : FcLB (evalCNF [[1, 8], [8, 9], [9, 10], [10, 15], [14, 15]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_1322 s_M8_rim_p_44

theorem s_M8_rim_p_1324 : FcLB (evalCNF [[1, 8], [9, 10], [10, 15], [14, 15], [8, 9, 17]]) 8 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1323

theorem s_M8_rim_p_1325 : FcLB (evalCNF [[1, 8], [9, 10], [10, 15], [13, 14], [14, 15], [8, 9, 17]]) 9 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1324

theorem s_M8_rim_p_1326 : FcLB (evalCNF [[12], [1, 8], [9, 10], [10, 15], [13, 14], [14, 15], [8, 9, 17]]) 10 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1325

theorem s_M8_rim_p_1327 : FcLB (evalCNF [[11, 12], [13, 14], [14, 15], [10, 11, 15], [12, 13, 17]]) 9 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1271

theorem s_M8_rim_p_1328 : FcLB (evalCNF [[9, 10], [11, 12], [13, 14], [14, 15], [10, 11, 15], [12, 13, 17]]) 10 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1327

theorem s_M8_rim_p_1329 : FcLB (evalCNF [[8], [9, 10], [11, 12], [13, 14], [14, 15], [10, 11, 15], [12, 13, 17]]) 11 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1328

set_option maxHeartbeats 4000000 in
theorem s_M8_rim_p_1330 : FcLB (evalCNF [[1, 8], [9, 10], [11, 12], [13, 14], [14, 15], [8, 9, 17], [10, 11, 15], [12, 13, 17]]) 14 :=
  have hn : isNormCNF [[1, 8], [9, 10], [11, 12], [13, 14], [14, 15], [8, 9, 17], [10, 11, 15], [12, 13, 17]] = true := rfl
  have hr0_1 : restrictCNF [[1, 8], [9, 10], [11, 12], [13, 14], [14, 15], [8, 9, 17], [10, 11, 15], [12, 13, 17]] 1 false = [[8], [9, 10], [11, 12], [13, 14], [14, 15], [10, 11, 15], [12, 13, 17]] := rfl
  have hn0_1 : isNormCNF [[8], [9, 10], [11, 12], [13, 14], [14, 15], [10, 11, 15], [12, 13, 17]] = true := rfl
  have hr1_1 : restrictCNF [[1, 8], [9, 10], [11, 12], [13, 14], [14, 15], [8, 9, 17], [10, 11, 15], [12, 13, 17]] 1 true = [[9, 10], [11, 12], [13, 14], [14, 15], [8, 9, 17], [10, 11, 15], [12, 13, 17]] := rfl
  have hr0_8 : restrictCNF [[1, 8], [9, 10], [11, 12], [13, 14], [14, 15], [8, 9, 17], [10, 11, 15], [12, 13, 17]] 8 false = [[1], [9, 10], [9, 17], [11, 12], [13, 14], [14, 15], [10, 11, 15], [12, 13, 17]] := rfl
  have hn0_8 : isNormCNF [[1], [9, 10], [9, 17], [11, 12], [13, 14], [14, 15], [10, 11, 15], [12, 13, 17]] = true := rfl
  have hr1_8 : restrictCNF [[1, 8], [9, 10], [11, 12], [13, 14], [14, 15], [8, 9, 17], [10, 11, 15], [12, 13, 17]] 8 true = [[9, 10], [11, 12], [13, 14], [14, 15], [10, 11, 15], [12, 13, 17]] := rfl
  have hn1_8 : isNormCNF [[9, 10], [11, 12], [13, 14], [14, 15], [10, 11, 15], [12, 13, 17]] = true := rfl
  have hr0_9 : restrictCNF [[1, 8], [9, 10], [11, 12], [13, 14], [14, 15], [8, 9, 17], [10, 11, 15], [12, 13, 17]] 9 false = [[10], [1, 8], [8, 17], [11, 12], [13, 14], [14, 15], [12, 13, 17]] := rfl
  have hn0_9 : isNormCNF [[10], [1, 8], [8, 17], [11, 12], [13, 14], [14, 15], [12, 13, 17]] = true := rfl
  have hr1_9 : restrictCNF [[1, 8], [9, 10], [11, 12], [13, 14], [14, 15], [8, 9, 17], [10, 11, 15], [12, 13, 17]] 9 true = [[1, 8], [11, 12], [13, 14], [14, 15], [10, 11, 15], [12, 13, 17]] := rfl
  have hn1_9 : isNormCNF [[1, 8], [11, 12], [13, 14], [14, 15], [10, 11, 15], [12, 13, 17]] = true := rfl
  have hr0_10 : restrictCNF [[1, 8], [9, 10], [11, 12], [13, 14], [14, 15], [8, 9, 17], [10, 11, 15], [12, 13, 17]] 10 false = [[9], [1, 8], [11, 12], [11, 15], [13, 14], [14, 15], [12, 13, 17]] := rfl
  have hn0_10 : isNormCNF [[9], [1, 8], [11, 12], [11, 15], [13, 14], [14, 15], [12, 13, 17]] = true := rfl
  have hr1_10 : restrictCNF [[1, 8], [9, 10], [11, 12], [13, 14], [14, 15], [8, 9, 17], [10, 11, 15], [12, 13, 17]] 10 true = [[1, 8], [11, 12], [13, 14], [14, 15], [8, 9, 17], [12, 13, 17]] := rfl
  have hn1_10 : isNormCNF [[1, 8], [11, 12], [13, 14], [14, 15], [8, 9, 17], [12, 13, 17]] = true := rfl
  have hr0_11 : restrictCNF [[1, 8], [9, 10], [11, 12], [13, 14], [14, 15], [8, 9, 17], [10, 11, 15], [12, 13, 17]] 11 false = [[12], [1, 8], [9, 10], [10, 15], [13, 14], [14, 15], [8, 9, 17]] := rfl
  have hn0_11 : isNormCNF [[12], [1, 8], [9, 10], [10, 15], [13, 14], [14, 15], [8, 9, 17]] = true := rfl
  have hr1_11 : restrictCNF [[1, 8], [9, 10], [11, 12], [13, 14], [14, 15], [8, 9, 17], [10, 11, 15], [12, 13, 17]] 11 true = [[1, 8], [9, 10], [13, 14], [14, 15], [8, 9, 17], [12, 13, 17]] := rfl
  have hn1_11 : isNormCNF [[1, 8], [9, 10], [13, 14], [14, 15], [8, 9, 17], [12, 13, 17]] = true := rfl
  have hr0_12 : restrictCNF [[1, 8], [9, 10], [11, 12], [13, 14], [14, 15], [8, 9, 17], [10, 11, 15], [12, 13, 17]] 12 false = [[11], [1, 8], [9, 10], [13, 14], [13, 17], [14, 15], [8, 9, 17]] := rfl
  have hn0_12 : isNormCNF [[11], [1, 8], [9, 10], [13, 14], [13, 17], [14, 15], [8, 9, 17]] = true := rfl
  have hr1_12 : restrictCNF [[1, 8], [9, 10], [11, 12], [13, 14], [14, 15], [8, 9, 17], [10, 11, 15], [12, 13, 17]] 12 true = [[1, 8], [9, 10], [13, 14], [14, 15], [8, 9, 17], [10, 11, 15]] := rfl
  have hn1_12 : isNormCNF [[1, 8], [9, 10], [13, 14], [14, 15], [8, 9, 17], [10, 11, 15]] = true := rfl
  have hr0_13 : restrictCNF [[1, 8], [9, 10], [11, 12], [13, 14], [14, 15], [8, 9, 17], [10, 11, 15], [12, 13, 17]] 13 false = [[14], [1, 8], [9, 10], [11, 12], [12, 17], [8, 9, 17], [10, 11, 15]] := rfl
  have hn0_13 : isNormCNF [[14], [1, 8], [9, 10], [11, 12], [12, 17], [8, 9, 17], [10, 11, 15]] = true := rfl
  have hr1_13 : restrictCNF [[1, 8], [9, 10], [11, 12], [13, 14], [14, 15], [8, 9, 17], [10, 11, 15], [12, 13, 17]] 13 true = [[1, 8], [9, 10], [11, 12], [14, 15], [8, 9, 17], [10, 11, 15]] := rfl
  have hn1_13 : isNormCNF [[1, 8], [9, 10], [11, 12], [14, 15], [8, 9, 17], [10, 11, 15]] = true := rfl
  have hr0_14 : restrictCNF [[1, 8], [9, 10], [11, 12], [13, 14], [14, 15], [8, 9, 17], [10, 11, 15], [12, 13, 17]] 14 false = [[13], [15], [1, 8], [9, 10], [11, 12], [8, 9, 17]] := rfl
  have hn0_14 : isNormCNF [[13], [15], [1, 8], [9, 10], [11, 12], [8, 9, 17]] = true := rfl
  have hr1_14 : restrictCNF [[1, 8], [9, 10], [11, 12], [13, 14], [14, 15], [8, 9, 17], [10, 11, 15], [12, 13, 17]] 14 true = [[1, 8], [9, 10], [11, 12], [8, 9, 17], [10, 11, 15], [12, 13, 17]] := rfl
  have hn1_14 : isNormCNF [[1, 8], [9, 10], [11, 12], [8, 9, 17], [10, 11, 15], [12, 13, 17]] = true := rfl
  have hr0_15 : restrictCNF [[1, 8], [9, 10], [11, 12], [13, 14], [14, 15], [8, 9, 17], [10, 11, 15], [12, 13, 17]] 15 false = [[14], [1, 8], [9, 10], [10, 11], [11, 12], [8, 9, 17], [12, 13, 17]] := rfl
  have hn0_15 : isNormCNF [[14], [1, 8], [9, 10], [10, 11], [11, 12], [8, 9, 17], [12, 13, 17]] = true := rfl
  have hr1_15 : restrictCNF [[1, 8], [9, 10], [11, 12], [13, 14], [14, 15], [8, 9, 17], [10, 11, 15], [12, 13, 17]] 15 true = [[1, 8], [9, 10], [11, 12], [13, 14], [8, 9, 17], [12, 13, 17]] := rfl
  have hn1_15 : isNormCNF [[1, 8], [9, 10], [11, 12], [13, 14], [8, 9, 17], [12, 13, 17]] = true := rfl
  have hr0_17 : restrictCNF [[1, 8], [9, 10], [11, 12], [13, 14], [14, 15], [8, 9, 17], [10, 11, 15], [12, 13, 17]] 17 false = [[1, 8], [8, 9], [9, 10], [11, 12], [12, 13], [13, 14], [14, 15], [10, 11, 15]] := rfl
  have hn0_17 : isNormCNF [[1, 8], [8, 9], [9, 10], [11, 12], [12, 13], [13, 14], [14, 15], [10, 11, 15]] = true := rfl
  have hr1_17 : restrictCNF [[1, 8], [9, 10], [11, 12], [13, 14], [14, 15], [8, 9, 17], [10, 11, 15], [12, 13, 17]] 17 true = [[1, 8], [9, 10], [11, 12], [13, 14], [14, 15], [10, 11, 15]] := rfl
  have hn1_17 : isNormCNF [[1, 8], [9, 10], [11, 12], [13, 14], [14, 15], [10, 11, 15]] = true := rfl
  cnf_first_gate (vs := [1, 8, 9, 10, 11, 12, 13, 14, 15, 17]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_1329) (fg_km4 hn hn0_1 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_1260) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_1301) (fg_km1_d1 hn hr1_1 rfl (le_of_ble rfl) s_M8_rim_p_1301)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_1329) (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_1329) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_1301) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_1301)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_1329) (fg_km1_d2 hn hn1_10 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_1329) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_1301) (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_1301)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_1329) (fg_km1_d2 hn hn1_11 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_1329) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_1301) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_1301)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1329) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1329) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1301) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1301)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1329) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1329) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1301) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1301)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1329) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1329) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1301) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1301)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_1 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1329) (fg_km1_d2 hn hn1_15 hr0_1 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1329) (fg_km1_d2 hn hn0_15 hr1_1 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1301) (fg_km1_d2 hn hn1_15 hr1_1 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1301)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_1 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1329) (fg_km1_d2 hn hn1_17 hr0_1 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1329) (fg_km1_d2 hn hn0_17 hr1_1 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1301) (fg_km1_d2 hn hn1_17 hr1_1 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1301)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_1260) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_1260) (fg_km3 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_1260) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_1263)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_1111) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_1260) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_1111) (fg_km3 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_1260)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_1260) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_1260) (fg_km3 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_1260) (fg_km2_d2 hn hn1_8 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_1289)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1260) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1260) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1305) (fg_km3 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1260)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1260) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1260) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1304) (fg_km2_d2 hn hn1_8 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1299)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1260) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1260) (fg_km3 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1260) (fg_km2_d2 hn hn1_8 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1300)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1260) (fg_km1_d2 hn hn1_15 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1260) (fg_km2_d2 hn hn1_8 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1307) (fg_km2_d2 hn hn1_8 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1233)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1260) (fg_km1_d2 hn hn1_17 hr0_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1260) (fg_km2_d2 hn hn1_8 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1275) (fg_km3 hn hn1_17 hr0_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1260)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_1111) (fg_km6 hn hn0_9 hr0_9 hr1_10 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_1206 rfl (le_of_ble rfl) s_M8_rim_p_1111) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_1111) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_1263)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_1320 rfl (le_of_ble rfl) s_M8_rim_p_1263) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_1289) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_1263) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_1263)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1305) (fg_km5 hn hn1_12 hr0_9 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1320 rfl (le_of_ble rfl) s_M8_rim_p_1263) (fg_km1_d2 hn hn0_12 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1263) (fg_km1_d2 hn hn1_12 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1263)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1304) (fg_km2_d2 hn hn0_9 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1299) (fg_km1_d2 hn hn0_13 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1263) (fg_km1_d2 hn hn1_13 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1263)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1320 rfl (le_of_ble rfl) s_M8_rim_p_1263) (fg_km2_d2 hn hn0_9 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1300) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1263) (fg_km1_d2 hn hn1_14 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1263)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1307) (fg_km2_d2 hn hn0_9 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1233) (fg_km1_d2 hn hn0_15 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1263) (fg_km1_d2 hn hn1_15 hr1_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1263)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1275) (fg_km4 hn hn0_9 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1275) (fg_km2_d2 hn hn1_9 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1275) (fg_km1_d2 hn hn1_17 hr1_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1263)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_1111) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_1111) (fg_km5 hn hn0_11 hr1_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_1206 rfl (le_of_ble rfl) s_M8_rim_p_1111) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_1289)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1111) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1111) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1305) (fg_km5 hn hn1_12 hr1_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1206 rfl (le_of_ble rfl) s_M8_rim_p_1111)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1111) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1111) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1304) (fg_km2_d2 hn hn1_10 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1299)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1111) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1111) (fg_km5 hn hn0_14 hr1_10 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1206 rfl (le_of_ble rfl) s_M8_rim_p_1111) (fg_km2_d2 hn hn1_10 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1300)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1111) (fg_km1_d2 hn hn1_15 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1111) (fg_km2_d2 hn hn1_10 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1307) (fg_km2_d2 hn hn1_10 hr1_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1233)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1111) (fg_km1_d2 hn hn1_17 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1111) (fg_km2_d2 hn hn1_10 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1275) (fg_km4 hn hn1_10 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1275)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1305) (fg_km5 hn hn1_12 hr0_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1326 rfl (le_of_ble rfl) s_M8_rim_p_1289) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1289) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1289)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1304) (fg_km2_d2 hn hn0_11 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1299) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1289) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1289)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1326 rfl (le_of_ble rfl) s_M8_rim_p_1289) (fg_km2_d2 hn hn0_11 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1300) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1289) (fg_km1_d2 hn hn1_14 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1289)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1307) (fg_km2_d2 hn hn0_11 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1233) (fg_km2_d2 hn hn1_11 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1307) (fg_km2_d2 hn hn1_11 hr1_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1233)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1275) (fg_km4 hn hn0_11 hr0_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1275) (fg_km2_d2 hn hn1_11 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1275) (fg_km1_d2 hn hn1_17 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1289)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1304) (fg_km2_d2 hn hn0_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1299) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1304) (fg_km2_d2 hn hn1_12 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1299)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1305) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1305) (fg_km5 hn hn0_14 hr1_12 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1314 rfl (le_of_ble rfl) s_M8_rim_p_1305) (fg_km2_d2 hn hn1_12 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1300)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1307) (fg_km2_d2 hn hn0_12 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1233) (fg_km2_d2 hn hn1_12 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1307) (fg_km2_d2 hn hn1_12 hr1_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1233)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1275) (fg_km1_d2 hn hn1_17 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1305) (fg_km2_d2 hn hn1_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1275) (fg_km4 hn hn1_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1275)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1304) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1304) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1299) (fg_km1_d2 hn hn1_14 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1299)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1307) (fg_km2_d2 hn hn0_13 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1233) (fg_km2_d2 hn hn1_13 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1307) (fg_km2_d2 hn hn1_13 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1233)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1275) (fg_km1_d2 hn hn1_17 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1304) (fg_km2_d2 hn hn1_13 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1275) (fg_km1_d2 hn hn1_17 hr1_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1299)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1307) (fg_km2_d2 hn hn0_14 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1233) (fg_km2_d2 hn hn1_14 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1307) (fg_km2_d2 hn hn1_14 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1233)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1275) (fg_km4 hn hn0_14 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1275) (fg_km2_d2 hn hn1_14 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1275) (fg_km1_d2 hn hn1_17 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1300)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1275) (fg_km1_d2 hn hn1_17 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1307) (fg_km2_d2 hn hn1_15 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1275) (fg_km1_d2 hn hn1_17 hr1_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1233)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rim_p_1331 : FcLB (evalCNF [[1, 8], [9, 10], [11, 12], [13, 14], [0, 14, 15], [8, 9, 17], [10, 11, 15], [12, 13, 17]]) 15 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1330

theorem s_M8_rim_p_1332 : FcLB (evalCNF [[1, 8], [9, 10], [11, 12], [0, 14, 15], [7, 13, 14], [8, 9, 17], [10, 11, 15], [12, 13, 17]]) 16 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1331

theorem s_M8_rim_p_1333 : FcLB (evalCNF [[9, 18], [12, 17], [8, 9, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_1334 : FcLB (evalCNF [[1, 8], [12, 17], [8, 9, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_1335 : FcLB (evalCNF [[17], [9, 18]]) 2 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1076

theorem s_M8_rim_p_1336 : FcLB (evalCNF [[9, 18], [12, 17]]) 3 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1335

theorem s_M8_rim_p_1337 : FcLB (evalCNF [[8], [9, 18], [12, 17]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1336

theorem s_M8_rim_p_1338 : FcLB (evalCNF [[17], [1, 8]]) 2 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1280

theorem s_M8_rim_p_1339 : FcLB (evalCNF [[1, 8], [12, 17]]) 3 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1338

theorem s_M8_rim_p_1340 : FcLB (evalCNF [[9], [1, 8], [12, 17]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1339

theorem s_M8_rim_p_1341 : FcLB (evalCNF [[9], [12, 17]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1049

theorem s_M8_rim_p_1342 : FcLB (evalCNF [[8], [9], [12, 17]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1341

theorem s_M8_rim_p_1343 : FcLB (evalCNF [[1, 8], [9, 18], [12, 17], [8, 9, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 18) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_1333 s_M8_rim_p_1334 s_M8_rim_p_1337 s_M8_rim_p_1340 s_M8_rim_p_1342

theorem s_M8_rim_p_1344 : FcLB (evalCNF [[14], [1, 8], [9, 18], [12, 17], [8, 9, 17]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1343

theorem s_M8_rim_p_1345 : FcLB (evalCNF [[1, 8], [9, 18], [12, 17], [14, 18], [8, 9, 17]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1343

theorem s_M8_rim_p_1346 : FcLB (evalCNF [[1, 8], [9, 18], [12, 17], [14, 15], [14, 18], [8, 9, 17]]) 10 :=
  cnf_split2 (v := 15) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_1344 s_M8_rim_p_1345

theorem s_M8_rim_p_1347 : FcLB (evalCNF [[1, 8], [12, 17], [14, 15], [14, 18], [8, 9, 17], [9, 10, 18]]) 11 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1346

theorem s_M8_rim_p_1348 : FcLB (evalCNF [[1, 8], [13, 17], [8, 9, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_1349 : FcLB (evalCNF [[1, 8], [13, 17]]) 3 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1041

theorem s_M8_rim_p_1350 : FcLB (evalCNF [[9], [1, 8], [13, 17]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1349

theorem s_M8_rim_p_1351 : FcLB (evalCNF [[8], [9, 10]]) 2 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1291

theorem s_M8_rim_p_1352 : FcLB (evalCNF [[1, 8], [9, 10]]) 3 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1351

theorem s_M8_rim_p_1353 : FcLB (evalCNF [[17], [1, 8], [9, 10]]) 4 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1352

theorem s_M8_rim_p_1354 : FcLB (evalCNF [[1, 8], [9, 10], [13, 17], [8, 9, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 10) (v2 := 13) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_1348 s_M8_rim_p_1230 s_M8_rim_p_1350 s_M8_rim_p_1353 s_M8_rim_p_1056

theorem s_M8_rim_p_1355 : FcLB (evalCNF [[14], [1, 8], [9, 10], [13, 17], [8, 9, 17]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1354

theorem s_M8_rim_p_1356 : FcLB (evalCNF [[1, 8], [9, 10], [13, 14], [13, 17], [8, 9, 17]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1354

theorem s_M8_rim_p_1357 : FcLB (evalCNF [[1, 8], [9, 10], [13, 14], [13, 17], [14, 15], [8, 9, 17]]) 10 :=
  cnf_split2 (v := 15) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_1355 s_M8_rim_p_1356

theorem s_M8_rim_p_1358 : FcLB (evalCNF [[1, 8], [9, 10], [13, 14], [14, 15], [8, 9, 17], [12, 13, 17]]) 11 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1357

theorem s_M8_rim_p_1359 : FcLB (evalCNF [[13, 17], [14, 15], [13, 14, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_1360 : FcLB (evalCNF [[13, 17], [14, 15]]) 3 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1081

theorem s_M8_rim_p_1361 : FcLB (evalCNF [[18], [13, 17], [14, 15]]) 4 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1360

theorem s_M8_rim_p_1362 : FcLB (evalCNF [[10, 18], [13, 17], [14, 15], [13, 14, 18]]) 7 :=
  cnf_f1_pair_cc (v1 := 10) (v2 := 17) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_1359 s_M8_rim_p_1168 s_M8_rim_p_1361 s_M8_rim_p_1175 s_M8_rim_p_1176

theorem s_M8_rim_p_1363 : FcLB (evalCNF [[8], [10, 18], [13, 17], [14, 15], [13, 14, 18]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1362

theorem s_M8_rim_p_1364 : FcLB (evalCNF [[8, 17], [10, 18], [13, 17], [14, 15], [13, 14, 18]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1362

theorem s_M8_rim_p_1365 : FcLB (evalCNF [[1, 8], [8, 17], [10, 18], [13, 17], [14, 15], [13, 14, 18]]) 10 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_1363 s_M8_rim_p_1364

theorem s_M8_rim_p_1366 : FcLB (evalCNF [[1, 8], [8, 17], [10, 18], [14, 15], [12, 13, 17], [13, 14, 18]]) 11 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1365

theorem s_M8_rim_p_1367 : FcLB (evalCNF [[9, 18], [14, 15], [13, 14, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_1368 : FcLB (evalCNF [[14], [9, 18]]) 2 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1036

theorem s_M8_rim_p_1369 : FcLB (evalCNF [[9, 18], [14, 15]]) 3 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1368

theorem s_M8_rim_p_1370 : FcLB (evalCNF [[13], [9, 18], [14, 15]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1369

theorem s_M8_rim_p_1371 : FcLB (evalCNF [[14], [12, 13]]) 2 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_857

theorem s_M8_rim_p_1372 : FcLB (evalCNF [[12, 13], [14, 15]]) 3 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1371

theorem s_M8_rim_p_1373 : FcLB (evalCNF [[18], [12, 13], [14, 15]]) 4 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1372

theorem s_M8_rim_p_1374 : FcLB (evalCNF [[18], [14, 15]]) 2 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1017

theorem s_M8_rim_p_1375 : FcLB (evalCNF [[13], [18], [14, 15]]) 3 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1374

theorem s_M8_rim_p_1376 : FcLB (evalCNF [[9, 18], [12, 13], [14, 15], [13, 14, 18]]) 7 :=
  cnf_f1_pair_cc (v1 := 12) (v2 := 9) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_1367 s_M8_rim_p_1167 s_M8_rim_p_1370 s_M8_rim_p_1373 s_M8_rim_p_1375

theorem s_M8_rim_p_1377 : FcLB (evalCNF [[8], [9, 18], [12, 13], [14, 15], [13, 14, 18]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1376

theorem s_M8_rim_p_1378 : FcLB (evalCNF [[8, 9], [9, 18], [12, 13], [14, 15], [13, 14, 18]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1376

theorem s_M8_rim_p_1379 : FcLB (evalCNF [[1, 8], [8, 9], [9, 18], [12, 13], [14, 15], [13, 14, 18]]) 10 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_1377 s_M8_rim_p_1378

theorem s_M8_rim_p_1380 : FcLB (evalCNF [[1, 8], [8, 9], [12, 13], [14, 15], [9, 10, 18], [13, 14, 18]]) 11 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1379

theorem s_M8_rim_p_1381 : FcLB (evalCNF [[14], [10, 18]]) 2 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_543

theorem s_M8_rim_p_1382 : FcLB (evalCNF [[10, 18], [14, 15]]) 3 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1381

theorem s_M8_rim_p_1383 : FcLB (evalCNF [[13], [10, 18], [14, 15]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1382

theorem s_M8_rim_p_1384 : FcLB (evalCNF [[10, 18], [12, 13], [14, 15], [13, 14, 18]]) 7 :=
  cnf_f1_pair_cc (v1 := 12) (v2 := 10) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_1168 s_M8_rim_p_1167 s_M8_rim_p_1383 s_M8_rim_p_1373 s_M8_rim_p_1375

theorem s_M8_rim_p_1385 : FcLB (evalCNF [[10, 18], [14, 15], [12, 13, 17], [13, 14, 18]]) 8 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1384

theorem s_M8_rim_p_1386 : FcLB (evalCNF [[14, 15], [9, 10, 18], [12, 13, 17], [13, 14, 18]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1385

theorem s_M8_rim_p_1387 : FcLB (evalCNF [[9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]]) 8 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_599

theorem s_M8_rim_p_1388 : FcLB (evalCNF [[9, 17], [14, 15], [9, 10, 18], [12, 13, 17], [13, 14, 18]]) 9 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1387

theorem s_M8_rim_p_1389 : FcLB (evalCNF [[1], [9, 17], [14, 15], [9, 10, 18], [12, 13, 17], [13, 14, 18]]) 10 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1388

theorem s_M8_rim_p_1390 : FcLB (evalCNF [[1, 8], [8, 17], [13, 17]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_1391 : FcLB (evalCNF [[14], [1, 8], [8, 17], [13, 17]]) 5 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1390

theorem s_M8_rim_p_1392 : FcLB (evalCNF [[1, 8], [8, 17], [13, 14], [13, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_1393 : FcLB (evalCNF [[1, 8], [8, 17], [13, 14], [13, 17], [14, 15]]) 7 :=
  cnf_split2 (v := 15) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_1391 s_M8_rim_p_1392

theorem s_M8_rim_p_1394 : FcLB (evalCNF [[1, 8], [8, 17], [13, 17], [14, 15], [13, 14, 18]]) 8 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1393

theorem s_M8_rim_p_1395 : FcLB (evalCNF [[1, 8], [13, 17], [14, 15], [8, 9, 17], [13, 14, 18]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1394

theorem s_M8_rim_p_1396 : FcLB (evalCNF [[1, 8], [14, 15], [8, 9, 17], [12, 13, 17], [13, 14, 18]]) 10 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1395

theorem s_M8_rim_p_1397 : FcLB (evalCNF [[9, 18], [14, 15], [8, 9, 17], [12, 13, 17], [13, 14, 18]]) 10 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1084

theorem s_M8_rim_p_1398 : FcLB (evalCNF [[14, 15], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]]) 11 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1397

theorem s_M8_rim_p_1399 : FcLB (evalCNF [[8], [9, 18], [14, 15], [14, 18]]) 5 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_947

theorem s_M8_rim_p_1400 : FcLB (evalCNF [[8, 9], [9, 18], [14, 15], [14, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_1401 : FcLB (evalCNF [[1, 8], [8, 9], [9, 18], [14, 15], [14, 18]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_1399 s_M8_rim_p_1400

theorem s_M8_rim_p_1402 : FcLB (evalCNF [[1, 8], [9, 18], [14, 15], [14, 18], [8, 9, 17]]) 8 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1401

theorem s_M8_rim_p_1403 : FcLB (evalCNF [[1, 8], [9, 18], [14, 15], [8, 9, 17], [13, 14, 18]]) 9 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1402

theorem s_M8_rim_p_1404 : FcLB (evalCNF [[1, 8], [14, 15], [8, 9, 17], [9, 10, 18], [13, 14, 18]]) 10 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1403

theorem s_M8_rim_p_1405 : FcLB (evalCNF [[1, 8], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]]) 11 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1045

theorem s_M8_rim_p_1406 : FcLB (evalCNF [[13, 18], [8, 9, 17], [9, 10, 18], [12, 13, 17]]) 8 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_819

theorem s_M8_rim_p_1407 : FcLB (evalCNF [[1, 8], [13, 18], [8, 9, 17], [9, 10, 18], [12, 13, 17]]) 9 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1406

theorem s_M8_rim_p_1408 : FcLB (evalCNF [[15], [1, 8], [13, 18], [8, 9, 17], [9, 10, 18], [12, 13, 17]]) 10 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1407

theorem s_M8_rim_p_1409 : FcLB (evalCNF [[1, 8], [9, 18]]) 3 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1123

theorem s_M8_rim_p_1410 : FcLB (evalCNF [[17], [1, 8], [9, 18]]) 4 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1409

theorem s_M8_rim_p_1411 : FcLB (evalCNF [[1, 8], [12, 17]]) 3 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_506

theorem s_M8_rim_p_1412 : FcLB (evalCNF [[9], [1, 8], [12, 17]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1411

theorem s_M8_rim_p_1413 : FcLB (evalCNF [[9], [17], [1, 8]]) 3 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1117

theorem s_M8_rim_p_1414 : FcLB (evalCNF [[1, 8], [9, 18], [12, 17], [8, 9, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 12) (v2 := 18) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_1048 s_M8_rim_p_1047 s_M8_rim_p_1410 s_M8_rim_p_1412 s_M8_rim_p_1413

theorem s_M8_rim_p_1415 : FcLB (evalCNF [[1, 8], [9, 18], [8, 9, 17], [12, 13, 17]]) 8 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1414

theorem s_M8_rim_p_1416 : FcLB (evalCNF [[1, 8], [8, 9, 17], [9, 10, 18], [12, 13, 17]]) 9 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1415

theorem s_M8_rim_p_1417 : FcLB (evalCNF [[14], [1, 8], [8, 9, 17], [9, 10, 18], [12, 13, 17]]) 10 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1416

theorem s_M8_rim_p_1418 : FcLB (evalCNF [[14], [9, 18]]) 2 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1076

theorem s_M8_rim_p_1419 : FcLB (evalCNF [[9, 18], [14, 15]]) 3 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1418

theorem s_M8_rim_p_1420 : FcLB (evalCNF [[13], [9, 18], [14, 15]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1419

theorem s_M8_rim_p_1421 : FcLB (evalCNF [[9, 18], [13, 17], [14, 15], [13, 14, 18]]) 7 :=
  cnf_f1_pair_cc (v1 := 9) (v2 := 17) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_1359 s_M8_rim_p_1367 s_M8_rim_p_1361 s_M8_rim_p_1420 s_M8_rim_p_1176

theorem s_M8_rim_p_1422 : FcLB (evalCNF [[13, 17], [14, 15], [9, 10, 18], [13, 14, 18]]) 8 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1421

theorem s_M8_rim_p_1423 : FcLB (evalCNF [[14, 15], [9, 10, 18], [12, 13, 17], [13, 14, 18]]) 9 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1422

theorem s_M8_rim_p_1424 : FcLB (evalCNF [[8], [14, 15], [9, 10, 18], [12, 13, 17], [13, 14, 18]]) 10 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1423

theorem s_M8_rim_p_1425 : FcLB (evalCNF [[9, 17], [9, 18], [13, 17]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_1426 : FcLB (evalCNF [[14], [9, 17], [9, 18], [13, 17]]) 5 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1425

theorem s_M8_rim_p_1427 : FcLB (evalCNF [[9, 17], [9, 18], [13, 17], [14, 15], [13, 14, 18]]) 7 :=
  cnf_split2 (v := 15) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_1426 s_M8_rim_p_388

theorem s_M8_rim_p_1428 : FcLB (evalCNF [[9, 18], [14, 15], [13, 14, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_1429 : FcLB (evalCNF [[9, 18], [14, 15]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1374

theorem s_M8_rim_p_1430 : FcLB (evalCNF [[13], [9, 18], [14, 15]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1429

theorem s_M8_rim_p_1431 : FcLB (evalCNF [[18], [13, 17]]) 2 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1040

theorem s_M8_rim_p_1432 : FcLB (evalCNF [[9, 18], [13, 17]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1431

theorem s_M8_rim_p_1433 : FcLB (evalCNF [[14], [9, 18], [13, 17]]) 4 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1432

theorem s_M8_rim_p_1434 : FcLB (evalCNF [[13], [14], [9, 18]]) 3 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1368

theorem s_M8_rim_p_1435 : FcLB (evalCNF [[9, 18], [13, 17], [14, 15], [13, 14, 18]]) 7 :=
  cnf_f1_pair_cc (v1 := 17) (v2 := 15) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_1428 s_M8_rim_p_362 s_M8_rim_p_1430 s_M8_rim_p_1433 s_M8_rim_p_1434

theorem s_M8_rim_p_1436 : FcLB (evalCNF [[9, 18], [13, 17], [14, 15], [8, 9, 17], [13, 14, 18]]) 9 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_1427 s_M8_rim_p_1435

theorem s_M8_rim_p_1437 : FcLB (evalCNF [[13, 17], [14, 15], [8, 9, 17], [9, 10, 18], [13, 14, 18]]) 10 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1436

theorem s_M8_rim_p_1438 : FcLB (evalCNF [[1, 8], [13, 17], [14, 15], [8, 9, 17], [9, 10, 18], [13, 14, 18]]) 11 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1437

theorem s_M8_rim_p_1439 : FcLB (evalCNF [[1, 8], [13, 17], [8, 9, 17], [9, 10, 18]]) 8 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1354

theorem s_M8_rim_p_1440 : FcLB (evalCNF [[1, 8], [8, 9, 17], [9, 10, 18], [12, 13, 17]]) 9 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1439

set_option maxHeartbeats 4000000 in
theorem s_M8_rim_p_1441 : FcLB (evalCNF [[1, 8], [14, 15], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]]) 13 :=
  have hn : isNormCNF [[1, 8], [14, 15], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] = true := rfl
  have hr0_1 : restrictCNF [[1, 8], [14, 15], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 1 false = [[8], [14, 15], [9, 10, 18], [12, 13, 17], [13, 14, 18]] := rfl
  have hn0_1 : isNormCNF [[8], [14, 15], [9, 10, 18], [12, 13, 17], [13, 14, 18]] = true := rfl
  have hr1_1 : restrictCNF [[1, 8], [14, 15], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 1 true = [[14, 15], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] := rfl
  have hr0_8 : restrictCNF [[1, 8], [14, 15], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 8 false = [[1], [9, 17], [14, 15], [9, 10, 18], [12, 13, 17], [13, 14, 18]] := rfl
  have hn0_8 : isNormCNF [[1], [9, 17], [14, 15], [9, 10, 18], [12, 13, 17], [13, 14, 18]] = true := rfl
  have hr1_8 : restrictCNF [[1, 8], [14, 15], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 8 true = [[14, 15], [9, 10, 18], [12, 13, 17], [13, 14, 18]] := rfl
  have hn1_8 : isNormCNF [[14, 15], [9, 10, 18], [12, 13, 17], [13, 14, 18]] = true := rfl
  have hr0_9 : restrictCNF [[1, 8], [14, 15], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 9 false = [[1, 8], [8, 17], [10, 18], [14, 15], [12, 13, 17], [13, 14, 18]] := rfl
  have hn0_9 : isNormCNF [[1, 8], [8, 17], [10, 18], [14, 15], [12, 13, 17], [13, 14, 18]] = true := rfl
  have hr1_9 : restrictCNF [[1, 8], [14, 15], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 9 true = [[1, 8], [14, 15], [12, 13, 17], [13, 14, 18]] := rfl
  have hn1_9 : isNormCNF [[1, 8], [14, 15], [12, 13, 17], [13, 14, 18]] = true := rfl
  have hr0_10 : restrictCNF [[1, 8], [14, 15], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 10 false = [[1, 8], [9, 18], [14, 15], [8, 9, 17], [12, 13, 17], [13, 14, 18]] := rfl
  have hn0_10 : isNormCNF [[1, 8], [9, 18], [14, 15], [8, 9, 17], [12, 13, 17], [13, 14, 18]] = true := rfl
  have hr1_10 : restrictCNF [[1, 8], [14, 15], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 10 true = [[1, 8], [14, 15], [8, 9, 17], [12, 13, 17], [13, 14, 18]] := rfl
  have hn1_10 : isNormCNF [[1, 8], [14, 15], [8, 9, 17], [12, 13, 17], [13, 14, 18]] = true := rfl
  have hr0_12 : restrictCNF [[1, 8], [14, 15], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 12 false = [[1, 8], [13, 17], [14, 15], [8, 9, 17], [9, 10, 18], [13, 14, 18]] := rfl
  have hn0_12 : isNormCNF [[1, 8], [13, 17], [14, 15], [8, 9, 17], [9, 10, 18], [13, 14, 18]] = true := rfl
  have hr1_12 : restrictCNF [[1, 8], [14, 15], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 12 true = [[1, 8], [14, 15], [8, 9, 17], [9, 10, 18], [13, 14, 18]] := rfl
  have hn1_12 : isNormCNF [[1, 8], [14, 15], [8, 9, 17], [9, 10, 18], [13, 14, 18]] = true := rfl
  have hr0_13 : restrictCNF [[1, 8], [14, 15], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 13 false = [[1, 8], [12, 17], [14, 15], [14, 18], [8, 9, 17], [9, 10, 18]] := rfl
  have hn0_13 : isNormCNF [[1, 8], [12, 17], [14, 15], [14, 18], [8, 9, 17], [9, 10, 18]] = true := rfl
  have hr1_13 : restrictCNF [[1, 8], [14, 15], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 13 true = [[1, 8], [14, 15], [8, 9, 17], [9, 10, 18]] := rfl
  have hn1_13 : isNormCNF [[1, 8], [14, 15], [8, 9, 17], [9, 10, 18]] = true := rfl
  have hr0_14 : restrictCNF [[1, 8], [14, 15], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 14 false = [[15], [1, 8], [13, 18], [8, 9, 17], [9, 10, 18], [12, 13, 17]] := rfl
  have hn0_14 : isNormCNF [[15], [1, 8], [13, 18], [8, 9, 17], [9, 10, 18], [12, 13, 17]] = true := rfl
  have hr1_14 : restrictCNF [[1, 8], [14, 15], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 14 true = [[1, 8], [8, 9, 17], [9, 10, 18], [12, 13, 17]] := rfl
  have hn1_14 : isNormCNF [[1, 8], [8, 9, 17], [9, 10, 18], [12, 13, 17]] = true := rfl
  have hr0_15 : restrictCNF [[1, 8], [14, 15], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 15 false = [[14], [1, 8], [8, 9, 17], [9, 10, 18], [12, 13, 17]] := rfl
  have hn0_15 : isNormCNF [[14], [1, 8], [8, 9, 17], [9, 10, 18], [12, 13, 17]] = true := rfl
  have hr1_15 : restrictCNF [[1, 8], [14, 15], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 15 true = [[1, 8], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] := rfl
  have hn1_15 : isNormCNF [[1, 8], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] = true := rfl
  have hr0_17 : restrictCNF [[1, 8], [14, 15], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 17 false = [[1, 8], [8, 9], [12, 13], [14, 15], [9, 10, 18], [13, 14, 18]] := rfl
  have hn0_17 : isNormCNF [[1, 8], [8, 9], [12, 13], [14, 15], [9, 10, 18], [13, 14, 18]] = true := rfl
  have hr1_17 : restrictCNF [[1, 8], [14, 15], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 17 true = [[1, 8], [14, 15], [9, 10, 18], [13, 14, 18]] := rfl
  have hn1_17 : isNormCNF [[1, 8], [14, 15], [9, 10, 18], [13, 14, 18]] = true := rfl
  have hr0_18 : restrictCNF [[1, 8], [14, 15], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 18 false = [[1, 8], [9, 10], [13, 14], [14, 15], [8, 9, 17], [12, 13, 17]] := rfl
  have hn0_18 : isNormCNF [[1, 8], [9, 10], [13, 14], [14, 15], [8, 9, 17], [12, 13, 17]] = true := rfl
  have hr1_18 : restrictCNF [[1, 8], [14, 15], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 18 true = [[1, 8], [14, 15], [8, 9, 17], [12, 13, 17]] := rfl
  have hn1_18 : isNormCNF [[1, 8], [14, 15], [8, 9, 17], [12, 13, 17]] = true := rfl
  cnf_first_gate (vs := [1, 8, 9, 10, 12, 13, 14, 15, 17, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_1424) (fg_km6 hn hn0_1 hr0_1 hr1_8 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_1386 rfl (le_of_ble rfl) s_M8_rim_p_1389) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_1398) (fg_km1_d1 hn hr1_1 rfl (le_of_ble rfl) s_M8_rim_p_1398)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_1424) (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_1424) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_1398) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_1398)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_1424) (fg_km1_d2 hn hn1_10 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_1424) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_1398) (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_1398)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1424) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1424) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1398) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1398)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1424) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1424) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1398) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1398)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1424) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1424) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1398) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1398)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_1 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1424) (fg_km1_d2 hn hn1_15 hr0_1 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1424) (fg_km1_d2 hn hn0_15 hr1_1 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1398) (fg_km1_d2 hn hn1_15 hr1_1 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1398)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_1 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1424) (fg_km1_d2 hn hn1_17 hr0_1 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1424) (fg_km1_d2 hn hn0_17 hr1_1 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1398) (fg_km1_d2 hn hn1_17 hr1_1 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1398)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_1 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1424) (fg_km1_d2 hn hn1_18 hr0_1 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1424) (fg_km1_d2 hn hn0_18 hr1_1 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1398) (fg_km1_d2 hn hn1_18 hr1_1 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1398)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_1366) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_1389) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_1366) (fg_km4 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_1366)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_1062) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_1396) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_1062) (fg_km2_d2 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_1396)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1438) (fg_km2_d2 hn hn0_8 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1404) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1438) (fg_km2_d2 hn hn1_8 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1404)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1347) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1389) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1347) (fg_km4 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1347)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1389) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1389) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1408) (fg_km5 hn hn1_14 hr1_8 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1386 rfl (le_of_ble rfl) s_M8_rim_p_1389)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1417) (fg_km2_d2 hn hn0_8 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1405) (fg_km2_d2 hn hn1_8 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1417) (fg_km2_d2 hn hn1_8 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1405)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1389) (fg_km1_d2 hn hn1_17 hr0_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1389) (fg_km2_d2 hn hn1_8 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1380) (fg_km4 hn hn1_8 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1380)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1358) (fg_km1_d2 hn hn1_18 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1389) (fg_km2_d2 hn hn1_8 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1358) (fg_km4 hn hn1_8 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1358)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_1062) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_1396) (fg_km2_d1 hn hr0_10 rfl (le_of_ble rfl) s_M8_rim_p_1062) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_1366)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1366) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1366) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1438) (fg_km2_d2 hn hn1_9 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1404)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1366) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1366) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1347) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1366)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1366) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1366) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1408) (fg_km3 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1366)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1366) (fg_km1_d2 hn hn1_15 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1366) (fg_km2_d2 hn hn1_9 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1417) (fg_km2_d2 hn hn1_9 hr1_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1405)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1366) (fg_km1_d2 hn hn1_17 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1366) (fg_km2_d2 hn hn1_9 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1380) (fg_km3 hn hn1_17 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1366)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1366) (fg_km1_d2 hn hn1_18 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1366) (fg_km2_d2 hn hn1_9 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1358) (fg_km3 hn hn1_18 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1366)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1062) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1062) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1396) (fg_km1_d2 hn hn1_12 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1396)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1062) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1062) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1396) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1396)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1062) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1062) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1396) (fg_km1_d2 hn hn1_14 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1396)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1062) (fg_km1_d2 hn hn1_15 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1062) (fg_km1_d2 hn hn0_15 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1396) (fg_km1_d2 hn hn1_15 hr1_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1396)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1062) (fg_km1_d2 hn hn1_17 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1062) (fg_km1_d2 hn hn0_17 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1396) (fg_km1_d2 hn hn1_17 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1396)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1062) (fg_km1_d1 hn hr0_10 rfl (le_of_ble rfl) s_M8_rim_p_1062) (fg_km1_d2 hn hn0_18 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1396) (fg_km4 hn hn1_10 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1358)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1347) (fg_km1_d1 hn hr0_12 rfl (le_of_ble rfl) s_M8_rim_p_1438) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1347) (fg_km4 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1347)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1438) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1438) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1404) (fg_km1_d2 hn hn1_14 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1404)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1417) (fg_km2_d2 hn hn0_12 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1405) (fg_km2_d2 hn hn1_12 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1417) (fg_km2_d2 hn hn1_12 hr1_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1405)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1438) (fg_km1_d1 hn hr0_12 rfl (le_of_ble rfl) s_M8_rim_p_1438) (fg_km1_d2 hn hn0_17 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1404) (fg_km4 hn hn1_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1380)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1358) (fg_km1_d2 hn hn1_18 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1438) (fg_km2_d2 hn hn1_12 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1358) (fg_km1_d2 hn hn1_18 hr1_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1404)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1347) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1347) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1408) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1347)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1347) (fg_km1_d2 hn hn1_15 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1347) (fg_km2_d2 hn hn1_13 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1417) (fg_km2_d2 hn hn1_13 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1405)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1347) (fg_km1_d2 hn hn1_17 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1347) (fg_km2_d2 hn hn1_13 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1380) (fg_km3 hn hn1_17 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1347)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1347) (fg_km1_d2 hn hn1_18 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1347) (fg_km2_d2 hn hn1_13 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1358) (fg_km3 hn hn1_18 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1347)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1417) (fg_km2_d2 hn hn0_14 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1405) (fg_km5 hn hn0_15 hr1_14 hr0_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1440 rfl (le_of_ble rfl) s_M8_rim_p_1408) (fg_km2_d1 hn hr1_15 rfl (le_of_ble rfl) s_M8_rim_p_1405)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1408) (fg_km1_d2 hn hn1_17 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1408) (fg_km2_d2 hn hn1_14 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1380) (fg_km4 hn hn1_14 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1380)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1358) (fg_km1_d2 hn hn1_18 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1408) (fg_km2_d2 hn hn1_14 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1358) (fg_km4 hn hn1_14 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1358)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1417) (fg_km1_d2 hn hn1_17 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1417) (fg_km1_d2 hn hn0_17 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1405) (fg_km1_d2 hn hn1_17 hr1_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1405)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1358) (fg_km1_d2 hn hn1_18 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1417) (fg_km2_d2 hn hn1_15 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1358) (fg_km1_d2 hn hn1_18 hr1_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1405)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_17 hr0_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1358) (fg_km1_d2 hn hn1_18 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1380) (fg_km2_d2 hn hn1_17 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1358) (fg_km4 hn hn1_17 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1358)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rim_p_1442 : FcLB (evalCNF [[1, 8], [14, 15], [8, 9, 17], [9, 10, 18], [12, 13, 17], [7, 13, 14, 18]]) 14 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1441

theorem s_M8_rim_p_1443 : FcLB (evalCNF [[1, 8], [0, 14, 15], [8, 9, 17], [9, 10, 18], [12, 13, 17], [7, 13, 14, 18]]) 15 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1442

theorem s_M8_rim_p_1444 : FcLB (evalCNF [[10, 18], [14, 15], [10, 11, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_1445 : FcLB (evalCNF [[10, 18], [14, 15], [10, 11, 15], [13, 14, 18]]) 7 :=
  cnf_split2 (v := 13) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_1161 s_M8_rim_p_1444

theorem s_M8_rim_p_1446 : FcLB (evalCNF [[11, 12], [14, 15]]) 3 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1186

theorem s_M8_rim_p_1447 : FcLB (evalCNF [[10], [11, 12], [14, 15]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1446

theorem s_M8_rim_p_1448 : FcLB (evalCNF [[10, 18], [11, 12]]) 3 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_782

theorem s_M8_rim_p_1449 : FcLB (evalCNF [[15], [10, 18], [11, 12]]) 4 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1448

theorem s_M8_rim_p_1450 : FcLB (evalCNF [[10], [15], [11, 12]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_553

theorem s_M8_rim_p_1451 : FcLB (evalCNF [[10, 18], [11, 12], [14, 15], [10, 11, 15]]) 7 :=
  cnf_f1_pair_cc (v1 := 18) (v2 := 14) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_1146 s_M8_rim_p_1145 s_M8_rim_p_1447 s_M8_rim_p_1449 s_M8_rim_p_1450

theorem s_M8_rim_p_1452 : FcLB (evalCNF [[12], [10, 18], [14, 15], [14, 18], [10, 11, 15]]) 6 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1140

theorem s_M8_rim_p_1453 : FcLB (evalCNF [[10, 11], [10, 18], [11, 12], [12, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_1454 : FcLB (evalCNF [[14], [10, 11], [10, 18], [11, 12], [12, 13]]) 6 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1453

theorem s_M8_rim_p_1455 : FcLB (evalCNF [[11, 12], [11, 15], [12, 13], [14, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_1456 : FcLB (evalCNF [[18], [11, 12], [11, 15], [12, 13], [14, 15]]) 6 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1455

theorem s_M8_rim_p_1457 : FcLB (evalCNF [[10, 18], [12, 13], [13, 14, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_1458 : FcLB (evalCNF [[10, 18], [14, 15], [13, 14, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_1459 : FcLB (evalCNF [[18], [12, 13]]) 2 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1169

theorem s_M8_rim_p_1460 : FcLB (evalCNF [[10, 18], [12, 13]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1459

theorem s_M8_rim_p_1461 : FcLB (evalCNF [[14], [10, 18], [12, 13]]) 4 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1460

theorem s_M8_rim_p_1462 : FcLB (evalCNF [[18], [14, 15]]) 2 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1185

theorem s_M8_rim_p_1463 : FcLB (evalCNF [[10, 18], [14, 15]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1462

theorem s_M8_rim_p_1464 : FcLB (evalCNF [[13], [10, 18], [14, 15]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1463

theorem s_M8_rim_p_1465 : FcLB (evalCNF [[13], [14], [10, 18]]) 3 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_544

theorem s_M8_rim_p_1466 : FcLB (evalCNF [[10, 18], [12, 13], [14, 15], [13, 14, 18]]) 7 :=
  cnf_f1_pair_cc (v1 := 15) (v2 := 12) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_1457 s_M8_rim_p_1458 s_M8_rim_p_1461 s_M8_rim_p_1464 s_M8_rim_p_1465

theorem s_M8_rim_p_1467 : FcLB (evalCNF [[12], [10, 15], [10, 18], [14, 15], [13, 14, 18]]) 6 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_241

theorem s_M8_rim_p_1468 : FcLB (evalCNF [[10, 18], [11, 12], [12, 13], [14, 15], [10, 11, 15], [13, 14, 18]]) 9 :=
  have hn : isNormCNF [[10, 18], [11, 12], [12, 13], [14, 15], [10, 11, 15], [13, 14, 18]] = true := rfl
  have hr0_10 : restrictCNF [[10, 18], [11, 12], [12, 13], [14, 15], [10, 11, 15], [13, 14, 18]] 10 false = [[18], [11, 12], [11, 15], [12, 13], [14, 15]] := rfl
  have hr1_10 : restrictCNF [[10, 18], [11, 12], [12, 13], [14, 15], [10, 11, 15], [13, 14, 18]] 10 true = [[11, 12], [12, 13], [14, 15], [13, 14, 18]] := rfl
  have hr0_11 : restrictCNF [[10, 18], [11, 12], [12, 13], [14, 15], [10, 11, 15], [13, 14, 18]] 11 false = [[12], [10, 15], [10, 18], [14, 15], [13, 14, 18]] := rfl
  have hn0_11 : isNormCNF [[12], [10, 15], [10, 18], [14, 15], [13, 14, 18]] = true := rfl
  have hr1_11 : restrictCNF [[10, 18], [11, 12], [12, 13], [14, 15], [10, 11, 15], [13, 14, 18]] 11 true = [[10, 18], [12, 13], [14, 15], [13, 14, 18]] := rfl
  have hn1_11 : isNormCNF [[10, 18], [12, 13], [14, 15], [13, 14, 18]] = true := rfl
  have hr0_12 : restrictCNF [[10, 18], [11, 12], [12, 13], [14, 15], [10, 11, 15], [13, 14, 18]] 12 false = [[11], [13], [10, 18], [14, 15]] := rfl
  have hn0_12 : isNormCNF [[11], [13], [10, 18], [14, 15]] = true := rfl
  have hr1_12 : restrictCNF [[10, 18], [11, 12], [12, 13], [14, 15], [10, 11, 15], [13, 14, 18]] 12 true = [[10, 18], [14, 15], [10, 11, 15], [13, 14, 18]] := rfl
  have hn1_12 : isNormCNF [[10, 18], [14, 15], [10, 11, 15], [13, 14, 18]] = true := rfl
  have hr0_13 : restrictCNF [[10, 18], [11, 12], [12, 13], [14, 15], [10, 11, 15], [13, 14, 18]] 13 false = [[12], [10, 18], [14, 15], [14, 18], [10, 11, 15]] := rfl
  have hn0_13 : isNormCNF [[12], [10, 18], [14, 15], [14, 18], [10, 11, 15]] = true := rfl
  have hr1_13 : restrictCNF [[10, 18], [11, 12], [12, 13], [14, 15], [10, 11, 15], [13, 14, 18]] 13 true = [[10, 18], [11, 12], [14, 15], [10, 11, 15]] := rfl
  have hn1_13 : isNormCNF [[10, 18], [11, 12], [14, 15], [10, 11, 15]] = true := rfl
  have hr0_14 : restrictCNF [[10, 18], [11, 12], [12, 13], [14, 15], [10, 11, 15], [13, 14, 18]] 14 false = [[15], [10, 18], [11, 12], [12, 13], [13, 18]] := rfl
  have hn0_14 : isNormCNF [[15], [10, 18], [11, 12], [12, 13], [13, 18]] = true := rfl
  have hr1_14 : restrictCNF [[10, 18], [11, 12], [12, 13], [14, 15], [10, 11, 15], [13, 14, 18]] 14 true = [[10, 18], [11, 12], [12, 13], [10, 11, 15]] := rfl
  have hn1_14 : isNormCNF [[10, 18], [11, 12], [12, 13], [10, 11, 15]] = true := rfl
  have hr0_15 : restrictCNF [[10, 18], [11, 12], [12, 13], [14, 15], [10, 11, 15], [13, 14, 18]] 15 false = [[14], [10, 11], [10, 18], [11, 12], [12, 13]] := rfl
  have hn0_15 : isNormCNF [[14], [10, 11], [10, 18], [11, 12], [12, 13]] = true := rfl
  have hr1_15 : restrictCNF [[10, 18], [11, 12], [12, 13], [14, 15], [10, 11, 15], [13, 14, 18]] 15 true = [[10, 18], [11, 12], [12, 13], [13, 14, 18]] := rfl
  have hn1_15 : isNormCNF [[10, 18], [11, 12], [12, 13], [13, 14, 18]] = true := rfl
  have hr0_18 : restrictCNF [[10, 18], [11, 12], [12, 13], [14, 15], [10, 11, 15], [13, 14, 18]] 18 false = [[10], [11, 12], [12, 13], [13, 14], [14, 15]] := rfl
  have hn0_18 : isNormCNF [[10], [11, 12], [12, 13], [13, 14], [14, 15]] = true := rfl
  have hr1_18 : restrictCNF [[10, 18], [11, 12], [12, 13], [14, 15], [10, 11, 15], [13, 14, 18]] 18 true = [[11, 12], [12, 13], [14, 15], [10, 11, 15]] := rfl
  have hn1_18 : isNormCNF [[11, 12], [12, 13], [14, 15], [10, 11, 15]] = true := rfl
  cnf_first_gate (vs := [10, 11, 12, 13, 14, 15, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_1456) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_1456) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_1156) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_1156)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1456) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1456) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1156) (fg_km1_d2 hn hn1_12 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1156)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1456) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1456) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1156) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1156)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1456) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1456) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1156) (fg_km1_d2 hn hn1_14 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1156)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1456) (fg_km1_d2 hn hn1_15 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1456) (fg_km1_d2 hn hn0_15 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1156) (fg_km1_d2 hn hn1_15 hr1_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1156)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1456) (fg_km1_d2 hn hn1_18 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1456) (fg_km1_d2 hn hn0_18 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1156) (fg_km1_d2 hn hn1_18 hr1_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1156)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1467) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1445) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1466) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1445)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1452) (fg_km2_d2 hn hn0_11 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1451) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1452) (fg_km2_d2 hn hn1_11 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1451)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1160) (fg_km2_d2 hn hn0_11 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1139) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1160) (fg_km2_d2 hn hn1_11 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1139)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1454) (fg_km2_d2 hn hn0_11 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1144) (fg_km2_d2 hn hn1_11 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1454) (fg_km2_d2 hn hn1_11 hr1_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1144)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1158) (fg_km2_d2 hn hn0_11 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1143) (fg_km2_d2 hn hn1_11 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1158) (fg_km2_d2 hn hn1_11 hr1_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1143)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1452) (fg_km2_d2 hn hn0_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1451) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1445) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1445)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1160) (fg_km2_d2 hn hn0_12 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1139) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1445) (fg_km1_d2 hn hn1_14 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1445)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1454) (fg_km2_d2 hn hn0_12 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1144) (fg_km1_d2 hn hn0_15 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1445) (fg_km1_d2 hn hn1_15 hr1_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1445)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1158) (fg_km2_d2 hn hn0_12 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1143) (fg_km1_d2 hn hn0_18 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1445) (fg_km1_d2 hn hn1_18 hr1_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1445)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1160) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1139) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1160) (fg_km2_d2 hn hn1_13 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1139)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1454) (fg_km2_d2 hn hn0_13 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1144) (fg_km2_d2 hn hn1_13 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1454) (fg_km2_d2 hn hn1_13 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1144)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1158) (fg_km2_d2 hn hn0_13 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1143) (fg_km2_d2 hn hn1_13 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1158) (fg_km2_d2 hn hn1_13 hr1_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1143)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1160) (fg_km1_d2 hn hn1_15 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1160) (fg_km1_d2 hn hn0_15 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1139) (fg_km1_d2 hn hn1_15 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1139)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1160) (fg_km1_d2 hn hn1_18 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1160) (fg_km1_d2 hn hn0_18 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1139) (fg_km1_d2 hn hn1_18 hr1_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1139)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1158) (fg_km2_d2 hn hn0_15 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1143) (fg_km2_d2 hn hn1_15 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1158) (fg_km2_d2 hn hn1_15 hr1_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1143)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rim_p_1469 : FcLB (evalCNF [[10, 18], [14, 15], [14, 18]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_1470 : FcLB (evalCNF [[11], [10, 18], [14, 15], [14, 18]]) 5 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1469

theorem s_M8_rim_p_1471 : FcLB (evalCNF [[10, 18], [11, 12], [14, 15], [14, 18], [10, 11, 15]]) 7 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_1470 s_M8_rim_p_1140

theorem s_M8_rim_p_1472 : FcLB (evalCNF [[11, 12], [14, 15], [10, 11, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_1473 : FcLB (evalCNF [[11, 12], [14, 15]]) 3 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_553

theorem s_M8_rim_p_1474 : FcLB (evalCNF [[10], [11, 12], [14, 15]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1473

theorem s_M8_rim_p_1475 : FcLB (evalCNF [[10, 18], [14, 15]]) 3 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_556

theorem s_M8_rim_p_1476 : FcLB (evalCNF [[11], [10, 18], [14, 15]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1475

theorem s_M8_rim_p_1477 : FcLB (evalCNF [[10], [11], [14, 15]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1186

theorem s_M8_rim_p_1478 : FcLB (evalCNF [[10, 18], [11, 12], [14, 15], [10, 11, 15]]) 7 :=
  cnf_f1_pair_cc (v1 := 18) (v2 := 12) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_1472 s_M8_rim_p_1444 s_M8_rim_p_1474 s_M8_rim_p_1476 s_M8_rim_p_1477

theorem s_M8_rim_p_1479 : FcLB (evalCNF [[10, 18], [11, 12], [14, 15], [10, 11, 15], [13, 14, 18]]) 9 :=
  cnf_split2 (v := 13) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_1471 s_M8_rim_p_1478

theorem s_M8_rim_p_1480 : FcLB (evalCNF [[10, 18], [11, 12], [14, 15], [10, 11, 15], [12, 13, 17], [13, 14, 18]]) 11 :=
  cnf_split2 (v := 17) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_1468 s_M8_rim_p_1479

theorem s_M8_rim_p_1481 : FcLB (evalCNF [[8], [10, 18], [11, 12], [14, 15], [10, 11, 15], [12, 13, 17], [13, 14, 18]]) 12 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1480

theorem s_M8_rim_p_1482 : FcLB (evalCNF [[8, 17], [10, 18], [11, 12], [14, 15], [10, 11, 15], [12, 13, 17], [13, 14, 18]]) 12 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1480

theorem s_M8_rim_p_1483 : FcLB (evalCNF [[1, 8], [8, 17], [10, 18], [11, 12], [14, 15], [10, 11, 15], [12, 13, 17], [13, 14, 18]]) 14 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_1481 s_M8_rim_p_1482

theorem s_M8_rim_p_1484 : FcLB (evalCNF [[1, 8], [8, 17], [10, 18], [11, 12], [14, 15], [10, 11, 15], [12, 13, 17], [7, 13, 14, 18]]) 15 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1483

theorem s_M8_rim_p_1485 : FcLB (evalCNF [[1, 8], [8, 17], [10, 18], [11, 12], [0, 14, 15], [10, 11, 15], [12, 13, 17], [7, 13, 14, 18]]) 16 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1484

theorem s_M8_rim_p_1486 : FcLB (evalCNF [[0, 14], [1, 8], [9, 10], [13, 14], [13, 17], [8, 9, 17]]) 10 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_1286 s_M8_rim_p_1287

theorem s_M8_rim_p_1487 : FcLB (evalCNF [[0, 14], [1, 8], [9, 10], [13, 14], [8, 9, 17], [12, 13, 17]]) 11 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1486

theorem s_M8_rim_p_1488 : FcLB (evalCNF [[14], [1, 8], [9, 18], [12, 17], [8, 9, 17]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1414

theorem s_M8_rim_p_1489 : FcLB (evalCNF [[1, 8], [9, 18], [12, 17], [14, 18], [8, 9, 17]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1414

theorem s_M8_rim_p_1490 : FcLB (evalCNF [[0, 14], [1, 8], [9, 18], [12, 17], [14, 18], [8, 9, 17]]) 10 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_1488 s_M8_rim_p_1489

theorem s_M8_rim_p_1491 : FcLB (evalCNF [[0, 14], [1, 8], [12, 17], [14, 18], [8, 9, 17], [9, 10, 18]]) 11 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1490

theorem s_M8_rim_p_1492 : FcLB (evalCNF [[0, 14], [9, 18], [13, 14, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_1493 : FcLB (evalCNF [[0, 14], [12, 13], [13, 14, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_1494 : FcLB (evalCNF [[0, 14], [9, 18]]) 3 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1368

theorem s_M8_rim_p_1495 : FcLB (evalCNF [[13], [0, 14], [9, 18]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1494

theorem s_M8_rim_p_1496 : FcLB (evalCNF [[0, 14], [12, 13]]) 3 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1371

theorem s_M8_rim_p_1497 : FcLB (evalCNF [[18], [0, 14], [12, 13]]) 4 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1496

theorem s_M8_rim_p_1498 : FcLB (evalCNF [[0, 14]]) 1 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_315

theorem s_M8_rim_p_1499 : FcLB (evalCNF [[18], [0, 14]]) 2 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1498

end FcKernel.Certs
