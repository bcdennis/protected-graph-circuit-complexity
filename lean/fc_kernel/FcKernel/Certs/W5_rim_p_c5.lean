import FcKernel.CertHelpers
import FcKernel.Certs.W5_rim_p_c0
import FcKernel.Certs.W5_rim_p_c1
import FcKernel.Certs.W5_rim_p_c2
import FcKernel.Certs.W5_rim_p_c3
import FcKernel.Certs.W5_rim_p_c4

namespace FcKernel.Certs

theorem s_W5_rim_p_1250 : FcLB (evalCNF [[5, 12], [7, 11], [10, 11, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_1251 : FcLB (evalCNF [[7, 11]]) 1 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_0

theorem s_W5_rim_p_1252 : FcLB (evalCNF [[12], [7, 11]]) 2 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1251

theorem s_W5_rim_p_1253 : FcLB (evalCNF [[5, 12], [7, 11]]) 3 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1252

theorem s_W5_rim_p_1254 : FcLB (evalCNF [[10], [5, 12], [7, 11]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1253

theorem s_W5_rim_p_1255 : FcLB (evalCNF [[3, 10], [5, 12], [7, 11], [10, 11, 12]]) 7 :=
  cnf_f1_pair_cc (v1 := 3) (v2 := 7) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_W5_rim_p_1250 s_W5_rim_p_1058 s_W5_rim_p_1254 s_W5_rim_p_1063 s_W5_rim_p_773

theorem s_W5_rim_p_1256 : FcLB (evalCNF [[2, 7], [3, 10], [5, 12], [7, 11], [10, 11, 12]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1255

theorem s_W5_rim_p_1257 : FcLB (evalCNF [[11, 12], [5, 12, 13], [7, 11, 13]]) 6 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_207

theorem s_W5_rim_p_1258 : FcLB (evalCNF [[2, 7], [11, 12], [5, 12, 13], [7, 11, 13]]) 7 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1257

theorem s_W5_rim_p_1259 : FcLB (evalCNF [[3], [2, 7], [11, 12], [5, 12, 13], [7, 11, 13]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1258

theorem s_W5_rim_p_1260 : FcLB (evalCNF [[5, 13], [10, 11], [7, 11, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_1261 : FcLB (evalCNF [[2, 7], [5, 13], [7, 11, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_1262 : FcLB (evalCNF [[7], [5, 13], [10, 11]]) 4 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_781

theorem s_W5_rim_p_1263 : FcLB (evalCNF [[13], [2, 7]]) 2 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1047

theorem s_W5_rim_p_1264 : FcLB (evalCNF [[2, 7], [5, 13]]) 3 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1263

theorem s_W5_rim_p_1265 : FcLB (evalCNF [[11], [2, 7], [5, 13]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1264

theorem s_W5_rim_p_1266 : FcLB (evalCNF [[7], [11], [5, 13]]) 3 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_786

theorem s_W5_rim_p_1267 : FcLB (evalCNF [[2, 7], [5, 13], [10, 11], [7, 11, 13]]) 7 :=
  cnf_f1_pair_cc (v1 := 2) (v2 := 10) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_W5_rim_p_1260 s_W5_rim_p_1261 s_W5_rim_p_1262 s_W5_rim_p_1265 s_W5_rim_p_1266

theorem s_W5_rim_p_1268 : FcLB (evalCNF [[2, 7], [3, 10], [5, 13], [10, 11], [7, 11, 13]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1267

theorem s_W5_rim_p_1269 : FcLB (evalCNF [[7], [3, 10], [10, 12], [12, 13]]) 5 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1068

theorem s_W5_rim_p_1270 : FcLB (evalCNF [[3, 10], [7, 13], [10, 12], [12, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_1271 : FcLB (evalCNF [[2, 7], [3, 10], [7, 13], [10, 12], [12, 13]]) 7 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W5_rim_p_1269 s_W5_rim_p_1270

theorem s_W5_rim_p_1272 : FcLB (evalCNF [[2, 7], [3, 10], [7, 13], [10, 12], [5, 12, 13]]) 8 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1271

theorem s_W5_rim_p_1273 : FcLB (evalCNF [[5, 12, 13], [7, 11, 13], [10, 11, 12]]) 7 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_796

theorem s_W5_rim_p_1274 : FcLB (evalCNF [[2, 7], [5, 12, 13], [7, 11, 13], [10, 11, 12]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1273

theorem s_W5_rim_p_1275 : FcLB (evalCNF [[11, 12], [5, 12, 13], [7, 11, 13]]) 6 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_799

theorem s_W5_rim_p_1276 : FcLB (evalCNF [[5, 12, 13], [7, 11, 13], [10, 11, 12]]) 7 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1275

theorem s_W5_rim_p_1277 : FcLB (evalCNF [[3, 10], [5, 12, 13], [7, 11, 13], [10, 11, 12]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1276

theorem s_W5_rim_p_1278 : FcLB (evalCNF [[2, 7], [3, 10], [7, 11, 13], [10, 11, 12]]) 7 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_1279 : FcLB (evalCNF [[2], [3, 10], [11, 13], [5, 12, 13], [10, 11, 12]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1075

theorem s_W5_rim_p_1280 : FcLB (evalCNF [[2, 7], [12, 13], [7, 11, 13], [10, 11, 12]]) 7 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_161

theorem s_W5_rim_p_1281 : FcLB (evalCNF [[2, 7], [3, 10], [12, 13], [7, 11, 13], [10, 11, 12]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1280

theorem s_W5_rim_p_1282 : FcLB (evalCNF [[7], [3, 10], [5, 12, 13], [10, 11, 12]]) 7 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1079

theorem s_W5_rim_p_1283 : FcLB (evalCNF [[2, 7], [12, 13], [7, 11, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_1284 : FcLB (evalCNF [[2, 7], [5, 12, 13], [7, 11, 13]]) 6 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1283

theorem s_W5_rim_p_1285 : FcLB (evalCNF [[10], [2, 7], [5, 12, 13], [7, 11, 13]]) 7 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1284

theorem s_W5_rim_p_1286 : FcLB (evalCNF [[2, 7], [3, 10], [5, 12, 13], [7, 11, 13], [10, 11, 12]]) 10 :=
  have hn : isNormCNF [[2, 7], [3, 10], [5, 12, 13], [7, 11, 13], [10, 11, 12]] = true := rfl
  have hr0_2 : restrictCNF [[2, 7], [3, 10], [5, 12, 13], [7, 11, 13], [10, 11, 12]] 2 false = [[7], [3, 10], [5, 12, 13], [10, 11, 12]] := rfl
  have hn0_2 : isNormCNF [[7], [3, 10], [5, 12, 13], [10, 11, 12]] = true := rfl
  have hr1_2 : restrictCNF [[2, 7], [3, 10], [5, 12, 13], [7, 11, 13], [10, 11, 12]] 2 true = [[3, 10], [5, 12, 13], [7, 11, 13], [10, 11, 12]] := rfl
  have hn1_2 : isNormCNF [[3, 10], [5, 12, 13], [7, 11, 13], [10, 11, 12]] = true := rfl
  have hr0_3 : restrictCNF [[2, 7], [3, 10], [5, 12, 13], [7, 11, 13], [10, 11, 12]] 3 false = [[10], [2, 7], [5, 12, 13], [7, 11, 13]] := rfl
  have hn0_3 : isNormCNF [[10], [2, 7], [5, 12, 13], [7, 11, 13]] = true := rfl
  have hr1_3 : restrictCNF [[2, 7], [3, 10], [5, 12, 13], [7, 11, 13], [10, 11, 12]] 3 true = [[2, 7], [5, 12, 13], [7, 11, 13], [10, 11, 12]] := rfl
  have hn1_3 : isNormCNF [[2, 7], [5, 12, 13], [7, 11, 13], [10, 11, 12]] = true := rfl
  have hr0_5 : restrictCNF [[2, 7], [3, 10], [5, 12, 13], [7, 11, 13], [10, 11, 12]] 5 false = [[2, 7], [3, 10], [12, 13], [7, 11, 13], [10, 11, 12]] := rfl
  have hn0_5 : isNormCNF [[2, 7], [3, 10], [12, 13], [7, 11, 13], [10, 11, 12]] = true := rfl
  have hr1_5 : restrictCNF [[2, 7], [3, 10], [5, 12, 13], [7, 11, 13], [10, 11, 12]] 5 true = [[2, 7], [3, 10], [7, 11, 13], [10, 11, 12]] := rfl
  have hn1_5 : isNormCNF [[2, 7], [3, 10], [7, 11, 13], [10, 11, 12]] = true := rfl
  have hr0_7 : restrictCNF [[2, 7], [3, 10], [5, 12, 13], [7, 11, 13], [10, 11, 12]] 7 false = [[2], [3, 10], [11, 13], [5, 12, 13], [10, 11, 12]] := rfl
  have hn0_7 : isNormCNF [[2], [3, 10], [11, 13], [5, 12, 13], [10, 11, 12]] = true := rfl
  have hr1_7 : restrictCNF [[2, 7], [3, 10], [5, 12, 13], [7, 11, 13], [10, 11, 12]] 7 true = [[3, 10], [5, 12, 13], [10, 11, 12]] := rfl
  have hn1_7 : isNormCNF [[3, 10], [5, 12, 13], [10, 11, 12]] = true := rfl
  have hr0_10 : restrictCNF [[2, 7], [3, 10], [5, 12, 13], [7, 11, 13], [10, 11, 12]] 10 false = [[3], [2, 7], [11, 12], [5, 12, 13], [7, 11, 13]] := rfl
  have hn0_10 : isNormCNF [[3], [2, 7], [11, 12], [5, 12, 13], [7, 11, 13]] = true := rfl
  have hr1_10 : restrictCNF [[2, 7], [3, 10], [5, 12, 13], [7, 11, 13], [10, 11, 12]] 10 true = [[2, 7], [5, 12, 13], [7, 11, 13]] := rfl
  have hn1_10 : isNormCNF [[2, 7], [5, 12, 13], [7, 11, 13]] = true := rfl
  have hr0_11 : restrictCNF [[2, 7], [3, 10], [5, 12, 13], [7, 11, 13], [10, 11, 12]] 11 false = [[2, 7], [3, 10], [7, 13], [10, 12], [5, 12, 13]] := rfl
  have hn0_11 : isNormCNF [[2, 7], [3, 10], [7, 13], [10, 12], [5, 12, 13]] = true := rfl
  have hr1_11 : restrictCNF [[2, 7], [3, 10], [5, 12, 13], [7, 11, 13], [10, 11, 12]] 11 true = [[2, 7], [3, 10], [5, 12, 13]] := rfl
  have hn1_11 : isNormCNF [[2, 7], [3, 10], [5, 12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[2, 7], [3, 10], [5, 12, 13], [7, 11, 13], [10, 11, 12]] 12 false = [[2, 7], [3, 10], [5, 13], [10, 11], [7, 11, 13]] := rfl
  have hn0_12 : isNormCNF [[2, 7], [3, 10], [5, 13], [10, 11], [7, 11, 13]] = true := rfl
  have hr1_12 : restrictCNF [[2, 7], [3, 10], [5, 12, 13], [7, 11, 13], [10, 11, 12]] 12 true = [[2, 7], [3, 10], [7, 11, 13]] := rfl
  have hn1_12 : isNormCNF [[2, 7], [3, 10], [7, 11, 13]] = true := rfl
  have hr0_13 : restrictCNF [[2, 7], [3, 10], [5, 12, 13], [7, 11, 13], [10, 11, 12]] 13 false = [[2, 7], [3, 10], [5, 12], [7, 11], [10, 11, 12]] := rfl
  have hr1_13 : restrictCNF [[2, 7], [3, 10], [5, 12, 13], [7, 11, 13], [10, 11, 12]] 13 true = [[2, 7], [3, 10], [10, 11, 12]] := rfl
  have hn1_13 : isNormCNF [[2, 7], [3, 10], [10, 11, 12]] = true := rfl
  cnf_first_gate (vs := [2, 3, 5, 7, 10, 11, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_W5_rim_p_1285) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_W5_rim_p_1274) (fg_km2_d2 hn hn1_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_W5_rim_p_1285) (fg_km2_d2 hn hn1_2 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_W5_rim_p_1274)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1282) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1282) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1277) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1277)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1282) (fg_km4 hn hn0_2 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1279) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1277) (fg_km1_d1 hn hr1_2 rfl (le_of_ble rfl) s_W5_rim_p_1277)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1282) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1282) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1277) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1277)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1272) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1282) (fg_km2_d2 hn hn1_2 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1272) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1277)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1268) (fg_km1_d2 hn hn1_12 hr0_2 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1282) (fg_km2_d2 hn hn1_2 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1268) (fg_km1_d2 hn hn1_12 hr1_2 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1277)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1256) (fg_km1_d2 hn hn1_13 hr0_2 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1282) (fg_km2_d2 hn hn1_2 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1256) (fg_km1_d2 hn hn1_13 hr1_2 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1277)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1285) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1285) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1274) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1274)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1285) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1285) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1274) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1274)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1285) (fg_km4 hn hn0_3 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1259) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1274) (fg_km1_d1 hn hr1_3 rfl (le_of_ble rfl) s_W5_rim_p_1274)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1285) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1285) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1274) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1274)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1285) (fg_km1_d2 hn hn1_12 hr0_3 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1285) (fg_km1_d2 hn hn0_12 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1274) (fg_km1_d2 hn hn1_12 hr1_3 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1274)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1256) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1285) (fg_km2_d2 hn hn1_3 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1256) (fg_km1_d2 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1274)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1279) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1281) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1279) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1278)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1259) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1281) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1259) (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1278)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1272) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1281) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1272) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1278)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1268) (fg_km1_d1 hn hr0_5 rfl (le_of_ble rfl) s_W5_rim_p_1281) (fg_km2_d2 hn hn1_5 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1268) (fg_km4 hn hn1_5 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1268)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1256) (fg_km1_d1 hn hr0_5 rfl (le_of_ble rfl) s_W5_rim_p_1281) (fg_km2_d2 hn hn1_5 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1256) (fg_km4 hn hn1_5 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1256)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1259) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1279) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1259) (fg_km4 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1259)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1272) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1279) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1272) (fg_km4 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1272)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1268) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1279) (fg_km2_d2 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1268) (fg_km4 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1268)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1256) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1279) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1256) (fg_km4 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1256)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1272) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1259) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1272) (fg_km4 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1272)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1268) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1259) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1268) (fg_km4 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1268)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1256) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1259) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1256) (fg_km4 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1256)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1272) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1272) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1268) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1272)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1256) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1272) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1256) (fg_km4 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1256)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1256) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1268) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1256) (fg_km4 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1256)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_W5_rim_p_1287 : FcLB (evalCNF [[1], [2, 7], [3, 10], [5, 12, 13], [7, 11, 13], [10, 11, 12]]) 11 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1286

theorem s_W5_rim_p_1288 : FcLB (evalCNF [[1, 6], [2, 7], [11, 12], [5, 12, 13], [6, 7, 11, 13]]) 10 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1212

theorem s_W5_rim_p_1289 : FcLB (evalCNF [[3], [1, 6], [2, 7], [11, 12], [5, 12, 13], [6, 7, 11, 13]]) 11 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1288

theorem s_W5_rim_p_1290 : FcLB (evalCNF [[1, 6], [10, 11], [6, 11, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_1291 : FcLB (evalCNF [[6], [10, 11]]) 2 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_174

theorem s_W5_rim_p_1292 : FcLB (evalCNF [[1, 6], [10, 11]]) 3 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1291

theorem s_W5_rim_p_1293 : FcLB (evalCNF [[13], [1, 6], [10, 11]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1292

theorem s_W5_rim_p_1294 : FcLB (evalCNF [[6], [5, 13]]) 2 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_573

theorem s_W5_rim_p_1295 : FcLB (evalCNF [[1, 6], [5, 13]]) 3 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1294

theorem s_W5_rim_p_1296 : FcLB (evalCNF [[11], [1, 6], [5, 13]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1295

theorem s_W5_rim_p_1297 : FcLB (evalCNF [[11], [1, 6]]) 2 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_268

theorem s_W5_rim_p_1298 : FcLB (evalCNF [[11], [13], [1, 6]]) 3 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1297

theorem s_W5_rim_p_1299 : FcLB (evalCNF [[1, 6], [5, 13], [10, 11], [6, 11, 13]]) 7 :=
  cnf_f1_pair_cc (v1 := 5) (v2 := 10) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_W5_rim_p_1290 s_W5_rim_p_567 s_W5_rim_p_1293 s_W5_rim_p_1296 s_W5_rim_p_1298

theorem s_W5_rim_p_1300 : FcLB (evalCNF [[2], [1, 6], [5, 13], [10, 11], [6, 11, 13]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1299

theorem s_W5_rim_p_1301 : FcLB (evalCNF [[2, 7], [10, 11], [7, 11, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_1302 : FcLB (evalCNF [[2, 7], [10, 11]]) 3 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_236

theorem s_W5_rim_p_1303 : FcLB (evalCNF [[13], [2, 7], [10, 11]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1302

theorem s_W5_rim_p_1304 : FcLB (evalCNF [[11], [2, 7], [5, 13]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1014

theorem s_W5_rim_p_1305 : FcLB (evalCNF [[11], [2, 7]]) 2 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1007

theorem s_W5_rim_p_1306 : FcLB (evalCNF [[11], [13], [2, 7]]) 3 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1305

theorem s_W5_rim_p_1307 : FcLB (evalCNF [[2, 7], [5, 13], [10, 11], [7, 11, 13]]) 7 :=
  cnf_f1_pair_cc (v1 := 5) (v2 := 10) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_W5_rim_p_1301 s_W5_rim_p_1023 s_W5_rim_p_1303 s_W5_rim_p_1304 s_W5_rim_p_1306

theorem s_W5_rim_p_1308 : FcLB (evalCNF [[1], [2, 7], [5, 13], [10, 11], [7, 11, 13]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1307

theorem s_W5_rim_p_1309 : FcLB (evalCNF [[10], [1, 6], [2, 7], [5, 13], [6, 7, 13]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1051

theorem s_W5_rim_p_1310 : FcLB (evalCNF [[1, 6], [2, 7], [5, 13], [6, 7, 11, 13]]) 8 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1010

theorem s_W5_rim_p_1311 : FcLB (evalCNF [[5, 13], [10, 11], [6, 11, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_1312 : FcLB (evalCNF [[1, 6], [10, 11], [6, 11, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_1313 : FcLB (evalCNF [[5, 13], [10, 11]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_786

theorem s_W5_rim_p_1314 : FcLB (evalCNF [[6], [5, 13], [10, 11]]) 4 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1313

theorem s_W5_rim_p_1315 : FcLB (evalCNF [[1, 6], [10, 11]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_910

theorem s_W5_rim_p_1316 : FcLB (evalCNF [[13], [1, 6], [10, 11]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1315

theorem s_W5_rim_p_1317 : FcLB (evalCNF [[6], [13], [10, 11]]) 3 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_175

theorem s_W5_rim_p_1318 : FcLB (evalCNF [[1, 6], [5, 13], [10, 11], [6, 11, 13]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 5) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_W5_rim_p_1311 s_W5_rim_p_1312 s_W5_rim_p_1314 s_W5_rim_p_1316 s_W5_rim_p_1317

theorem s_W5_rim_p_1319 : FcLB (evalCNF [[1, 6], [5, 13], [10, 11], [6, 7, 11, 13]]) 8 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1318

theorem s_W5_rim_p_1320 : FcLB (evalCNF [[2, 7], [10, 11], [6, 7, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_1321 : FcLB (evalCNF [[6], [2, 7], [10, 11]]) 4 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1302

theorem s_W5_rim_p_1322 : FcLB (evalCNF [[11], [1, 6], [2, 7]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1004

theorem s_W5_rim_p_1323 : FcLB (evalCNF [[6], [11], [2, 7]]) 3 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1305

theorem s_W5_rim_p_1324 : FcLB (evalCNF [[1, 6], [2, 7], [10, 11], [6, 7, 11]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 10) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_W5_rim_p_1320 s_W5_rim_p_976 s_W5_rim_p_1321 s_W5_rim_p_1322 s_W5_rim_p_1323

theorem s_W5_rim_p_1325 : FcLB (evalCNF [[1, 6], [2, 7], [10, 11], [6, 7, 11, 13]]) 8 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1324

theorem s_W5_rim_p_1326 : FcLB (evalCNF [[5, 13], [10, 11], [7, 11, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_1327 : FcLB (evalCNF [[2, 7], [10, 11], [7, 11, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_1328 : FcLB (evalCNF [[7], [5, 13], [10, 11]]) 4 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1313

theorem s_W5_rim_p_1329 : FcLB (evalCNF [[11], [2, 7]]) 2 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1047

theorem s_W5_rim_p_1330 : FcLB (evalCNF [[2, 7], [10, 11]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1329

theorem s_W5_rim_p_1331 : FcLB (evalCNF [[13], [2, 7], [10, 11]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1330

theorem s_W5_rim_p_1332 : FcLB (evalCNF [[2, 7], [5, 13], [10, 11], [7, 11, 13]]) 7 :=
  cnf_f1_pair_cc (v1 := 2) (v2 := 5) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_W5_rim_p_1326 s_W5_rim_p_1327 s_W5_rim_p_1328 s_W5_rim_p_1331 s_W5_rim_p_176

theorem s_W5_rim_p_1333 : FcLB (evalCNF [[2, 7], [5, 13], [10, 11], [6, 7, 11, 13]]) 8 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1332

theorem s_W5_rim_p_1334 : FcLB (evalCNF [[1, 6], [10, 11], [6, 7, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_1335 : FcLB (evalCNF [[7], [1, 6], [10, 11]]) 4 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1292

theorem s_W5_rim_p_1336 : FcLB (evalCNF [[11], [1, 6], [2, 7]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1049

theorem s_W5_rim_p_1337 : FcLB (evalCNF [[7], [11], [1, 6]]) 3 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1297

theorem s_W5_rim_p_1338 : FcLB (evalCNF [[1, 6], [2, 7], [10, 11], [6, 7, 11]]) 7 :=
  cnf_f1_pair_cc (v1 := 2) (v2 := 10) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_W5_rim_p_1334 s_W5_rim_p_1196 s_W5_rim_p_1335 s_W5_rim_p_1336 s_W5_rim_p_1337

theorem s_W5_rim_p_1339 : FcLB (evalCNF [[5], [1, 6], [2, 7], [10, 11], [6, 7, 11]]) 8 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1338

theorem s_W5_rim_p_1340 : FcLB (evalCNF [[1, 6], [2, 7], [5, 13], [10, 11], [6, 7, 11, 13]]) 10 :=
  have hn : isNormCNF [[1, 6], [2, 7], [5, 13], [10, 11], [6, 7, 11, 13]] = true := rfl
  have hr0_1 : restrictCNF [[1, 6], [2, 7], [5, 13], [10, 11], [6, 7, 11, 13]] 1 false = [[6], [2, 7], [5, 13], [10, 11]] := rfl
  have hn0_1 : isNormCNF [[6], [2, 7], [5, 13], [10, 11]] = true := rfl
  have hr1_1 : restrictCNF [[1, 6], [2, 7], [5, 13], [10, 11], [6, 7, 11, 13]] 1 true = [[2, 7], [5, 13], [10, 11], [6, 7, 11, 13]] := rfl
  have hr0_2 : restrictCNF [[1, 6], [2, 7], [5, 13], [10, 11], [6, 7, 11, 13]] 2 false = [[7], [1, 6], [5, 13], [10, 11]] := rfl
  have hn0_2 : isNormCNF [[7], [1, 6], [5, 13], [10, 11]] = true := rfl
  have hr1_2 : restrictCNF [[1, 6], [2, 7], [5, 13], [10, 11], [6, 7, 11, 13]] 2 true = [[1, 6], [5, 13], [10, 11], [6, 7, 11, 13]] := rfl
  have hn1_2 : isNormCNF [[1, 6], [5, 13], [10, 11], [6, 7, 11, 13]] = true := rfl
  have hr0_5 : restrictCNF [[1, 6], [2, 7], [5, 13], [10, 11], [6, 7, 11, 13]] 5 false = [[13], [1, 6], [2, 7], [10, 11]] := rfl
  have hn0_5 : isNormCNF [[13], [1, 6], [2, 7], [10, 11]] = true := rfl
  have hr1_5 : restrictCNF [[1, 6], [2, 7], [5, 13], [10, 11], [6, 7, 11, 13]] 5 true = [[1, 6], [2, 7], [10, 11], [6, 7, 11, 13]] := rfl
  have hn1_5 : isNormCNF [[1, 6], [2, 7], [10, 11], [6, 7, 11, 13]] = true := rfl
  have hr0_6 : restrictCNF [[1, 6], [2, 7], [5, 13], [10, 11], [6, 7, 11, 13]] 6 false = [[1], [2, 7], [5, 13], [10, 11], [7, 11, 13]] := rfl
  have hn0_6 : isNormCNF [[1], [2, 7], [5, 13], [10, 11], [7, 11, 13]] = true := rfl
  have hr1_6 : restrictCNF [[1, 6], [2, 7], [5, 13], [10, 11], [6, 7, 11, 13]] 6 true = [[2, 7], [5, 13], [10, 11]] := rfl
  have hn1_6 : isNormCNF [[2, 7], [5, 13], [10, 11]] = true := rfl
  have hr0_7 : restrictCNF [[1, 6], [2, 7], [5, 13], [10, 11], [6, 7, 11, 13]] 7 false = [[2], [1, 6], [5, 13], [10, 11], [6, 11, 13]] := rfl
  have hn0_7 : isNormCNF [[2], [1, 6], [5, 13], [10, 11], [6, 11, 13]] = true := rfl
  have hr1_7 : restrictCNF [[1, 6], [2, 7], [5, 13], [10, 11], [6, 7, 11, 13]] 7 true = [[1, 6], [5, 13], [10, 11]] := rfl
  have hn1_7 : isNormCNF [[1, 6], [5, 13], [10, 11]] = true := rfl
  have hr0_10 : restrictCNF [[1, 6], [2, 7], [5, 13], [10, 11], [6, 7, 11, 13]] 10 false = [[11], [1, 6], [2, 7], [5, 13]] := rfl
  have hn0_10 : isNormCNF [[11], [1, 6], [2, 7], [5, 13]] = true := rfl
  have hr1_10 : restrictCNF [[1, 6], [2, 7], [5, 13], [10, 11], [6, 7, 11, 13]] 10 true = [[1, 6], [2, 7], [5, 13], [6, 7, 11, 13]] := rfl
  have hn1_10 : isNormCNF [[1, 6], [2, 7], [5, 13], [6, 7, 11, 13]] = true := rfl
  have hr0_11 : restrictCNF [[1, 6], [2, 7], [5, 13], [10, 11], [6, 7, 11, 13]] 11 false = [[10], [1, 6], [2, 7], [5, 13], [6, 7, 13]] := rfl
  have hn0_11 : isNormCNF [[10], [1, 6], [2, 7], [5, 13], [6, 7, 13]] = true := rfl
  have hr1_11 : restrictCNF [[1, 6], [2, 7], [5, 13], [10, 11], [6, 7, 11, 13]] 11 true = [[1, 6], [2, 7], [5, 13]] := rfl
  have hn1_11 : isNormCNF [[1, 6], [2, 7], [5, 13]] = true := rfl
  have hr0_13 : restrictCNF [[1, 6], [2, 7], [5, 13], [10, 11], [6, 7, 11, 13]] 13 false = [[5], [1, 6], [2, 7], [10, 11], [6, 7, 11]] := rfl
  have hn0_13 : isNormCNF [[5], [1, 6], [2, 7], [10, 11], [6, 7, 11]] = true := rfl
  have hr1_13 : restrictCNF [[1, 6], [2, 7], [5, 13], [10, 11], [6, 7, 11, 13]] 13 true = [[1, 6], [2, 7], [10, 11]] := rfl
  have hn1_13 : isNormCNF [[1, 6], [2, 7], [10, 11]] = true := rfl
  cnf_first_gate (vs := [1, 2, 5, 6, 7, 10, 11, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km3 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_W5_rim_p_1333) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_W5_rim_p_1319) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_W5_rim_p_1333) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_W5_rim_p_1333)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1333) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1325) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1333) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1333)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1308) (fg_km4 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1308) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1333) (fg_km1_d1 hn hr1_1 rfl (le_of_ble rfl) s_W5_rim_p_1333)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1300) (fg_km3 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1333) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1333) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1333)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1333) (fg_km2_d2 hn hn0_1 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1310) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1333) (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1333)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1309) (fg_km3 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1333) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1333) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1333)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1339) (fg_km3 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1333) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1333) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1333)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km3 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1319) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1325) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1319) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1319)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1308) (fg_km3 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1319) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1319) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1319)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1300) (fg_km4 hn hn0_2 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1300) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1319) (fg_km1_d1 hn hr1_2 rfl (le_of_ble rfl) s_W5_rim_p_1319)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1319) (fg_km2_d2 hn hn0_2 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1310) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1319) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1319)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1309) (fg_km3 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1319) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1319) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1319)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1339) (fg_km3 hn hn1_13 hr1_2 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1319) (fg_km1_d2 hn hn0_13 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1319) (fg_km1_d2 hn hn1_13 hr1_2 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1319)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1308) (fg_km4 hn hn0_5 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1308) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1308) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1325)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1300) (fg_km4 hn hn0_5 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1300) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1300) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1325)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1325) (fg_km2_d2 hn hn0_5 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1310) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1325) (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1325)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1309) (fg_km4 hn hn0_5 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1309) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1309) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1325)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1339) (fg_km4 hn hn0_5 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1339) (fg_km1_d2 hn hn0_13 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1325) (fg_km1_d1 hn hr1_5 rfl (le_of_ble rfl) s_W5_rim_p_1325)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1308) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1308) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1300) (fg_km3 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1308)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1308) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1308) (fg_km3 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1308) (fg_km2_d2 hn hn1_6 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1310)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1308) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1308) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1309) (fg_km3 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1308)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1308) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1308) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1339) (fg_km3 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1308)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1300) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1300) (fg_km3 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1300) (fg_km2_d2 hn hn1_7 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1310)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1300) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1300) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1309) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1300)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1300) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1300) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1339) (fg_km3 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1300)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1309) (fg_km4 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1309) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1309) (fg_km1_d1 hn hr1_10 rfl (le_of_ble rfl) s_W5_rim_p_1310)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1339) (fg_km4 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1339) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1339) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1310)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1309) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1309) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1339) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1309)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_W5_rim_p_1341 : FcLB (evalCNF [[1, 6], [2, 7], [3, 10], [5, 13], [10, 11], [6, 7, 11, 13]]) 11 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1340

theorem s_W5_rim_p_1342 : FcLB (evalCNF [[2, 7], [12, 13], [6, 7, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_1343 : FcLB (evalCNF [[7], [12, 13]]) 2 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_192

theorem s_W5_rim_p_1344 : FcLB (evalCNF [[2, 7], [12, 13]]) 3 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1343

theorem s_W5_rim_p_1345 : FcLB (evalCNF [[6], [2, 7], [12, 13]]) 4 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1344

theorem s_W5_rim_p_1346 : FcLB (evalCNF [[1, 6], [2, 7], [12, 13], [6, 7, 13]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 12) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_W5_rim_p_1342 s_W5_rim_p_999 s_W5_rim_p_1345 s_W5_rim_p_1005 s_W5_rim_p_1009

theorem s_W5_rim_p_1347 : FcLB (evalCNF [[10], [1, 6], [2, 7], [12, 13], [6, 7, 13]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1346

theorem s_W5_rim_p_1348 : FcLB (evalCNF [[1, 6], [2, 7], [10, 12], [12, 13], [6, 7, 13]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1346

theorem s_W5_rim_p_1349 : FcLB (evalCNF [[1, 6], [2, 7], [3, 10], [10, 12], [12, 13], [6, 7, 13]]) 10 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W5_rim_p_1347 s_W5_rim_p_1348

theorem s_W5_rim_p_1350 : FcLB (evalCNF [[1, 6], [2, 7], [3, 10], [10, 12], [5, 12, 13], [6, 7, 13]]) 11 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1349

theorem s_W5_rim_p_1351 : FcLB (evalCNF [[3, 10], [7, 11], [10, 11, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_1352 : FcLB (evalCNF [[10], [5, 12]]) 2 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_771

theorem s_W5_rim_p_1353 : FcLB (evalCNF [[3, 10], [5, 12]]) 3 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1352

theorem s_W5_rim_p_1354 : FcLB (evalCNF [[11], [3, 10], [5, 12]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1353

theorem s_W5_rim_p_1355 : FcLB (evalCNF [[7, 11]]) 1 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1006

theorem s_W5_rim_p_1356 : FcLB (evalCNF [[10], [7, 11]]) 2 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1355

theorem s_W5_rim_p_1357 : FcLB (evalCNF [[3, 10], [7, 11]]) 3 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1356

theorem s_W5_rim_p_1358 : FcLB (evalCNF [[12], [3, 10], [7, 11]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1357

theorem s_W5_rim_p_1359 : FcLB (evalCNF [[12], [3, 10]]) 2 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1089

theorem s_W5_rim_p_1360 : FcLB (evalCNF [[11], [12], [3, 10]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1359

theorem s_W5_rim_p_1361 : FcLB (evalCNF [[3, 10], [5, 12], [7, 11], [10, 11, 12]]) 7 :=
  cnf_f1_pair_cc (v1 := 7) (v2 := 5) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_W5_rim_p_1084 s_W5_rim_p_1351 s_W5_rim_p_1354 s_W5_rim_p_1358 s_W5_rim_p_1360

theorem s_W5_rim_p_1362 : FcLB (evalCNF [[3, 10], [5, 12], [6, 7, 11], [10, 11, 12]]) 8 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1361

theorem s_W5_rim_p_1363 : FcLB (evalCNF [[1, 6], [3, 10], [5, 12], [6, 7, 11], [10, 11, 12]]) 9 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1362

theorem s_W5_rim_p_1364 : FcLB (evalCNF [[10], [6, 11]]) 2 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_675

theorem s_W5_rim_p_1365 : FcLB (evalCNF [[3, 10], [6, 11]]) 3 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1364

theorem s_W5_rim_p_1366 : FcLB (evalCNF [[12], [3, 10], [6, 11]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1365

theorem s_W5_rim_p_1367 : FcLB (evalCNF [[3, 10], [5, 12], [6, 11], [10, 11, 12]]) 7 :=
  cnf_f1_pair_cc (v1 := 6) (v2 := 5) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_W5_rim_p_1084 s_W5_rim_p_1083 s_W5_rim_p_1354 s_W5_rim_p_1366 s_W5_rim_p_1360

theorem s_W5_rim_p_1368 : FcLB (evalCNF [[3, 10], [5, 12], [6, 7, 11], [10, 11, 12]]) 8 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1367

theorem s_W5_rim_p_1369 : FcLB (evalCNF [[2, 7], [3, 10], [5, 12], [6, 7, 11], [10, 11, 12]]) 9 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1368

theorem s_W5_rim_p_1370 : FcLB (evalCNF [[6], [3, 10], [5, 12], [10, 11, 12]]) 6 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1084

theorem s_W5_rim_p_1371 : FcLB (evalCNF [[1, 6], [3, 10], [5, 12], [10, 11, 12]]) 7 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1370

theorem s_W5_rim_p_1372 : FcLB (evalCNF [[7], [1, 6], [3, 10], [5, 12], [10, 11, 12]]) 8 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1371

theorem s_W5_rim_p_1373 : FcLB (evalCNF [[2], [3, 10], [5, 12], [10, 11, 12]]) 6 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1084

theorem s_W5_rim_p_1374 : FcLB (evalCNF [[2, 7], [3, 10], [5, 12], [10, 11, 12]]) 7 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1373

theorem s_W5_rim_p_1375 : FcLB (evalCNF [[6], [2, 7], [3, 10], [5, 12], [10, 11, 12]]) 8 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1374

theorem s_W5_rim_p_1376 : FcLB (evalCNF [[7], [3, 10], [5, 12], [10, 11, 12]]) 6 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1058

theorem s_W5_rim_p_1377 : FcLB (evalCNF [[6], [7], [3, 10], [5, 12], [10, 11, 12]]) 7 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1376

theorem s_W5_rim_p_1378 : FcLB (evalCNF [[1, 6], [2, 7], [3, 10], [5, 12], [6, 7, 11], [10, 11, 12]]) 11 :=
  cnf_f1_pair_cc (v1 := 2) (v2 := 1) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_W5_rim_p_1363 s_W5_rim_p_1369 s_W5_rim_p_1372 s_W5_rim_p_1375 s_W5_rim_p_1377

theorem s_W5_rim_p_1379 : FcLB (evalCNF [[1, 6], [3, 10], [5, 12, 13], [10, 11, 12], [6, 7, 11, 13]]) 11 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1081

theorem s_W5_rim_p_1380 : FcLB (evalCNF [[1, 6], [2, 7], [10, 11, 12], [6, 7, 11, 13]]) 9 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1325

theorem s_W5_rim_p_1381 : FcLB (evalCNF [[1, 6], [2, 7], [3, 10], [10, 11, 12], [6, 7, 11, 13]]) 10 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1380

theorem s_W5_rim_p_1382 : FcLB (evalCNF [[2], [1, 6], [11, 12], [12, 13], [6, 11, 13]]) 7 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_304

theorem s_W5_rim_p_1383 : FcLB (evalCNF [[1, 6], [2, 7], [6, 7, 11, 13]]) 6 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_999

theorem s_W5_rim_p_1384 : FcLB (evalCNF [[2, 7], [11, 12], [12, 13], [7, 11, 13]]) 6 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_207

theorem s_W5_rim_p_1385 : FcLB (evalCNF [[1], [2, 7], [11, 12], [12, 13], [7, 11, 13]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1384

theorem s_W5_rim_p_1386 : FcLB (evalCNF [[12], [1, 6], [2, 7]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_982

theorem s_W5_rim_p_1387 : FcLB (evalCNF [[1, 6], [2, 7], [11, 12]]) 5 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1386

theorem s_W5_rim_p_1388 : FcLB (evalCNF [[12], [1, 6], [2, 7], [6, 7, 11]]) 6 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_976

theorem s_W5_rim_p_1389 : FcLB (evalCNF [[2, 7], [11, 12], [12, 13], [6, 7, 11, 13]]) 7 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_318

theorem s_W5_rim_p_1390 : FcLB (evalCNF [[11], [1, 6], [2, 7]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_992

theorem s_W5_rim_p_1391 : FcLB (evalCNF [[11], [13], [1, 6], [2, 7]]) 5 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1390

theorem s_W5_rim_p_1392 : FcLB (evalCNF [[12], [1, 6], [2, 7], [6, 7, 13]]) 6 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_999

theorem s_W5_rim_p_1393 : FcLB (evalCNF [[1, 6], [2, 7], [11, 12], [12, 13], [6, 7, 11, 13]]) 9 :=
  have hn : isNormCNF [[1, 6], [2, 7], [11, 12], [12, 13], [6, 7, 11, 13]] = true := rfl
  have hr0_1 : restrictCNF [[1, 6], [2, 7], [11, 12], [12, 13], [6, 7, 11, 13]] 1 false = [[6], [2, 7], [11, 12], [12, 13]] := rfl
  have hn0_1 : isNormCNF [[6], [2, 7], [11, 12], [12, 13]] = true := rfl
  have hr1_1 : restrictCNF [[1, 6], [2, 7], [11, 12], [12, 13], [6, 7, 11, 13]] 1 true = [[2, 7], [11, 12], [12, 13], [6, 7, 11, 13]] := rfl
  have hn1_1 : isNormCNF [[2, 7], [11, 12], [12, 13], [6, 7, 11, 13]] = true := rfl
  have hr0_2 : restrictCNF [[1, 6], [2, 7], [11, 12], [12, 13], [6, 7, 11, 13]] 2 false = [[7], [1, 6], [11, 12], [12, 13]] := rfl
  have hn0_2 : isNormCNF [[7], [1, 6], [11, 12], [12, 13]] = true := rfl
  have hr1_2 : restrictCNF [[1, 6], [2, 7], [11, 12], [12, 13], [6, 7, 11, 13]] 2 true = [[1, 6], [11, 12], [12, 13], [6, 7, 11, 13]] := rfl
  have hn1_2 : isNormCNF [[1, 6], [11, 12], [12, 13], [6, 7, 11, 13]] = true := rfl
  have hr0_6 : restrictCNF [[1, 6], [2, 7], [11, 12], [12, 13], [6, 7, 11, 13]] 6 false = [[1], [2, 7], [11, 12], [12, 13], [7, 11, 13]] := rfl
  have hn0_6 : isNormCNF [[1], [2, 7], [11, 12], [12, 13], [7, 11, 13]] = true := rfl
  have hr1_6 : restrictCNF [[1, 6], [2, 7], [11, 12], [12, 13], [6, 7, 11, 13]] 6 true = [[2, 7], [11, 12], [12, 13]] := rfl
  have hn1_6 : isNormCNF [[2, 7], [11, 12], [12, 13]] = true := rfl
  have hr0_7 : restrictCNF [[1, 6], [2, 7], [11, 12], [12, 13], [6, 7, 11, 13]] 7 false = [[2], [1, 6], [11, 12], [12, 13], [6, 11, 13]] := rfl
  have hn0_7 : isNormCNF [[2], [1, 6], [11, 12], [12, 13], [6, 11, 13]] = true := rfl
  have hr1_7 : restrictCNF [[1, 6], [2, 7], [11, 12], [12, 13], [6, 7, 11, 13]] 7 true = [[1, 6], [11, 12], [12, 13]] := rfl
  have hn1_7 : isNormCNF [[1, 6], [11, 12], [12, 13]] = true := rfl
  have hr0_11 : restrictCNF [[1, 6], [2, 7], [11, 12], [12, 13], [6, 7, 11, 13]] 11 false = [[12], [1, 6], [2, 7], [6, 7, 13]] := rfl
  have hn0_11 : isNormCNF [[12], [1, 6], [2, 7], [6, 7, 13]] = true := rfl
  have hr1_11 : restrictCNF [[1, 6], [2, 7], [11, 12], [12, 13], [6, 7, 11, 13]] 11 true = [[1, 6], [2, 7], [12, 13]] := rfl
  have hn1_11 : isNormCNF [[1, 6], [2, 7], [12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[1, 6], [2, 7], [11, 12], [12, 13], [6, 7, 11, 13]] 12 false = [[11], [13], [1, 6], [2, 7]] := rfl
  have hn0_12 : isNormCNF [[11], [13], [1, 6], [2, 7]] = true := rfl
  have hr1_12 : restrictCNF [[1, 6], [2, 7], [11, 12], [12, 13], [6, 7, 11, 13]] 12 true = [[1, 6], [2, 7], [6, 7, 11, 13]] := rfl
  have hn1_12 : isNormCNF [[1, 6], [2, 7], [6, 7, 11, 13]] = true := rfl
  have hr0_13 : restrictCNF [[1, 6], [2, 7], [11, 12], [12, 13], [6, 7, 11, 13]] 13 false = [[12], [1, 6], [2, 7], [6, 7, 11]] := rfl
  have hr1_13 : restrictCNF [[1, 6], [2, 7], [11, 12], [12, 13], [6, 7, 11, 13]] 13 true = [[1, 6], [2, 7], [11, 12]] := rfl
  have hn1_13 : isNormCNF [[1, 6], [2, 7], [11, 12]] = true := rfl
  cnf_first_gate (vs := [1, 2, 6, 7, 11, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km4 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_W5_rim_p_321) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_W5_rim_p_321) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_W5_rim_p_1389) (fg_km2_d2 hn hn1_1 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_W5_rim_p_321)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1385) (fg_km4 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1385) (fg_km2_d2 hn hn1_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1385) (fg_km1_d1 hn hr1_1 rfl (le_of_ble rfl) s_W5_rim_p_1389)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1382) (fg_km4 hn hn0_1 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1382) (fg_km2_d2 hn hn1_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1382) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1389)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1392) (fg_km3 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1389) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1389) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1389)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1389) (fg_km2_d2 hn hn0_1 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1383) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1389) (fg_km2_d2 hn hn1_1 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1383)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1388) (fg_km3 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1389) (fg_km2_d2 hn hn1_1 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1388) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1389)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1385) (fg_km4 hn hn0_2 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1385) (fg_km2_d2 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1385) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_321)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1382) (fg_km4 hn hn0_2 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1382) (fg_km2_d2 hn hn1_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1382) (fg_km1_d1 hn hr1_2 rfl (le_of_ble rfl) s_W5_rim_p_321)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1392) (fg_km3 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_321) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_321) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_321)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_12 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_321) (fg_km2_d2 hn hn0_2 hr0_2 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1383) (fg_km1_d2 hn hn0_12 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_321) (fg_km2_d2 hn hn1_2 hr1_2 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1383)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1388) (fg_km3 hn hn1_13 hr1_2 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_321) (fg_km2_d2 hn hn1_2 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1388) (fg_km1_d2 hn hn1_13 hr1_2 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_321)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1382) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1385) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1382) (fg_km4 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1382)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1385) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1385) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1392) (fg_km3 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1385)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1385) (fg_km2_d2 hn hn0_6 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1383) (fg_km3 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1385) (fg_km2_d2 hn hn1_6 hr1_6 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1383)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1388) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1385) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1388) (fg_km3 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1385)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1382) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1382) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1392) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1382)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1382) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1382) (fg_km3 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1382) (fg_km2_d2 hn hn1_7 hr1_7 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1383)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1388) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1382) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1388) (fg_km3 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1382)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1392) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1383) (fg_km6 hn hn1_11 hr1_11 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1391 rfl (le_of_ble rfl) s_W5_rim_p_1383) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1383)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1388) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1392) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1388) (fg_km6 hn hn1_11 hr1_11 hr1_13 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1387 rfl (le_of_ble rfl) s_W5_rim_p_1388)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1388) (fg_km6 hn hn0_12 hr0_12 hr1_13 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1387 rfl (le_of_ble rfl) s_W5_rim_p_1388) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1388) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1383)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_W5_rim_p_1394 : FcLB (evalCNF [[1, 6], [2, 7], [12, 13], [10, 11, 12], [6, 7, 11, 13]]) 10 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1393

theorem s_W5_rim_p_1395 : FcLB (evalCNF [[1, 6], [2, 7], [5, 12, 13], [10, 11, 12], [6, 7, 11, 13]]) 11 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1394

theorem s_W5_rim_p_1396 : FcLB (evalCNF [[2, 7], [3, 10], [5, 12, 13], [10, 11, 12], [6, 7, 11, 13]]) 11 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1286

theorem s_W5_rim_p_1397 : FcLB (evalCNF [[1, 6], [6, 13], [12, 13]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_1398 : FcLB (evalCNF [[10], [1, 6], [6, 13], [12, 13]]) 5 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1397

theorem s_W5_rim_p_1399 : FcLB (evalCNF [[1, 6], [6, 13], [10, 12], [12, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_1400 : FcLB (evalCNF [[1, 6], [3, 10], [6, 13], [10, 12], [12, 13]]) 7 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W5_rim_p_1398 s_W5_rim_p_1399

theorem s_W5_rim_p_1401 : FcLB (evalCNF [[1, 6], [3, 10], [6, 13], [10, 12], [5, 12, 13]]) 8 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1400

theorem s_W5_rim_p_1402 : FcLB (evalCNF [[1, 6], [3, 10], [6, 11, 13], [10, 11, 12]]) 7 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_1403 : FcLB (evalCNF [[12, 13], [6, 11, 13], [10, 11, 12]]) 6 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_196

theorem s_W5_rim_p_1404 : FcLB (evalCNF [[3, 10], [12, 13], [6, 11, 13], [10, 11, 12]]) 7 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1403

theorem s_W5_rim_p_1405 : FcLB (evalCNF [[1, 6], [3, 10], [12, 13], [6, 11, 13], [10, 11, 12]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1404

theorem s_W5_rim_p_1406 : FcLB (evalCNF [[1, 6], [3, 10], [5, 12, 13], [6, 11, 13], [10, 11, 12]]) 10 :=
  have hn : isNormCNF [[1, 6], [3, 10], [5, 12, 13], [6, 11, 13], [10, 11, 12]] = true := rfl
  have hr0_1 : restrictCNF [[1, 6], [3, 10], [5, 12, 13], [6, 11, 13], [10, 11, 12]] 1 false = [[6], [3, 10], [5, 12, 13], [10, 11, 12]] := rfl
  have hn0_1 : isNormCNF [[6], [3, 10], [5, 12, 13], [10, 11, 12]] = true := rfl
  have hr1_1 : restrictCNF [[1, 6], [3, 10], [5, 12, 13], [6, 11, 13], [10, 11, 12]] 1 true = [[3, 10], [5, 12, 13], [6, 11, 13], [10, 11, 12]] := rfl
  have hn1_1 : isNormCNF [[3, 10], [5, 12, 13], [6, 11, 13], [10, 11, 12]] = true := rfl
  have hr0_3 : restrictCNF [[1, 6], [3, 10], [5, 12, 13], [6, 11, 13], [10, 11, 12]] 3 false = [[10], [1, 6], [5, 12, 13], [6, 11, 13]] := rfl
  have hn0_3 : isNormCNF [[10], [1, 6], [5, 12, 13], [6, 11, 13]] = true := rfl
  have hr1_3 : restrictCNF [[1, 6], [3, 10], [5, 12, 13], [6, 11, 13], [10, 11, 12]] 3 true = [[1, 6], [5, 12, 13], [6, 11, 13], [10, 11, 12]] := rfl
  have hn1_3 : isNormCNF [[1, 6], [5, 12, 13], [6, 11, 13], [10, 11, 12]] = true := rfl
  have hr0_5 : restrictCNF [[1, 6], [3, 10], [5, 12, 13], [6, 11, 13], [10, 11, 12]] 5 false = [[1, 6], [3, 10], [12, 13], [6, 11, 13], [10, 11, 12]] := rfl
  have hn0_5 : isNormCNF [[1, 6], [3, 10], [12, 13], [6, 11, 13], [10, 11, 12]] = true := rfl
  have hr1_5 : restrictCNF [[1, 6], [3, 10], [5, 12, 13], [6, 11, 13], [10, 11, 12]] 5 true = [[1, 6], [3, 10], [6, 11, 13], [10, 11, 12]] := rfl
  have hn1_5 : isNormCNF [[1, 6], [3, 10], [6, 11, 13], [10, 11, 12]] = true := rfl
  have hr0_6 : restrictCNF [[1, 6], [3, 10], [5, 12, 13], [6, 11, 13], [10, 11, 12]] 6 false = [[1], [3, 10], [11, 13], [5, 12, 13], [10, 11, 12]] := rfl
  have hn0_6 : isNormCNF [[1], [3, 10], [11, 13], [5, 12, 13], [10, 11, 12]] = true := rfl
  have hr1_6 : restrictCNF [[1, 6], [3, 10], [5, 12, 13], [6, 11, 13], [10, 11, 12]] 6 true = [[3, 10], [5, 12, 13], [10, 11, 12]] := rfl
  have hn1_6 : isNormCNF [[3, 10], [5, 12, 13], [10, 11, 12]] = true := rfl
  have hr0_10 : restrictCNF [[1, 6], [3, 10], [5, 12, 13], [6, 11, 13], [10, 11, 12]] 10 false = [[3], [1, 6], [11, 12], [5, 12, 13], [6, 11, 13]] := rfl
  have hn0_10 : isNormCNF [[3], [1, 6], [11, 12], [5, 12, 13], [6, 11, 13]] = true := rfl
  have hr1_10 : restrictCNF [[1, 6], [3, 10], [5, 12, 13], [6, 11, 13], [10, 11, 12]] 10 true = [[1, 6], [5, 12, 13], [6, 11, 13]] := rfl
  have hn1_10 : isNormCNF [[1, 6], [5, 12, 13], [6, 11, 13]] = true := rfl
  have hr0_11 : restrictCNF [[1, 6], [3, 10], [5, 12, 13], [6, 11, 13], [10, 11, 12]] 11 false = [[1, 6], [3, 10], [6, 13], [10, 12], [5, 12, 13]] := rfl
  have hn0_11 : isNormCNF [[1, 6], [3, 10], [6, 13], [10, 12], [5, 12, 13]] = true := rfl
  have hr1_11 : restrictCNF [[1, 6], [3, 10], [5, 12, 13], [6, 11, 13], [10, 11, 12]] 11 true = [[1, 6], [3, 10], [5, 12, 13]] := rfl
  have hn1_11 : isNormCNF [[1, 6], [3, 10], [5, 12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[1, 6], [3, 10], [5, 12, 13], [6, 11, 13], [10, 11, 12]] 12 false = [[1, 6], [3, 10], [5, 13], [10, 11], [6, 11, 13]] := rfl
  have hr1_12 : restrictCNF [[1, 6], [3, 10], [5, 12, 13], [6, 11, 13], [10, 11, 12]] 12 true = [[1, 6], [3, 10], [6, 11, 13]] := rfl
  have hn1_12 : isNormCNF [[1, 6], [3, 10], [6, 11, 13]] = true := rfl
  have hr0_13 : restrictCNF [[1, 6], [3, 10], [5, 12, 13], [6, 11, 13], [10, 11, 12]] 13 false = [[1, 6], [3, 10], [5, 12], [6, 11], [10, 11, 12]] := rfl
  have hn0_13 : isNormCNF [[1, 6], [3, 10], [5, 12], [6, 11], [10, 11, 12]] = true := rfl
  have hr1_13 : restrictCNF [[1, 6], [3, 10], [5, 12, 13], [6, 11, 13], [10, 11, 12]] 13 true = [[1, 6], [3, 10], [10, 11, 12]] := rfl
  have hn1_13 : isNormCNF [[1, 6], [3, 10], [10, 11, 12]] = true := rfl
  cnf_first_gate (vs := [1, 3, 5, 6, 10, 11, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_W5_rim_p_1080) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_W5_rim_p_1080) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_W5_rim_p_1073) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_W5_rim_p_1073)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1080) (fg_km1_d2 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1080) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1073) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1073)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1080) (fg_km4 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1076) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1073) (fg_km1_d1 hn hr1_1 rfl (le_of_ble rfl) s_W5_rim_p_1073)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1080) (fg_km1_d2 hn hn1_10 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1080) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1073) (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1073)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1080) (fg_km1_d2 hn hn1_11 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1080) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1073) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1073)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1067) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1080) (fg_km2_d2 hn hn1_1 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1067) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1073)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1080) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1080) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1073) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1073)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_815) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_815) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_798) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_798)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_815) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_815) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_798) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_798)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_815) (fg_km4 hn hn0_3 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1066) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_798) (fg_km1_d1 hn hr1_3 rfl (le_of_ble rfl) s_W5_rim_p_798)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1401) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_815) (fg_km2_d2 hn hn1_3 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1401) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_798)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1067) (fg_km1_d2 hn hn1_12 hr0_3 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_815) (fg_km2_d2 hn hn1_3 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1067) (fg_km1_d2 hn hn1_12 hr1_3 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_798)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1065) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_815) (fg_km2_d2 hn hn1_3 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1065) (fg_km1_d2 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_798)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1076) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1405) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1076) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1402)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1066) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1405) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1066) (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1402)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1401) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1405) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1401) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1402)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1067) (fg_km1_d1 hn hr0_5 rfl (le_of_ble rfl) s_W5_rim_p_1405) (fg_km2_d2 hn hn1_5 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1067) (fg_km4 hn hn1_5 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1067)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1065) (fg_km1_d1 hn hr0_5 rfl (le_of_ble rfl) s_W5_rim_p_1405) (fg_km2_d2 hn hn1_5 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1065) (fg_km4 hn hn1_5 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1065)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1076) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1076) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1066) (fg_km3 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1076)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1401) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1076) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1401) (fg_km4 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1401)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1067) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1076) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1067) (fg_km4 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1067)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1065) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1076) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1065) (fg_km4 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1065)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1401) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1066) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1401) (fg_km4 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1401)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1067) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1066) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1067) (fg_km4 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1067)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1065) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1066) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1065) (fg_km4 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1065)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1067) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1401) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1067) (fg_km4 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1067)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1401) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1401) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1065) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1401)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1067) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1067) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1065) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1067)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_W5_rim_p_1407 : FcLB (evalCNF [[2], [1, 6], [3, 10], [5, 12, 13], [6, 11, 13], [10, 11, 12]]) 11 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1406

theorem s_W5_rim_p_1408 : FcLB (evalCNF [[1, 6], [2, 7], [5, 12, 13], [6, 7, 11, 13]]) 9 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1052

theorem s_W5_rim_p_1409 : FcLB (evalCNF [[10], [1, 6], [2, 7], [5, 12, 13], [6, 7, 11, 13]]) 10 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1408

theorem s_W5_rim_p_1410 : FcLB (evalCNF [[1, 6], [2, 7], [3, 10], [12, 13], [10, 11, 12], [6, 7, 11, 13]]) 11 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1394

set_option maxHeartbeats 4000000 in
theorem s_W5_rim_p_1411 : FcLB (evalCNF [[1, 6], [2, 7], [3, 10], [5, 12, 13], [10, 11, 12], [6, 7, 11, 13]]) 13 :=
  have hn : isNormCNF [[1, 6], [2, 7], [3, 10], [5, 12, 13], [10, 11, 12], [6, 7, 11, 13]] = true := rfl
  have hr0_1 : restrictCNF [[1, 6], [2, 7], [3, 10], [5, 12, 13], [10, 11, 12], [6, 7, 11, 13]] 1 false = [[6], [2, 7], [3, 10], [5, 12, 13], [10, 11, 12]] := rfl
  have hn0_1 : isNormCNF [[6], [2, 7], [3, 10], [5, 12, 13], [10, 11, 12]] = true := rfl
  have hr1_1 : restrictCNF [[1, 6], [2, 7], [3, 10], [5, 12, 13], [10, 11, 12], [6, 7, 11, 13]] 1 true = [[2, 7], [3, 10], [5, 12, 13], [10, 11, 12], [6, 7, 11, 13]] := rfl
  have hn1_1 : isNormCNF [[2, 7], [3, 10], [5, 12, 13], [10, 11, 12], [6, 7, 11, 13]] = true := rfl
  have hr0_2 : restrictCNF [[1, 6], [2, 7], [3, 10], [5, 12, 13], [10, 11, 12], [6, 7, 11, 13]] 2 false = [[7], [1, 6], [3, 10], [5, 12, 13], [10, 11, 12]] := rfl
  have hn0_2 : isNormCNF [[7], [1, 6], [3, 10], [5, 12, 13], [10, 11, 12]] = true := rfl
  have hr1_2 : restrictCNF [[1, 6], [2, 7], [3, 10], [5, 12, 13], [10, 11, 12], [6, 7, 11, 13]] 2 true = [[1, 6], [3, 10], [5, 12, 13], [10, 11, 12], [6, 7, 11, 13]] := rfl
  have hn1_2 : isNormCNF [[1, 6], [3, 10], [5, 12, 13], [10, 11, 12], [6, 7, 11, 13]] = true := rfl
  have hr0_3 : restrictCNF [[1, 6], [2, 7], [3, 10], [5, 12, 13], [10, 11, 12], [6, 7, 11, 13]] 3 false = [[10], [1, 6], [2, 7], [5, 12, 13], [6, 7, 11, 13]] := rfl
  have hn0_3 : isNormCNF [[10], [1, 6], [2, 7], [5, 12, 13], [6, 7, 11, 13]] = true := rfl
  have hr1_3 : restrictCNF [[1, 6], [2, 7], [3, 10], [5, 12, 13], [10, 11, 12], [6, 7, 11, 13]] 3 true = [[1, 6], [2, 7], [5, 12, 13], [10, 11, 12], [6, 7, 11, 13]] := rfl
  have hn1_3 : isNormCNF [[1, 6], [2, 7], [5, 12, 13], [10, 11, 12], [6, 7, 11, 13]] = true := rfl
  have hr0_5 : restrictCNF [[1, 6], [2, 7], [3, 10], [5, 12, 13], [10, 11, 12], [6, 7, 11, 13]] 5 false = [[1, 6], [2, 7], [3, 10], [12, 13], [10, 11, 12], [6, 7, 11, 13]] := rfl
  have hn0_5 : isNormCNF [[1, 6], [2, 7], [3, 10], [12, 13], [10, 11, 12], [6, 7, 11, 13]] = true := rfl
  have hr1_5 : restrictCNF [[1, 6], [2, 7], [3, 10], [5, 12, 13], [10, 11, 12], [6, 7, 11, 13]] 5 true = [[1, 6], [2, 7], [3, 10], [10, 11, 12], [6, 7, 11, 13]] := rfl
  have hn1_5 : isNormCNF [[1, 6], [2, 7], [3, 10], [10, 11, 12], [6, 7, 11, 13]] = true := rfl
  have hr0_6 : restrictCNF [[1, 6], [2, 7], [3, 10], [5, 12, 13], [10, 11, 12], [6, 7, 11, 13]] 6 false = [[1], [2, 7], [3, 10], [5, 12, 13], [7, 11, 13], [10, 11, 12]] := rfl
  have hn0_6 : isNormCNF [[1], [2, 7], [3, 10], [5, 12, 13], [7, 11, 13], [10, 11, 12]] = true := rfl
  have hr1_6 : restrictCNF [[1, 6], [2, 7], [3, 10], [5, 12, 13], [10, 11, 12], [6, 7, 11, 13]] 6 true = [[2, 7], [3, 10], [5, 12, 13], [10, 11, 12]] := rfl
  have hn1_6 : isNormCNF [[2, 7], [3, 10], [5, 12, 13], [10, 11, 12]] = true := rfl
  have hr0_7 : restrictCNF [[1, 6], [2, 7], [3, 10], [5, 12, 13], [10, 11, 12], [6, 7, 11, 13]] 7 false = [[2], [1, 6], [3, 10], [5, 12, 13], [6, 11, 13], [10, 11, 12]] := rfl
  have hn0_7 : isNormCNF [[2], [1, 6], [3, 10], [5, 12, 13], [6, 11, 13], [10, 11, 12]] = true := rfl
  have hr1_7 : restrictCNF [[1, 6], [2, 7], [3, 10], [5, 12, 13], [10, 11, 12], [6, 7, 11, 13]] 7 true = [[1, 6], [3, 10], [5, 12, 13], [10, 11, 12]] := rfl
  have hn1_7 : isNormCNF [[1, 6], [3, 10], [5, 12, 13], [10, 11, 12]] = true := rfl
  have hr0_10 : restrictCNF [[1, 6], [2, 7], [3, 10], [5, 12, 13], [10, 11, 12], [6, 7, 11, 13]] 10 false = [[3], [1, 6], [2, 7], [11, 12], [5, 12, 13], [6, 7, 11, 13]] := rfl
  have hn0_10 : isNormCNF [[3], [1, 6], [2, 7], [11, 12], [5, 12, 13], [6, 7, 11, 13]] = true := rfl
  have hr1_10 : restrictCNF [[1, 6], [2, 7], [3, 10], [5, 12, 13], [10, 11, 12], [6, 7, 11, 13]] 10 true = [[1, 6], [2, 7], [5, 12, 13], [6, 7, 11, 13]] := rfl
  have hn1_10 : isNormCNF [[1, 6], [2, 7], [5, 12, 13], [6, 7, 11, 13]] = true := rfl
  have hr0_11 : restrictCNF [[1, 6], [2, 7], [3, 10], [5, 12, 13], [10, 11, 12], [6, 7, 11, 13]] 11 false = [[1, 6], [2, 7], [3, 10], [10, 12], [5, 12, 13], [6, 7, 13]] := rfl
  have hn0_11 : isNormCNF [[1, 6], [2, 7], [3, 10], [10, 12], [5, 12, 13], [6, 7, 13]] = true := rfl
  have hr1_11 : restrictCNF [[1, 6], [2, 7], [3, 10], [5, 12, 13], [10, 11, 12], [6, 7, 11, 13]] 11 true = [[1, 6], [2, 7], [3, 10], [5, 12, 13]] := rfl
  have hn1_11 : isNormCNF [[1, 6], [2, 7], [3, 10], [5, 12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[1, 6], [2, 7], [3, 10], [5, 12, 13], [10, 11, 12], [6, 7, 11, 13]] 12 false = [[1, 6], [2, 7], [3, 10], [5, 13], [10, 11], [6, 7, 11, 13]] := rfl
  have hr1_12 : restrictCNF [[1, 6], [2, 7], [3, 10], [5, 12, 13], [10, 11, 12], [6, 7, 11, 13]] 12 true = [[1, 6], [2, 7], [3, 10], [6, 7, 11, 13]] := rfl
  have hn1_12 : isNormCNF [[1, 6], [2, 7], [3, 10], [6, 7, 11, 13]] = true := rfl
  have hr0_13 : restrictCNF [[1, 6], [2, 7], [3, 10], [5, 12, 13], [10, 11, 12], [6, 7, 11, 13]] 13 false = [[1, 6], [2, 7], [3, 10], [5, 12], [6, 7, 11], [10, 11, 12]] := rfl
  have hn0_13 : isNormCNF [[1, 6], [2, 7], [3, 10], [5, 12], [6, 7, 11], [10, 11, 12]] = true := rfl
  have hr1_13 : restrictCNF [[1, 6], [2, 7], [3, 10], [5, 12, 13], [10, 11, 12], [6, 7, 11, 13]] 13 true = [[1, 6], [2, 7], [3, 10], [10, 11, 12]] := rfl
  have hn1_13 : isNormCNF [[1, 6], [2, 7], [3, 10], [10, 11, 12]] = true := rfl
  cnf_first_gate (vs := [1, 2, 3, 5, 6, 7, 10, 11, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km4 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_W5_rim_p_1379) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_W5_rim_p_1379) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_W5_rim_p_1396) (fg_km2_d2 hn hn1_1 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_W5_rim_p_1379)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_W5_rim_p_1409) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_W5_rim_p_1395) (fg_km2_d2 hn hn1_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_W5_rim_p_1409) (fg_km2_d2 hn hn1_1 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_W5_rim_p_1395)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1410) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1381) (fg_km2_d2 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1410) (fg_km2_d2 hn hn1_1 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1381)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1287) (fg_km4 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1287) (fg_km2_d2 hn hn1_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1287) (fg_km1_d1 hn hr1_1 rfl (le_of_ble rfl) s_W5_rim_p_1396)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1407) (fg_km4 hn hn0_1 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1407) (fg_km2_d2 hn hn1_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1407) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1396)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1289) (fg_km4 hn hn0_1 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1289) (fg_km2_d2 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1289) (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1396)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1350) (fg_km4 hn hn0_1 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1350) (fg_km2_d2 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1350) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1396)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1341) (fg_km4 hn hn0_1 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1341) (fg_km2_d2 hn hn1_1 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1341) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1396)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1378) (fg_km4 hn hn0_1 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1378) (fg_km2_d2 hn hn1_1 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1378) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1396)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_W5_rim_p_1409) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_W5_rim_p_1395) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_W5_rim_p_1379) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_W5_rim_p_1379)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1410) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1381) (fg_km2_d2 hn hn1_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1410) (fg_km2_d2 hn hn1_2 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1381)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1287) (fg_km4 hn hn0_2 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1287) (fg_km2_d2 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1287) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1379)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1407) (fg_km4 hn hn0_2 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1407) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1379) (fg_km1_d1 hn hr1_2 rfl (le_of_ble rfl) s_W5_rim_p_1379)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1289) (fg_km4 hn hn0_2 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1289) (fg_km2_d2 hn hn1_2 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1289) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1379)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1350) (fg_km3 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1379) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1379) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1379)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1341) (fg_km4 hn hn0_2 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1341) (fg_km2_d2 hn hn1_2 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1341) (fg_km1_d2 hn hn1_12 hr1_2 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1379)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1378) (fg_km3 hn hn1_13 hr1_2 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1379) (fg_km1_d2 hn hn0_13 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1379) (fg_km1_d2 hn hn1_13 hr1_2 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1379)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1410) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1381) (fg_km2_d2 hn hn1_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1410) (fg_km2_d2 hn hn1_3 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1381)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1287) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1409) (fg_km2_d2 hn hn1_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1287) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1395)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1409) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1409) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1395) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1395)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1289) (fg_km4 hn hn0_3 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1289) (fg_km2_d2 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1289) (fg_km1_d1 hn hr1_3 rfl (le_of_ble rfl) s_W5_rim_p_1395)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1409) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1409) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1395) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1395)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1341) (fg_km1_d2 hn hn1_12 hr0_3 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1409) (fg_km2_d2 hn hn1_3 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1341) (fg_km1_d2 hn hn1_12 hr1_3 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1395)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1409) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1409) (fg_km1_d2 hn hn0_13 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1395) (fg_km1_d2 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1395)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1410) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1410) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1381) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1381)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1410) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1410) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1381) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1381)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1289) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1410) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1289) (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1381)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1410) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1410) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1381) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1381)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1341) (fg_km1_d1 hn hr0_5 rfl (le_of_ble rfl) s_W5_rim_p_1410) (fg_km2_d2 hn hn1_5 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1341) (fg_km4 hn hn1_5 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1341)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1410) (fg_km1_d1 hn hr0_5 rfl (le_of_ble rfl) s_W5_rim_p_1410) (fg_km1_d2 hn hn0_13 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1381) (fg_km4 hn hn1_5 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1378)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1287) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1287) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1407) (fg_km3 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1287)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1289) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1287) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1289) (fg_km4 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1289)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1287) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1287) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1350) (fg_km3 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1287)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1341) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1287) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1341) (fg_km4 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1341)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1287) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1287) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1378) (fg_km3 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1287)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1289) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1407) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1289) (fg_km4 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1289)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1350) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1407) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1350) (fg_km4 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1350)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1341) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1407) (fg_km2_d2 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1341) (fg_km4 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1341)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1378) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1407) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1378) (fg_km4 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1378)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1289) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1289) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1350) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1289)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1341) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1289) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1341) (fg_km4 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1341)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1289) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1289) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1378) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1289)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1341) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1350) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1341) (fg_km4 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1341)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1350) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1350) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1378) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1350)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1341) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1341) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1378) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1341)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_W5_rim_p_1412 : FcLB (evalCNF [[2, 7], [5, 13], [10, 11], [3, 9, 10], [7, 9, 11, 13]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1039

theorem s_W5_rim_p_1413 : FcLB (evalCNF [[10], [7, 11]]) 2 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1251

theorem s_W5_rim_p_1414 : FcLB (evalCNF [[3, 10], [7, 11]]) 3 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1413

theorem s_W5_rim_p_1415 : FcLB (evalCNF [[12], [3, 10], [7, 11]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1414

theorem s_W5_rim_p_1416 : FcLB (evalCNF [[3, 10], [5, 12], [7, 11], [10, 11, 12]]) 7 :=
  cnf_f1_pair_cc (v1 := 5) (v2 := 7) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_W5_rim_p_1351 s_W5_rim_p_1084 s_W5_rim_p_1415 s_W5_rim_p_1088 s_W5_rim_p_1091

theorem s_W5_rim_p_1417 : FcLB (evalCNF [[2, 7], [3, 10], [5, 12], [7, 11], [10, 11, 12]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1416

theorem s_W5_rim_p_1418 : FcLB (evalCNF [[10, 11], [3, 9, 10], [7, 9, 11]]) 6 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_989

theorem s_W5_rim_p_1419 : FcLB (evalCNF [[2, 7], [10, 11], [3, 9, 10], [7, 9, 11]]) 7 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1418

theorem s_W5_rim_p_1420 : FcLB (evalCNF [[5], [2, 7], [10, 11], [3, 9, 10], [7, 9, 11]]) 8 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1419

theorem s_W5_rim_p_1421 : FcLB (evalCNF [[3, 9], [11, 12], [7, 9, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_1422 : FcLB (evalCNF [[7], [3, 9], [11, 12]]) 4 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1099

theorem s_W5_rim_p_1423 : FcLB (evalCNF [[11], [2, 7], [3, 9]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1188

theorem s_W5_rim_p_1424 : FcLB (evalCNF [[7], [11], [3, 9]]) 3 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1104

theorem s_W5_rim_p_1425 : FcLB (evalCNF [[2, 7], [3, 9], [11, 12], [7, 9, 11]]) 7 :=
  cnf_f1_pair_cc (v1 := 2) (v2 := 12) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_W5_rim_p_1421 s_W5_rim_p_1215 s_W5_rim_p_1422 s_W5_rim_p_1423 s_W5_rim_p_1424

theorem s_W5_rim_p_1426 : FcLB (evalCNF [[2, 7], [3, 9], [5, 12], [11, 12], [7, 9, 11]]) 8 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1425

theorem s_W5_rim_p_1427 : FcLB (evalCNF [[7], [5, 12], [9, 10], [10, 12]]) 5 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_818

theorem s_W5_rim_p_1428 : FcLB (evalCNF [[5, 12], [7, 9], [9, 10], [10, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_1429 : FcLB (evalCNF [[2, 7], [5, 12], [7, 9], [9, 10], [10, 12]]) 7 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W5_rim_p_1427 s_W5_rim_p_1428

theorem s_W5_rim_p_1430 : FcLB (evalCNF [[2, 7], [5, 12], [7, 9], [10, 12], [3, 9, 10]]) 8 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1429

theorem s_W5_rim_p_1431 : FcLB (evalCNF [[3, 9, 10], [7, 9, 11], [10, 11, 12]]) 7 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1110

theorem s_W5_rim_p_1432 : FcLB (evalCNF [[2, 7], [3, 9, 10], [7, 9, 11], [10, 11, 12]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1431

theorem s_W5_rim_p_1433 : FcLB (evalCNF [[10, 11], [3, 9, 10], [7, 9, 11]]) 6 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1113

theorem s_W5_rim_p_1434 : FcLB (evalCNF [[3, 9, 10], [7, 9, 11], [10, 11, 12]]) 7 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1433

theorem s_W5_rim_p_1435 : FcLB (evalCNF [[5, 12], [3, 9, 10], [7, 9, 11], [10, 11, 12]]) 8 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1434

theorem s_W5_rim_p_1436 : FcLB (evalCNF [[2, 7], [5, 12], [7, 9, 11], [10, 11, 12]]) 7 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_1437 : FcLB (evalCNF [[2], [5, 12], [9, 11], [3, 9, 10], [10, 11, 12]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1118

theorem s_W5_rim_p_1438 : FcLB (evalCNF [[9, 10], [7, 9, 11], [10, 11, 12]]) 6 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_978

theorem s_W5_rim_p_1439 : FcLB (evalCNF [[2, 7], [9, 10], [7, 9, 11], [10, 11, 12]]) 7 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1438

theorem s_W5_rim_p_1440 : FcLB (evalCNF [[2, 7], [5, 12], [9, 10], [7, 9, 11], [10, 11, 12]]) 8 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1439

theorem s_W5_rim_p_1441 : FcLB (evalCNF [[7], [5, 12], [3, 9, 10], [10, 11, 12]]) 7 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1120

theorem s_W5_rim_p_1442 : FcLB (evalCNF [[2, 7], [9, 10], [7, 9, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_1443 : FcLB (evalCNF [[2, 7], [3, 9, 10], [7, 9, 11]]) 6 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1442

theorem s_W5_rim_p_1444 : FcLB (evalCNF [[12], [2, 7], [3, 9, 10], [7, 9, 11]]) 7 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1443

theorem s_W5_rim_p_1445 : FcLB (evalCNF [[2, 7], [5, 12], [3, 9, 10], [7, 9, 11], [10, 11, 12]]) 10 :=
  have hn : isNormCNF [[2, 7], [5, 12], [3, 9, 10], [7, 9, 11], [10, 11, 12]] = true := rfl
  have hr0_2 : restrictCNF [[2, 7], [5, 12], [3, 9, 10], [7, 9, 11], [10, 11, 12]] 2 false = [[7], [5, 12], [3, 9, 10], [10, 11, 12]] := rfl
  have hn0_2 : isNormCNF [[7], [5, 12], [3, 9, 10], [10, 11, 12]] = true := rfl
  have hr1_2 : restrictCNF [[2, 7], [5, 12], [3, 9, 10], [7, 9, 11], [10, 11, 12]] 2 true = [[5, 12], [3, 9, 10], [7, 9, 11], [10, 11, 12]] := rfl
  have hn1_2 : isNormCNF [[5, 12], [3, 9, 10], [7, 9, 11], [10, 11, 12]] = true := rfl
  have hr0_3 : restrictCNF [[2, 7], [5, 12], [3, 9, 10], [7, 9, 11], [10, 11, 12]] 3 false = [[2, 7], [5, 12], [9, 10], [7, 9, 11], [10, 11, 12]] := rfl
  have hn0_3 : isNormCNF [[2, 7], [5, 12], [9, 10], [7, 9, 11], [10, 11, 12]] = true := rfl
  have hr1_3 : restrictCNF [[2, 7], [5, 12], [3, 9, 10], [7, 9, 11], [10, 11, 12]] 3 true = [[2, 7], [5, 12], [7, 9, 11], [10, 11, 12]] := rfl
  have hn1_3 : isNormCNF [[2, 7], [5, 12], [7, 9, 11], [10, 11, 12]] = true := rfl
  have hr0_5 : restrictCNF [[2, 7], [5, 12], [3, 9, 10], [7, 9, 11], [10, 11, 12]] 5 false = [[12], [2, 7], [3, 9, 10], [7, 9, 11]] := rfl
  have hn0_5 : isNormCNF [[12], [2, 7], [3, 9, 10], [7, 9, 11]] = true := rfl
  have hr1_5 : restrictCNF [[2, 7], [5, 12], [3, 9, 10], [7, 9, 11], [10, 11, 12]] 5 true = [[2, 7], [3, 9, 10], [7, 9, 11], [10, 11, 12]] := rfl
  have hn1_5 : isNormCNF [[2, 7], [3, 9, 10], [7, 9, 11], [10, 11, 12]] = true := rfl
  have hr0_7 : restrictCNF [[2, 7], [5, 12], [3, 9, 10], [7, 9, 11], [10, 11, 12]] 7 false = [[2], [5, 12], [9, 11], [3, 9, 10], [10, 11, 12]] := rfl
  have hn0_7 : isNormCNF [[2], [5, 12], [9, 11], [3, 9, 10], [10, 11, 12]] = true := rfl
  have hr1_7 : restrictCNF [[2, 7], [5, 12], [3, 9, 10], [7, 9, 11], [10, 11, 12]] 7 true = [[5, 12], [3, 9, 10], [10, 11, 12]] := rfl
  have hn1_7 : isNormCNF [[5, 12], [3, 9, 10], [10, 11, 12]] = true := rfl
  have hr0_9 : restrictCNF [[2, 7], [5, 12], [3, 9, 10], [7, 9, 11], [10, 11, 12]] 9 false = [[2, 7], [3, 10], [5, 12], [7, 11], [10, 11, 12]] := rfl
  have hr1_9 : restrictCNF [[2, 7], [5, 12], [3, 9, 10], [7, 9, 11], [10, 11, 12]] 9 true = [[2, 7], [5, 12], [10, 11, 12]] := rfl
  have hn1_9 : isNormCNF [[2, 7], [5, 12], [10, 11, 12]] = true := rfl
  have hr0_10 : restrictCNF [[2, 7], [5, 12], [3, 9, 10], [7, 9, 11], [10, 11, 12]] 10 false = [[2, 7], [3, 9], [5, 12], [11, 12], [7, 9, 11]] := rfl
  have hn0_10 : isNormCNF [[2, 7], [3, 9], [5, 12], [11, 12], [7, 9, 11]] = true := rfl
  have hr1_10 : restrictCNF [[2, 7], [5, 12], [3, 9, 10], [7, 9, 11], [10, 11, 12]] 10 true = [[2, 7], [5, 12], [7, 9, 11]] := rfl
  have hn1_10 : isNormCNF [[2, 7], [5, 12], [7, 9, 11]] = true := rfl
  have hr0_11 : restrictCNF [[2, 7], [5, 12], [3, 9, 10], [7, 9, 11], [10, 11, 12]] 11 false = [[2, 7], [5, 12], [7, 9], [10, 12], [3, 9, 10]] := rfl
  have hn0_11 : isNormCNF [[2, 7], [5, 12], [7, 9], [10, 12], [3, 9, 10]] = true := rfl
  have hr1_11 : restrictCNF [[2, 7], [5, 12], [3, 9, 10], [7, 9, 11], [10, 11, 12]] 11 true = [[2, 7], [5, 12], [3, 9, 10]] := rfl
  have hn1_11 : isNormCNF [[2, 7], [5, 12], [3, 9, 10]] = true := rfl
  have hr0_12 : restrictCNF [[2, 7], [5, 12], [3, 9, 10], [7, 9, 11], [10, 11, 12]] 12 false = [[5], [2, 7], [10, 11], [3, 9, 10], [7, 9, 11]] := rfl
  have hn0_12 : isNormCNF [[5], [2, 7], [10, 11], [3, 9, 10], [7, 9, 11]] = true := rfl
  have hr1_12 : restrictCNF [[2, 7], [5, 12], [3, 9, 10], [7, 9, 11], [10, 11, 12]] 12 true = [[2, 7], [3, 9, 10], [7, 9, 11]] := rfl
  have hn1_12 : isNormCNF [[2, 7], [3, 9, 10], [7, 9, 11]] = true := rfl
  cnf_first_gate (vs := [2, 3, 5, 7, 9, 10, 11, 12]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_W5_rim_p_1441) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_W5_rim_p_1441) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_W5_rim_p_1435) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_W5_rim_p_1435)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1444) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1432) (fg_km2_d2 hn hn1_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1444) (fg_km2_d2 hn hn1_2 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1432)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1441) (fg_km4 hn hn0_2 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1437) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1435) (fg_km1_d1 hn hr1_2 rfl (le_of_ble rfl) s_W5_rim_p_1435)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1417) (fg_km1_d2 hn hn1_9 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1441) (fg_km2_d2 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1417) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1435)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1426) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1441) (fg_km2_d2 hn hn1_2 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1426) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1435)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1430) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1441) (fg_km2_d2 hn hn1_2 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1430) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1435)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1441) (fg_km1_d2 hn hn1_12 hr0_2 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1441) (fg_km1_d2 hn hn0_12 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1435) (fg_km1_d2 hn hn1_12 hr1_2 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1435)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1444) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1432) (fg_km2_d2 hn hn1_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1444) (fg_km2_d2 hn hn1_3 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1432)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1437) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1440) (fg_km2_d2 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1437) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1436)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1417) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_W5_rim_p_1440) (fg_km2_d2 hn hn1_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1417) (fg_km4 hn hn1_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1417)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1426) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_W5_rim_p_1440) (fg_km2_d2 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1426) (fg_km4 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1426)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1430) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1440) (fg_km2_d2 hn hn1_3 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1430) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1436)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1420) (fg_km1_d2 hn hn1_12 hr0_3 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1440) (fg_km2_d2 hn hn1_3 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1420) (fg_km1_d2 hn hn1_12 hr1_3 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1436)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1444) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1444) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1432) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1432)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1417) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1444) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1417) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1432)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1444) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1444) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1432) (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1432)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1444) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1444) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1432) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1432)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1444) (fg_km4 hn hn0_5 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1420) (fg_km1_d2 hn hn0_12 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1432) (fg_km1_d1 hn hr1_5 rfl (le_of_ble rfl) s_W5_rim_p_1432)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1417) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1437) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1417) (fg_km4 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1417)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1426) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1437) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1426) (fg_km4 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1426)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1430) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1437) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1430) (fg_km4 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1430)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1420) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1437) (fg_km2_d2 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1420) (fg_km4 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1420)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1417) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1417) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1426) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1417)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1417) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1417) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1430) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1417)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1417) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1417) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1420) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1417)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1430) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1426) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1430) (fg_km4 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1430)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1426) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1426) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1420) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1426)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1430) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1430) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1420) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1430)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_W5_rim_p_1446 : FcLB (evalCNF [[2, 7], [3, 9], [7, 9, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_1447 : FcLB (evalCNF [[2, 7], [3, 9], [7, 9, 11, 13]]) 6 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1446

theorem s_W5_rim_p_1448 : FcLB (evalCNF [[2], [3, 9]]) 2 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1130

theorem s_W5_rim_p_1449 : FcLB (evalCNF [[2, 7], [3, 9]]) 3 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1448

theorem s_W5_rim_p_1450 : FcLB (evalCNF [[12], [2, 7], [3, 9]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1449

theorem s_W5_rim_p_1451 : FcLB (evalCNF [[2, 7], [3, 9], [12, 13]]) 5 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1450

theorem s_W5_rim_p_1452 : FcLB (evalCNF [[2, 7], [3, 9], [7, 9, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_1453 : FcLB (evalCNF [[12], [2, 7], [3, 9], [7, 9, 13]]) 6 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1452

theorem s_W5_rim_p_1454 : FcLB (evalCNF [[2, 7], [3, 9]]) 3 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1182

theorem s_W5_rim_p_1455 : FcLB (evalCNF [[13], [2, 7], [3, 9]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1454

theorem s_W5_rim_p_1456 : FcLB (evalCNF [[11], [13], [2, 7], [3, 9]]) 5 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1455

theorem s_W5_rim_p_1457 : FcLB (evalCNF [[12], [2, 7], [3, 9], [7, 9, 11]]) 6 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1446

theorem s_W5_rim_p_1458 : FcLB (evalCNF [[2, 7], [3, 9], [11, 12], [12, 13], [7, 9, 11, 13]]) 9 :=
  have hn : isNormCNF [[2, 7], [3, 9], [11, 12], [12, 13], [7, 9, 11, 13]] = true := rfl
  have hr0_2 : restrictCNF [[2, 7], [3, 9], [11, 12], [12, 13], [7, 9, 11, 13]] 2 false = [[7], [3, 9], [11, 12], [12, 13]] := rfl
  have hn0_2 : isNormCNF [[7], [3, 9], [11, 12], [12, 13]] = true := rfl
  have hr1_2 : restrictCNF [[2, 7], [3, 9], [11, 12], [12, 13], [7, 9, 11, 13]] 2 true = [[3, 9], [11, 12], [12, 13], [7, 9, 11, 13]] := rfl
  have hn1_2 : isNormCNF [[3, 9], [11, 12], [12, 13], [7, 9, 11, 13]] = true := rfl
  have hr0_3 : restrictCNF [[2, 7], [3, 9], [11, 12], [12, 13], [7, 9, 11, 13]] 3 false = [[9], [2, 7], [11, 12], [12, 13]] := rfl
  have hn0_3 : isNormCNF [[9], [2, 7], [11, 12], [12, 13]] = true := rfl
  have hr1_3 : restrictCNF [[2, 7], [3, 9], [11, 12], [12, 13], [7, 9, 11, 13]] 3 true = [[2, 7], [11, 12], [12, 13], [7, 9, 11, 13]] := rfl
  have hn1_3 : isNormCNF [[2, 7], [11, 12], [12, 13], [7, 9, 11, 13]] = true := rfl
  have hr0_7 : restrictCNF [[2, 7], [3, 9], [11, 12], [12, 13], [7, 9, 11, 13]] 7 false = [[2], [3, 9], [11, 12], [12, 13], [9, 11, 13]] := rfl
  have hn0_7 : isNormCNF [[2], [3, 9], [11, 12], [12, 13], [9, 11, 13]] = true := rfl
  have hr1_7 : restrictCNF [[2, 7], [3, 9], [11, 12], [12, 13], [7, 9, 11, 13]] 7 true = [[3, 9], [11, 12], [12, 13]] := rfl
  have hn1_7 : isNormCNF [[3, 9], [11, 12], [12, 13]] = true := rfl
  have hr0_9 : restrictCNF [[2, 7], [3, 9], [11, 12], [12, 13], [7, 9, 11, 13]] 9 false = [[3], [2, 7], [11, 12], [12, 13], [7, 11, 13]] := rfl
  have hn0_9 : isNormCNF [[3], [2, 7], [11, 12], [12, 13], [7, 11, 13]] = true := rfl
  have hr1_9 : restrictCNF [[2, 7], [3, 9], [11, 12], [12, 13], [7, 9, 11, 13]] 9 true = [[2, 7], [11, 12], [12, 13]] := rfl
  have hn1_9 : isNormCNF [[2, 7], [11, 12], [12, 13]] = true := rfl
  have hr0_11 : restrictCNF [[2, 7], [3, 9], [11, 12], [12, 13], [7, 9, 11, 13]] 11 false = [[12], [2, 7], [3, 9], [7, 9, 13]] := rfl
  have hr1_11 : restrictCNF [[2, 7], [3, 9], [11, 12], [12, 13], [7, 9, 11, 13]] 11 true = [[2, 7], [3, 9], [12, 13]] := rfl
  have hn1_11 : isNormCNF [[2, 7], [3, 9], [12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[2, 7], [3, 9], [11, 12], [12, 13], [7, 9, 11, 13]] 12 false = [[11], [13], [2, 7], [3, 9]] := rfl
  have hn0_12 : isNormCNF [[11], [13], [2, 7], [3, 9]] = true := rfl
  have hr1_12 : restrictCNF [[2, 7], [3, 9], [11, 12], [12, 13], [7, 9, 11, 13]] 12 true = [[2, 7], [3, 9], [7, 9, 11, 13]] := rfl
  have hn1_12 : isNormCNF [[2, 7], [3, 9], [7, 9, 11, 13]] = true := rfl
  have hr0_13 : restrictCNF [[2, 7], [3, 9], [11, 12], [12, 13], [7, 9, 11, 13]] 13 false = [[12], [2, 7], [3, 9], [7, 9, 11]] := rfl
  have hn0_13 : isNormCNF [[12], [2, 7], [3, 9], [7, 9, 11]] = true := rfl
  have hr1_13 : restrictCNF [[2, 7], [3, 9], [11, 12], [12, 13], [7, 9, 11, 13]] 13 true = [[2, 7], [3, 9], [11, 12]] := rfl
  have hn1_13 : isNormCNF [[2, 7], [3, 9], [11, 12]] = true := rfl
  cnf_first_gate (vs := [2, 3, 7, 9, 11, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km3 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_W5_rim_p_1225) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_W5_rim_p_1227) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_W5_rim_p_1225) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_W5_rim_p_1225)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1217) (fg_km4 hn hn0_2 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1217) (fg_km2_d2 hn hn1_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1217) (fg_km1_d1 hn hr1_2 rfl (le_of_ble rfl) s_W5_rim_p_1225)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1214) (fg_km4 hn hn0_2 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1214) (fg_km2_d2 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1214) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1225)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1453) (fg_km3 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1225) (fg_km2_d2 hn hn1_2 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1453) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1225)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_12 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1225) (fg_km2_d2 hn hn0_2 hr0_2 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1447) (fg_km1_d2 hn hn0_12 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1225) (fg_km2_d2 hn hn1_2 hr1_2 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1447)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1457) (fg_km3 hn hn1_13 hr1_2 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1225) (fg_km1_d2 hn hn0_13 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1225) (fg_km1_d2 hn hn1_13 hr1_2 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1225)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1217) (fg_km4 hn hn0_3 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1217) (fg_km2_d2 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1217) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1227)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1214) (fg_km4 hn hn0_3 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1214) (fg_km2_d2 hn hn1_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1214) (fg_km1_d1 hn hr1_3 rfl (le_of_ble rfl) s_W5_rim_p_1227)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1453) (fg_km3 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1227) (fg_km2_d2 hn hn1_3 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1453) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1227)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_12 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1227) (fg_km2_d2 hn hn0_3 hr0_3 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1447) (fg_km1_d2 hn hn0_12 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1227) (fg_km2_d2 hn hn1_3 hr1_3 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1447)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1457) (fg_km3 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1227) (fg_km1_d2 hn hn0_13 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1227) (fg_km1_d2 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1227)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1217) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1217) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1214) (fg_km3 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1217)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1453) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1217) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1453) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1217)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1217) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1217) (fg_km3 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1217) (fg_km2_d2 hn hn1_7 hr1_7 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1447)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1217) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1217) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1457) (fg_km3 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1217)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1453) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1214) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1453) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1214)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1214) (fg_km2_d2 hn hn0_9 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1447) (fg_km3 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1214) (fg_km2_d2 hn hn1_9 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1447)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1214) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1214) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1457) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1214)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1453) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1453) (fg_km5 hn hn0_12 hr1_11 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1451 rfl (le_of_ble rfl) s_W5_rim_p_1453) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1447)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1453) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1453) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1457) (fg_km5 hn hn1_13 hr1_11 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1451 rfl (le_of_ble rfl) s_W5_rim_p_1453)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1457) (fg_km5 hn hn1_13 hr0_12 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1456 rfl (le_of_ble rfl) s_W5_rim_p_1447) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1447) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1447)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_W5_rim_p_1459 : FcLB (evalCNF [[2, 7], [3, 9], [11, 12], [5, 12, 13], [7, 9, 11, 13]]) 10 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1458

theorem s_W5_rim_p_1460 : FcLB (evalCNF [[2], [3, 9, 10], [5, 12, 13], [9, 11, 13], [10, 11, 12]]) 10 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1146

theorem s_W5_rim_p_1461 : FcLB (evalCNF [[12, 13], [3, 9, 10], [10, 11, 12], [7, 9, 11, 13]]) 9 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1148

theorem s_W5_rim_p_1462 : FcLB (evalCNF [[3, 9, 10], [5, 12, 13], [10, 11, 12], [7, 9, 11, 13]]) 10 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1461

theorem s_W5_rim_p_1463 : FcLB (evalCNF [[5, 12, 13], [10, 11, 12], [7, 9, 11, 13]]) 8 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_865

theorem s_W5_rim_p_1464 : FcLB (evalCNF [[2, 7], [5, 12, 13], [10, 11, 12], [7, 9, 11, 13]]) 9 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1463

theorem s_W5_rim_p_1465 : FcLB (evalCNF [[3, 9, 10], [10, 11, 12], [7, 9, 11, 13]]) 8 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1151

theorem s_W5_rim_p_1466 : FcLB (evalCNF [[2, 7], [3, 9, 10], [10, 11, 12], [7, 9, 11, 13]]) 9 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1465

theorem s_W5_rim_p_1467 : FcLB (evalCNF [[10, 12], [3, 9, 10], [5, 12, 13], [7, 9, 13]]) 8 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1156

theorem s_W5_rim_p_1468 : FcLB (evalCNF [[2, 7], [10, 12], [3, 9, 10], [5, 12, 13], [7, 9, 13]]) 9 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1467

theorem s_W5_rim_p_1469 : FcLB (evalCNF [[9, 10], [5, 12, 13], [10, 11, 12], [7, 9, 11, 13]]) 9 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_882

theorem s_W5_rim_p_1470 : FcLB (evalCNF [[2, 7], [9, 10], [5, 12, 13], [10, 11, 12], [7, 9, 11, 13]]) 10 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1469

theorem s_W5_rim_p_1471 : FcLB (evalCNF [[2, 7], [12, 13], [3, 9, 10], [10, 11, 12], [7, 9, 11, 13]]) 10 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1461

set_option maxHeartbeats 4000000 in
theorem s_W5_rim_p_1472 : FcLB (evalCNF [[2, 7], [3, 9, 10], [5, 12, 13], [10, 11, 12], [7, 9, 11, 13]]) 12 :=
  have hn : isNormCNF [[2, 7], [3, 9, 10], [5, 12, 13], [10, 11, 12], [7, 9, 11, 13]] = true := rfl
  have hr0_2 : restrictCNF [[2, 7], [3, 9, 10], [5, 12, 13], [10, 11, 12], [7, 9, 11, 13]] 2 false = [[7], [3, 9, 10], [5, 12, 13], [10, 11, 12]] := rfl
  have hn0_2 : isNormCNF [[7], [3, 9, 10], [5, 12, 13], [10, 11, 12]] = true := rfl
  have hr1_2 : restrictCNF [[2, 7], [3, 9, 10], [5, 12, 13], [10, 11, 12], [7, 9, 11, 13]] 2 true = [[3, 9, 10], [5, 12, 13], [10, 11, 12], [7, 9, 11, 13]] := rfl
  have hn1_2 : isNormCNF [[3, 9, 10], [5, 12, 13], [10, 11, 12], [7, 9, 11, 13]] = true := rfl
  have hr0_3 : restrictCNF [[2, 7], [3, 9, 10], [5, 12, 13], [10, 11, 12], [7, 9, 11, 13]] 3 false = [[2, 7], [9, 10], [5, 12, 13], [10, 11, 12], [7, 9, 11, 13]] := rfl
  have hr1_3 : restrictCNF [[2, 7], [3, 9, 10], [5, 12, 13], [10, 11, 12], [7, 9, 11, 13]] 3 true = [[2, 7], [5, 12, 13], [10, 11, 12], [7, 9, 11, 13]] := rfl
  have hn1_3 : isNormCNF [[2, 7], [5, 12, 13], [10, 11, 12], [7, 9, 11, 13]] = true := rfl
  have hr0_5 : restrictCNF [[2, 7], [3, 9, 10], [5, 12, 13], [10, 11, 12], [7, 9, 11, 13]] 5 false = [[2, 7], [12, 13], [3, 9, 10], [10, 11, 12], [7, 9, 11, 13]] := rfl
  have hn0_5 : isNormCNF [[2, 7], [12, 13], [3, 9, 10], [10, 11, 12], [7, 9, 11, 13]] = true := rfl
  have hr1_5 : restrictCNF [[2, 7], [3, 9, 10], [5, 12, 13], [10, 11, 12], [7, 9, 11, 13]] 5 true = [[2, 7], [3, 9, 10], [10, 11, 12], [7, 9, 11, 13]] := rfl
  have hn1_5 : isNormCNF [[2, 7], [3, 9, 10], [10, 11, 12], [7, 9, 11, 13]] = true := rfl
  have hr0_7 : restrictCNF [[2, 7], [3, 9, 10], [5, 12, 13], [10, 11, 12], [7, 9, 11, 13]] 7 false = [[2], [3, 9, 10], [5, 12, 13], [9, 11, 13], [10, 11, 12]] := rfl
  have hn0_7 : isNormCNF [[2], [3, 9, 10], [5, 12, 13], [9, 11, 13], [10, 11, 12]] = true := rfl
  have hr1_7 : restrictCNF [[2, 7], [3, 9, 10], [5, 12, 13], [10, 11, 12], [7, 9, 11, 13]] 7 true = [[3, 9, 10], [5, 12, 13], [10, 11, 12]] := rfl
  have hn1_7 : isNormCNF [[3, 9, 10], [5, 12, 13], [10, 11, 12]] = true := rfl
  have hr0_9 : restrictCNF [[2, 7], [3, 9, 10], [5, 12, 13], [10, 11, 12], [7, 9, 11, 13]] 9 false = [[2, 7], [3, 10], [5, 12, 13], [7, 11, 13], [10, 11, 12]] := rfl
  have hn0_9 : isNormCNF [[2, 7], [3, 10], [5, 12, 13], [7, 11, 13], [10, 11, 12]] = true := rfl
  have hr1_9 : restrictCNF [[2, 7], [3, 9, 10], [5, 12, 13], [10, 11, 12], [7, 9, 11, 13]] 9 true = [[2, 7], [5, 12, 13], [10, 11, 12]] := rfl
  have hn1_9 : isNormCNF [[2, 7], [5, 12, 13], [10, 11, 12]] = true := rfl
  have hr0_10 : restrictCNF [[2, 7], [3, 9, 10], [5, 12, 13], [10, 11, 12], [7, 9, 11, 13]] 10 false = [[2, 7], [3, 9], [11, 12], [5, 12, 13], [7, 9, 11, 13]] := rfl
  have hn0_10 : isNormCNF [[2, 7], [3, 9], [11, 12], [5, 12, 13], [7, 9, 11, 13]] = true := rfl
  have hr1_10 : restrictCNF [[2, 7], [3, 9, 10], [5, 12, 13], [10, 11, 12], [7, 9, 11, 13]] 10 true = [[2, 7], [5, 12, 13], [7, 9, 11, 13]] := rfl
  have hn1_10 : isNormCNF [[2, 7], [5, 12, 13], [7, 9, 11, 13]] = true := rfl
  have hr0_11 : restrictCNF [[2, 7], [3, 9, 10], [5, 12, 13], [10, 11, 12], [7, 9, 11, 13]] 11 false = [[2, 7], [10, 12], [3, 9, 10], [5, 12, 13], [7, 9, 13]] := rfl
  have hn0_11 : isNormCNF [[2, 7], [10, 12], [3, 9, 10], [5, 12, 13], [7, 9, 13]] = true := rfl
  have hr1_11 : restrictCNF [[2, 7], [3, 9, 10], [5, 12, 13], [10, 11, 12], [7, 9, 11, 13]] 11 true = [[2, 7], [3, 9, 10], [5, 12, 13]] := rfl
  have hn1_11 : isNormCNF [[2, 7], [3, 9, 10], [5, 12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[2, 7], [3, 9, 10], [5, 12, 13], [10, 11, 12], [7, 9, 11, 13]] 12 false = [[2, 7], [5, 13], [10, 11], [3, 9, 10], [7, 9, 11, 13]] := rfl
  have hn0_12 : isNormCNF [[2, 7], [5, 13], [10, 11], [3, 9, 10], [7, 9, 11, 13]] = true := rfl
  have hr1_12 : restrictCNF [[2, 7], [3, 9, 10], [5, 12, 13], [10, 11, 12], [7, 9, 11, 13]] 12 true = [[2, 7], [3, 9, 10], [7, 9, 11, 13]] := rfl
  have hn1_12 : isNormCNF [[2, 7], [3, 9, 10], [7, 9, 11, 13]] = true := rfl
  have hr0_13 : restrictCNF [[2, 7], [3, 9, 10], [5, 12, 13], [10, 11, 12], [7, 9, 11, 13]] 13 false = [[2, 7], [5, 12], [3, 9, 10], [7, 9, 11], [10, 11, 12]] := rfl
  have hn0_13 : isNormCNF [[2, 7], [5, 12], [3, 9, 10], [7, 9, 11], [10, 11, 12]] = true := rfl
  have hr1_13 : restrictCNF [[2, 7], [3, 9, 10], [5, 12, 13], [10, 11, 12], [7, 9, 11, 13]] 13 true = [[2, 7], [3, 9, 10], [10, 11, 12]] := rfl
  have hn1_13 : isNormCNF [[2, 7], [3, 9, 10], [10, 11, 12]] = true := rfl
  cnf_first_gate (vs := [2, 3, 5, 7, 9, 10, 11, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_W5_rim_p_1470) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_W5_rim_p_1464) (fg_km2_d2 hn hn1_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_W5_rim_p_1470) (fg_km2_d2 hn hn1_2 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_W5_rim_p_1464)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1471) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1466) (fg_km2_d2 hn hn1_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1471) (fg_km2_d2 hn hn1_2 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1466)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1460) (fg_km4 hn hn0_2 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1460) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1462) (fg_km1_d1 hn hr1_2 rfl (le_of_ble rfl) s_W5_rim_p_1462)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1286) (fg_km4 hn hn0_2 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1286) (fg_km2_d2 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1286) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1462)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1459) (fg_km4 hn hn0_2 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1459) (fg_km2_d2 hn hn1_2 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1459) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1462)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1468) (fg_km3 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1462) (fg_km2_d2 hn hn1_2 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1468) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1462)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1412) (fg_km4 hn hn0_2 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1412) (fg_km2_d2 hn hn1_2 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1412) (fg_km1_d2 hn hn1_12 hr1_2 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1462)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1445) (fg_km4 hn hn0_2 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1445) (fg_km2_d2 hn hn1_2 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1445) (fg_km1_d2 hn hn1_13 hr1_2 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1462)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1470) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1470) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1464) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1464)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1470) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1470) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1464) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1464)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1470) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_W5_rim_p_1470) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1464) (fg_km4 hn hn1_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1286)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1470) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_W5_rim_p_1470) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1464) (fg_km4 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1459)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1470) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1470) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1464) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1464)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1470) (fg_km1_d2 hn hn1_12 hr0_3 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1470) (fg_km1_d2 hn hn0_12 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1464) (fg_km1_d2 hn hn1_12 hr1_3 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1464)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1470) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1470) (fg_km1_d2 hn hn0_13 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1464) (fg_km1_d2 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1464)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1471) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1471) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1466) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1466)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1286) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1471) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1286) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1466)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1459) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1471) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1459) (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1466)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1471) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1471) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1466) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1466)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1412) (fg_km1_d1 hn hr0_5 rfl (le_of_ble rfl) s_W5_rim_p_1471) (fg_km2_d2 hn hn1_5 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1412) (fg_km4 hn hn1_5 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1412)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1445) (fg_km1_d1 hn hr0_5 rfl (le_of_ble rfl) s_W5_rim_p_1471) (fg_km2_d2 hn hn1_5 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1445) (fg_km4 hn hn1_5 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1445)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1286) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1460) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1286) (fg_km4 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1286)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1459) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1460) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1459) (fg_km4 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1459)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1468) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1460) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1468) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1460)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1412) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1460) (fg_km2_d2 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1412) (fg_km4 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1412)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1445) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1460) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1445) (fg_km4 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1445)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1286) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1286) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1459) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1286)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1286) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1286) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1468) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1286)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1286) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1286) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1412) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1286)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1286) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1286) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1445) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1286)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1459) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1459) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1468) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1459)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1459) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1459) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1412) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1459)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1445) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1459) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1445) (fg_km4 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1445)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1412) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1468) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1412) (fg_km4 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1412)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1445) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1468) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1445) (fg_km4 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1445)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1445) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1412) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1445) (fg_km4 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1445)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_W5_rim_p_1473 : FcLB (evalCNF [[1], [2, 7], [3, 9, 10], [5, 12, 13], [10, 11, 12], [7, 9, 11, 13]]) 13 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1472

theorem s_W5_rim_p_1474 : FcLB (evalCNF [[1], [2, 7], [5, 12], [3, 9, 10], [7, 9, 11], [10, 11, 12]]) 11 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1445

theorem s_W5_rim_p_1475 : FcLB (evalCNF [[1, 6], [2, 7], [6, 7, 9, 11]]) 6 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1196

theorem s_W5_rim_p_1476 : FcLB (evalCNF [[10], [1, 6], [2, 7]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1200

theorem s_W5_rim_p_1477 : FcLB (evalCNF [[1, 6], [2, 7], [9, 10]]) 5 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1476

theorem s_W5_rim_p_1478 : FcLB (evalCNF [[10], [1, 6], [2, 7], [6, 7, 9]]) 6 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1236

theorem s_W5_rim_p_1479 : FcLB (evalCNF [[9], [11], [1, 6], [2, 7]]) 5 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1238

theorem s_W5_rim_p_1480 : FcLB (evalCNF [[10], [1, 6], [2, 7], [6, 7, 11]]) 6 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1196

theorem s_W5_rim_p_1481 : FcLB (evalCNF [[1, 6], [2, 7], [9, 10], [10, 11], [6, 7, 9, 11]]) 9 :=
  have hn : isNormCNF [[1, 6], [2, 7], [9, 10], [10, 11], [6, 7, 9, 11]] = true := rfl
  have hr0_1 : restrictCNF [[1, 6], [2, 7], [9, 10], [10, 11], [6, 7, 9, 11]] 1 false = [[6], [2, 7], [9, 10], [10, 11]] := rfl
  have hn0_1 : isNormCNF [[6], [2, 7], [9, 10], [10, 11]] = true := rfl
  have hr1_1 : restrictCNF [[1, 6], [2, 7], [9, 10], [10, 11], [6, 7, 9, 11]] 1 true = [[2, 7], [9, 10], [10, 11], [6, 7, 9, 11]] := rfl
  have hn1_1 : isNormCNF [[2, 7], [9, 10], [10, 11], [6, 7, 9, 11]] = true := rfl
  have hr0_2 : restrictCNF [[1, 6], [2, 7], [9, 10], [10, 11], [6, 7, 9, 11]] 2 false = [[7], [1, 6], [9, 10], [10, 11]] := rfl
  have hn0_2 : isNormCNF [[7], [1, 6], [9, 10], [10, 11]] = true := rfl
  have hr1_2 : restrictCNF [[1, 6], [2, 7], [9, 10], [10, 11], [6, 7, 9, 11]] 2 true = [[1, 6], [9, 10], [10, 11], [6, 7, 9, 11]] := rfl
  have hn1_2 : isNormCNF [[1, 6], [9, 10], [10, 11], [6, 7, 9, 11]] = true := rfl
  have hr0_6 : restrictCNF [[1, 6], [2, 7], [9, 10], [10, 11], [6, 7, 9, 11]] 6 false = [[1], [2, 7], [9, 10], [10, 11], [7, 9, 11]] := rfl
  have hn0_6 : isNormCNF [[1], [2, 7], [9, 10], [10, 11], [7, 9, 11]] = true := rfl
  have hr1_6 : restrictCNF [[1, 6], [2, 7], [9, 10], [10, 11], [6, 7, 9, 11]] 6 true = [[2, 7], [9, 10], [10, 11]] := rfl
  have hn1_6 : isNormCNF [[2, 7], [9, 10], [10, 11]] = true := rfl
  have hr0_7 : restrictCNF [[1, 6], [2, 7], [9, 10], [10, 11], [6, 7, 9, 11]] 7 false = [[2], [1, 6], [9, 10], [10, 11], [6, 9, 11]] := rfl
  have hn0_7 : isNormCNF [[2], [1, 6], [9, 10], [10, 11], [6, 9, 11]] = true := rfl
  have hr1_7 : restrictCNF [[1, 6], [2, 7], [9, 10], [10, 11], [6, 7, 9, 11]] 7 true = [[1, 6], [9, 10], [10, 11]] := rfl
  have hn1_7 : isNormCNF [[1, 6], [9, 10], [10, 11]] = true := rfl
  have hr0_9 : restrictCNF [[1, 6], [2, 7], [9, 10], [10, 11], [6, 7, 9, 11]] 9 false = [[10], [1, 6], [2, 7], [6, 7, 11]] := rfl
  have hn0_9 : isNormCNF [[10], [1, 6], [2, 7], [6, 7, 11]] = true := rfl
  have hr1_9 : restrictCNF [[1, 6], [2, 7], [9, 10], [10, 11], [6, 7, 9, 11]] 9 true = [[1, 6], [2, 7], [10, 11]] := rfl
  have hn1_9 : isNormCNF [[1, 6], [2, 7], [10, 11]] = true := rfl
  have hr0_10 : restrictCNF [[1, 6], [2, 7], [9, 10], [10, 11], [6, 7, 9, 11]] 10 false = [[9], [11], [1, 6], [2, 7]] := rfl
  have hn0_10 : isNormCNF [[9], [11], [1, 6], [2, 7]] = true := rfl
  have hr1_10 : restrictCNF [[1, 6], [2, 7], [9, 10], [10, 11], [6, 7, 9, 11]] 10 true = [[1, 6], [2, 7], [6, 7, 9, 11]] := rfl
  have hn1_10 : isNormCNF [[1, 6], [2, 7], [6, 7, 9, 11]] = true := rfl
  have hr0_11 : restrictCNF [[1, 6], [2, 7], [9, 10], [10, 11], [6, 7, 9, 11]] 11 false = [[10], [1, 6], [2, 7], [6, 7, 9]] := rfl
  have hr1_11 : restrictCNF [[1, 6], [2, 7], [9, 10], [10, 11], [6, 7, 9, 11]] 11 true = [[1, 6], [2, 7], [9, 10]] := rfl
  have hn1_11 : isNormCNF [[1, 6], [2, 7], [9, 10]] = true := rfl
  cnf_first_gate (vs := [1, 2, 6, 7, 9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km3 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_W5_rim_p_988) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_W5_rim_p_991) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_W5_rim_p_988) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_W5_rim_p_988)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_980) (fg_km4 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_980) (fg_km2_d2 hn hn1_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_980) (fg_km1_d1 hn hr1_1 rfl (le_of_ble rfl) s_W5_rim_p_988)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_975) (fg_km4 hn hn0_1 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_975) (fg_km2_d2 hn hn1_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_975) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_988)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1480) (fg_km3 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_988) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_988) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_988)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_988) (fg_km2_d2 hn hn0_1 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1475) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_988) (fg_km2_d2 hn hn1_1 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1475)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1478) (fg_km3 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_988) (fg_km2_d2 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1478) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_988)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_980) (fg_km4 hn hn0_2 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_980) (fg_km2_d2 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_980) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_991)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_975) (fg_km4 hn hn0_2 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_975) (fg_km2_d2 hn hn1_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_975) (fg_km1_d1 hn hr1_2 rfl (le_of_ble rfl) s_W5_rim_p_991)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1480) (fg_km3 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_991) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_991) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_991)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_991) (fg_km2_d2 hn hn0_2 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1475) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_991) (fg_km2_d2 hn hn1_2 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1475)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1478) (fg_km3 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_991) (fg_km2_d2 hn hn1_2 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1478) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_991)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_980) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_980) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_975) (fg_km3 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_980)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_980) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_980) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1480) (fg_km3 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_980)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_980) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_980) (fg_km3 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_980) (fg_km2_d2 hn hn1_6 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1475)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1478) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_980) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1478) (fg_km3 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_980)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_975) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_975) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1480) (fg_km3 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_975)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_975) (fg_km2_d2 hn hn0_7 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1475) (fg_km3 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_975) (fg_km2_d2 hn hn1_7 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1475)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1478) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_975) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1478) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_975)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1480) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1475) (fg_km6 hn hn1_9 hr1_9 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1479 rfl (le_of_ble rfl) s_W5_rim_p_1475) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1475)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1478) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1480) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1478) (fg_km6 hn hn1_9 hr1_9 hr1_11 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1477 rfl (le_of_ble rfl) s_W5_rim_p_1478)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1478) (fg_km6 hn hn0_10 hr0_10 hr1_11 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1477 rfl (le_of_ble rfl) s_W5_rim_p_1478) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1478) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1475)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_W5_rim_p_1482 : FcLB (evalCNF [[1, 6], [2, 7], [10, 11], [3, 9, 10], [6, 7, 9, 11]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1481

theorem s_W5_rim_p_1483 : FcLB (evalCNF [[5], [1, 6], [2, 7], [10, 11], [3, 9, 10], [6, 7, 9, 11]]) 11 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1482

theorem s_W5_rim_p_1484 : FcLB (evalCNF [[1, 6], [11, 12], [6, 9, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_1485 : FcLB (evalCNF [[1, 6], [11, 12]]) 3 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_2

theorem s_W5_rim_p_1486 : FcLB (evalCNF [[9], [1, 6], [11, 12]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1485

theorem s_W5_rim_p_1487 : FcLB (evalCNF [[11], [1, 6], [3, 9]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1240

theorem s_W5_rim_p_1488 : FcLB (evalCNF [[9], [11], [1, 6]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1297

theorem s_W5_rim_p_1489 : FcLB (evalCNF [[1, 6], [3, 9], [11, 12], [6, 9, 11]]) 7 :=
  cnf_f1_pair_cc (v1 := 3) (v2 := 12) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_W5_rim_p_1484 s_W5_rim_p_1127 s_W5_rim_p_1486 s_W5_rim_p_1487 s_W5_rim_p_1488

theorem s_W5_rim_p_1490 : FcLB (evalCNF [[2], [1, 6], [3, 9], [11, 12], [6, 9, 11]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1489

theorem s_W5_rim_p_1491 : FcLB (evalCNF [[2, 7], [11, 12], [7, 9, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_1492 : FcLB (evalCNF [[7], [11, 12]]) 2 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1

theorem s_W5_rim_p_1493 : FcLB (evalCNF [[2, 7], [11, 12]]) 3 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1492

theorem s_W5_rim_p_1494 : FcLB (evalCNF [[9], [2, 7], [11, 12]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1493

theorem s_W5_rim_p_1495 : FcLB (evalCNF [[7], [3, 9]]) 2 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1130

theorem s_W5_rim_p_1496 : FcLB (evalCNF [[2, 7], [3, 9]]) 3 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1495

theorem s_W5_rim_p_1497 : FcLB (evalCNF [[11], [2, 7], [3, 9]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1496

theorem s_W5_rim_p_1498 : FcLB (evalCNF [[9], [11], [2, 7]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1305

theorem s_W5_rim_p_1499 : FcLB (evalCNF [[2, 7], [3, 9], [11, 12], [7, 9, 11]]) 7 :=
  cnf_f1_pair_cc (v1 := 3) (v2 := 12) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_W5_rim_p_1491 s_W5_rim_p_1446 s_W5_rim_p_1494 s_W5_rim_p_1497 s_W5_rim_p_1498

end FcKernel.Certs
