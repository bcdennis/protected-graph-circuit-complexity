import FcKernel.CertHelpers
import FcKernel.Certs.COVER_Q3_c0
import FcKernel.Certs.COVER_Q3_c1
import FcKernel.Certs.COVER_Q3_c2
import FcKernel.Certs.COVER_Q3_c3
import FcKernel.Certs.COVER_Q3_c4

namespace FcKernel.Certs

theorem s_COVER_Q3_1250 : FcLB (evalCNF [[1], [0, 3], [3, 7], [7, 10]]) 5 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1249

theorem s_COVER_Q3_1251 : FcLB (evalCNF [[0, 1], [0, 3], [3, 7], [7, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_1252 : FcLB (evalCNF [[0, 1], [0, 3], [1, 6], [3, 7], [7, 10]]) 7 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_1250 s_COVER_Q3_1251

theorem s_COVER_Q3_1253 : FcLB (evalCNF [[0, 1], [0, 3], [1, 6], [3, 7], [6, 9], [7, 10]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1252

theorem s_COVER_Q3_1254 : FcLB (evalCNF [[3, 7], [7, 10], [8, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_1255 : FcLB (evalCNF [[0], [3, 7], [7, 10], [8, 10]]) 5 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1254

theorem s_COVER_Q3_1256 : FcLB (evalCNF [[0, 1], [0, 3], [3, 7], [7, 10], [8, 10]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_1255 s_COVER_Q3_710

theorem s_COVER_Q3_1257 : FcLB (evalCNF [[0, 1], [0, 3], [1, 6], [3, 7], [7, 10], [8, 10]]) 8 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1256

theorem s_COVER_Q3_1258 : FcLB (evalCNF [[1, 6], [6, 9], [8, 9]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_1259 : FcLB (evalCNF [[0], [1, 6], [6, 9], [8, 9]]) 5 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1258

theorem s_COVER_Q3_1260 : FcLB (evalCNF [[0, 1], [0, 3], [1, 6], [6, 9], [8, 9]]) 7 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_1259 s_COVER_Q3_1119

theorem s_COVER_Q3_1261 : FcLB (evalCNF [[0, 1], [0, 3], [1, 6], [3, 7], [6, 9], [8, 9]]) 8 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1260

theorem s_COVER_Q3_1262 : FcLB (evalCNF [[6], [3, 7], [7, 10], [8, 9], [8, 10]]) 6 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1242

theorem s_COVER_Q3_1263 : FcLB (evalCNF [[0], [6], [3, 7], [7, 10], [8, 9], [8, 10]]) 7 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1262

theorem s_COVER_Q3_1264 : FcLB (evalCNF [[7], [1, 6], [6, 9], [8, 9], [8, 10]]) 6 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1246

theorem s_COVER_Q3_1265 : FcLB (evalCNF [[0], [7], [1, 6], [6, 9], [8, 9], [8, 10]]) 7 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1264

theorem s_COVER_Q3_1266 : FcLB (evalCNF [[9], [0, 3], [3, 7], [7, 10], [8, 10]]) 6 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_710

theorem s_COVER_Q3_1267 : FcLB (evalCNF [[1], [9], [0, 3], [3, 7], [7, 10], [8, 10]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1266

theorem s_COVER_Q3_1268 : FcLB (evalCNF [[10], [0, 1], [1, 6], [6, 9], [8, 9]]) 6 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1119

theorem s_COVER_Q3_1269 : FcLB (evalCNF [[3], [10], [0, 1], [1, 6], [6, 9], [8, 9]]) 7 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1268

theorem s_COVER_Q3_1270 : FcLB (evalCNF [[0, 1], [0, 3], [1, 6], [3, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_1271 : FcLB (evalCNF [[10], [0, 1], [0, 3], [1, 6], [3, 7]]) 6 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1270

theorem s_COVER_Q3_1272 : FcLB (evalCNF [[9], [10], [0, 1], [0, 3], [1, 6], [3, 7]]) 7 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1271

theorem s_COVER_Q3_1273 : FcLB (evalCNF [[8], [0, 1], [0, 3], [3, 7], [7, 10]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1251

theorem s_COVER_Q3_1274 : FcLB (evalCNF [[6], [8], [0, 1], [0, 3], [3, 7], [7, 10]]) 7 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1273

theorem s_COVER_Q3_1275 : FcLB (evalCNF [[0, 1], [0, 3], [1, 6], [3, 7], [6, 9], [7, 10], [8, 9], [8, 10]]) 11 :=
  have hn : isNormCNF [[0, 1], [0, 3], [1, 6], [3, 7], [6, 9], [7, 10], [8, 9], [8, 10]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [0, 3], [1, 6], [3, 7], [6, 9], [7, 10], [8, 9], [8, 10]] 0 false = [[1], [3], [6, 9], [7, 10], [8, 9], [8, 10]] := rfl
  have hn0_0 : isNormCNF [[1], [3], [6, 9], [7, 10], [8, 9], [8, 10]] = true := rfl
  have hr1_0 : restrictCNF [[0, 1], [0, 3], [1, 6], [3, 7], [6, 9], [7, 10], [8, 9], [8, 10]] 0 true = [[1, 6], [3, 7], [6, 9], [7, 10], [8, 9], [8, 10]] := rfl
  have hr0_1 : restrictCNF [[0, 1], [0, 3], [1, 6], [3, 7], [6, 9], [7, 10], [8, 9], [8, 10]] 1 false = [[0], [6], [3, 7], [7, 10], [8, 9], [8, 10]] := rfl
  have hn0_1 : isNormCNF [[0], [6], [3, 7], [7, 10], [8, 9], [8, 10]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [0, 3], [1, 6], [3, 7], [6, 9], [7, 10], [8, 9], [8, 10]] 1 true = [[0, 3], [3, 7], [6, 9], [7, 10], [8, 9], [8, 10]] := rfl
  have hn1_1 : isNormCNF [[0, 3], [3, 7], [6, 9], [7, 10], [8, 9], [8, 10]] = true := rfl
  have hr0_3 : restrictCNF [[0, 1], [0, 3], [1, 6], [3, 7], [6, 9], [7, 10], [8, 9], [8, 10]] 3 false = [[0], [7], [1, 6], [6, 9], [8, 9], [8, 10]] := rfl
  have hn0_3 : isNormCNF [[0], [7], [1, 6], [6, 9], [8, 9], [8, 10]] = true := rfl
  have hr1_3 : restrictCNF [[0, 1], [0, 3], [1, 6], [3, 7], [6, 9], [7, 10], [8, 9], [8, 10]] 3 true = [[0, 1], [1, 6], [6, 9], [7, 10], [8, 9], [8, 10]] := rfl
  have hn1_3 : isNormCNF [[0, 1], [1, 6], [6, 9], [7, 10], [8, 9], [8, 10]] = true := rfl
  have hr0_6 : restrictCNF [[0, 1], [0, 3], [1, 6], [3, 7], [6, 9], [7, 10], [8, 9], [8, 10]] 6 false = [[1], [9], [0, 3], [3, 7], [7, 10], [8, 10]] := rfl
  have hn0_6 : isNormCNF [[1], [9], [0, 3], [3, 7], [7, 10], [8, 10]] = true := rfl
  have hr1_6 : restrictCNF [[0, 1], [0, 3], [1, 6], [3, 7], [6, 9], [7, 10], [8, 9], [8, 10]] 6 true = [[0, 1], [0, 3], [3, 7], [7, 10], [8, 9], [8, 10]] := rfl
  have hn1_6 : isNormCNF [[0, 1], [0, 3], [3, 7], [7, 10], [8, 9], [8, 10]] = true := rfl
  have hr0_7 : restrictCNF [[0, 1], [0, 3], [1, 6], [3, 7], [6, 9], [7, 10], [8, 9], [8, 10]] 7 false = [[3], [10], [0, 1], [1, 6], [6, 9], [8, 9]] := rfl
  have hn0_7 : isNormCNF [[3], [10], [0, 1], [1, 6], [6, 9], [8, 9]] = true := rfl
  have hr1_7 : restrictCNF [[0, 1], [0, 3], [1, 6], [3, 7], [6, 9], [7, 10], [8, 9], [8, 10]] 7 true = [[0, 1], [0, 3], [1, 6], [6, 9], [8, 9], [8, 10]] := rfl
  have hn1_7 : isNormCNF [[0, 1], [0, 3], [1, 6], [6, 9], [8, 9], [8, 10]] = true := rfl
  have hr0_8 : restrictCNF [[0, 1], [0, 3], [1, 6], [3, 7], [6, 9], [7, 10], [8, 9], [8, 10]] 8 false = [[9], [10], [0, 1], [0, 3], [1, 6], [3, 7]] := rfl
  have hn0_8 : isNormCNF [[9], [10], [0, 1], [0, 3], [1, 6], [3, 7]] = true := rfl
  have hr1_8 : restrictCNF [[0, 1], [0, 3], [1, 6], [3, 7], [6, 9], [7, 10], [8, 9], [8, 10]] 8 true = [[0, 1], [0, 3], [1, 6], [3, 7], [6, 9], [7, 10]] := rfl
  have hn1_8 : isNormCNF [[0, 1], [0, 3], [1, 6], [3, 7], [6, 9], [7, 10]] = true := rfl
  have hr0_9 : restrictCNF [[0, 1], [0, 3], [1, 6], [3, 7], [6, 9], [7, 10], [8, 9], [8, 10]] 9 false = [[6], [8], [0, 1], [0, 3], [3, 7], [7, 10]] := rfl
  have hn0_9 : isNormCNF [[6], [8], [0, 1], [0, 3], [3, 7], [7, 10]] = true := rfl
  have hr1_9 : restrictCNF [[0, 1], [0, 3], [1, 6], [3, 7], [6, 9], [7, 10], [8, 9], [8, 10]] 9 true = [[0, 1], [0, 3], [1, 6], [3, 7], [7, 10], [8, 10]] := rfl
  have hn1_9 : isNormCNF [[0, 1], [0, 3], [1, 6], [3, 7], [7, 10], [8, 10]] = true := rfl
  have hr0_10 : restrictCNF [[0, 1], [0, 3], [1, 6], [3, 7], [6, 9], [7, 10], [8, 9], [8, 10]] 10 false = [[7], [8], [0, 1], [0, 3], [1, 6], [6, 9]] := rfl
  have hn0_10 : isNormCNF [[7], [8], [0, 1], [0, 3], [1, 6], [6, 9]] = true := rfl
  have hr1_10 : restrictCNF [[0, 1], [0, 3], [1, 6], [3, 7], [6, 9], [7, 10], [8, 9], [8, 10]] 10 true = [[0, 1], [0, 3], [1, 6], [3, 7], [6, 9], [8, 9]] := rfl
  have hn1_10 : isNormCNF [[0, 1], [0, 3], [1, 6], [3, 7], [6, 9], [8, 9]] = true := rfl
  cnf_first_gate (vs := [0, 1, 3, 6, 7, 8, 9, 10]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_1 hr0_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_1233 rfl (le_of_ble rfl) s_COVER_Q3_1235) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_1236) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_1235) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_1235)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_1233 rfl (le_of_ble rfl) s_COVER_Q3_1235) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_1240) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_1235) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_1235)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1233 rfl (le_of_ble rfl) s_COVER_Q3_1235) (fg_km2_d2 hn hn0_0 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1244) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1235) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1235)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1233 rfl (le_of_ble rfl) s_COVER_Q3_1235) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1248) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1235) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1235)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1233 rfl (le_of_ble rfl) s_COVER_Q3_1235) (fg_km2_d2 hn hn0_0 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1253) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1235) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1235)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1233 rfl (le_of_ble rfl) s_COVER_Q3_1235) (fg_km2_d2 hn hn0_0 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1257) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1235) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1235)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_0 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1233 rfl (le_of_ble rfl) s_COVER_Q3_1235) (fg_km2_d2 hn hn0_0 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1261) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1235) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1235)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_1263 rfl (le_of_ble rfl) s_COVER_Q3_1236) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_1240) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_1236) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_1236)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1263 rfl (le_of_ble rfl) s_COVER_Q3_1236) (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1244) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1236) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1236)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1263 rfl (le_of_ble rfl) s_COVER_Q3_1236) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1248) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1236) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1236)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1263 rfl (le_of_ble rfl) s_COVER_Q3_1236) (fg_km2_d2 hn hn0_1 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1253) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1236) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1236)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1263 rfl (le_of_ble rfl) s_COVER_Q3_1236) (fg_km2_d2 hn hn0_1 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1257) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1236) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1236)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1263 rfl (le_of_ble rfl) s_COVER_Q3_1236) (fg_km2_d2 hn hn0_1 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1261) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1236) (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1236)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1265 rfl (le_of_ble rfl) s_COVER_Q3_1240) (fg_km2_d2 hn hn0_3 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1244) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1240) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1240)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1265 rfl (le_of_ble rfl) s_COVER_Q3_1240) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1248) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1240) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1240)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1265 rfl (le_of_ble rfl) s_COVER_Q3_1240) (fg_km2_d2 hn hn0_3 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1253) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1240) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1240)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1265 rfl (le_of_ble rfl) s_COVER_Q3_1240) (fg_km2_d2 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1257) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1240) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1240)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1265 rfl (le_of_ble rfl) s_COVER_Q3_1240) (fg_km2_d2 hn hn0_3 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1261) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1240) (fg_km1_d2 hn hn1_10 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1240)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1267 rfl (le_of_ble rfl) s_COVER_Q3_1244) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1248) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1244) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1244)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1267 rfl (le_of_ble rfl) s_COVER_Q3_1244) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1253) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1244) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1244)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1267 rfl (le_of_ble rfl) s_COVER_Q3_1244) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1257) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1244) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1244)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1267 rfl (le_of_ble rfl) s_COVER_Q3_1244) (fg_km2_d2 hn hn0_6 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1261) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1244) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1244)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1269 rfl (le_of_ble rfl) s_COVER_Q3_1248) (fg_km2_d2 hn hn0_7 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1253) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1248) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1248)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1269 rfl (le_of_ble rfl) s_COVER_Q3_1248) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1257) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1248) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1248)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1269 rfl (le_of_ble rfl) s_COVER_Q3_1248) (fg_km2_d2 hn hn0_7 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1261) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1248) (fg_km1_d2 hn hn1_10 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1248)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1272 rfl (le_of_ble rfl) s_COVER_Q3_1253) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1257) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1253) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1253)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1272 rfl (le_of_ble rfl) s_COVER_Q3_1253) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1261) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1253) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1253)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1274 rfl (le_of_ble rfl) s_COVER_Q3_1257) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1261) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1257) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1257)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_Q3_1276 : FcLB (evalCNF [[0, 1], [0, 3], [1, 6], [3, 7], [8, 9], [8, 10], [6, 9, 11], [7, 10, 11]]) 12 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1275

theorem s_COVER_Q3_1277 : FcLB (evalCNF [[0, 1], [0, 3], [8, 9], [8, 10], [1, 5, 6], [3, 5, 7], [6, 9, 11], [7, 10, 11]]) 13 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1276

theorem s_COVER_Q3_1278 : FcLB (evalCNF [[1], [3, 4], [3, 7], [8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_67

theorem s_COVER_Q3_1279 : FcLB (evalCNF [[1, 6], [8, 9], [8, 10], [10, 11], [6, 9, 11]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_619 s_COVER_Q3_620

theorem s_COVER_Q3_1280 : FcLB (evalCNF [[1, 6], [10, 11], [6, 9, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_1281 : FcLB (evalCNF [[1], [10, 11]]) 2 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_75

theorem s_COVER_Q3_1282 : FcLB (evalCNF [[1, 6], [10, 11]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1281

theorem s_COVER_Q3_1283 : FcLB (evalCNF [[9], [1, 6], [10, 11]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1282

theorem s_COVER_Q3_1284 : FcLB (evalCNF [[1, 6], [8, 9], [10, 11], [6, 9, 11]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 8) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_622 s_COVER_Q3_1280 s_COVER_Q3_624 s_COVER_Q3_1283 s_COVER_Q3_629

theorem s_COVER_Q3_1285 : FcLB (evalCNF [[1, 6], [8, 9], [10, 11], [4, 8, 10], [6, 9, 11]]) 9 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_1279 s_COVER_Q3_1284

theorem s_COVER_Q3_1286 : FcLB (evalCNF [[1, 6], [8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1285

theorem s_COVER_Q3_1287 : FcLB (evalCNF [[1, 6], [3, 7], [8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1286

theorem s_COVER_Q3_1288 : FcLB (evalCNF [[0, 1], [1, 6], [8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1286

theorem s_COVER_Q3_1289 : FcLB (evalCNF [[3, 7], [8, 9], [0, 3, 4], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_67

theorem s_COVER_Q3_1290 : FcLB (evalCNF [[3, 7], [8, 9], [9, 11], [0, 3, 4], [4, 8, 10], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_66

theorem s_COVER_Q3_1291 : FcLB (evalCNF [[1], [3, 7], [8, 9], [9, 11], [0, 3, 4], [4, 8, 10], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1290

theorem s_COVER_Q3_1292 : FcLB (evalCNF [[0, 1], [3, 7], [4, 10], [7, 10], [0, 3, 4]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_828 s_COVER_Q3_829

theorem s_COVER_Q3_1293 : FcLB (evalCNF [[0, 1], [4, 10], [0, 3, 4]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_1294 : FcLB (evalCNF [[0, 1], [4, 10]]) 3 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_838

theorem s_COVER_Q3_1295 : FcLB (evalCNF [[3], [0, 1], [4, 10]]) 4 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1294

theorem s_COVER_Q3_1296 : FcLB (evalCNF [[0, 1], [3, 7], [4, 10], [0, 3, 4]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 7) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_831 s_COVER_Q3_1293 s_COVER_Q3_837 s_COVER_Q3_1295 s_COVER_Q3_841

theorem s_COVER_Q3_1297 : FcLB (evalCNF [[0, 1], [3, 7], [4, 10], [0, 3, 4], [7, 10, 11]]) 9 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_1292 s_COVER_Q3_1296

theorem s_COVER_Q3_1298 : FcLB (evalCNF [[9], [0, 1], [3, 7], [4, 10], [0, 3, 4], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1297

theorem s_COVER_Q3_1299 : FcLB (evalCNF [[0, 1], [3, 7], [8, 9], [0, 3, 4], [4, 8, 10], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1298

theorem s_COVER_Q3_1300 : FcLB (evalCNF [[0, 1], [1, 6], [8, 9], [10, 11], [4, 8, 10], [6, 9, 11]]) 10 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1285

theorem s_COVER_Q3_1301 : FcLB (evalCNF [[3], [0, 1], [1, 6], [8, 9], [10, 11], [4, 8, 10], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1300

theorem s_COVER_Q3_1302 : FcLB (evalCNF [[0, 1], [1, 6], [8, 9], [0, 3, 4], [4, 8, 10], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1136

theorem s_COVER_Q3_1303 : FcLB (evalCNF [[0, 1], [1, 6], [3, 7], [4, 10], [0, 3, 4], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1297

theorem s_COVER_Q3_1304 : FcLB (evalCNF [[9], [0, 1], [1, 6], [3, 7], [4, 10], [0, 3, 4], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1303

theorem s_COVER_Q3_1305 : FcLB (evalCNF [[6, 11], [7, 11]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_1306 : FcLB (evalCNF [[3], [6, 11], [7, 11]]) 3 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1305

theorem s_COVER_Q3_1307 : FcLB (evalCNF [[1], [3], [6, 11], [7, 11]]) 4 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1306

theorem s_COVER_Q3_1308 : FcLB (evalCNF [[0, 3], [3, 7], [6, 11], [7, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_1309 : FcLB (evalCNF [[0, 1], [1, 6], [6, 11], [7, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_1310 : FcLB (evalCNF [[0, 1], [0, 3], [3, 7], [7, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_1311 : FcLB (evalCNF [[0, 1], [0, 3], [1, 6], [6, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_1312 : FcLB (evalCNF [[6], [3, 7], [7, 11]]) 3 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_59

theorem s_COVER_Q3_1313 : FcLB (evalCNF [[0], [6], [3, 7], [7, 11]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1312

theorem s_COVER_Q3_1314 : FcLB (evalCNF [[7], [1, 6], [6, 11]]) 3 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_147

theorem s_COVER_Q3_1315 : FcLB (evalCNF [[0], [7], [1, 6], [6, 11]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1314

theorem s_COVER_Q3_1316 : FcLB (evalCNF [[11], [0, 3], [3, 7]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_723

theorem s_COVER_Q3_1317 : FcLB (evalCNF [[1], [11], [0, 3], [3, 7]]) 4 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1316

theorem s_COVER_Q3_1318 : FcLB (evalCNF [[11], [0, 1], [1, 6]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1131

theorem s_COVER_Q3_1319 : FcLB (evalCNF [[3], [11], [0, 1], [1, 6]]) 4 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1318

theorem s_COVER_Q3_1320 : FcLB (evalCNF [[0, 1], [0, 3], [1, 6], [3, 7], [6, 11], [7, 11]]) 8 :=
  have hn : isNormCNF [[0, 1], [0, 3], [1, 6], [3, 7], [6, 11], [7, 11]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [0, 3], [1, 6], [3, 7], [6, 11], [7, 11]] 0 false = [[1], [3], [6, 11], [7, 11]] := rfl
  have hn0_0 : isNormCNF [[1], [3], [6, 11], [7, 11]] = true := rfl
  have hr1_0 : restrictCNF [[0, 1], [0, 3], [1, 6], [3, 7], [6, 11], [7, 11]] 0 true = [[1, 6], [3, 7], [6, 11], [7, 11]] := rfl
  have hr0_1 : restrictCNF [[0, 1], [0, 3], [1, 6], [3, 7], [6, 11], [7, 11]] 1 false = [[0], [6], [3, 7], [7, 11]] := rfl
  have hn0_1 : isNormCNF [[0], [6], [3, 7], [7, 11]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [0, 3], [1, 6], [3, 7], [6, 11], [7, 11]] 1 true = [[0, 3], [3, 7], [6, 11], [7, 11]] := rfl
  have hn1_1 : isNormCNF [[0, 3], [3, 7], [6, 11], [7, 11]] = true := rfl
  have hr0_3 : restrictCNF [[0, 1], [0, 3], [1, 6], [3, 7], [6, 11], [7, 11]] 3 false = [[0], [7], [1, 6], [6, 11]] := rfl
  have hn0_3 : isNormCNF [[0], [7], [1, 6], [6, 11]] = true := rfl
  have hr1_3 : restrictCNF [[0, 1], [0, 3], [1, 6], [3, 7], [6, 11], [7, 11]] 3 true = [[0, 1], [1, 6], [6, 11], [7, 11]] := rfl
  have hn1_3 : isNormCNF [[0, 1], [1, 6], [6, 11], [7, 11]] = true := rfl
  have hr0_6 : restrictCNF [[0, 1], [0, 3], [1, 6], [3, 7], [6, 11], [7, 11]] 6 false = [[1], [11], [0, 3], [3, 7]] := rfl
  have hn0_6 : isNormCNF [[1], [11], [0, 3], [3, 7]] = true := rfl
  have hr1_6 : restrictCNF [[0, 1], [0, 3], [1, 6], [3, 7], [6, 11], [7, 11]] 6 true = [[0, 1], [0, 3], [3, 7], [7, 11]] := rfl
  have hn1_6 : isNormCNF [[0, 1], [0, 3], [3, 7], [7, 11]] = true := rfl
  have hr0_7 : restrictCNF [[0, 1], [0, 3], [1, 6], [3, 7], [6, 11], [7, 11]] 7 false = [[3], [11], [0, 1], [1, 6]] := rfl
  have hn0_7 : isNormCNF [[3], [11], [0, 1], [1, 6]] = true := rfl
  have hr1_7 : restrictCNF [[0, 1], [0, 3], [1, 6], [3, 7], [6, 11], [7, 11]] 7 true = [[0, 1], [0, 3], [1, 6], [6, 11]] := rfl
  have hn1_7 : isNormCNF [[0, 1], [0, 3], [1, 6], [6, 11]] = true := rfl
  have hr0_11 : restrictCNF [[0, 1], [0, 3], [1, 6], [3, 7], [6, 11], [7, 11]] 11 false = [[6], [7], [0, 1], [0, 3]] := rfl
  have hn0_11 : isNormCNF [[6], [7], [0, 1], [0, 3]] = true := rfl
  have hr1_11 : restrictCNF [[0, 1], [0, 3], [1, 6], [3, 7], [6, 11], [7, 11]] 11 true = [[0, 1], [0, 3], [1, 6], [3, 7]] := rfl
  have hn1_11 : isNormCNF [[0, 1], [0, 3], [1, 6], [3, 7]] = true := rfl
  cnf_first_gate (vs := [0, 1, 3, 6, 7, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_1 hr0_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_1307 rfl (le_of_ble rfl) s_COVER_Q3_218) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_1308) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_218) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_218)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_1307 rfl (le_of_ble rfl) s_COVER_Q3_218) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_1309) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_218) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_218)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1307 rfl (le_of_ble rfl) s_COVER_Q3_218) (fg_km2_d2 hn hn0_0 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1310) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_218) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_218)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1307 rfl (le_of_ble rfl) s_COVER_Q3_218) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1311) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_218) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_218)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_0 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1307 rfl (le_of_ble rfl) s_COVER_Q3_218) (fg_km2_d2 hn hn0_0 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1270) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_218) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_218)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_1313 rfl (le_of_ble rfl) s_COVER_Q3_1308) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_1309) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_1308) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_1308)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1313 rfl (le_of_ble rfl) s_COVER_Q3_1308) (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1310) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1308) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1308)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1313 rfl (le_of_ble rfl) s_COVER_Q3_1308) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1311) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1308) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1308)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1313 rfl (le_of_ble rfl) s_COVER_Q3_1308) (fg_km2_d2 hn hn0_1 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1270) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1308) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1308)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1315 rfl (le_of_ble rfl) s_COVER_Q3_1309) (fg_km2_d2 hn hn0_3 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1310) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1309) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1309)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1315 rfl (le_of_ble rfl) s_COVER_Q3_1309) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1311) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1309) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1309)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_3 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1315 rfl (le_of_ble rfl) s_COVER_Q3_1309) (fg_km2_d2 hn hn0_3 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1270) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1309) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1309)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1317 rfl (le_of_ble rfl) s_COVER_Q3_1310) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1311) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1310) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1310)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1317 rfl (le_of_ble rfl) s_COVER_Q3_1310) (fg_km2_d2 hn hn0_6 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1270) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1310) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1310)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1319 rfl (le_of_ble rfl) s_COVER_Q3_1311) (fg_km2_d2 hn hn0_7 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1270) (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1311) (fg_km1_d2 hn hn1_11 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1311)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_COVER_Q3_1321 : FcLB (evalCNF [[0, 1], [0, 3], [1, 6], [3, 7], [6, 11], [7, 10, 11]]) 9 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1320

theorem s_COVER_Q3_1322 : FcLB (evalCNF [[0, 1], [0, 3], [1, 6], [3, 7], [6, 9, 11], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1321

theorem s_COVER_Q3_1323 : FcLB (evalCNF [[0, 1], [1, 6], [3, 7], [0, 3, 4], [6, 9, 11], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1322

theorem s_COVER_Q3_1324 : FcLB (evalCNF [[0, 1], [1, 6], [3, 7], [6, 11], [0, 3, 4], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1321

theorem s_COVER_Q3_1325 : FcLB (evalCNF [[8], [0, 1], [1, 6], [3, 7], [6, 11], [0, 3, 4], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1324

theorem s_COVER_Q3_1326 : FcLB (evalCNF [[0, 1], [3, 7], [0, 3, 4], [4, 8, 10], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1297

theorem s_COVER_Q3_1327 : FcLB (evalCNF [[0, 1], [1, 6], [3, 7], [0, 3, 4], [4, 8, 10], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1326

theorem s_COVER_Q3_1328 : FcLB (evalCNF [[1], [3, 4], [3, 7], [4, 8], [7, 11], [8, 9], [6, 9, 11]]) 10 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_453

theorem s_COVER_Q3_1329 : FcLB (evalCNF [[7], [0, 1], [0, 4], [1, 6], [4, 8], [8, 9], [6, 9, 11]]) 10 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1135

theorem s_COVER_Q3_1330 : FcLB (evalCNF [[7], [4, 8], [8, 9], [9, 11]]) 5 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1154

theorem s_COVER_Q3_1331 : FcLB (evalCNF [[3, 7], [4, 8], [7, 11], [8, 9], [9, 11]]) 7 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_1330 s_COVER_Q3_47

theorem s_COVER_Q3_1332 : FcLB (evalCNF [[3, 7], [4, 8], [7, 11], [8, 9], [6, 9, 11]]) 8 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1331

theorem s_COVER_Q3_1333 : FcLB (evalCNF [[1, 6], [3, 7], [4, 8], [7, 11], [8, 9], [6, 9, 11]]) 9 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1332

theorem s_COVER_Q3_1334 : FcLB (evalCNF [[1, 6], [8, 9], [6, 9, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_1335 : FcLB (evalCNF [[1], [8, 9]]) 2 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_504

theorem s_COVER_Q3_1336 : FcLB (evalCNF [[1, 6], [8, 9]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1335

theorem s_COVER_Q3_1337 : FcLB (evalCNF [[11], [1, 6], [8, 9]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1336

theorem s_COVER_Q3_1338 : FcLB (evalCNF [[1, 6], [7, 11], [8, 9], [6, 9, 11]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 7) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_965 s_COVER_Q3_1334 s_COVER_Q3_969 s_COVER_Q3_1337 s_COVER_Q3_974

theorem s_COVER_Q3_1339 : FcLB (evalCNF [[1, 6], [4, 8], [7, 11], [8, 9], [6, 9, 11]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1338

theorem s_COVER_Q3_1340 : FcLB (evalCNF [[0, 1], [1, 6], [4, 8], [7, 11], [8, 9], [6, 9, 11]]) 9 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1339

theorem s_COVER_Q3_1341 : FcLB (evalCNF [[0, 1], [1, 6], [3, 7], [4, 8], [7, 11], [8, 9], [0, 3, 4], [6, 9, 11]]) 12 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 3) (a1 := true) (a2 := true)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_1328 s_COVER_Q3_1329 s_COVER_Q3_1333 s_COVER_Q3_1340 s_COVER_Q3_1339

theorem s_COVER_Q3_1342 : FcLB (evalCNF [[0, 1], [1, 6], [3, 7], [6, 9], [7, 10], [8, 9], [0, 3, 4], [4, 8, 10]]) 12 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1275

theorem s_COVER_Q3_1343 : FcLB (evalCNF [[0, 1], [1, 6], [3, 7], [8, 9], [0, 3, 4], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 14 :=
  have hn : isNormCNF [[0, 1], [1, 6], [3, 7], [8, 9], [0, 3, 4], [4, 8, 10], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [1, 6], [3, 7], [8, 9], [0, 3, 4], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 0 false = [[1], [3, 4], [3, 7], [8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]] := rfl
  have hr1_0 : restrictCNF [[0, 1], [1, 6], [3, 7], [8, 9], [0, 3, 4], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 0 true = [[1, 6], [3, 7], [8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]] := rfl
  have hr0_1 : restrictCNF [[0, 1], [1, 6], [3, 7], [8, 9], [0, 3, 4], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 1 false = [[0], [6], [3, 7], [8, 9], [4, 8, 10], [7, 10, 11]] := rfl
  have hn0_1 : isNormCNF [[0], [6], [3, 7], [8, 9], [4, 8, 10], [7, 10, 11]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [1, 6], [3, 7], [8, 9], [0, 3, 4], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 1 true = [[3, 7], [8, 9], [0, 3, 4], [4, 8, 10], [6, 9, 11], [7, 10, 11]] := rfl
  have hn1_1 : isNormCNF [[3, 7], [8, 9], [0, 3, 4], [4, 8, 10], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr0_3 : restrictCNF [[0, 1], [1, 6], [3, 7], [8, 9], [0, 3, 4], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 3 false = [[7], [0, 1], [0, 4], [1, 6], [8, 9], [4, 8, 10], [6, 9, 11]] := rfl
  have hn0_3 : isNormCNF [[7], [0, 1], [0, 4], [1, 6], [8, 9], [4, 8, 10], [6, 9, 11]] = true := rfl
  have hr1_3 : restrictCNF [[0, 1], [1, 6], [3, 7], [8, 9], [0, 3, 4], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 3 true = [[0, 1], [1, 6], [8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]] := rfl
  have hn1_3 : isNormCNF [[0, 1], [1, 6], [8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr0_4 : restrictCNF [[0, 1], [1, 6], [3, 7], [8, 9], [0, 3, 4], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 4 false = [[0, 1], [0, 3], [1, 6], [3, 7], [8, 9], [8, 10], [6, 9, 11], [7, 10, 11]] := rfl
  have hn0_4 : isNormCNF [[0, 1], [0, 3], [1, 6], [3, 7], [8, 9], [8, 10], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr1_4 : restrictCNF [[0, 1], [1, 6], [3, 7], [8, 9], [0, 3, 4], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 4 true = [[0, 1], [1, 6], [3, 7], [8, 9], [6, 9, 11], [7, 10, 11]] := rfl
  have hn1_4 : isNormCNF [[0, 1], [1, 6], [3, 7], [8, 9], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr0_6 : restrictCNF [[0, 1], [1, 6], [3, 7], [8, 9], [0, 3, 4], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 6 false = [[1], [3, 7], [8, 9], [9, 11], [0, 3, 4], [4, 8, 10], [7, 10, 11]] := rfl
  have hn0_6 : isNormCNF [[1], [3, 7], [8, 9], [9, 11], [0, 3, 4], [4, 8, 10], [7, 10, 11]] = true := rfl
  have hr1_6 : restrictCNF [[0, 1], [1, 6], [3, 7], [8, 9], [0, 3, 4], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 6 true = [[0, 1], [3, 7], [8, 9], [0, 3, 4], [4, 8, 10], [7, 10, 11]] := rfl
  have hn1_6 : isNormCNF [[0, 1], [3, 7], [8, 9], [0, 3, 4], [4, 8, 10], [7, 10, 11]] = true := rfl
  have hr0_7 : restrictCNF [[0, 1], [1, 6], [3, 7], [8, 9], [0, 3, 4], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 7 false = [[3], [0, 1], [1, 6], [8, 9], [10, 11], [4, 8, 10], [6, 9, 11]] := rfl
  have hn0_7 : isNormCNF [[3], [0, 1], [1, 6], [8, 9], [10, 11], [4, 8, 10], [6, 9, 11]] = true := rfl
  have hr1_7 : restrictCNF [[0, 1], [1, 6], [3, 7], [8, 9], [0, 3, 4], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 7 true = [[0, 1], [1, 6], [8, 9], [0, 3, 4], [4, 8, 10], [6, 9, 11]] := rfl
  have hn1_7 : isNormCNF [[0, 1], [1, 6], [8, 9], [0, 3, 4], [4, 8, 10], [6, 9, 11]] = true := rfl
  have hr0_8 : restrictCNF [[0, 1], [1, 6], [3, 7], [8, 9], [0, 3, 4], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 8 false = [[9], [0, 1], [1, 6], [3, 7], [4, 10], [0, 3, 4], [7, 10, 11]] := rfl
  have hn0_8 : isNormCNF [[9], [0, 1], [1, 6], [3, 7], [4, 10], [0, 3, 4], [7, 10, 11]] = true := rfl
  have hr1_8 : restrictCNF [[0, 1], [1, 6], [3, 7], [8, 9], [0, 3, 4], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 8 true = [[0, 1], [1, 6], [3, 7], [0, 3, 4], [6, 9, 11], [7, 10, 11]] := rfl
  have hn1_8 : isNormCNF [[0, 1], [1, 6], [3, 7], [0, 3, 4], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr0_9 : restrictCNF [[0, 1], [1, 6], [3, 7], [8, 9], [0, 3, 4], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 9 false = [[8], [0, 1], [1, 6], [3, 7], [6, 11], [0, 3, 4], [7, 10, 11]] := rfl
  have hn0_9 : isNormCNF [[8], [0, 1], [1, 6], [3, 7], [6, 11], [0, 3, 4], [7, 10, 11]] = true := rfl
  have hr1_9 : restrictCNF [[0, 1], [1, 6], [3, 7], [8, 9], [0, 3, 4], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 9 true = [[0, 1], [1, 6], [3, 7], [0, 3, 4], [4, 8, 10], [7, 10, 11]] := rfl
  have hn1_9 : isNormCNF [[0, 1], [1, 6], [3, 7], [0, 3, 4], [4, 8, 10], [7, 10, 11]] = true := rfl
  have hr0_10 : restrictCNF [[0, 1], [1, 6], [3, 7], [8, 9], [0, 3, 4], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 10 false = [[0, 1], [1, 6], [3, 7], [4, 8], [7, 11], [8, 9], [0, 3, 4], [6, 9, 11]] := rfl
  have hn0_10 : isNormCNF [[0, 1], [1, 6], [3, 7], [4, 8], [7, 11], [8, 9], [0, 3, 4], [6, 9, 11]] = true := rfl
  have hr1_10 : restrictCNF [[0, 1], [1, 6], [3, 7], [8, 9], [0, 3, 4], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 10 true = [[0, 1], [1, 6], [3, 7], [8, 9], [0, 3, 4], [6, 9, 11]] := rfl
  have hn1_10 : isNormCNF [[0, 1], [1, 6], [3, 7], [8, 9], [0, 3, 4], [6, 9, 11]] = true := rfl
  have hr0_11 : restrictCNF [[0, 1], [1, 6], [3, 7], [8, 9], [0, 3, 4], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 11 false = [[0, 1], [1, 6], [3, 7], [6, 9], [7, 10], [8, 9], [0, 3, 4], [4, 8, 10]] := rfl
  have hn0_11 : isNormCNF [[0, 1], [1, 6], [3, 7], [6, 9], [7, 10], [8, 9], [0, 3, 4], [4, 8, 10]] = true := rfl
  have hr1_11 : restrictCNF [[0, 1], [1, 6], [3, 7], [8, 9], [0, 3, 4], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 11 true = [[0, 1], [1, 6], [3, 7], [8, 9], [0, 3, 4], [4, 8, 10]] := rfl
  have hn1_11 : isNormCNF [[0, 1], [1, 6], [3, 7], [8, 9], [0, 3, 4], [4, 8, 10]] = true := rfl
  cnf_first_gate (vs := [0, 1, 3, 4, 6, 7, 8, 9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_1278) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_1278) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_1287) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_1287)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_1278) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_1278) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_1287) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_1287)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_1278) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_1278) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_1287) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_1287)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1278) (fg_km1_d2 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1278) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1287) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1287)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1278) (fg_km1_d2 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1278) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1287) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1287)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1278) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1278) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1287) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1287)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1278) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1278) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1287) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1287)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1278) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1278) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1287) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1287)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1278) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1278) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1287) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1287)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_1137) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_1288) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_1289) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_1289)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_1276) (fg_km4 hn hn0_1 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_1276) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_1289) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_1289)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1291) (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1299) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1289) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1289)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1301) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1302) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1289) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1289)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1304) (fg_km2_d2 hn hn0_1 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1323) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1289) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1289)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1325) (fg_km2_d2 hn hn0_1 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1327) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1289) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1289)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1341) (fg_km4 hn hn0_1 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1341) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1289) (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1289)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1342) (fg_km4 hn hn0_1 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1342) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1289) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1289)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_1137) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_1137) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_1288) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_1288)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1137) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1137) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1288) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1288)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1137) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1137) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1288) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1288)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1137) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1137) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1288) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1288)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1137) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1137) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1288) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1288)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1137) (fg_km1_d2 hn hn1_10 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1137) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1288) (fg_km1_d2 hn hn1_10 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1288)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1137) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1137) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1288) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1288)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1276) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1276) (fg_km2_d2 hn hn1_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1291) (fg_km2_d2 hn hn1_4 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1299)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1276) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1276) (fg_km2_d2 hn hn1_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1301) (fg_km2_d2 hn hn1_4 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1302)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1276) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1276) (fg_km2_d2 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1304) (fg_km2_d2 hn hn1_4 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1323)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1276) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1276) (fg_km2_d2 hn hn1_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1325) (fg_km2_d2 hn hn1_4 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1327)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1276) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1276) (fg_km2_d2 hn hn1_4 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1341) (fg_km3 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1276)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1276) (fg_km1_d2 hn hn1_11 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1276) (fg_km2_d2 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1342) (fg_km3 hn hn1_11 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1276)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1291) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1291) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1299) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1299)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1291) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1291) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1299) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1299)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1291) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1291) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1299) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1299)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1291) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1291) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1299) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1299)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1291) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1291) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1299) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1299)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1301) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1301) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1302) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1302)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1301) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1301) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1302) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1302)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1301) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1301) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1302) (fg_km1_d2 hn hn1_10 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1302)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1301) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1301) (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1302) (fg_km1_d2 hn hn1_11 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1302)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1304) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1304) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1323) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1323)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1304) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1304) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1323) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1323)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1304) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1304) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1323) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1323)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1325) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1325) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1327) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1327)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1325) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1325) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1327) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1327)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1341) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1341) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1342) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1341)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_Q3_1344 : FcLB (evalCNF [[0, 1], [1, 5], [8, 9], [9, 11], [0, 3, 4], [3, 5, 7], [4, 8, 10], [7, 10, 11]]) 13 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1185

theorem s_COVER_Q3_1345 : FcLB (evalCNF [[3, 5], [8, 9], [10, 11], [1, 5, 6], [4, 8, 10], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_871

theorem s_COVER_Q3_1346 : FcLB (evalCNF [[3, 5], [8, 9], [10, 11], [0, 3, 4], [4, 8, 10], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_354

theorem s_COVER_Q3_1347 : FcLB (evalCNF [[8, 9], [10, 11], [1, 5, 6], [4, 8, 10], [6, 9, 11]]) 10 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1285

theorem s_COVER_Q3_1348 : FcLB (evalCNF [[0, 1], [8, 9], [10, 11], [1, 5, 6], [4, 8, 10], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1347

theorem s_COVER_Q3_1349 : FcLB (evalCNF [[3, 5], [5, 6], [8, 9], [8, 10], [10, 11], [6, 9, 11]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_621

theorem s_COVER_Q3_1350 : FcLB (evalCNF [[0], [3, 5], [5, 6], [8, 9], [8, 10], [10, 11], [6, 9, 11]]) 9 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1349

theorem s_COVER_Q3_1351 : FcLB (evalCNF [[0, 1], [1, 6], [8, 9], [8, 10], [10, 11], [6, 9, 11]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1279

theorem s_COVER_Q3_1352 : FcLB (evalCNF [[3], [0, 1], [1, 6], [8, 9], [8, 10], [10, 11], [6, 9, 11]]) 9 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1351

theorem s_COVER_Q3_1353 : FcLB (evalCNF [[0, 3], [3, 5], [8, 9], [8, 10], [10, 11], [6, 9, 11]]) 8 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_1354 : FcLB (evalCNF [[0, 1], [0, 3], [8, 9], [8, 10], [10, 11], [6, 9, 11]]) 8 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_1355 : FcLB (evalCNF [[0], [8, 9], [8, 10], [10, 11], [6, 9, 11]]) 6 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_620

theorem s_COVER_Q3_1356 : FcLB (evalCNF [[0, 3], [8, 9], [8, 10], [10, 11], [6, 9, 11]]) 7 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1355

theorem s_COVER_Q3_1357 : FcLB (evalCNF [[0, 1], [0, 3], [3, 5], [8, 9], [8, 10], [10, 11], [1, 5, 6], [6, 9, 11]]) 11 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 5) (a1 := true) (a2 := true)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_1350 s_COVER_Q3_1352 s_COVER_Q3_1353 s_COVER_Q3_1354 s_COVER_Q3_1356

theorem s_COVER_Q3_1358 : FcLB (evalCNF [[3, 5], [5, 6], [8, 9], [10, 11], [6, 9, 11]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_630

theorem s_COVER_Q3_1359 : FcLB (evalCNF [[3, 5], [8, 9], [10, 11], [1, 5, 6], [6, 9, 11]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1358

theorem s_COVER_Q3_1360 : FcLB (evalCNF [[8, 9], [10, 11], [1, 5, 6], [6, 9, 11]]) 8 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1284

theorem s_COVER_Q3_1361 : FcLB (evalCNF [[0, 1], [8, 9], [10, 11], [1, 5, 6], [6, 9, 11]]) 9 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1360

theorem s_COVER_Q3_1362 : FcLB (evalCNF [[3], [8, 9], [10, 11], [6, 9, 11]]) 6 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_622

theorem s_COVER_Q3_1363 : FcLB (evalCNF [[3, 5], [8, 9], [10, 11], [6, 9, 11]]) 7 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1362

theorem s_COVER_Q3_1364 : FcLB (evalCNF [[1], [3, 5], [8, 9], [10, 11], [6, 9, 11]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1363

theorem s_COVER_Q3_1365 : FcLB (evalCNF [[0], [8, 9], [10, 11], [6, 9, 11]]) 6 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_622

theorem s_COVER_Q3_1366 : FcLB (evalCNF [[0, 1], [8, 9], [10, 11], [6, 9, 11]]) 7 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1365

theorem s_COVER_Q3_1367 : FcLB (evalCNF [[5], [0, 1], [8, 9], [10, 11], [6, 9, 11]]) 8 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1366

theorem s_COVER_Q3_1368 : FcLB (evalCNF [[5], [8, 9], [10, 11], [6, 9, 11]]) 6 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_622

theorem s_COVER_Q3_1369 : FcLB (evalCNF [[1], [5], [8, 9], [10, 11], [6, 9, 11]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1368

theorem s_COVER_Q3_1370 : FcLB (evalCNF [[0, 1], [3, 5], [8, 9], [10, 11], [1, 5, 6], [6, 9, 11]]) 11 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 3) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_1359 s_COVER_Q3_1361 s_COVER_Q3_1364 s_COVER_Q3_1367 s_COVER_Q3_1369

theorem s_COVER_Q3_1371 : FcLB (evalCNF [[1], [3, 4], [8, 9], [10, 11], [4, 8, 10], [6, 9, 11]]) 10 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_84

theorem s_COVER_Q3_1372 : FcLB (evalCNF [[0, 1], [8, 9], [10, 11], [0, 3, 4], [4, 8, 10], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1371

theorem s_COVER_Q3_1373 : FcLB (evalCNF [[3, 4], [3, 5], [8, 9], [9, 11], [10, 11], [4, 8, 10]]) 8 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_71

theorem s_COVER_Q3_1374 : FcLB (evalCNF [[1], [3, 4], [3, 5], [8, 9], [9, 11], [10, 11], [4, 8, 10]]) 9 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1373

theorem s_COVER_Q3_1375 : FcLB (evalCNF [[0, 1], [0, 4], [8, 9], [9, 11], [10, 11], [4, 8, 10]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1094

theorem s_COVER_Q3_1376 : FcLB (evalCNF [[5], [0, 1], [0, 4], [8, 9], [9, 11], [10, 11], [4, 8, 10]]) 9 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1375

theorem s_COVER_Q3_1377 : FcLB (evalCNF [[1, 5], [3, 5], [8, 9], [9, 11], [10, 11], [4, 8, 10]]) 8 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_1378 : FcLB (evalCNF [[0, 1], [1, 5], [8, 9], [9, 11], [10, 11], [4, 8, 10]]) 8 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_1379 : FcLB (evalCNF [[1], [8, 9], [9, 11], [10, 11], [4, 8, 10]]) 6 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_70

theorem s_COVER_Q3_1380 : FcLB (evalCNF [[1, 5], [8, 9], [9, 11], [10, 11], [4, 8, 10]]) 7 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1379

theorem s_COVER_Q3_1381 : FcLB (evalCNF [[0, 1], [1, 5], [3, 5], [8, 9], [9, 11], [10, 11], [0, 3, 4], [4, 8, 10]]) 11 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 3) (a1 := true) (a2 := true)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_1374 s_COVER_Q3_1376 s_COVER_Q3_1377 s_COVER_Q3_1378 s_COVER_Q3_1380

theorem s_COVER_Q3_1382 : FcLB (evalCNF [[3, 4], [3, 5], [8, 9], [10, 11], [4, 8, 10]]) 8 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_83

theorem s_COVER_Q3_1383 : FcLB (evalCNF [[3, 5], [8, 9], [10, 11], [0, 3, 4], [4, 8, 10]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1382

theorem s_COVER_Q3_1384 : FcLB (evalCNF [[1], [3, 4], [8, 9], [10, 11], [4, 8, 10]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_83

theorem s_COVER_Q3_1385 : FcLB (evalCNF [[0, 1], [8, 9], [10, 11], [0, 3, 4], [4, 8, 10]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1384

theorem s_COVER_Q3_1386 : FcLB (evalCNF [[3], [8, 9], [10, 11], [4, 8, 10]]) 6 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_72

theorem s_COVER_Q3_1387 : FcLB (evalCNF [[3, 5], [8, 9], [10, 11], [4, 8, 10]]) 7 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1386

theorem s_COVER_Q3_1388 : FcLB (evalCNF [[0], [3, 5], [8, 9], [10, 11], [4, 8, 10]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1387

theorem s_COVER_Q3_1389 : FcLB (evalCNF [[0], [8, 9], [10, 11], [4, 8, 10]]) 6 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_72

theorem s_COVER_Q3_1390 : FcLB (evalCNF [[0, 1], [8, 9], [10, 11], [4, 8, 10]]) 7 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1389

theorem s_COVER_Q3_1391 : FcLB (evalCNF [[3], [0, 1], [8, 9], [10, 11], [4, 8, 10]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1390

theorem s_COVER_Q3_1392 : FcLB (evalCNF [[0], [3], [8, 9], [10, 11], [4, 8, 10]]) 7 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1386

theorem s_COVER_Q3_1393 : FcLB (evalCNF [[0, 1], [3, 5], [8, 9], [10, 11], [0, 3, 4], [4, 8, 10]]) 11 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 5) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_1383 s_COVER_Q3_1385 s_COVER_Q3_1388 s_COVER_Q3_1391 s_COVER_Q3_1392

theorem s_COVER_Q3_1394 : FcLB (evalCNF [[0, 1], [1, 5], [3, 5]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_1395 : FcLB (evalCNF [[4], [0, 1], [1, 5], [3, 5]]) 5 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1394

theorem s_COVER_Q3_1396 : FcLB (evalCNF [[0, 1], [1, 5], [3, 5], [0, 3, 4]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_1397 : FcLB (evalCNF [[0, 1], [1, 5], [3, 5], [4, 10], [0, 3, 4]]) 7 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_1395 s_COVER_Q3_1396

theorem s_COVER_Q3_1398 : FcLB (evalCNF [[3, 5], [4, 10], [0, 3, 4]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_1399 : FcLB (evalCNF [[3, 5], [4, 10]]) 3 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_835

theorem s_COVER_Q3_1400 : FcLB (evalCNF [[0], [3, 5], [4, 10]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1399

theorem s_COVER_Q3_1401 : FcLB (evalCNF [[0, 1], [3, 5], [4, 10], [0, 3, 4]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 5) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_1398 s_COVER_Q3_1293 s_COVER_Q3_1400 s_COVER_Q3_1295 s_COVER_Q3_841

theorem s_COVER_Q3_1402 : FcLB (evalCNF [[0, 1], [3, 5], [4, 10], [0, 3, 4], [1, 5, 6]]) 9 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_1397 s_COVER_Q3_1401

theorem s_COVER_Q3_1403 : FcLB (evalCNF [[0, 1], [3, 5], [4, 10], [10, 11], [0, 3, 4], [1, 5, 6]]) 10 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1402

theorem s_COVER_Q3_1404 : FcLB (evalCNF [[9], [0, 1], [3, 5], [4, 10], [10, 11], [0, 3, 4], [1, 5, 6]]) 11 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1403

theorem s_COVER_Q3_1405 : FcLB (evalCNF [[0, 1], [0, 3], [3, 5]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_1406 : FcLB (evalCNF [[6], [0, 1], [0, 3], [3, 5]]) 5 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1405

theorem s_COVER_Q3_1407 : FcLB (evalCNF [[0, 1], [0, 3], [3, 5], [1, 5, 6]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_1408 : FcLB (evalCNF [[0, 1], [0, 3], [3, 5], [6, 11], [1, 5, 6]]) 7 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_1406 s_COVER_Q3_1407

theorem s_COVER_Q3_1409 : FcLB (evalCNF [[3, 5], [6, 11], [1, 5, 6]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_1410 : FcLB (evalCNF [[3], [6, 11]]) 2 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_120

theorem s_COVER_Q3_1411 : FcLB (evalCNF [[3, 5], [6, 11]]) 3 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1410

theorem s_COVER_Q3_1412 : FcLB (evalCNF [[1], [3, 5], [6, 11]]) 4 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1411

theorem s_COVER_Q3_1413 : FcLB (evalCNF [[0, 1], [3, 5], [6, 11], [1, 5, 6]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 3) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_1409 s_COVER_Q3_1107 s_COVER_Q3_1412 s_COVER_Q3_1110 s_COVER_Q3_127

theorem s_COVER_Q3_1414 : FcLB (evalCNF [[0, 1], [3, 5], [6, 11], [0, 3, 4], [1, 5, 6]]) 9 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_1408 s_COVER_Q3_1413

theorem s_COVER_Q3_1415 : FcLB (evalCNF [[0, 1], [3, 5], [6, 11], [10, 11], [0, 3, 4], [1, 5, 6]]) 10 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1414

theorem s_COVER_Q3_1416 : FcLB (evalCNF [[0, 1], [3, 5], [10, 11], [0, 3, 4], [1, 5, 6], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1415

theorem s_COVER_Q3_1417 : FcLB (evalCNF [[8], [0, 1], [3, 5], [6, 11], [10, 11], [0, 3, 4], [1, 5, 6]]) 11 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1415

theorem s_COVER_Q3_1418 : FcLB (evalCNF [[0, 1], [3, 5], [10, 11], [0, 3, 4], [1, 5, 6], [4, 8, 10]]) 11 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1403

theorem s_COVER_Q3_1419 : FcLB (evalCNF [[0, 1], [1, 5], [3, 5], [4, 8], [0, 3, 4]]) 7 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_1395 s_COVER_Q3_1396

theorem s_COVER_Q3_1420 : FcLB (evalCNF [[0, 1], [4, 8], [0, 3, 4]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_1421 : FcLB (evalCNF [[0, 1], [4, 8]]) 3 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_893

theorem s_COVER_Q3_1422 : FcLB (evalCNF [[3], [0, 1], [4, 8]]) 4 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1421

theorem s_COVER_Q3_1423 : FcLB (evalCNF [[0, 1], [3, 5], [4, 8], [0, 3, 4]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 5) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_886 s_COVER_Q3_1420 s_COVER_Q3_892 s_COVER_Q3_1422 s_COVER_Q3_896

theorem s_COVER_Q3_1424 : FcLB (evalCNF [[0, 1], [3, 5], [4, 8], [0, 3, 4], [1, 5, 6]]) 9 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_1419 s_COVER_Q3_1423

theorem s_COVER_Q3_1425 : FcLB (evalCNF [[0, 1], [3, 5], [4, 8], [8, 9], [0, 3, 4], [1, 5, 6]]) 10 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1424

theorem s_COVER_Q3_1426 : FcLB (evalCNF [[11], [0, 1], [3, 5], [4, 8], [8, 9], [0, 3, 4], [1, 5, 6]]) 11 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1425

theorem s_COVER_Q3_1427 : FcLB (evalCNF [[0, 1], [0, 3], [3, 5], [6, 9], [1, 5, 6]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_1406 s_COVER_Q3_1407

theorem s_COVER_Q3_1428 : FcLB (evalCNF [[0, 1], [6, 9], [1, 5, 6]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_1429 : FcLB (evalCNF [[0, 1], [6, 9]]) 3 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1029

theorem s_COVER_Q3_1430 : FcLB (evalCNF [[5], [0, 1], [6, 9]]) 4 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1429

theorem s_COVER_Q3_1431 : FcLB (evalCNF [[0, 1], [3, 5], [6, 9], [1, 5, 6]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 3) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_364 s_COVER_Q3_1428 s_COVER_Q3_370 s_COVER_Q3_1430 s_COVER_Q3_375

theorem s_COVER_Q3_1432 : FcLB (evalCNF [[0, 1], [3, 5], [6, 9], [0, 3, 4], [1, 5, 6]]) 9 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_1427 s_COVER_Q3_1431

theorem s_COVER_Q3_1433 : FcLB (evalCNF [[0, 1], [3, 5], [0, 3, 4], [1, 5, 6], [6, 9, 11]]) 10 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1432

theorem s_COVER_Q3_1434 : FcLB (evalCNF [[0, 1], [3, 5], [8, 9], [0, 3, 4], [1, 5, 6], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1433

theorem s_COVER_Q3_1435 : FcLB (evalCNF [[0, 1], [3, 5], [8, 9], [10, 11], [0, 3, 4], [1, 5, 6], [4, 8, 10], [6, 9, 11]]) 14 :=
  have hn : isNormCNF [[0, 1], [3, 5], [8, 9], [10, 11], [0, 3, 4], [1, 5, 6], [4, 8, 10], [6, 9, 11]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [3, 5], [8, 9], [10, 11], [0, 3, 4], [1, 5, 6], [4, 8, 10], [6, 9, 11]] 0 false = [[1], [3, 4], [3, 5], [8, 9], [10, 11], [4, 8, 10], [6, 9, 11]] := rfl
  have hr1_0 : restrictCNF [[0, 1], [3, 5], [8, 9], [10, 11], [0, 3, 4], [1, 5, 6], [4, 8, 10], [6, 9, 11]] 0 true = [[3, 5], [8, 9], [10, 11], [1, 5, 6], [4, 8, 10], [6, 9, 11]] := rfl
  have hr0_1 : restrictCNF [[0, 1], [3, 5], [8, 9], [10, 11], [0, 3, 4], [1, 5, 6], [4, 8, 10], [6, 9, 11]] 1 false = [[0], [3, 5], [5, 6], [8, 9], [10, 11], [4, 8, 10], [6, 9, 11]] := rfl
  have hn0_1 : isNormCNF [[0], [3, 5], [5, 6], [8, 9], [10, 11], [4, 8, 10], [6, 9, 11]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [3, 5], [8, 9], [10, 11], [0, 3, 4], [1, 5, 6], [4, 8, 10], [6, 9, 11]] 1 true = [[3, 5], [8, 9], [10, 11], [0, 3, 4], [4, 8, 10], [6, 9, 11]] := rfl
  have hn1_1 : isNormCNF [[3, 5], [8, 9], [10, 11], [0, 3, 4], [4, 8, 10], [6, 9, 11]] = true := rfl
  have hr0_3 : restrictCNF [[0, 1], [3, 5], [8, 9], [10, 11], [0, 3, 4], [1, 5, 6], [4, 8, 10], [6, 9, 11]] 3 false = [[5], [0, 1], [0, 4], [8, 9], [10, 11], [4, 8, 10], [6, 9, 11]] := rfl
  have hn0_3 : isNormCNF [[5], [0, 1], [0, 4], [8, 9], [10, 11], [4, 8, 10], [6, 9, 11]] = true := rfl
  have hr1_3 : restrictCNF [[0, 1], [3, 5], [8, 9], [10, 11], [0, 3, 4], [1, 5, 6], [4, 8, 10], [6, 9, 11]] 3 true = [[0, 1], [8, 9], [10, 11], [1, 5, 6], [4, 8, 10], [6, 9, 11]] := rfl
  have hn1_3 : isNormCNF [[0, 1], [8, 9], [10, 11], [1, 5, 6], [4, 8, 10], [6, 9, 11]] = true := rfl
  have hr0_4 : restrictCNF [[0, 1], [3, 5], [8, 9], [10, 11], [0, 3, 4], [1, 5, 6], [4, 8, 10], [6, 9, 11]] 4 false = [[0, 1], [0, 3], [3, 5], [8, 9], [8, 10], [10, 11], [1, 5, 6], [6, 9, 11]] := rfl
  have hn0_4 : isNormCNF [[0, 1], [0, 3], [3, 5], [8, 9], [8, 10], [10, 11], [1, 5, 6], [6, 9, 11]] = true := rfl
  have hr1_4 : restrictCNF [[0, 1], [3, 5], [8, 9], [10, 11], [0, 3, 4], [1, 5, 6], [4, 8, 10], [6, 9, 11]] 4 true = [[0, 1], [3, 5], [8, 9], [10, 11], [1, 5, 6], [6, 9, 11]] := rfl
  have hn1_4 : isNormCNF [[0, 1], [3, 5], [8, 9], [10, 11], [1, 5, 6], [6, 9, 11]] = true := rfl
  have hr0_5 : restrictCNF [[0, 1], [3, 5], [8, 9], [10, 11], [0, 3, 4], [1, 5, 6], [4, 8, 10], [6, 9, 11]] 5 false = [[3], [0, 1], [1, 6], [8, 9], [10, 11], [4, 8, 10], [6, 9, 11]] := rfl
  have hn0_5 : isNormCNF [[3], [0, 1], [1, 6], [8, 9], [10, 11], [4, 8, 10], [6, 9, 11]] = true := rfl
  have hr1_5 : restrictCNF [[0, 1], [3, 5], [8, 9], [10, 11], [0, 3, 4], [1, 5, 6], [4, 8, 10], [6, 9, 11]] 5 true = [[0, 1], [8, 9], [10, 11], [0, 3, 4], [4, 8, 10], [6, 9, 11]] := rfl
  have hn1_5 : isNormCNF [[0, 1], [8, 9], [10, 11], [0, 3, 4], [4, 8, 10], [6, 9, 11]] = true := rfl
  have hr0_6 : restrictCNF [[0, 1], [3, 5], [8, 9], [10, 11], [0, 3, 4], [1, 5, 6], [4, 8, 10], [6, 9, 11]] 6 false = [[0, 1], [1, 5], [3, 5], [8, 9], [9, 11], [10, 11], [0, 3, 4], [4, 8, 10]] := rfl
  have hn0_6 : isNormCNF [[0, 1], [1, 5], [3, 5], [8, 9], [9, 11], [10, 11], [0, 3, 4], [4, 8, 10]] = true := rfl
  have hr1_6 : restrictCNF [[0, 1], [3, 5], [8, 9], [10, 11], [0, 3, 4], [1, 5, 6], [4, 8, 10], [6, 9, 11]] 6 true = [[0, 1], [3, 5], [8, 9], [10, 11], [0, 3, 4], [4, 8, 10]] := rfl
  have hn1_6 : isNormCNF [[0, 1], [3, 5], [8, 9], [10, 11], [0, 3, 4], [4, 8, 10]] = true := rfl
  have hr0_8 : restrictCNF [[0, 1], [3, 5], [8, 9], [10, 11], [0, 3, 4], [1, 5, 6], [4, 8, 10], [6, 9, 11]] 8 false = [[9], [0, 1], [3, 5], [4, 10], [10, 11], [0, 3, 4], [1, 5, 6]] := rfl
  have hn0_8 : isNormCNF [[9], [0, 1], [3, 5], [4, 10], [10, 11], [0, 3, 4], [1, 5, 6]] = true := rfl
  have hr1_8 : restrictCNF [[0, 1], [3, 5], [8, 9], [10, 11], [0, 3, 4], [1, 5, 6], [4, 8, 10], [6, 9, 11]] 8 true = [[0, 1], [3, 5], [10, 11], [0, 3, 4], [1, 5, 6], [6, 9, 11]] := rfl
  have hn1_8 : isNormCNF [[0, 1], [3, 5], [10, 11], [0, 3, 4], [1, 5, 6], [6, 9, 11]] = true := rfl
  have hr0_9 : restrictCNF [[0, 1], [3, 5], [8, 9], [10, 11], [0, 3, 4], [1, 5, 6], [4, 8, 10], [6, 9, 11]] 9 false = [[8], [0, 1], [3, 5], [6, 11], [10, 11], [0, 3, 4], [1, 5, 6]] := rfl
  have hn0_9 : isNormCNF [[8], [0, 1], [3, 5], [6, 11], [10, 11], [0, 3, 4], [1, 5, 6]] = true := rfl
  have hr1_9 : restrictCNF [[0, 1], [3, 5], [8, 9], [10, 11], [0, 3, 4], [1, 5, 6], [4, 8, 10], [6, 9, 11]] 9 true = [[0, 1], [3, 5], [10, 11], [0, 3, 4], [1, 5, 6], [4, 8, 10]] := rfl
  have hn1_9 : isNormCNF [[0, 1], [3, 5], [10, 11], [0, 3, 4], [1, 5, 6], [4, 8, 10]] = true := rfl
  have hr0_10 : restrictCNF [[0, 1], [3, 5], [8, 9], [10, 11], [0, 3, 4], [1, 5, 6], [4, 8, 10], [6, 9, 11]] 10 false = [[11], [0, 1], [3, 5], [4, 8], [8, 9], [0, 3, 4], [1, 5, 6]] := rfl
  have hn0_10 : isNormCNF [[11], [0, 1], [3, 5], [4, 8], [8, 9], [0, 3, 4], [1, 5, 6]] = true := rfl
  have hr1_10 : restrictCNF [[0, 1], [3, 5], [8, 9], [10, 11], [0, 3, 4], [1, 5, 6], [4, 8, 10], [6, 9, 11]] 10 true = [[0, 1], [3, 5], [8, 9], [0, 3, 4], [1, 5, 6], [6, 9, 11]] := rfl
  have hn1_10 : isNormCNF [[0, 1], [3, 5], [8, 9], [0, 3, 4], [1, 5, 6], [6, 9, 11]] = true := rfl
  have hr0_11 : restrictCNF [[0, 1], [3, 5], [8, 9], [10, 11], [0, 3, 4], [1, 5, 6], [4, 8, 10], [6, 9, 11]] 11 false = [[10], [0, 1], [3, 5], [6, 9], [8, 9], [0, 3, 4], [1, 5, 6]] := rfl
  have hn0_11 : isNormCNF [[10], [0, 1], [3, 5], [6, 9], [8, 9], [0, 3, 4], [1, 5, 6]] = true := rfl
  have hr1_11 : restrictCNF [[0, 1], [3, 5], [8, 9], [10, 11], [0, 3, 4], [1, 5, 6], [4, 8, 10], [6, 9, 11]] 11 true = [[0, 1], [3, 5], [8, 9], [0, 3, 4], [1, 5, 6], [4, 8, 10]] := rfl
  have hn1_11 : isNormCNF [[0, 1], [3, 5], [8, 9], [0, 3, 4], [1, 5, 6], [4, 8, 10]] = true := rfl
  cnf_first_gate (vs := [0, 1, 3, 4, 5, 6, 8, 9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_356) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_356) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_1345) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_1345)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_356) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_356) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_1345) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_1345)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_356) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_356) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_1345) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_1345)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_356) (fg_km1_d2 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_356) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1345) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1345)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_356) (fg_km1_d2 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_356) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1345) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1345)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_356) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_356) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1345) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1345)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_356) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_356) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1345) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1345)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_356) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_356) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1345) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1345)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_356) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_356) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1345) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1345)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_873) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_873) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_1346) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_1346)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_873) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_873) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_1346) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_1346)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_873) (fg_km1_d2 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_873) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1346) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1346)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_873) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_873) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1346) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1346)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_873) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_873) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1346) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1346)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_873) (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_873) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1346) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1346)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_873) (fg_km1_d2 hn hn1_10 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_873) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1346) (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1346)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_873) (fg_km1_d2 hn hn1_11 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_873) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1346) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1346)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_1187) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_1187) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_1348) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_1348)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1187) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1187) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1348) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1348)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1187) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1187) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1348) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1348)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1187) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1187) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1348) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1348)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1187) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1187) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1348) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1348)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1187) (fg_km1_d2 hn hn1_10 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1187) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1348) (fg_km1_d2 hn hn1_10 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1348)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1187) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1187) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1348) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1348)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1357) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1357) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1370) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1370)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1357) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1357) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1370) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1370)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1357) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1357) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1370) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1370)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1357) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1357) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1370) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1370)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1357) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1357) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1370) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1370)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1357) (fg_km1_d2 hn hn1_11 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1357) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1370) (fg_km1_d2 hn hn1_11 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1370)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1301) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1301) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1372) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1372)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1301) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1301) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1372) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1372)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1301) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1301) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1372) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1372)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1301) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1301) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1372) (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1372)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1301) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1301) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1372) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1372)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1381) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1381) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1393) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1393)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1381) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1381) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1393) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1393)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1381) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1381) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1393) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1393)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1381) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1381) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1393) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1393)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1404) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1404) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1416) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1416)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1404) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1404) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1416) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1416)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1404) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1404) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1416) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1416)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1417) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1417) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1418) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1418)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1417) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1417) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1418) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1418)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1426) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1426) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1434) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1434)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_Q3_1436 : FcLB (evalCNF [[0, 1], [1, 5], [4, 10], [0, 3, 4], [3, 5, 7], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1206

theorem s_COVER_Q3_1437 : FcLB (evalCNF [[0, 1], [4, 10], [0, 3, 4], [3, 5, 7], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1297

theorem s_COVER_Q3_1438 : FcLB (evalCNF [[0, 1], [4, 10], [0, 3, 4], [1, 5, 6], [3, 5, 7], [7, 10, 11]]) 12 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_1436 s_COVER_Q3_1437

theorem s_COVER_Q3_1439 : FcLB (evalCNF [[9], [0, 1], [4, 10], [0, 3, 4], [1, 5, 6], [3, 5, 7], [7, 10, 11]]) 13 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1438

theorem s_COVER_Q3_1440 : FcLB (evalCNF [[0, 1], [0, 3], [6, 11], [1, 5, 6], [3, 5, 7], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1321

theorem s_COVER_Q3_1441 : FcLB (evalCNF [[0, 1], [6, 11], [1, 5, 6], [3, 5, 7], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1112

theorem s_COVER_Q3_1442 : FcLB (evalCNF [[0, 1], [6, 11], [0, 3, 4], [1, 5, 6], [3, 5, 7], [7, 10, 11]]) 12 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_1440 s_COVER_Q3_1441

theorem s_COVER_Q3_1443 : FcLB (evalCNF [[0, 1], [0, 3, 4], [1, 5, 6], [3, 5, 7], [6, 9, 11], [7, 10, 11]]) 13 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1442

theorem s_COVER_Q3_1444 : FcLB (evalCNF [[8], [0, 1], [6, 11], [0, 3, 4], [1, 5, 6], [3, 5, 7], [7, 10, 11]]) 13 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1442

theorem s_COVER_Q3_1445 : FcLB (evalCNF [[0, 1], [0, 3, 4], [1, 5, 6], [3, 5, 7], [4, 8, 10], [7, 10, 11]]) 13 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1438

theorem s_COVER_Q3_1446 : FcLB (evalCNF [[4, 8], [7, 11], [8, 9], [1, 5, 6], [3, 5, 7], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_977

theorem s_COVER_Q3_1447 : FcLB (evalCNF [[4, 8], [7, 11], [8, 9], [0, 3, 4], [3, 5, 7], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_454

theorem s_COVER_Q3_1448 : FcLB (evalCNF [[0, 1], [0, 3], [1, 6], [3, 7], [7, 11], [6, 9, 11]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1320

theorem s_COVER_Q3_1449 : FcLB (evalCNF [[0, 1], [0, 3], [7, 11], [1, 5, 6], [3, 5, 7], [6, 9, 11]]) 10 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1448

theorem s_COVER_Q3_1450 : FcLB (evalCNF [[8], [0, 1], [0, 3], [7, 11], [1, 5, 6], [3, 5, 7], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1449

theorem s_COVER_Q3_1451 : FcLB (evalCNF [[7, 11], [8, 9], [1, 5, 6], [3, 5, 7], [6, 9, 11]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_976

theorem s_COVER_Q3_1452 : FcLB (evalCNF [[0, 1], [7, 11], [8, 9], [1, 5, 6], [3, 5, 7], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1451

theorem s_COVER_Q3_1453 : FcLB (evalCNF [[0, 1], [1, 5], [4, 8], [7, 11], [8, 9], [9, 11], [0, 3, 4], [3, 5, 7]]) 12 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1184

theorem s_COVER_Q3_1454 : FcLB (evalCNF [[0, 1], [0, 4], [4, 8], [8, 9], [1, 5, 6], [6, 9, 11]]) 10 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1135

theorem s_COVER_Q3_1455 : FcLB (evalCNF [[0, 1], [4, 8], [8, 9], [0, 3, 4], [1, 5, 6], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1454

theorem s_COVER_Q3_1456 : FcLB (evalCNF [[5, 7], [7, 11], [6, 9, 11]]) 5 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_113

theorem s_COVER_Q3_1457 : FcLB (evalCNF [[5, 7], [7, 11], [1, 5, 6], [6, 9, 11]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_928 s_COVER_Q3_1456

theorem s_COVER_Q3_1458 : FcLB (evalCNF [[0], [5, 7], [7, 11], [1, 5, 6], [6, 9, 11]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1457

theorem s_COVER_Q3_1459 : FcLB (evalCNF [[0, 1], [5, 7], [7, 11], [1, 5, 6], [6, 9, 11]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1457

theorem s_COVER_Q3_1460 : FcLB (evalCNF [[0, 1], [0, 4], [5, 7], [7, 11], [1, 5, 6], [6, 9, 11]]) 10 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_1458 s_COVER_Q3_1459

theorem s_COVER_Q3_1461 : FcLB (evalCNF [[0, 1], [7, 11], [0, 3, 4], [1, 5, 6], [3, 5, 7], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1460

theorem s_COVER_Q3_1462 : FcLB (evalCNF [[0, 1], [0, 3], [6, 11], [7, 11], [1, 5, 6], [3, 5, 7]]) 9 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1320

theorem s_COVER_Q3_1463 : FcLB (evalCNF [[0, 1], [6, 11], [7, 11], [0, 3, 4], [1, 5, 6], [3, 5, 7]]) 10 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1462

theorem s_COVER_Q3_1464 : FcLB (evalCNF [[8], [0, 1], [6, 11], [7, 11], [0, 3, 4], [1, 5, 6], [3, 5, 7]]) 11 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1463

theorem s_COVER_Q3_1465 : FcLB (evalCNF [[11], [0, 1], [3, 5], [4, 8], [0, 3, 4], [1, 5, 6]]) 10 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1424

theorem s_COVER_Q3_1466 : FcLB (evalCNF [[0, 1], [4, 8], [7, 11], [0, 3, 4], [1, 5, 6], [3, 5, 7]]) 11 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1465

theorem s_COVER_Q3_1467 : FcLB (evalCNF [[0, 1], [0, 4], [4, 8], [6, 9], [8, 9], [1, 5, 6]]) 9 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1134

theorem s_COVER_Q3_1468 : FcLB (evalCNF [[0, 1], [4, 8], [6, 9], [8, 9], [0, 3, 4], [1, 5, 6]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1467

theorem s_COVER_Q3_1469 : FcLB (evalCNF [[7], [0, 1], [4, 8], [6, 9], [8, 9], [0, 3, 4], [1, 5, 6]]) 11 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1468

theorem s_COVER_Q3_1470 : FcLB (evalCNF [[0, 1], [1, 5], [3, 5], [4, 8], [8, 9], [0, 3, 4]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1419

theorem s_COVER_Q3_1471 : FcLB (evalCNF [[0, 1], [1, 5], [4, 8], [8, 9], [0, 3, 4]]) 8 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1169

theorem s_COVER_Q3_1472 : FcLB (evalCNF [[0, 1], [1, 5], [4, 8], [8, 9], [0, 3, 4], [3, 5, 7]]) 10 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_1470 s_COVER_Q3_1471

theorem s_COVER_Q3_1473 : FcLB (evalCNF [[0, 1], [4, 8], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7]]) 11 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1472

theorem s_COVER_Q3_1474 : FcLB (evalCNF [[0, 1], [4, 8], [7, 11], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [6, 9, 11]]) 14 :=
  have hn : isNormCNF [[0, 1], [4, 8], [7, 11], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [6, 9, 11]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [4, 8], [7, 11], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [6, 9, 11]] 0 false = [[1], [3, 4], [4, 8], [7, 11], [8, 9], [3, 5, 7], [6, 9, 11]] := rfl
  have hr1_0 : restrictCNF [[0, 1], [4, 8], [7, 11], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [6, 9, 11]] 0 true = [[4, 8], [7, 11], [8, 9], [1, 5, 6], [3, 5, 7], [6, 9, 11]] := rfl
  have hr0_1 : restrictCNF [[0, 1], [4, 8], [7, 11], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [6, 9, 11]] 1 false = [[0], [4, 8], [5, 6], [7, 11], [8, 9], [3, 5, 7], [6, 9, 11]] := rfl
  have hn0_1 : isNormCNF [[0], [4, 8], [5, 6], [7, 11], [8, 9], [3, 5, 7], [6, 9, 11]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [4, 8], [7, 11], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [6, 9, 11]] 1 true = [[4, 8], [7, 11], [8, 9], [0, 3, 4], [3, 5, 7], [6, 9, 11]] := rfl
  have hn1_1 : isNormCNF [[4, 8], [7, 11], [8, 9], [0, 3, 4], [3, 5, 7], [6, 9, 11]] = true := rfl
  have hr0_3 : restrictCNF [[0, 1], [4, 8], [7, 11], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [6, 9, 11]] 3 false = [[0, 1], [0, 4], [4, 8], [5, 7], [7, 11], [8, 9], [1, 5, 6], [6, 9, 11]] := rfl
  have hn0_3 : isNormCNF [[0, 1], [0, 4], [4, 8], [5, 7], [7, 11], [8, 9], [1, 5, 6], [6, 9, 11]] = true := rfl
  have hr1_3 : restrictCNF [[0, 1], [4, 8], [7, 11], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [6, 9, 11]] 3 true = [[0, 1], [4, 8], [7, 11], [8, 9], [1, 5, 6], [6, 9, 11]] := rfl
  have hn1_3 : isNormCNF [[0, 1], [4, 8], [7, 11], [8, 9], [1, 5, 6], [6, 9, 11]] = true := rfl
  have hr0_4 : restrictCNF [[0, 1], [4, 8], [7, 11], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [6, 9, 11]] 4 false = [[8], [0, 1], [0, 3], [7, 11], [1, 5, 6], [3, 5, 7], [6, 9, 11]] := rfl
  have hn0_4 : isNormCNF [[8], [0, 1], [0, 3], [7, 11], [1, 5, 6], [3, 5, 7], [6, 9, 11]] = true := rfl
  have hr1_4 : restrictCNF [[0, 1], [4, 8], [7, 11], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [6, 9, 11]] 4 true = [[0, 1], [7, 11], [8, 9], [1, 5, 6], [3, 5, 7], [6, 9, 11]] := rfl
  have hn1_4 : isNormCNF [[0, 1], [7, 11], [8, 9], [1, 5, 6], [3, 5, 7], [6, 9, 11]] = true := rfl
  have hr0_5 : restrictCNF [[0, 1], [4, 8], [7, 11], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [6, 9, 11]] 5 false = [[0, 1], [1, 6], [3, 7], [4, 8], [7, 11], [8, 9], [0, 3, 4], [6, 9, 11]] := rfl
  have hn0_5 : isNormCNF [[0, 1], [1, 6], [3, 7], [4, 8], [7, 11], [8, 9], [0, 3, 4], [6, 9, 11]] = true := rfl
  have hr1_5 : restrictCNF [[0, 1], [4, 8], [7, 11], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [6, 9, 11]] 5 true = [[0, 1], [4, 8], [7, 11], [8, 9], [0, 3, 4], [6, 9, 11]] := rfl
  have hn1_5 : isNormCNF [[0, 1], [4, 8], [7, 11], [8, 9], [0, 3, 4], [6, 9, 11]] = true := rfl
  have hr0_6 : restrictCNF [[0, 1], [4, 8], [7, 11], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [6, 9, 11]] 6 false = [[0, 1], [1, 5], [4, 8], [7, 11], [8, 9], [9, 11], [0, 3, 4], [3, 5, 7]] := rfl
  have hn0_6 : isNormCNF [[0, 1], [1, 5], [4, 8], [7, 11], [8, 9], [9, 11], [0, 3, 4], [3, 5, 7]] = true := rfl
  have hr1_6 : restrictCNF [[0, 1], [4, 8], [7, 11], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [6, 9, 11]] 6 true = [[0, 1], [4, 8], [7, 11], [8, 9], [0, 3, 4], [3, 5, 7]] := rfl
  have hn1_6 : isNormCNF [[0, 1], [4, 8], [7, 11], [8, 9], [0, 3, 4], [3, 5, 7]] = true := rfl
  have hr0_7 : restrictCNF [[0, 1], [4, 8], [7, 11], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [6, 9, 11]] 7 false = [[11], [0, 1], [3, 5], [4, 8], [8, 9], [0, 3, 4], [1, 5, 6]] := rfl
  have hn0_7 : isNormCNF [[11], [0, 1], [3, 5], [4, 8], [8, 9], [0, 3, 4], [1, 5, 6]] = true := rfl
  have hr1_7 : restrictCNF [[0, 1], [4, 8], [7, 11], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [6, 9, 11]] 7 true = [[0, 1], [4, 8], [8, 9], [0, 3, 4], [1, 5, 6], [6, 9, 11]] := rfl
  have hn1_7 : isNormCNF [[0, 1], [4, 8], [8, 9], [0, 3, 4], [1, 5, 6], [6, 9, 11]] = true := rfl
  have hr0_8 : restrictCNF [[0, 1], [4, 8], [7, 11], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [6, 9, 11]] 8 false = [[4], [9], [0, 1], [7, 11], [1, 5, 6], [3, 5, 7]] := rfl
  have hn0_8 : isNormCNF [[4], [9], [0, 1], [7, 11], [1, 5, 6], [3, 5, 7]] = true := rfl
  have hr1_8 : restrictCNF [[0, 1], [4, 8], [7, 11], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [6, 9, 11]] 8 true = [[0, 1], [7, 11], [0, 3, 4], [1, 5, 6], [3, 5, 7], [6, 9, 11]] := rfl
  have hn1_8 : isNormCNF [[0, 1], [7, 11], [0, 3, 4], [1, 5, 6], [3, 5, 7], [6, 9, 11]] = true := rfl
  have hr0_9 : restrictCNF [[0, 1], [4, 8], [7, 11], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [6, 9, 11]] 9 false = [[8], [0, 1], [6, 11], [7, 11], [0, 3, 4], [1, 5, 6], [3, 5, 7]] := rfl
  have hn0_9 : isNormCNF [[8], [0, 1], [6, 11], [7, 11], [0, 3, 4], [1, 5, 6], [3, 5, 7]] = true := rfl
  have hr1_9 : restrictCNF [[0, 1], [4, 8], [7, 11], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [6, 9, 11]] 9 true = [[0, 1], [4, 8], [7, 11], [0, 3, 4], [1, 5, 6], [3, 5, 7]] := rfl
  have hn1_9 : isNormCNF [[0, 1], [4, 8], [7, 11], [0, 3, 4], [1, 5, 6], [3, 5, 7]] = true := rfl
  have hr0_11 : restrictCNF [[0, 1], [4, 8], [7, 11], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [6, 9, 11]] 11 false = [[7], [0, 1], [4, 8], [6, 9], [8, 9], [0, 3, 4], [1, 5, 6]] := rfl
  have hn0_11 : isNormCNF [[7], [0, 1], [4, 8], [6, 9], [8, 9], [0, 3, 4], [1, 5, 6]] = true := rfl
  have hr1_11 : restrictCNF [[0, 1], [4, 8], [7, 11], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [6, 9, 11]] 11 true = [[0, 1], [4, 8], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7]] := rfl
  have hn1_11 : isNormCNF [[0, 1], [4, 8], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7]] = true := rfl
  cnf_first_gate (vs := [0, 1, 3, 4, 5, 6, 7, 8, 9, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_456) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_456) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_1446) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_1446)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_456) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_456) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_1446) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_1446)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_456) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_456) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_1446) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_1446)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_456) (fg_km1_d2 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_456) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1446) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1446)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_456) (fg_km1_d2 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_456) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1446) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1446)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_456) (fg_km1_d2 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_456) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1446) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1446)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_456) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_456) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1446) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1446)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_456) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_456) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1446) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1446)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_456) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_456) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1446) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1446)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_979) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_979) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_1447) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_1447)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_979) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_979) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_1447) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_1447)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_979) (fg_km1_d2 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_979) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1447) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1447)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_979) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_979) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1447) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1447)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_979) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_979) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1447) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1447)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_979) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_979) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1447) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1447)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_979) (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_979) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1447) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1447)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_979) (fg_km1_d2 hn hn1_11 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_979) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1447) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1447)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_1214) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_1214) (fg_km2_d2 hn hn1_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_1450) (fg_km2_d2 hn hn1_3 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_1452)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1214) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1214) (fg_km2_d2 hn hn1_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1341) (fg_km3 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1214)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1214) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1214) (fg_km2_d2 hn hn1_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1453) (fg_km3 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1214)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1214) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1214) (fg_km2_d2 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1426) (fg_km2_d2 hn hn1_3 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1455)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1214) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1214) (fg_km3 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1214) (fg_km2_d2 hn hn1_3 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1461)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1214) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1214) (fg_km2_d2 hn hn1_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1464) (fg_km2_d2 hn hn1_3 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1466)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1214) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1214) (fg_km2_d2 hn hn1_3 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1469) (fg_km2_d2 hn hn1_3 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1473)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1450) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1450) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1452) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1452)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1450) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1450) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1452) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1452)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1450) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1450) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1452) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1452)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1450) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1450) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1452) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1452)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1450) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1450) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1452) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1452)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1450) (fg_km1_d2 hn hn1_11 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1450) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1452) (fg_km1_d2 hn hn1_11 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1452)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1341) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1341) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1453) (fg_km3 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1341)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1341) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1341) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1426) (fg_km2_d2 hn hn1_5 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1455)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1341) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1341) (fg_km3 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1341) (fg_km2_d2 hn hn1_5 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1461)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1341) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1341) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1464) (fg_km2_d2 hn hn1_5 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1466)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1341) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1341) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1469) (fg_km2_d2 hn hn1_5 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1473)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1453) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1453) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1426) (fg_km2_d2 hn hn1_6 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1455)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1453) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1453) (fg_km3 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1453) (fg_km2_d2 hn hn1_6 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1461)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1453) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1453) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1464) (fg_km2_d2 hn hn1_6 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1466)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1453) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1453) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1469) (fg_km2_d2 hn hn1_6 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1473)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1426) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1426) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1455) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1455)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1426) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1426) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1455) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1455)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1426) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1426) (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1455) (fg_km1_d2 hn hn1_11 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1455)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1464) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1466) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1461) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1461)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1469) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1473) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1461) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1461)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1464) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1464) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1466) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1466)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_Q3_1475 : FcLB (evalCNF [[6, 9], [7, 10], [8, 9], [1, 5, 6], [3, 5, 7], [4, 8, 10]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1060

theorem s_COVER_Q3_1476 : FcLB (evalCNF [[6, 9], [7, 10], [8, 9], [0, 3, 4], [3, 5, 7], [4, 8, 10]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_512

theorem s_COVER_Q3_1477 : FcLB (evalCNF [[0, 1], [0, 3], [6, 9], [7, 10], [8, 9], [8, 10], [1, 5, 6], [3, 5, 7]]) 12 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1275

theorem s_COVER_Q3_1478 : FcLB (evalCNF [[0, 1], [0, 4], [1, 5], [5, 7], [7, 10], [4, 8, 10]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1205

theorem s_COVER_Q3_1479 : FcLB (evalCNF [[0, 1], [1, 5], [7, 10], [0, 3, 4], [3, 5, 7], [4, 8, 10]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1478

theorem s_COVER_Q3_1480 : FcLB (evalCNF [[9], [0, 1], [1, 5], [7, 10], [0, 3, 4], [3, 5, 7], [4, 8, 10]]) 11 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1479

theorem s_COVER_Q3_1481 : FcLB (evalCNF [[1], [3, 4], [7, 10], [8, 9], [3, 5, 7], [4, 8, 10]]) 10 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_511

theorem s_COVER_Q3_1482 : FcLB (evalCNF [[0, 1], [7, 10], [8, 9], [0, 3, 4], [3, 5, 7], [4, 8, 10]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1481

theorem s_COVER_Q3_1483 : FcLB (evalCNF [[0, 1], [3, 5], [6, 9], [8, 9], [0, 3, 4], [1, 5, 6]]) 10 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1432

theorem s_COVER_Q3_1484 : FcLB (evalCNF [[10], [0, 1], [3, 5], [6, 9], [8, 9], [0, 3, 4], [1, 5, 6]]) 11 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1483

theorem s_COVER_Q3_1485 : FcLB (evalCNF [[0, 1], [0, 4], [6, 9], [8, 9], [1, 5, 6], [4, 8, 10]]) 10 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1216

theorem s_COVER_Q3_1486 : FcLB (evalCNF [[0, 1], [6, 9], [8, 9], [0, 3, 4], [1, 5, 6], [4, 8, 10]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1485

theorem s_COVER_Q3_1487 : FcLB (evalCNF [[0, 1], [0, 4], [4, 10], [5, 7], [7, 10], [1, 5, 6]]) 9 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1205

theorem s_COVER_Q3_1488 : FcLB (evalCNF [[0, 1], [4, 10], [7, 10], [0, 3, 4], [1, 5, 6], [3, 5, 7]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1487

theorem s_COVER_Q3_1489 : FcLB (evalCNF [[9], [0, 1], [4, 10], [7, 10], [0, 3, 4], [1, 5, 6], [3, 5, 7]]) 11 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1488

theorem s_COVER_Q3_1490 : FcLB (evalCNF [[10], [0, 1], [3, 5], [6, 9], [0, 3, 4], [1, 5, 6]]) 10 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1432

theorem s_COVER_Q3_1491 : FcLB (evalCNF [[0, 1], [6, 9], [7, 10], [0, 3, 4], [1, 5, 6], [3, 5, 7]]) 11 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1490

theorem s_COVER_Q3_1492 : FcLB (evalCNF [[0, 1], [0, 4], [5, 7], [7, 10], [1, 5, 6], [4, 8, 10]]) 10 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1478

theorem s_COVER_Q3_1493 : FcLB (evalCNF [[0, 1], [7, 10], [0, 3, 4], [1, 5, 6], [3, 5, 7], [4, 8, 10]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1492

theorem s_COVER_Q3_1494 : FcLB (evalCNF [[0, 1], [0, 3], [3, 5], [6, 9], [8, 9], [1, 5, 6]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1427

theorem s_COVER_Q3_1495 : FcLB (evalCNF [[0, 1], [0, 3], [6, 9], [8, 9], [1, 5, 6]]) 8 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1260

theorem s_COVER_Q3_1496 : FcLB (evalCNF [[0, 1], [0, 3], [6, 9], [8, 9], [1, 5, 6], [3, 5, 7]]) 10 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_1494 s_COVER_Q3_1495

theorem s_COVER_Q3_1497 : FcLB (evalCNF [[0, 1], [6, 9], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7]]) 11 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1496

theorem s_COVER_Q3_1498 : FcLB (evalCNF [[0, 1], [6, 9], [7, 10], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [4, 8, 10]]) 14 :=
  have hn : isNormCNF [[0, 1], [6, 9], [7, 10], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [4, 8, 10]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [6, 9], [7, 10], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [4, 8, 10]] 0 false = [[1], [3, 4], [6, 9], [7, 10], [8, 9], [3, 5, 7], [4, 8, 10]] := rfl
  have hr1_0 : restrictCNF [[0, 1], [6, 9], [7, 10], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [4, 8, 10]] 0 true = [[6, 9], [7, 10], [8, 9], [1, 5, 6], [3, 5, 7], [4, 8, 10]] := rfl
  have hr0_1 : restrictCNF [[0, 1], [6, 9], [7, 10], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [4, 8, 10]] 1 false = [[0], [5, 6], [6, 9], [7, 10], [8, 9], [3, 5, 7], [4, 8, 10]] := rfl
  have hn0_1 : isNormCNF [[0], [5, 6], [6, 9], [7, 10], [8, 9], [3, 5, 7], [4, 8, 10]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [6, 9], [7, 10], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [4, 8, 10]] 1 true = [[6, 9], [7, 10], [8, 9], [0, 3, 4], [3, 5, 7], [4, 8, 10]] := rfl
  have hn1_1 : isNormCNF [[6, 9], [7, 10], [8, 9], [0, 3, 4], [3, 5, 7], [4, 8, 10]] = true := rfl
  have hr0_3 : restrictCNF [[0, 1], [6, 9], [7, 10], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [4, 8, 10]] 3 false = [[0, 1], [0, 4], [5, 7], [6, 9], [7, 10], [8, 9], [1, 5, 6], [4, 8, 10]] := rfl
  have hn0_3 : isNormCNF [[0, 1], [0, 4], [5, 7], [6, 9], [7, 10], [8, 9], [1, 5, 6], [4, 8, 10]] = true := rfl
  have hr1_3 : restrictCNF [[0, 1], [6, 9], [7, 10], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [4, 8, 10]] 3 true = [[0, 1], [6, 9], [7, 10], [8, 9], [1, 5, 6], [4, 8, 10]] := rfl
  have hn1_3 : isNormCNF [[0, 1], [6, 9], [7, 10], [8, 9], [1, 5, 6], [4, 8, 10]] = true := rfl
  have hr0_4 : restrictCNF [[0, 1], [6, 9], [7, 10], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [4, 8, 10]] 4 false = [[0, 1], [0, 3], [6, 9], [7, 10], [8, 9], [8, 10], [1, 5, 6], [3, 5, 7]] := rfl
  have hn0_4 : isNormCNF [[0, 1], [0, 3], [6, 9], [7, 10], [8, 9], [8, 10], [1, 5, 6], [3, 5, 7]] = true := rfl
  have hr1_4 : restrictCNF [[0, 1], [6, 9], [7, 10], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [4, 8, 10]] 4 true = [[0, 1], [6, 9], [7, 10], [8, 9], [1, 5, 6], [3, 5, 7]] := rfl
  have hn1_4 : isNormCNF [[0, 1], [6, 9], [7, 10], [8, 9], [1, 5, 6], [3, 5, 7]] = true := rfl
  have hr0_5 : restrictCNF [[0, 1], [6, 9], [7, 10], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [4, 8, 10]] 5 false = [[0, 1], [1, 6], [3, 7], [6, 9], [7, 10], [8, 9], [0, 3, 4], [4, 8, 10]] := rfl
  have hn0_5 : isNormCNF [[0, 1], [1, 6], [3, 7], [6, 9], [7, 10], [8, 9], [0, 3, 4], [4, 8, 10]] = true := rfl
  have hr1_5 : restrictCNF [[0, 1], [6, 9], [7, 10], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [4, 8, 10]] 5 true = [[0, 1], [6, 9], [7, 10], [8, 9], [0, 3, 4], [4, 8, 10]] := rfl
  have hn1_5 : isNormCNF [[0, 1], [6, 9], [7, 10], [8, 9], [0, 3, 4], [4, 8, 10]] = true := rfl
  have hr0_6 : restrictCNF [[0, 1], [6, 9], [7, 10], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [4, 8, 10]] 6 false = [[9], [0, 1], [1, 5], [7, 10], [0, 3, 4], [3, 5, 7], [4, 8, 10]] := rfl
  have hn0_6 : isNormCNF [[9], [0, 1], [1, 5], [7, 10], [0, 3, 4], [3, 5, 7], [4, 8, 10]] = true := rfl
  have hr1_6 : restrictCNF [[0, 1], [6, 9], [7, 10], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [4, 8, 10]] 6 true = [[0, 1], [7, 10], [8, 9], [0, 3, 4], [3, 5, 7], [4, 8, 10]] := rfl
  have hn1_6 : isNormCNF [[0, 1], [7, 10], [8, 9], [0, 3, 4], [3, 5, 7], [4, 8, 10]] = true := rfl
  have hr0_7 : restrictCNF [[0, 1], [6, 9], [7, 10], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [4, 8, 10]] 7 false = [[10], [0, 1], [3, 5], [6, 9], [8, 9], [0, 3, 4], [1, 5, 6]] := rfl
  have hn0_7 : isNormCNF [[10], [0, 1], [3, 5], [6, 9], [8, 9], [0, 3, 4], [1, 5, 6]] = true := rfl
  have hr1_7 : restrictCNF [[0, 1], [6, 9], [7, 10], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [4, 8, 10]] 7 true = [[0, 1], [6, 9], [8, 9], [0, 3, 4], [1, 5, 6], [4, 8, 10]] := rfl
  have hn1_7 : isNormCNF [[0, 1], [6, 9], [8, 9], [0, 3, 4], [1, 5, 6], [4, 8, 10]] = true := rfl
  have hr0_8 : restrictCNF [[0, 1], [6, 9], [7, 10], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [4, 8, 10]] 8 false = [[9], [0, 1], [4, 10], [7, 10], [0, 3, 4], [1, 5, 6], [3, 5, 7]] := rfl
  have hn0_8 : isNormCNF [[9], [0, 1], [4, 10], [7, 10], [0, 3, 4], [1, 5, 6], [3, 5, 7]] = true := rfl
  have hr1_8 : restrictCNF [[0, 1], [6, 9], [7, 10], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [4, 8, 10]] 8 true = [[0, 1], [6, 9], [7, 10], [0, 3, 4], [1, 5, 6], [3, 5, 7]] := rfl
  have hn1_8 : isNormCNF [[0, 1], [6, 9], [7, 10], [0, 3, 4], [1, 5, 6], [3, 5, 7]] = true := rfl
  have hr0_9 : restrictCNF [[0, 1], [6, 9], [7, 10], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [4, 8, 10]] 9 false = [[6], [8], [0, 1], [7, 10], [0, 3, 4], [3, 5, 7]] := rfl
  have hn0_9 : isNormCNF [[6], [8], [0, 1], [7, 10], [0, 3, 4], [3, 5, 7]] = true := rfl
  have hr1_9 : restrictCNF [[0, 1], [6, 9], [7, 10], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [4, 8, 10]] 9 true = [[0, 1], [7, 10], [0, 3, 4], [1, 5, 6], [3, 5, 7], [4, 8, 10]] := rfl
  have hn1_9 : isNormCNF [[0, 1], [7, 10], [0, 3, 4], [1, 5, 6], [3, 5, 7], [4, 8, 10]] = true := rfl
  have hr0_10 : restrictCNF [[0, 1], [6, 9], [7, 10], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [4, 8, 10]] 10 false = [[7], [0, 1], [4, 8], [6, 9], [8, 9], [0, 3, 4], [1, 5, 6]] := rfl
  have hn0_10 : isNormCNF [[7], [0, 1], [4, 8], [6, 9], [8, 9], [0, 3, 4], [1, 5, 6]] = true := rfl
  have hr1_10 : restrictCNF [[0, 1], [6, 9], [7, 10], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7], [4, 8, 10]] 10 true = [[0, 1], [6, 9], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7]] := rfl
  have hn1_10 : isNormCNF [[0, 1], [6, 9], [8, 9], [0, 3, 4], [1, 5, 6], [3, 5, 7]] = true := rfl
  cnf_first_gate (vs := [0, 1, 3, 4, 5, 6, 7, 8, 9, 10]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_514) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_514) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_1475) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_1475)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_514) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_514) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_1475) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_1475)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_514) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_514) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_1475) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_1475)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_514) (fg_km1_d2 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_514) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1475) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1475)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_514) (fg_km1_d2 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_514) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1475) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1475)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_514) (fg_km1_d2 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_514) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1475) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1475)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_514) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_514) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1475) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1475)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_514) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_514) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1475) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1475)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_514) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_514) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1475) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1475)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_1062) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_1062) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_1476) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_1476)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_1062) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_1062) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_1476) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_1476)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1062) (fg_km1_d2 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1062) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1476) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1476)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1062) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1062) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1476) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1476)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1062) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1062) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1476) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1476)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1062) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1062) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1476) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1476)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1062) (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1062) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1476) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1476)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1062) (fg_km1_d2 hn hn1_10 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1062) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1476) (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1476)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_1230) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_1230) (fg_km2_d2 hn hn1_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_1477) (fg_km3 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_1230)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1230) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1230) (fg_km2_d2 hn hn1_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1342) (fg_km3 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1230)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1230) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1230) (fg_km2_d2 hn hn1_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1480) (fg_km2_d2 hn hn1_3 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1482)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1230) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1230) (fg_km2_d2 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1484) (fg_km2_d2 hn hn1_3 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1486)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1230) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1230) (fg_km2_d2 hn hn1_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1489) (fg_km2_d2 hn hn1_3 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1491)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1230) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1230) (fg_km3 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1230) (fg_km2_d2 hn hn1_3 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1493)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1230) (fg_km1_d2 hn hn1_10 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1230) (fg_km2_d2 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1469) (fg_km2_d2 hn hn1_3 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1497)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1477) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1477) (fg_km2_d2 hn hn1_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1342) (fg_km3 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1477)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1477) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1477) (fg_km2_d2 hn hn1_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1480) (fg_km2_d2 hn hn1_4 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1482)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1477) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1477) (fg_km2_d2 hn hn1_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1484) (fg_km2_d2 hn hn1_4 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1486)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1477) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1477) (fg_km2_d2 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1489) (fg_km2_d2 hn hn1_4 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1491)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1477) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1477) (fg_km3 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1477) (fg_km2_d2 hn hn1_4 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1493)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1477) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1477) (fg_km2_d2 hn hn1_4 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1469) (fg_km2_d2 hn hn1_4 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1497)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1342) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1342) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1480) (fg_km2_d2 hn hn1_5 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1482)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1342) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1342) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1484) (fg_km2_d2 hn hn1_5 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1486)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1342) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1342) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1489) (fg_km2_d2 hn hn1_5 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1491)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1342) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1342) (fg_km3 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1342) (fg_km2_d2 hn hn1_5 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1493)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1342) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1342) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1469) (fg_km2_d2 hn hn1_5 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1497)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1480) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1480) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1482) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1482)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1480) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1480) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1482) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1482)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1480) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1480) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1482) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1482)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1480) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1480) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1482) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1482)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1484) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1484) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1486) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1486)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1484) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1484) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1486) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1486)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1484) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1484) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1486) (fg_km1_d2 hn hn1_10 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1486)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1489) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1489) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1491) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1491)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1489) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1489) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1491) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1491)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1469) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1497) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1493) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1493)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_Q3_1499 : FcLB (evalCNF [[5, 6], [8, 9], [3, 5, 7], [6, 9, 11], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_976

end FcKernel.Certs
