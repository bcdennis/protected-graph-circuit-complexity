import FcKernel.DagDescent
import FcKernel.Certs.COVER_Q3_19_c0
import FcKernel.Certs.COVER_Q3_19_c2
import FcKernel.Certs.COVER_Q3_19_c3
import FcKernel.Certs.COVER_Q3_19_c4

namespace FcKernel.Certs

theorem s_COVER_Q3_19_1250 : FcLB (evalCNF [[2, 9], [5, 6], [3, 5, 7], [6, 9, 11], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1249

theorem s_COVER_Q3_19_1251 : FcLB (evalCNF [[0, 2], [2, 9], [5, 6], [3, 5, 7], [6, 9, 11], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1250

theorem s_COVER_Q3_19_1252 : FcLB (evalCNF [[0, 2], [2, 9], [3, 7], [4, 10], [0, 3, 4], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1157

theorem s_COVER_Q3_19_1253 : FcLB (evalCNF [[6], [0, 2], [2, 9], [3, 7], [4, 10], [0, 3, 4], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1252

theorem s_COVER_Q3_19_1254 : FcLB (evalCNF [[0, 2], [0, 4], [2, 9], [4, 10], [9, 11], [7, 10, 11]]) 9 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_850

theorem s_COVER_Q3_19_1255 : FcLB (evalCNF [[0, 2], [0, 4], [2, 9], [4, 10], [6, 9, 11], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1254

theorem s_COVER_Q3_19_1256 : FcLB (evalCNF [[0, 2], [2, 9], [4, 10], [0, 3, 4], [6, 9, 11], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1255

theorem s_COVER_Q3_19_1257 : FcLB (evalCNF [[0, 2], [2, 9], [4, 10], [9, 11], [0, 3, 4], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1254

theorem s_COVER_Q3_19_1258 : FcLB (evalCNF [[5], [0, 2], [2, 9], [4, 10], [9, 11], [0, 3, 4], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1257

theorem s_COVER_Q3_19_1259 : FcLB (evalCNF [[0, 2], [2, 9], [4, 10], [0, 3, 4], [3, 5, 7], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1252

theorem s_COVER_Q3_19_1260 : FcLB (evalCNF [[4, 10], [5, 6], [6, 11], [0, 3, 4], [3, 5, 7], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_601

theorem s_COVER_Q3_19_1261 : FcLB (evalCNF [[2], [4, 10], [5, 6], [6, 11], [0, 3, 4], [3, 5, 7], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1260

theorem s_COVER_Q3_19_1262 : FcLB (evalCNF [[6], [0, 2], [3, 7], [4, 10], [0, 3, 4], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1157

theorem s_COVER_Q3_19_1263 : FcLB (evalCNF [[0, 2], [4, 10], [5, 6], [0, 3, 4], [3, 5, 7], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1262

theorem s_COVER_Q3_19_1264 : FcLB (evalCNF [[0, 2], [2, 9], [5, 6], [7, 11], [3, 5, 7], [6, 9, 11]]) 10 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1249

theorem s_COVER_Q3_19_1265 : FcLB (evalCNF [[4], [0, 2], [2, 9], [5, 6], [7, 11], [3, 5, 7], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1264

theorem s_COVER_Q3_19_1266 : FcLB (evalCNF [[0, 2], [2, 9], [5, 6], [0, 3, 4], [3, 5, 7], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1118

theorem s_COVER_Q3_19_1267 : FcLB (evalCNF [[0, 2], [2, 9], [4, 10], [5, 6], [6, 9], [7, 10], [0, 3, 4], [3, 5, 7]]) 12 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_912

set_option maxHeartbeats 4000000 in
theorem s_COVER_Q3_19_1268 : FcLB (evalCNF [[0, 2], [2, 9], [4, 10], [5, 6], [0, 3, 4], [3, 5, 7], [6, 9, 11], [7, 10, 11]]) 14 :=
  have hn : isNormCNF [[0, 2], [2, 9], [4, 10], [5, 6], [0, 3, 4], [3, 5, 7], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr0_0 : restrictCNF [[0, 2], [2, 9], [4, 10], [5, 6], [0, 3, 4], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 0 false = [[2], [3, 4], [4, 10], [5, 6], [3, 5, 7], [6, 9, 11], [7, 10, 11]] := rfl
  have hr1_0 : restrictCNF [[0, 2], [2, 9], [4, 10], [5, 6], [0, 3, 4], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 0 true = [[2, 9], [4, 10], [5, 6], [3, 5, 7], [6, 9, 11], [7, 10, 11]] := rfl
  have hr0_2 : restrictCNF [[0, 2], [2, 9], [4, 10], [5, 6], [0, 3, 4], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 2 false = [[0], [9], [4, 10], [5, 6], [3, 5, 7], [7, 10, 11]] := rfl
  have hn0_2 : isNormCNF [[0], [9], [4, 10], [5, 6], [3, 5, 7], [7, 10, 11]] = true := rfl
  have hr1_2 : restrictCNF [[0, 2], [2, 9], [4, 10], [5, 6], [0, 3, 4], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 2 true = [[4, 10], [5, 6], [0, 3, 4], [3, 5, 7], [6, 9, 11], [7, 10, 11]] := rfl
  have hn1_2 : isNormCNF [[4, 10], [5, 6], [0, 3, 4], [3, 5, 7], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr0_3 : restrictCNF [[0, 2], [2, 9], [4, 10], [5, 6], [0, 3, 4], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 3 false = [[0, 2], [0, 4], [2, 9], [4, 10], [5, 6], [5, 7], [6, 9, 11], [7, 10, 11]] := rfl
  have hn0_3 : isNormCNF [[0, 2], [0, 4], [2, 9], [4, 10], [5, 6], [5, 7], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr1_3 : restrictCNF [[0, 2], [2, 9], [4, 10], [5, 6], [0, 3, 4], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 3 true = [[0, 2], [2, 9], [4, 10], [5, 6], [6, 9, 11], [7, 10, 11]] := rfl
  have hn1_3 : isNormCNF [[0, 2], [2, 9], [4, 10], [5, 6], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr0_4 : restrictCNF [[0, 2], [2, 9], [4, 10], [5, 6], [0, 3, 4], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 4 false = [[10], [0, 2], [0, 3], [2, 9], [5, 6], [3, 5, 7], [6, 9, 11]] := rfl
  have hn0_4 : isNormCNF [[10], [0, 2], [0, 3], [2, 9], [5, 6], [3, 5, 7], [6, 9, 11]] = true := rfl
  have hr1_4 : restrictCNF [[0, 2], [2, 9], [4, 10], [5, 6], [0, 3, 4], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 4 true = [[0, 2], [2, 9], [5, 6], [3, 5, 7], [6, 9, 11], [7, 10, 11]] := rfl
  have hn1_4 : isNormCNF [[0, 2], [2, 9], [5, 6], [3, 5, 7], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr0_5 : restrictCNF [[0, 2], [2, 9], [4, 10], [5, 6], [0, 3, 4], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 5 false = [[6], [0, 2], [2, 9], [3, 7], [4, 10], [0, 3, 4], [7, 10, 11]] := rfl
  have hn0_5 : isNormCNF [[6], [0, 2], [2, 9], [3, 7], [4, 10], [0, 3, 4], [7, 10, 11]] = true := rfl
  have hr1_5 : restrictCNF [[0, 2], [2, 9], [4, 10], [5, 6], [0, 3, 4], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 5 true = [[0, 2], [2, 9], [4, 10], [0, 3, 4], [6, 9, 11], [7, 10, 11]] := rfl
  have hn1_5 : isNormCNF [[0, 2], [2, 9], [4, 10], [0, 3, 4], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr0_6 : restrictCNF [[0, 2], [2, 9], [4, 10], [5, 6], [0, 3, 4], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 6 false = [[5], [0, 2], [2, 9], [4, 10], [9, 11], [0, 3, 4], [7, 10, 11]] := rfl
  have hn0_6 : isNormCNF [[5], [0, 2], [2, 9], [4, 10], [9, 11], [0, 3, 4], [7, 10, 11]] = true := rfl
  have hr1_6 : restrictCNF [[0, 2], [2, 9], [4, 10], [5, 6], [0, 3, 4], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 6 true = [[0, 2], [2, 9], [4, 10], [0, 3, 4], [3, 5, 7], [7, 10, 11]] := rfl
  have hn1_6 : isNormCNF [[0, 2], [2, 9], [4, 10], [0, 3, 4], [3, 5, 7], [7, 10, 11]] = true := rfl
  have hr0_7 : restrictCNF [[0, 2], [2, 9], [4, 10], [5, 6], [0, 3, 4], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 7 false = [[0, 2], [2, 9], [3, 5], [4, 10], [5, 6], [10, 11], [0, 3, 4], [6, 9, 11]] := rfl
  have hn0_7 : isNormCNF [[0, 2], [2, 9], [3, 5], [4, 10], [5, 6], [10, 11], [0, 3, 4], [6, 9, 11]] = true := rfl
  have hr1_7 : restrictCNF [[0, 2], [2, 9], [4, 10], [5, 6], [0, 3, 4], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 7 true = [[0, 2], [2, 9], [4, 10], [5, 6], [0, 3, 4], [6, 9, 11]] := rfl
  have hn1_7 : isNormCNF [[0, 2], [2, 9], [4, 10], [5, 6], [0, 3, 4], [6, 9, 11]] = true := rfl
  have hr0_9 : restrictCNF [[0, 2], [2, 9], [4, 10], [5, 6], [0, 3, 4], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 9 false = [[2], [4, 10], [5, 6], [6, 11], [0, 3, 4], [3, 5, 7], [7, 10, 11]] := rfl
  have hn0_9 : isNormCNF [[2], [4, 10], [5, 6], [6, 11], [0, 3, 4], [3, 5, 7], [7, 10, 11]] = true := rfl
  have hr1_9 : restrictCNF [[0, 2], [2, 9], [4, 10], [5, 6], [0, 3, 4], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 9 true = [[0, 2], [4, 10], [5, 6], [0, 3, 4], [3, 5, 7], [7, 10, 11]] := rfl
  have hn1_9 : isNormCNF [[0, 2], [4, 10], [5, 6], [0, 3, 4], [3, 5, 7], [7, 10, 11]] = true := rfl
  have hr0_10 : restrictCNF [[0, 2], [2, 9], [4, 10], [5, 6], [0, 3, 4], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 10 false = [[4], [0, 2], [2, 9], [5, 6], [7, 11], [3, 5, 7], [6, 9, 11]] := rfl
  have hn0_10 : isNormCNF [[4], [0, 2], [2, 9], [5, 6], [7, 11], [3, 5, 7], [6, 9, 11]] = true := rfl
  have hr1_10 : restrictCNF [[0, 2], [2, 9], [4, 10], [5, 6], [0, 3, 4], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 10 true = [[0, 2], [2, 9], [5, 6], [0, 3, 4], [3, 5, 7], [6, 9, 11]] := rfl
  have hn1_10 : isNormCNF [[0, 2], [2, 9], [5, 6], [0, 3, 4], [3, 5, 7], [6, 9, 11]] = true := rfl
  have hr0_11 : restrictCNF [[0, 2], [2, 9], [4, 10], [5, 6], [0, 3, 4], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 11 false = [[0, 2], [2, 9], [4, 10], [5, 6], [6, 9], [7, 10], [0, 3, 4], [3, 5, 7]] := rfl
  have hn0_11 : isNormCNF [[0, 2], [2, 9], [4, 10], [5, 6], [6, 9], [7, 10], [0, 3, 4], [3, 5, 7]] = true := rfl
  have hr1_11 : restrictCNF [[0, 2], [2, 9], [4, 10], [5, 6], [0, 3, 4], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 11 true = [[0, 2], [2, 9], [4, 10], [5, 6], [0, 3, 4], [3, 5, 7]] := rfl
  have hn1_11 : isNormCNF [[0, 2], [2, 9], [4, 10], [5, 6], [0, 3, 4], [3, 5, 7]] = true := rfl
  cnf_first_gate (vs := [0, 2, 3, 4, 5, 6, 7, 9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_581) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_581) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1238) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1238)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_581) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_581) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1238) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1238)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_581) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_581) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1238) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1238)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_581) (fg_km1_d2 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_581) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1238) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1238)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_581) (fg_km1_d2 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_581) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1238) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1238)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_581) (fg_km1_d2 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_581) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1238) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1238)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_581) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_581) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1238) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1238)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_581) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_581) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1238) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1238)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_581) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_581) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1238) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1238)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_913) (fg_km4 hn hn0_2 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_913) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1239) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1239)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1119) (fg_km2_d2 hn hn0_2 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1251) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1239) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1239)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1253) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1256) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1239) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1239)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1258) (fg_km2_d2 hn hn0_2 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1259) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1239) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1239)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1214) (fg_km4 hn hn0_2 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1214) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1239) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1239)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1261) (fg_km2_d2 hn hn0_2 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1263) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1239) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1239)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1265) (fg_km2_d2 hn hn0_2 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1266) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1239) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1239)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1267) (fg_km4 hn hn0_2 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1267) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1239) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1239)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_913) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_913) (fg_km2_d2 hn hn1_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1119) (fg_km2_d2 hn hn1_3 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1251)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_913) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_913) (fg_km2_d2 hn hn1_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1253) (fg_km2_d2 hn hn1_3 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1256)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_913) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_913) (fg_km2_d2 hn hn1_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1258) (fg_km2_d2 hn hn1_3 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1259)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_913) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_913) (fg_km2_d2 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1214) (fg_km3 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_913)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_913) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_913) (fg_km2_d2 hn hn1_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1261) (fg_km2_d2 hn hn1_3 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1263)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_913) (fg_km1_d2 hn hn1_10 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_913) (fg_km2_d2 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1265) (fg_km2_d2 hn hn1_3 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1266)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_913) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_913) (fg_km2_d2 hn hn1_3 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1267) (fg_km3 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_913)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1119) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1119) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1251) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1251)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1119) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1119) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1251) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1251)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1119) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1119) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1251) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1251)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1119) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1119) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1251) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1251)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1119) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1119) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1251) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1251)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1119) (fg_km1_d2 hn hn1_11 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1119) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1251) (fg_km1_d2 hn hn1_11 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1251)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1253) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1253) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1256) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1256)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1253) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1253) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1256) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1256)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1253) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1253) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1256) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1256)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1253) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1253) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1256) (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1256)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1253) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1253) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1256) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1256)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1258) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1258) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1259) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1259)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1258) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1258) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1259) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1259)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1258) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1258) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1259) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1259)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1258) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1258) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1259) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1259)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1214) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1214) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1261) (fg_km2_d2 hn hn1_7 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1263)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1214) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1214) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1265) (fg_km2_d2 hn hn1_7 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1266)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1214) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1214) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1267) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1214)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1261) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1261) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1263) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1263)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1261) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1261) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1263) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1263)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1265) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1265) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1266) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1266)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_Q3_19_1269 : FcLB (evalCNF [[5, 6], [6, 11], [7, 10, 11]]) 5 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_24

theorem s_COVER_Q3_19_1270 : FcLB (evalCNF [[5, 6], [6, 11], [3, 5, 7], [7, 10, 11]]) 7 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_591 s_COVER_Q3_19_1269

theorem s_COVER_Q3_19_1271 : FcLB (evalCNF [[8], [5, 6], [6, 11], [3, 5, 7], [7, 10, 11]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1270

theorem s_COVER_Q3_19_1272 : FcLB (evalCNF [[5, 6], [6, 11], [8, 10], [3, 5, 7], [7, 10, 11]]) 8 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_945

theorem s_COVER_Q3_19_1273 : FcLB (evalCNF [[2, 8], [5, 6], [6, 11], [8, 10], [3, 5, 7], [7, 10, 11]]) 10 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_1271 s_COVER_Q3_19_1272

theorem s_COVER_Q3_19_1274 : FcLB (evalCNF [[2, 8], [5, 6], [6, 11], [3, 5, 7], [4, 8, 10], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1273

theorem s_COVER_Q3_19_1275 : FcLB (evalCNF [[2, 8], [5, 6], [6, 11], [8, 10], [7, 10, 11]]) 8 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1061

theorem s_COVER_Q3_19_1276 : FcLB (evalCNF [[2, 8], [5, 6], [6, 11], [4, 8, 10], [7, 10, 11]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1275

theorem s_COVER_Q3_19_1277 : FcLB (evalCNF [[0, 2], [2, 8], [5, 6], [6, 11], [4, 8, 10], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1276

theorem s_COVER_Q3_19_1278 : FcLB (evalCNF [[5, 6], [6, 11], [0, 3, 4], [3, 5, 7], [4, 8, 10], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_631

theorem s_COVER_Q3_19_1279 : FcLB (evalCNF [[0], [8], [5, 6], [6, 11], [3, 5, 7], [7, 10, 11]]) 9 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1271

theorem s_COVER_Q3_19_1280 : FcLB (evalCNF [[5, 6], [6, 11], [8, 10], [7, 10, 11]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1281 : FcLB (evalCNF [[3], [5, 6], [6, 11], [8, 10], [7, 10, 11]]) 7 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1280

theorem s_COVER_Q3_19_1282 : FcLB (evalCNF [[0], [5, 6], [5, 7], [6, 11], [8, 10], [7, 10, 11]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_945

theorem s_COVER_Q3_19_1283 : FcLB (evalCNF [[0, 3], [3, 7], [8, 10], [7, 10, 11]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1284 : FcLB (evalCNF [[6], [0, 3], [3, 7], [8, 10], [7, 10, 11]]) 7 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1283

theorem s_COVER_Q3_19_1285 : FcLB (evalCNF [[6, 11], [8, 10], [7, 10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1286 : FcLB (evalCNF [[0], [6, 11], [8, 10], [7, 10, 11]]) 6 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1285

theorem s_COVER_Q3_19_1287 : FcLB (evalCNF [[0, 3], [6, 11], [8, 10], [7, 10, 11]]) 7 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1286

theorem s_COVER_Q3_19_1288 : FcLB (evalCNF [[0, 3], [8, 10], [3, 5, 7], [7, 10, 11]]) 7 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1289 : FcLB (evalCNF [[0, 3], [5, 6], [6, 11], [3, 5, 7]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1290 : FcLB (evalCNF [[10], [0, 3], [5, 6], [6, 11], [3, 5, 7]]) 7 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1289

theorem s_COVER_Q3_19_1291 : FcLB (evalCNF [[0, 3], [5, 6], [6, 11], [3, 5, 7], [7, 10, 11]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1270

theorem s_COVER_Q3_19_1292 : FcLB (evalCNF [[8], [0, 3], [5, 6], [6, 11], [7, 11], [3, 5, 7]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1005

theorem s_COVER_Q3_19_1293 : FcLB (evalCNF [[0, 3], [7, 10], [8, 10], [3, 5, 7]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1294 : FcLB (evalCNF [[6], [0, 3], [7, 10], [8, 10], [3, 5, 7]]) 7 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1293

theorem s_COVER_Q3_19_1295 : FcLB (evalCNF [[0, 3], [5, 6], [3, 5, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1296 : FcLB (evalCNF [[8], [0, 3], [5, 6], [3, 5, 7]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1295

theorem s_COVER_Q3_19_1297 : FcLB (evalCNF [[0, 3], [5, 6], [8, 10], [3, 5, 7]]) 7 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1296

theorem s_COVER_Q3_19_1298 : FcLB (evalCNF [[0], [8, 10]]) 2 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_728

theorem s_COVER_Q3_19_1299 : FcLB (evalCNF [[0, 3], [8, 10]]) 3 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1298

theorem s_COVER_Q3_19_1300 : FcLB (evalCNF [[11], [0, 3], [8, 10]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1299

theorem s_COVER_Q3_19_1301 : FcLB (evalCNF [[5], [11], [0, 3], [8, 10]]) 5 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1300

set_option maxHeartbeats 4000000 in
theorem s_COVER_Q3_19_1302 : FcLB (evalCNF [[0, 3], [5, 6], [6, 11], [8, 10], [3, 5, 7], [7, 10, 11]]) 10 :=
  have hn : isNormCNF [[0, 3], [5, 6], [6, 11], [8, 10], [3, 5, 7], [7, 10, 11]] = true := rfl
  have hr0_0 : restrictCNF [[0, 3], [5, 6], [6, 11], [8, 10], [3, 5, 7], [7, 10, 11]] 0 false = [[3], [5, 6], [6, 11], [8, 10], [7, 10, 11]] := rfl
  have hn0_0 : isNormCNF [[3], [5, 6], [6, 11], [8, 10], [7, 10, 11]] = true := rfl
  have hr1_0 : restrictCNF [[0, 3], [5, 6], [6, 11], [8, 10], [3, 5, 7], [7, 10, 11]] 0 true = [[5, 6], [6, 11], [8, 10], [3, 5, 7], [7, 10, 11]] := rfl
  have hr0_3 : restrictCNF [[0, 3], [5, 6], [6, 11], [8, 10], [3, 5, 7], [7, 10, 11]] 3 false = [[0], [5, 6], [5, 7], [6, 11], [8, 10], [7, 10, 11]] := rfl
  have hn0_3 : isNormCNF [[0], [5, 6], [5, 7], [6, 11], [8, 10], [7, 10, 11]] = true := rfl
  have hr1_3 : restrictCNF [[0, 3], [5, 6], [6, 11], [8, 10], [3, 5, 7], [7, 10, 11]] 3 true = [[5, 6], [6, 11], [8, 10], [7, 10, 11]] := rfl
  have hn1_3 : isNormCNF [[5, 6], [6, 11], [8, 10], [7, 10, 11]] = true := rfl
  have hr0_5 : restrictCNF [[0, 3], [5, 6], [6, 11], [8, 10], [3, 5, 7], [7, 10, 11]] 5 false = [[6], [0, 3], [3, 7], [8, 10], [7, 10, 11]] := rfl
  have hn0_5 : isNormCNF [[6], [0, 3], [3, 7], [8, 10], [7, 10, 11]] = true := rfl
  have hr1_5 : restrictCNF [[0, 3], [5, 6], [6, 11], [8, 10], [3, 5, 7], [7, 10, 11]] 5 true = [[0, 3], [6, 11], [8, 10], [7, 10, 11]] := rfl
  have hn1_5 : isNormCNF [[0, 3], [6, 11], [8, 10], [7, 10, 11]] = true := rfl
  have hr0_6 : restrictCNF [[0, 3], [5, 6], [6, 11], [8, 10], [3, 5, 7], [7, 10, 11]] 6 false = [[5], [11], [0, 3], [8, 10]] := rfl
  have hn0_6 : isNormCNF [[5], [11], [0, 3], [8, 10]] = true := rfl
  have hr1_6 : restrictCNF [[0, 3], [5, 6], [6, 11], [8, 10], [3, 5, 7], [7, 10, 11]] 6 true = [[0, 3], [8, 10], [3, 5, 7], [7, 10, 11]] := rfl
  have hn1_6 : isNormCNF [[0, 3], [8, 10], [3, 5, 7], [7, 10, 11]] = true := rfl
  have hr0_7 : restrictCNF [[0, 3], [5, 6], [6, 11], [8, 10], [3, 5, 7], [7, 10, 11]] 7 false = [[0, 3], [3, 5], [5, 6], [6, 11], [8, 10], [10, 11]] := rfl
  have hn0_7 : isNormCNF [[0, 3], [3, 5], [5, 6], [6, 11], [8, 10], [10, 11]] = true := rfl
  have hr1_7 : restrictCNF [[0, 3], [5, 6], [6, 11], [8, 10], [3, 5, 7], [7, 10, 11]] 7 true = [[0, 3], [5, 6], [6, 11], [8, 10]] := rfl
  have hn1_7 : isNormCNF [[0, 3], [5, 6], [6, 11], [8, 10]] = true := rfl
  have hr0_8 : restrictCNF [[0, 3], [5, 6], [6, 11], [8, 10], [3, 5, 7], [7, 10, 11]] 8 false = [[10], [0, 3], [5, 6], [6, 11], [3, 5, 7]] := rfl
  have hn0_8 : isNormCNF [[10], [0, 3], [5, 6], [6, 11], [3, 5, 7]] = true := rfl
  have hr1_8 : restrictCNF [[0, 3], [5, 6], [6, 11], [8, 10], [3, 5, 7], [7, 10, 11]] 8 true = [[0, 3], [5, 6], [6, 11], [3, 5, 7], [7, 10, 11]] := rfl
  have hn1_8 : isNormCNF [[0, 3], [5, 6], [6, 11], [3, 5, 7], [7, 10, 11]] = true := rfl
  have hr0_10 : restrictCNF [[0, 3], [5, 6], [6, 11], [8, 10], [3, 5, 7], [7, 10, 11]] 10 false = [[8], [0, 3], [5, 6], [6, 11], [7, 11], [3, 5, 7]] := rfl
  have hn0_10 : isNormCNF [[8], [0, 3], [5, 6], [6, 11], [7, 11], [3, 5, 7]] = true := rfl
  have hr1_10 : restrictCNF [[0, 3], [5, 6], [6, 11], [8, 10], [3, 5, 7], [7, 10, 11]] 10 true = [[0, 3], [5, 6], [6, 11], [3, 5, 7]] := rfl
  have hn1_10 : isNormCNF [[0, 3], [5, 6], [6, 11], [3, 5, 7]] = true := rfl
  have hr0_11 : restrictCNF [[0, 3], [5, 6], [6, 11], [8, 10], [3, 5, 7], [7, 10, 11]] 11 false = [[6], [0, 3], [7, 10], [8, 10], [3, 5, 7]] := rfl
  have hn0_11 : isNormCNF [[6], [0, 3], [7, 10], [8, 10], [3, 5, 7]] = true := rfl
  have hr1_11 : restrictCNF [[0, 3], [5, 6], [6, 11], [8, 10], [3, 5, 7], [7, 10, 11]] 11 true = [[0, 3], [5, 6], [8, 10], [3, 5, 7]] := rfl
  have hn1_11 : isNormCNF [[0, 3], [5, 6], [8, 10], [3, 5, 7]] = true := rfl
  cnf_first_gate_ext (vs := [0, 3, 5, 6, 7, 8, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1281)) (fg_ext_base (fg_km4 hn hn0_0 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1282)) (fg_ext_base (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1272)) (fg_ext_base (fg_km1_d1 hn hr1_0 rfl (le_of_ble rfl) s_COVER_Q3_19_1272))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1281)) (fg_ext_base (fg_km1_d2 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1281)) (fg_ext_base (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1272)) (fg_ext_base (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1272))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1281)) (fg_ext_base (fg_km1_d2 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1281)) (fg_ext_base (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1272)) (fg_ext_base (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1272))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1281)) (fg_ext_base (fg_km1_d2 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1281)) (fg_ext_base (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1272)) (fg_ext_base (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1272))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1281)) (fg_ext_base (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1281)) (fg_ext_base (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1272)) (fg_ext_base (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1272))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1281)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1281)) (fg_ext_base (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1272)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1272))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1281)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1281)) (fg_ext_base (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1272)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1272))) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1282)) (fg_ext_base (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1282)) (fg_ext_base (fg_km2_d2 hn hn1_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1284)) (fg_ext_base (fg_km2_d2 hn hn1_3 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1287))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1282)) (fg_ext_base (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1282)) (fg_ext_base (fg_km3 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1282)) (fg_ext_base (fg_km2_d2 hn hn1_3 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1288))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1282)) (fg_ext_base (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1282)) (fg_ext_base (fg_km2_d2 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1058)) (fg_ext_base (fg_km3 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1282))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1282)) (fg_ext_base (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1282)) (fg_ext_base (fg_km2_d2 hn hn1_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1290)) (fg_ext_base (fg_km2_d2 hn hn1_3 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1291))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1282)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1282)) (fg_ext_base (fg_km2_d2 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1292)) (fg_ext_base (fg_km3 hn hn1_10 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1282))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1282)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1282)) (fg_ext_base (fg_km2_d2 hn hn1_3 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1294)) (fg_ext_base (fg_km2_d2 hn hn1_3 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1297))) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1284)) (fg_ext_base (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1284)) (fg_ext_base (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1287)) (fg_ext_base (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1287))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1284)) (fg_ext_base (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1284)) (fg_ext_base (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1287)) (fg_ext_base (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1287))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1284)) (fg_ext_base (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1284)) (fg_ext_base (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1287)) (fg_ext_base (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1287))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1284)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1284)) (fg_ext_base (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1287)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1287))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1284)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1284)) (fg_ext_base (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1287)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1287))) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d1 hn hr0_7 rfl (le_of_ble rfl) s_COVER_Q3_19_1058)) (fg_km13 (U := [(0, false), (3, true), (7, true), (8, false), (10, true)]) (R := [(3, true), (10, true)]) hn hn1_7 hr0_6 hr1_6 hr1_7 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1058 rfl (le_of_ble rfl) s_COVER_Q3_19_1288 rfl (le_of_ble rfl) s_COVER_Q3_19_1301 rfl (forall_mem_cons (f1Mem_of_cnf (v := 0) (c := false) hn rfl hr1_0 rfl (le_of_ble rfl) s_COVER_Q3_19_1272) (forall_mem_cons (f1Mem_of_cnf (v := 3) (c := true) hn rfl hr0_3 rfl (le_of_ble rfl) s_COVER_Q3_19_1282) (forall_mem_cons (f1Mem_of_cnf (v := 7) (c := true) hn rfl hr0_7 rfl (le_of_ble rfl) s_COVER_Q3_19_1058) (forall_mem_cons (f1Mem_of_cnf (v := 8) (c := false) hn rfl hr1_8 rfl (le_of_ble rfl) s_COVER_Q3_19_1291) (forall_mem_cons (f1Mem_of_cnf (v := 10) (c := true) hn rfl hr0_10 rfl (le_of_ble rfl) s_COVER_Q3_19_1292) forall_mem_nil))))) rfl rfl (le_of_ble rfl) s_COVER_Q3_19_9) (fg_ext_base (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1288)) (fg_ext_base (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1288))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d2 hn hn0_6 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1290)) (fg_ext_base (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1291)) (fg_ext_base (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1288)) (fg_ext_base (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1288))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d2 hn hn0_6 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1292)) (fg_ext_base (fg_km4 hn hn0_6 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1292)) (fg_ext_base (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1288)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1288))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d2 hn hn0_6 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1294)) (fg_ext_base (fg_km2_d2 hn hn0_6 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1297)) (fg_ext_base (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1288)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1288))) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1058)) (fg_ext_base (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1058)) (fg_ext_base (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1290)) (fg_ext_base (fg_km2_d2 hn hn1_7 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1291))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1058)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1058)) (fg_ext_base (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1292)) (fg_ext_base (fg_km3 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1058))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1058)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1058)) (fg_ext_base (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1294)) (fg_ext_base (fg_km2_d2 hn hn1_7 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1297))) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1290)) (fg_ext_base (fg_km4 hn hn0_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1292)) (fg_ext_base (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1291)) (fg_ext_base (fg_km1_d1 hn hr1_8 rfl (le_of_ble rfl) s_COVER_Q3_19_1291))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1290)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1290)) (fg_ext_base (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1291)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1291))) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1292)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1292)) (fg_ext_base (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1294)) (fg_ext_base (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1297))) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_Q3_19_1303 : FcLB (evalCNF [[6], [0, 2], [2, 8], [3, 7], [0, 3, 4], [4, 8, 10], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1142

theorem s_COVER_Q3_19_1304 : FcLB (evalCNF [[0, 2], [0, 4], [2, 8], [6, 11], [10, 11], [4, 8, 10]]) 8 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1179

theorem s_COVER_Q3_19_1305 : FcLB (evalCNF [[0, 2], [2, 8], [6, 11], [10, 11], [4, 8, 10]]) 8 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1064

theorem s_COVER_Q3_19_1306 : FcLB (evalCNF [[0, 2], [2, 8], [6, 11], [10, 11], [0, 3, 4], [4, 8, 10]]) 10 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_1304 s_COVER_Q3_19_1305

theorem s_COVER_Q3_19_1307 : FcLB (evalCNF [[0, 2], [2, 8], [6, 11], [0, 3, 4], [4, 8, 10], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1306

theorem s_COVER_Q3_19_1308 : FcLB (evalCNF [[0, 2], [0, 3], [2, 8], [8, 10], [3, 5, 7], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1044

theorem s_COVER_Q3_19_1309 : FcLB (evalCNF [[0, 2], [2, 8], [0, 3, 4], [3, 5, 7], [4, 8, 10], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1308

theorem s_COVER_Q3_19_1310 : FcLB (evalCNF [[3, 4], [3, 5, 7], [4, 8, 10], [7, 10, 11]]) 8 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_182

theorem s_COVER_Q3_19_1311 : FcLB (evalCNF [[0, 3, 4], [3, 5, 7], [4, 8, 10], [7, 10, 11]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1310

theorem s_COVER_Q3_19_1312 : FcLB (evalCNF [[0], [5, 6], [6, 11], [3, 5, 7], [7, 10, 11]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1270

theorem s_COVER_Q3_19_1313 : FcLB (evalCNF [[0, 2], [0, 3], [5, 6], [6, 11], [3, 5, 7], [7, 10, 11]]) 10 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_1312 s_COVER_Q3_19_1291

theorem s_COVER_Q3_19_1314 : FcLB (evalCNF [[0, 2], [5, 6], [6, 11], [0, 3, 4], [3, 5, 7], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1313

theorem s_COVER_Q3_19_1315 : FcLB (evalCNF [[3, 4], [4, 8], [5, 6], [6, 11], [7, 11], [3, 5, 7]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_27

theorem s_COVER_Q3_19_1316 : FcLB (evalCNF [[2], [3, 4], [4, 8], [5, 6], [6, 11], [7, 11], [3, 5, 7]]) 9 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1315

theorem s_COVER_Q3_19_1317 : FcLB (evalCNF [[0, 2], [0, 3], [5, 6], [6, 11], [7, 11], [3, 5, 7]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1005

theorem s_COVER_Q3_19_1318 : FcLB (evalCNF [[8], [0, 2], [0, 3], [5, 6], [6, 11], [7, 11], [3, 5, 7]]) 9 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1317

theorem s_COVER_Q3_19_1319 : FcLB (evalCNF [[2, 8], [4, 8], [5, 6], [6, 11], [7, 11], [3, 5, 7]]) 8 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1320 : FcLB (evalCNF [[0, 2], [2, 8], [5, 6], [6, 11], [7, 11], [3, 5, 7]]) 8 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1321 : FcLB (evalCNF [[2], [5, 6], [6, 11], [7, 11], [3, 5, 7]]) 6 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_26

theorem s_COVER_Q3_19_1322 : FcLB (evalCNF [[2, 8], [5, 6], [6, 11], [7, 11], [3, 5, 7]]) 7 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1321

theorem s_COVER_Q3_19_1323 : FcLB (evalCNF [[0, 2], [2, 8], [4, 8], [5, 6], [6, 11], [7, 11], [0, 3, 4], [3, 5, 7]]) 11 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 4) (a1 := true) (a2 := true)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_19_1316 s_COVER_Q3_19_1318 s_COVER_Q3_19_1319 s_COVER_Q3_19_1320 s_COVER_Q3_19_1322

theorem s_COVER_Q3_19_1324 : FcLB (evalCNF [[2], [5, 6], [5, 7], [6, 11]]) 5 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_916

theorem s_COVER_Q3_19_1325 : FcLB (evalCNF [[2, 8], [5, 6], [5, 7], [6, 11]]) 6 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1324

theorem s_COVER_Q3_19_1326 : FcLB (evalCNF [[0], [2, 8], [5, 6], [5, 7], [6, 11]]) 7 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1325

theorem s_COVER_Q3_19_1327 : FcLB (evalCNF [[0, 2], [2, 8], [5, 6], [5, 7], [6, 11]]) 7 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1328 : FcLB (evalCNF [[0, 2], [0, 4], [2, 8], [5, 6], [5, 7], [6, 11]]) 9 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_1326 s_COVER_Q3_19_1327

theorem s_COVER_Q3_19_1329 : FcLB (evalCNF [[0, 2], [2, 8], [5, 6], [6, 11], [0, 3, 4], [3, 5, 7]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1328

theorem s_COVER_Q3_19_1330 : FcLB (evalCNF [[0, 2], [0, 3], [2, 8], [7, 10], [8, 10], [3, 5, 7]]) 9 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1043

theorem s_COVER_Q3_19_1331 : FcLB (evalCNF [[0, 2], [2, 8], [7, 10], [0, 3, 4], [3, 5, 7], [4, 8, 10]]) 10 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1330

theorem s_COVER_Q3_19_1332 : FcLB (evalCNF [[6], [0, 2], [2, 8], [7, 10], [0, 3, 4], [3, 5, 7], [4, 8, 10]]) 11 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1331

theorem s_COVER_Q3_19_1333 : FcLB (evalCNF [[0, 2], [2, 8], [4, 8, 10]]) 5 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1185

theorem s_COVER_Q3_19_1334 : FcLB (evalCNF [[0, 2], [2, 8], [0, 3, 4], [4, 8, 10]]) 7 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_856 s_COVER_Q3_19_1333

theorem s_COVER_Q3_19_1335 : FcLB (evalCNF [[5], [0, 2], [2, 8], [0, 3, 4], [4, 8, 10]]) 8 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1334

theorem s_COVER_Q3_19_1336 : FcLB (evalCNF [[0, 2], [2, 8], [3, 5], [5, 6], [0, 3, 4], [4, 8, 10]]) 10 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_1335 s_COVER_Q3_19_1190

theorem s_COVER_Q3_19_1337 : FcLB (evalCNF [[0, 2], [2, 8], [5, 6], [0, 3, 4], [3, 5, 7], [4, 8, 10]]) 11 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1336

theorem s_COVER_Q3_19_1338 : FcLB (evalCNF [[11], [0, 2], [2, 8], [0, 3, 4], [4, 8, 10]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1334

theorem s_COVER_Q3_19_1339 : FcLB (evalCNF [[5], [11], [0, 2], [2, 8], [0, 3, 4], [4, 8, 10]]) 9 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1338

set_option maxHeartbeats 4000000 in
theorem s_COVER_Q3_19_1340 : FcLB (evalCNF [[0, 2], [2, 8], [5, 6], [6, 11], [0, 3, 4], [3, 5, 7], [4, 8, 10], [7, 10, 11]]) 14 :=
  have hn : isNormCNF [[0, 2], [2, 8], [5, 6], [6, 11], [0, 3, 4], [3, 5, 7], [4, 8, 10], [7, 10, 11]] = true := rfl
  have hr0_0 : restrictCNF [[0, 2], [2, 8], [5, 6], [6, 11], [0, 3, 4], [3, 5, 7], [4, 8, 10], [7, 10, 11]] 0 false = [[2], [3, 4], [5, 6], [6, 11], [3, 5, 7], [4, 8, 10], [7, 10, 11]] := rfl
  have hr1_0 : restrictCNF [[0, 2], [2, 8], [5, 6], [6, 11], [0, 3, 4], [3, 5, 7], [4, 8, 10], [7, 10, 11]] 0 true = [[2, 8], [5, 6], [6, 11], [3, 5, 7], [4, 8, 10], [7, 10, 11]] := rfl
  have hr0_2 : restrictCNF [[0, 2], [2, 8], [5, 6], [6, 11], [0, 3, 4], [3, 5, 7], [4, 8, 10], [7, 10, 11]] 2 false = [[0], [8], [5, 6], [6, 11], [3, 5, 7], [7, 10, 11]] := rfl
  have hn0_2 : isNormCNF [[0], [8], [5, 6], [6, 11], [3, 5, 7], [7, 10, 11]] = true := rfl
  have hr1_2 : restrictCNF [[0, 2], [2, 8], [5, 6], [6, 11], [0, 3, 4], [3, 5, 7], [4, 8, 10], [7, 10, 11]] 2 true = [[5, 6], [6, 11], [0, 3, 4], [3, 5, 7], [4, 8, 10], [7, 10, 11]] := rfl
  have hn1_2 : isNormCNF [[5, 6], [6, 11], [0, 3, 4], [3, 5, 7], [4, 8, 10], [7, 10, 11]] = true := rfl
  have hr0_3 : restrictCNF [[0, 2], [2, 8], [5, 6], [6, 11], [0, 3, 4], [3, 5, 7], [4, 8, 10], [7, 10, 11]] 3 false = [[0, 2], [0, 4], [2, 8], [5, 6], [5, 7], [6, 11], [4, 8, 10], [7, 10, 11]] := rfl
  have hn0_3 : isNormCNF [[0, 2], [0, 4], [2, 8], [5, 6], [5, 7], [6, 11], [4, 8, 10], [7, 10, 11]] = true := rfl
  have hr1_3 : restrictCNF [[0, 2], [2, 8], [5, 6], [6, 11], [0, 3, 4], [3, 5, 7], [4, 8, 10], [7, 10, 11]] 3 true = [[0, 2], [2, 8], [5, 6], [6, 11], [4, 8, 10], [7, 10, 11]] := rfl
  have hn1_3 : isNormCNF [[0, 2], [2, 8], [5, 6], [6, 11], [4, 8, 10], [7, 10, 11]] = true := rfl
  have hr0_4 : restrictCNF [[0, 2], [2, 8], [5, 6], [6, 11], [0, 3, 4], [3, 5, 7], [4, 8, 10], [7, 10, 11]] 4 false = [[0, 2], [0, 3], [2, 8], [5, 6], [6, 11], [8, 10], [3, 5, 7], [7, 10, 11]] := rfl
  have hn0_4 : isNormCNF [[0, 2], [0, 3], [2, 8], [5, 6], [6, 11], [8, 10], [3, 5, 7], [7, 10, 11]] = true := rfl
  have hr1_4 : restrictCNF [[0, 2], [2, 8], [5, 6], [6, 11], [0, 3, 4], [3, 5, 7], [4, 8, 10], [7, 10, 11]] 4 true = [[0, 2], [2, 8], [5, 6], [6, 11], [3, 5, 7], [7, 10, 11]] := rfl
  have hn1_4 : isNormCNF [[0, 2], [2, 8], [5, 6], [6, 11], [3, 5, 7], [7, 10, 11]] = true := rfl
  have hr0_5 : restrictCNF [[0, 2], [2, 8], [5, 6], [6, 11], [0, 3, 4], [3, 5, 7], [4, 8, 10], [7, 10, 11]] 5 false = [[6], [0, 2], [2, 8], [3, 7], [0, 3, 4], [4, 8, 10], [7, 10, 11]] := rfl
  have hn0_5 : isNormCNF [[6], [0, 2], [2, 8], [3, 7], [0, 3, 4], [4, 8, 10], [7, 10, 11]] = true := rfl
  have hr1_5 : restrictCNF [[0, 2], [2, 8], [5, 6], [6, 11], [0, 3, 4], [3, 5, 7], [4, 8, 10], [7, 10, 11]] 5 true = [[0, 2], [2, 8], [6, 11], [0, 3, 4], [4, 8, 10], [7, 10, 11]] := rfl
  have hn1_5 : isNormCNF [[0, 2], [2, 8], [6, 11], [0, 3, 4], [4, 8, 10], [7, 10, 11]] = true := rfl
  have hr0_6 : restrictCNF [[0, 2], [2, 8], [5, 6], [6, 11], [0, 3, 4], [3, 5, 7], [4, 8, 10], [7, 10, 11]] 6 false = [[5], [11], [0, 2], [2, 8], [0, 3, 4], [4, 8, 10]] := rfl
  have hn0_6 : isNormCNF [[5], [11], [0, 2], [2, 8], [0, 3, 4], [4, 8, 10]] = true := rfl
  have hr1_6 : restrictCNF [[0, 2], [2, 8], [5, 6], [6, 11], [0, 3, 4], [3, 5, 7], [4, 8, 10], [7, 10, 11]] 6 true = [[0, 2], [2, 8], [0, 3, 4], [3, 5, 7], [4, 8, 10], [7, 10, 11]] := rfl
  have hn1_6 : isNormCNF [[0, 2], [2, 8], [0, 3, 4], [3, 5, 7], [4, 8, 10], [7, 10, 11]] = true := rfl
  have hr0_7 : restrictCNF [[0, 2], [2, 8], [5, 6], [6, 11], [0, 3, 4], [3, 5, 7], [4, 8, 10], [7, 10, 11]] 7 false = [[0, 2], [2, 8], [3, 5], [5, 6], [6, 11], [10, 11], [0, 3, 4], [4, 8, 10]] := rfl
  have hn0_7 : isNormCNF [[0, 2], [2, 8], [3, 5], [5, 6], [6, 11], [10, 11], [0, 3, 4], [4, 8, 10]] = true := rfl
  have hr1_7 : restrictCNF [[0, 2], [2, 8], [5, 6], [6, 11], [0, 3, 4], [3, 5, 7], [4, 8, 10], [7, 10, 11]] 7 true = [[0, 2], [2, 8], [5, 6], [6, 11], [0, 3, 4], [4, 8, 10]] := rfl
  have hn1_7 : isNormCNF [[0, 2], [2, 8], [5, 6], [6, 11], [0, 3, 4], [4, 8, 10]] = true := rfl
  have hr0_8 : restrictCNF [[0, 2], [2, 8], [5, 6], [6, 11], [0, 3, 4], [3, 5, 7], [4, 8, 10], [7, 10, 11]] 8 false = [[2], [4, 10], [5, 6], [6, 11], [0, 3, 4], [3, 5, 7], [7, 10, 11]] := rfl
  have hn0_8 : isNormCNF [[2], [4, 10], [5, 6], [6, 11], [0, 3, 4], [3, 5, 7], [7, 10, 11]] = true := rfl
  have hr1_8 : restrictCNF [[0, 2], [2, 8], [5, 6], [6, 11], [0, 3, 4], [3, 5, 7], [4, 8, 10], [7, 10, 11]] 8 true = [[0, 2], [5, 6], [6, 11], [0, 3, 4], [3, 5, 7], [7, 10, 11]] := rfl
  have hn1_8 : isNormCNF [[0, 2], [5, 6], [6, 11], [0, 3, 4], [3, 5, 7], [7, 10, 11]] = true := rfl
  have hr0_10 : restrictCNF [[0, 2], [2, 8], [5, 6], [6, 11], [0, 3, 4], [3, 5, 7], [4, 8, 10], [7, 10, 11]] 10 false = [[0, 2], [2, 8], [4, 8], [5, 6], [6, 11], [7, 11], [0, 3, 4], [3, 5, 7]] := rfl
  have hn0_10 : isNormCNF [[0, 2], [2, 8], [4, 8], [5, 6], [6, 11], [7, 11], [0, 3, 4], [3, 5, 7]] = true := rfl
  have hr1_10 : restrictCNF [[0, 2], [2, 8], [5, 6], [6, 11], [0, 3, 4], [3, 5, 7], [4, 8, 10], [7, 10, 11]] 10 true = [[0, 2], [2, 8], [5, 6], [6, 11], [0, 3, 4], [3, 5, 7]] := rfl
  have hn1_10 : isNormCNF [[0, 2], [2, 8], [5, 6], [6, 11], [0, 3, 4], [3, 5, 7]] = true := rfl
  have hr0_11 : restrictCNF [[0, 2], [2, 8], [5, 6], [6, 11], [0, 3, 4], [3, 5, 7], [4, 8, 10], [7, 10, 11]] 11 false = [[6], [0, 2], [2, 8], [7, 10], [0, 3, 4], [3, 5, 7], [4, 8, 10]] := rfl
  have hn0_11 : isNormCNF [[6], [0, 2], [2, 8], [7, 10], [0, 3, 4], [3, 5, 7], [4, 8, 10]] = true := rfl
  have hr1_11 : restrictCNF [[0, 2], [2, 8], [5, 6], [6, 11], [0, 3, 4], [3, 5, 7], [4, 8, 10], [7, 10, 11]] 11 true = [[0, 2], [2, 8], [5, 6], [0, 3, 4], [3, 5, 7], [4, 8, 10]] := rfl
  have hn1_11 : isNormCNF [[0, 2], [2, 8], [5, 6], [0, 3, 4], [3, 5, 7], [4, 8, 10]] = true := rfl
  cnf_first_gate_ext (vs := [0, 2, 3, 4, 5, 6, 7, 8, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_632)) (fg_ext_base (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_632)) (fg_ext_base (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1274)) (fg_ext_base (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1274))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_632)) (fg_ext_base (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_632)) (fg_ext_base (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1274)) (fg_ext_base (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1274))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_632)) (fg_ext_base (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_632)) (fg_ext_base (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1274)) (fg_ext_base (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1274))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_632)) (fg_ext_base (fg_km1_d2 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_632)) (fg_ext_base (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1274)) (fg_ext_base (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1274))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_632)) (fg_ext_base (fg_km1_d2 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_632)) (fg_ext_base (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1274)) (fg_ext_base (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1274))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_632)) (fg_ext_base (fg_km1_d2 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_632)) (fg_ext_base (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1274)) (fg_ext_base (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1274))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_632)) (fg_ext_base (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_632)) (fg_ext_base (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1274)) (fg_ext_base (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1274))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_632)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_632)) (fg_ext_base (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1274)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1274))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_632)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_632)) (fg_ext_base (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1274)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1274))) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d2 hn hn0_2 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_954)) (fg_ext_base (fg_km6 hn hn0_2 hr0_2 hr1_3 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1277 rfl (le_of_ble rfl) s_COVER_Q3_19_954)) (fg_ext_base (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1278)) (fg_ext_base (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1278))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d1 hn hr0_4 rfl (le_of_ble rfl) s_COVER_Q3_19_1121)) (fg_km11 hn hn1_4 hn1_2 hr0_2 hr1_2 hr1_4 hr0_4 rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1121 rfl (le_of_ble rfl) s_COVER_Q3_19_1278 rfl (le_of_ble rfl) s_COVER_Q3_19_1279 rfl (le_of_ble rfl) s_COVER_Q3_19_1302) (fg_ext_base (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1278)) (fg_ext_base (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1278))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d2 hn hn0_2 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1303)) (fg_ext_base (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1307)) (fg_ext_base (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1278)) (fg_ext_base (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1278))) (forall_mem_cons (forall_bool2 (fg_km10_s0 hn hn0_2 hn0_6 hn1_2 hr0_2 hr1_2 hr0_6 hr1_6 rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1278 rfl (le_of_ble rfl) s_COVER_Q3_19_1309 rfl (le_of_ble rfl) s_COVER_Q3_19_1311 rfl (le_of_ble rfl) s_COVER_Q3_19_1279) (fg_ext_base (fg_km2_d2 hn hn0_2 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1309)) (fg_ext_base (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1278)) (fg_ext_base (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1278))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d2 hn hn0_2 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1215)) (fg_ext_base (fg_km4 hn hn0_2 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1215)) (fg_ext_base (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1278)) (fg_ext_base (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1278))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d2 hn hn0_2 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1261)) (fg_ext_base (fg_km2_d2 hn hn0_2 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1314)) (fg_ext_base (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1278)) (fg_ext_base (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1278))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d2 hn hn0_2 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1323)) (fg_ext_base (fg_km6 hn hn0_2 hr0_2 hr1_10 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1329 rfl (le_of_ble rfl) s_COVER_Q3_19_1323)) (fg_ext_base (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1278)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1278))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d2 hn hn0_2 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1332)) (fg_ext_base (fg_km2_d2 hn hn0_2 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1337)) (fg_ext_base (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1278)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1278))) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_954)) (fg_ext_base (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_954)) (fg_ext_base (fg_km2_d2 hn hn1_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1121)) (fg_ext_base (fg_km4 hn hn1_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1121))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_954)) (fg_ext_base (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_954)) (fg_ext_base (fg_km2_d2 hn hn1_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1303)) (fg_ext_base (fg_km2_d2 hn hn1_3 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1307))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_954)) (fg_ext_base (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_954)) (fg_ext_base (fg_km5 hn hn0_6 hr1_3 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1277 rfl (le_of_ble rfl) s_COVER_Q3_19_954)) (fg_ext_base (fg_km2_d2 hn hn1_3 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1309))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_954)) (fg_ext_base (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_954)) (fg_ext_base (fg_km2_d2 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1215)) (fg_ext_base (fg_km4 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1215))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_954)) (fg_ext_base (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_954)) (fg_ext_base (fg_km2_d2 hn hn1_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1261)) (fg_ext_base (fg_km2_d2 hn hn1_3 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1314))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_954)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_954)) (fg_ext_base (fg_km2_d2 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1323)) (fg_ext_base (fg_km5 hn hn1_10 hr1_3 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1277 rfl (le_of_ble rfl) s_COVER_Q3_19_954))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_954)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_954)) (fg_ext_base (fg_km2_d2 hn hn1_3 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1332)) (fg_ext_base (fg_km2_d2 hn hn1_3 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1337))) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1121)) (fg_ext_base (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1121)) (fg_ext_base (fg_km2_d2 hn hn1_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1303)) (fg_ext_base (fg_km2_d2 hn hn1_4 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1307))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1121)) (fg_ext_base (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1121)) (fg_ext_base (fg_km3 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1121)) (fg_ext_base (fg_km2_d2 hn hn1_4 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1309))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1121)) (fg_ext_base (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1121)) (fg_ext_base (fg_km2_d2 hn hn1_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1215)) (fg_ext_base (fg_km3 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1121))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1121)) (fg_ext_base (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1121)) (fg_ext_base (fg_km2_d2 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1261)) (fg_ext_base (fg_km2_d2 hn hn1_4 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1314))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1121)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1121)) (fg_ext_base (fg_km2_d2 hn hn1_4 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1323)) (fg_ext_base (fg_km3 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1121))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1121)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1121)) (fg_ext_base (fg_km2_d2 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1332)) (fg_ext_base (fg_km2_d2 hn hn1_4 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1337))) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1303)) (fg_ext_base (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1303)) (fg_ext_base (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1307)) (fg_ext_base (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1307))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1303)) (fg_ext_base (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1303)) (fg_ext_base (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1307)) (fg_ext_base (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1307))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1303)) (fg_ext_base (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1303)) (fg_ext_base (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1307)) (fg_ext_base (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1307))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1303)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1303)) (fg_ext_base (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1307)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1307))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1303)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1303)) (fg_ext_base (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1307)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1307))) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d1 hn hr0_7 rfl (le_of_ble rfl) s_COVER_Q3_19_1215)) (fg_km11 hn hn1_7 hn1_6 hr0_6 hr1_6 hr1_7 hr0_7 rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1215 rfl (le_of_ble rfl) s_COVER_Q3_19_1309 rfl (le_of_ble rfl) s_COVER_Q3_19_1339 rfl (le_of_ble rfl) s_COVER_Q3_19_1200) (fg_ext_base (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1309)) (fg_ext_base (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1309))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d2 hn hn0_6 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1261)) (fg_ext_base (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1314)) (fg_ext_base (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1309)) (fg_ext_base (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1309))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d2 hn hn0_6 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1323)) (fg_ext_base (fg_km6 hn hn0_6 hr0_6 hr1_10 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1329 rfl (le_of_ble rfl) s_COVER_Q3_19_1323)) (fg_ext_base (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1309)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1309))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d2 hn hn0_6 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1332)) (fg_ext_base (fg_km2_d2 hn hn0_6 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1337)) (fg_ext_base (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1309)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1309))) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1215)) (fg_ext_base (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1215)) (fg_ext_base (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1261)) (fg_ext_base (fg_km2_d2 hn hn1_7 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1314))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1215)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1215)) (fg_ext_base (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1323)) (fg_ext_base (fg_km3 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1215))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1215)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1215)) (fg_ext_base (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1332)) (fg_ext_base (fg_km2_d2 hn hn1_7 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1337))) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1261)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1261)) (fg_ext_base (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1314)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1314))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1261)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1261)) (fg_ext_base (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1314)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1314))) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1323)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1323)) (fg_ext_base (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1332)) (fg_ext_base (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1337))) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_Q3_19_1341 : FcLB (evalCNF [[7, 11], [8, 9], [6, 9, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1342 : FcLB (evalCNF [[5, 6], [8, 9], [6, 9, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1343 : FcLB (evalCNF [[8], [7, 11]]) 2 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_31

theorem s_COVER_Q3_19_1344 : FcLB (evalCNF [[7, 11], [8, 9]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1343

theorem s_COVER_Q3_19_1345 : FcLB (evalCNF [[6], [7, 11], [8, 9]]) 4 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1344

theorem s_COVER_Q3_19_1346 : FcLB (evalCNF [[5], [8, 9]]) 2 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_704

theorem s_COVER_Q3_19_1347 : FcLB (evalCNF [[5, 6], [8, 9]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1346

theorem s_COVER_Q3_19_1348 : FcLB (evalCNF [[11], [5, 6], [8, 9]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1347

theorem s_COVER_Q3_19_1349 : FcLB (evalCNF [[11], [8, 9]]) 2 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_704

theorem s_COVER_Q3_19_1350 : FcLB (evalCNF [[6], [11], [8, 9]]) 3 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1349

theorem s_COVER_Q3_19_1351 : FcLB (evalCNF [[5, 6], [7, 11], [8, 9], [6, 9, 11]]) 7 :=
  cnf_f1_pair_cc (v1 := 5) (v2 := 7) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_19_1341 s_COVER_Q3_19_1342 s_COVER_Q3_19_1345 s_COVER_Q3_19_1348 s_COVER_Q3_19_1350

theorem s_COVER_Q3_19_1352 : FcLB (evalCNF [[5, 6], [7, 11], [8, 9], [3, 5, 7], [6, 9, 11]]) 9 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_958 s_COVER_Q3_19_1351

theorem s_COVER_Q3_19_1353 : FcLB (evalCNF [[4, 8], [5, 6], [7, 11], [8, 9], [3, 5, 7], [6, 9, 11]]) 10 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1352

theorem s_COVER_Q3_19_1354 : FcLB (evalCNF [[4, 8], [5, 6], [7, 11], [2, 8, 9], [3, 5, 7], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1353

theorem s_COVER_Q3_19_1355 : FcLB (evalCNF [[0], [4, 8], [5, 6], [7, 11], [8, 9], [3, 5, 7], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1353

theorem s_COVER_Q3_19_1356 : FcLB (evalCNF [[4, 8], [5, 6], [7, 11], [0, 3, 4], [3, 5, 7], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_661

theorem s_COVER_Q3_19_1357 : FcLB (evalCNF [[4, 8], [5, 6], [7, 11], [8, 9], [6, 9, 11]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1351

theorem s_COVER_Q3_19_1358 : FcLB (evalCNF [[4, 8], [5, 6], [7, 11], [2, 8, 9], [6, 9, 11]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1357

theorem s_COVER_Q3_19_1359 : FcLB (evalCNF [[5, 6], [7, 11], [2, 8, 9], [6, 9, 11]]) 8 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1248

theorem s_COVER_Q3_19_1360 : FcLB (evalCNF [[0, 2], [5, 6], [7, 11], [2, 8, 9], [6, 9, 11]]) 9 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1359

theorem s_COVER_Q3_19_1361 : FcLB (evalCNF [[4], [5, 6], [7, 11], [6, 9, 11]]) 6 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1240

theorem s_COVER_Q3_19_1362 : FcLB (evalCNF [[4, 8], [5, 6], [7, 11], [6, 9, 11]]) 7 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1361

theorem s_COVER_Q3_19_1363 : FcLB (evalCNF [[2], [4, 8], [5, 6], [7, 11], [6, 9, 11]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1362

theorem s_COVER_Q3_19_1364 : FcLB (evalCNF [[0], [5, 6], [7, 11], [6, 9, 11]]) 6 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1240

theorem s_COVER_Q3_19_1365 : FcLB (evalCNF [[0, 2], [5, 6], [7, 11], [6, 9, 11]]) 7 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1364

theorem s_COVER_Q3_19_1366 : FcLB (evalCNF [[8], [0, 2], [5, 6], [7, 11], [6, 9, 11]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1365

theorem s_COVER_Q3_19_1367 : FcLB (evalCNF [[8], [5, 6], [7, 11], [6, 9, 11]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1240

theorem s_COVER_Q3_19_1368 : FcLB (evalCNF [[2], [8], [5, 6], [7, 11], [6, 9, 11]]) 7 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1367

theorem s_COVER_Q3_19_1369 : FcLB (evalCNF [[0, 2], [4, 8], [5, 6], [7, 11], [2, 8, 9], [6, 9, 11]]) 11 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 4) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_19_1358 s_COVER_Q3_19_1360 s_COVER_Q3_19_1363 s_COVER_Q3_19_1366 s_COVER_Q3_19_1368

theorem s_COVER_Q3_19_1370 : FcLB (evalCNF [[5, 6], [7, 11], [2, 8, 9], [3, 5, 7], [6, 9, 11]]) 10 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1249

theorem s_COVER_Q3_19_1371 : FcLB (evalCNF [[0, 2], [5, 6], [7, 11], [2, 8, 9], [3, 5, 7], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1370

theorem s_COVER_Q3_19_1372 : FcLB (evalCNF [[0, 2], [2, 8], [3, 7], [4, 8], [0, 3, 4]]) 7 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_1186 s_COVER_Q3_19_1187

theorem s_COVER_Q3_19_1373 : FcLB (evalCNF [[3, 7], [4, 8], [0, 3, 4]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1374 : FcLB (evalCNF [[3, 7], [4, 8]]) 3 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1220

theorem s_COVER_Q3_19_1375 : FcLB (evalCNF [[0], [3, 7], [4, 8]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1374

theorem s_COVER_Q3_19_1376 : FcLB (evalCNF [[0, 2], [3, 7], [4, 8], [0, 3, 4]]) 7 :=
  cnf_f1_pair_cc (v1 := 2) (v2 := 7) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_19_1373 s_COVER_Q3_19_1217 s_COVER_Q3_19_1375 s_COVER_Q3_19_1225 s_COVER_Q3_19_1226

theorem s_COVER_Q3_19_1377 : FcLB (evalCNF [[0, 2], [3, 7], [4, 8], [0, 3, 4], [2, 8, 9]]) 9 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_1372 s_COVER_Q3_19_1376

theorem s_COVER_Q3_19_1378 : FcLB (evalCNF [[0, 2], [3, 7], [4, 8], [7, 11], [0, 3, 4], [2, 8, 9]]) 10 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1377

theorem s_COVER_Q3_19_1379 : FcLB (evalCNF [[6], [0, 2], [3, 7], [4, 8], [7, 11], [0, 3, 4], [2, 8, 9]]) 11 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1378

theorem s_COVER_Q3_19_1380 : FcLB (evalCNF [[0, 2], [0, 4], [4, 8], [9, 11], [2, 8, 9]]) 7 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_996 s_COVER_Q3_19_997

theorem s_COVER_Q3_19_1381 : FcLB (evalCNF [[4, 8], [9, 11], [2, 8, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1382 : FcLB (evalCNF [[4], [9, 11]]) 2 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_163

theorem s_COVER_Q3_19_1383 : FcLB (evalCNF [[4, 8], [9, 11]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1382

theorem s_COVER_Q3_19_1384 : FcLB (evalCNF [[2], [4, 8], [9, 11]]) 4 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1383

theorem s_COVER_Q3_19_1385 : FcLB (evalCNF [[0, 2], [4, 8], [9, 11], [2, 8, 9]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 4) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_19_1381 s_COVER_Q3_19_1016 s_COVER_Q3_19_1384 s_COVER_Q3_19_1019 s_COVER_Q3_19_170

theorem s_COVER_Q3_19_1386 : FcLB (evalCNF [[0, 2], [4, 8], [9, 11], [0, 3, 4], [2, 8, 9]]) 9 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_1380 s_COVER_Q3_19_1385

theorem s_COVER_Q3_19_1387 : FcLB (evalCNF [[0, 2], [4, 8], [7, 11], [9, 11], [0, 3, 4], [2, 8, 9]]) 10 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1386

theorem s_COVER_Q3_19_1388 : FcLB (evalCNF [[0, 2], [4, 8], [7, 11], [0, 3, 4], [2, 8, 9], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1387

theorem s_COVER_Q3_19_1389 : FcLB (evalCNF [[5], [0, 2], [4, 8], [7, 11], [9, 11], [0, 3, 4], [2, 8, 9]]) 11 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1387

theorem s_COVER_Q3_19_1390 : FcLB (evalCNF [[0, 2], [4, 8], [7, 11], [0, 3, 4], [2, 8, 9], [3, 5, 7]]) 11 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1378

theorem s_COVER_Q3_19_1391 : FcLB (evalCNF [[0], [6, 9]]) 2 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_564

theorem s_COVER_Q3_19_1392 : FcLB (evalCNF [[0, 2], [6, 9]]) 3 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1391

theorem s_COVER_Q3_19_1393 : FcLB (evalCNF [[8], [0, 2], [6, 9]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1392

theorem s_COVER_Q3_19_1394 : FcLB (evalCNF [[0, 2], [4, 8], [6, 9], [2, 8, 9]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 4) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_19_673 s_COVER_Q3_19_981 s_COVER_Q3_19_677 s_COVER_Q3_19_1393 s_COVER_Q3_19_680

theorem s_COVER_Q3_19_1395 : FcLB (evalCNF [[0, 2], [4, 8], [6, 9], [0, 3, 4], [2, 8, 9]]) 9 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_998 s_COVER_Q3_19_1394

theorem s_COVER_Q3_19_1396 : FcLB (evalCNF [[0, 2], [4, 8], [0, 3, 4], [2, 8, 9], [6, 9, 11]]) 10 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1395

theorem s_COVER_Q3_19_1397 : FcLB (evalCNF [[0, 2], [4, 8], [5, 6], [0, 3, 4], [2, 8, 9], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1396

theorem s_COVER_Q3_19_1398 : FcLB (evalCNF [[0, 2], [5, 6], [7, 11], [0, 3, 4], [3, 5, 7], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_685

theorem s_COVER_Q3_19_1399 : FcLB (evalCNF [[3, 4], [4, 8], [5, 6], [7, 11], [3, 5, 7]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_39

theorem s_COVER_Q3_19_1400 : FcLB (evalCNF [[4, 8], [5, 6], [7, 11], [0, 3, 4], [3, 5, 7]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1399

theorem s_COVER_Q3_19_1401 : FcLB (evalCNF [[2], [3, 4], [5, 6], [7, 11], [3, 5, 7]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_39

theorem s_COVER_Q3_19_1402 : FcLB (evalCNF [[0, 2], [5, 6], [7, 11], [0, 3, 4], [3, 5, 7]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1401

theorem s_COVER_Q3_19_1403 : FcLB (evalCNF [[4], [5, 6], [7, 11], [3, 5, 7]]) 6 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_28

theorem s_COVER_Q3_19_1404 : FcLB (evalCNF [[4, 8], [5, 6], [7, 11], [3, 5, 7]]) 7 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1403

theorem s_COVER_Q3_19_1405 : FcLB (evalCNF [[0], [4, 8], [5, 6], [7, 11], [3, 5, 7]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1404

theorem s_COVER_Q3_19_1406 : FcLB (evalCNF [[0], [5, 6], [7, 11], [3, 5, 7]]) 6 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_28

theorem s_COVER_Q3_19_1407 : FcLB (evalCNF [[0, 2], [5, 6], [7, 11], [3, 5, 7]]) 7 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1406

theorem s_COVER_Q3_19_1408 : FcLB (evalCNF [[4], [0, 2], [5, 6], [7, 11], [3, 5, 7]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1407

theorem s_COVER_Q3_19_1409 : FcLB (evalCNF [[0], [4], [5, 6], [7, 11], [3, 5, 7]]) 7 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1403

theorem s_COVER_Q3_19_1410 : FcLB (evalCNF [[0, 2], [4, 8], [5, 6], [7, 11], [0, 3, 4], [3, 5, 7]]) 11 :=
  cnf_f1_pair_cc (v1 := 2) (v2 := 8) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_19_1400 s_COVER_Q3_19_1402 s_COVER_Q3_19_1405 s_COVER_Q3_19_1408 s_COVER_Q3_19_1409

set_option maxHeartbeats 4000000 in
theorem s_COVER_Q3_19_1411 : FcLB (evalCNF [[0, 2], [4, 8], [5, 6], [7, 11], [0, 3, 4], [2, 8, 9], [3, 5, 7], [6, 9, 11]]) 14 :=
  have hn : isNormCNF [[0, 2], [4, 8], [5, 6], [7, 11], [0, 3, 4], [2, 8, 9], [3, 5, 7], [6, 9, 11]] = true := rfl
  have hr0_0 : restrictCNF [[0, 2], [4, 8], [5, 6], [7, 11], [0, 3, 4], [2, 8, 9], [3, 5, 7], [6, 9, 11]] 0 false = [[2], [3, 4], [4, 8], [5, 6], [7, 11], [3, 5, 7], [6, 9, 11]] := rfl
  have hr1_0 : restrictCNF [[0, 2], [4, 8], [5, 6], [7, 11], [0, 3, 4], [2, 8, 9], [3, 5, 7], [6, 9, 11]] 0 true = [[4, 8], [5, 6], [7, 11], [2, 8, 9], [3, 5, 7], [6, 9, 11]] := rfl
  have hr0_2 : restrictCNF [[0, 2], [4, 8], [5, 6], [7, 11], [0, 3, 4], [2, 8, 9], [3, 5, 7], [6, 9, 11]] 2 false = [[0], [4, 8], [5, 6], [7, 11], [8, 9], [3, 5, 7], [6, 9, 11]] := rfl
  have hn0_2 : isNormCNF [[0], [4, 8], [5, 6], [7, 11], [8, 9], [3, 5, 7], [6, 9, 11]] = true := rfl
  have hr1_2 : restrictCNF [[0, 2], [4, 8], [5, 6], [7, 11], [0, 3, 4], [2, 8, 9], [3, 5, 7], [6, 9, 11]] 2 true = [[4, 8], [5, 6], [7, 11], [0, 3, 4], [3, 5, 7], [6, 9, 11]] := rfl
  have hn1_2 : isNormCNF [[4, 8], [5, 6], [7, 11], [0, 3, 4], [3, 5, 7], [6, 9, 11]] = true := rfl
  have hr0_3 : restrictCNF [[0, 2], [4, 8], [5, 6], [7, 11], [0, 3, 4], [2, 8, 9], [3, 5, 7], [6, 9, 11]] 3 false = [[0, 2], [0, 4], [4, 8], [5, 6], [5, 7], [7, 11], [2, 8, 9], [6, 9, 11]] := rfl
  have hn0_3 : isNormCNF [[0, 2], [0, 4], [4, 8], [5, 6], [5, 7], [7, 11], [2, 8, 9], [6, 9, 11]] = true := rfl
  have hr1_3 : restrictCNF [[0, 2], [4, 8], [5, 6], [7, 11], [0, 3, 4], [2, 8, 9], [3, 5, 7], [6, 9, 11]] 3 true = [[0, 2], [4, 8], [5, 6], [7, 11], [2, 8, 9], [6, 9, 11]] := rfl
  have hn1_3 : isNormCNF [[0, 2], [4, 8], [5, 6], [7, 11], [2, 8, 9], [6, 9, 11]] = true := rfl
  have hr0_4 : restrictCNF [[0, 2], [4, 8], [5, 6], [7, 11], [0, 3, 4], [2, 8, 9], [3, 5, 7], [6, 9, 11]] 4 false = [[8], [0, 2], [0, 3], [5, 6], [7, 11], [3, 5, 7], [6, 9, 11]] := rfl
  have hn0_4 : isNormCNF [[8], [0, 2], [0, 3], [5, 6], [7, 11], [3, 5, 7], [6, 9, 11]] = true := rfl
  have hr1_4 : restrictCNF [[0, 2], [4, 8], [5, 6], [7, 11], [0, 3, 4], [2, 8, 9], [3, 5, 7], [6, 9, 11]] 4 true = [[0, 2], [5, 6], [7, 11], [2, 8, 9], [3, 5, 7], [6, 9, 11]] := rfl
  have hn1_4 : isNormCNF [[0, 2], [5, 6], [7, 11], [2, 8, 9], [3, 5, 7], [6, 9, 11]] = true := rfl
  have hr0_5 : restrictCNF [[0, 2], [4, 8], [5, 6], [7, 11], [0, 3, 4], [2, 8, 9], [3, 5, 7], [6, 9, 11]] 5 false = [[6], [0, 2], [3, 7], [4, 8], [7, 11], [0, 3, 4], [2, 8, 9]] := rfl
  have hn0_5 : isNormCNF [[6], [0, 2], [3, 7], [4, 8], [7, 11], [0, 3, 4], [2, 8, 9]] = true := rfl
  have hr1_5 : restrictCNF [[0, 2], [4, 8], [5, 6], [7, 11], [0, 3, 4], [2, 8, 9], [3, 5, 7], [6, 9, 11]] 5 true = [[0, 2], [4, 8], [7, 11], [0, 3, 4], [2, 8, 9], [6, 9, 11]] := rfl
  have hn1_5 : isNormCNF [[0, 2], [4, 8], [7, 11], [0, 3, 4], [2, 8, 9], [6, 9, 11]] = true := rfl
  have hr0_6 : restrictCNF [[0, 2], [4, 8], [5, 6], [7, 11], [0, 3, 4], [2, 8, 9], [3, 5, 7], [6, 9, 11]] 6 false = [[5], [0, 2], [4, 8], [7, 11], [9, 11], [0, 3, 4], [2, 8, 9]] := rfl
  have hn0_6 : isNormCNF [[5], [0, 2], [4, 8], [7, 11], [9, 11], [0, 3, 4], [2, 8, 9]] = true := rfl
  have hr1_6 : restrictCNF [[0, 2], [4, 8], [5, 6], [7, 11], [0, 3, 4], [2, 8, 9], [3, 5, 7], [6, 9, 11]] 6 true = [[0, 2], [4, 8], [7, 11], [0, 3, 4], [2, 8, 9], [3, 5, 7]] := rfl
  have hn1_6 : isNormCNF [[0, 2], [4, 8], [7, 11], [0, 3, 4], [2, 8, 9], [3, 5, 7]] = true := rfl
  have hr0_7 : restrictCNF [[0, 2], [4, 8], [5, 6], [7, 11], [0, 3, 4], [2, 8, 9], [3, 5, 7], [6, 9, 11]] 7 false = [[11], [0, 2], [3, 5], [4, 8], [5, 6], [0, 3, 4], [2, 8, 9]] := rfl
  have hn0_7 : isNormCNF [[11], [0, 2], [3, 5], [4, 8], [5, 6], [0, 3, 4], [2, 8, 9]] = true := rfl
  have hr1_7 : restrictCNF [[0, 2], [4, 8], [5, 6], [7, 11], [0, 3, 4], [2, 8, 9], [3, 5, 7], [6, 9, 11]] 7 true = [[0, 2], [4, 8], [5, 6], [0, 3, 4], [2, 8, 9], [6, 9, 11]] := rfl
  have hn1_7 : isNormCNF [[0, 2], [4, 8], [5, 6], [0, 3, 4], [2, 8, 9], [6, 9, 11]] = true := rfl
  have hr0_8 : restrictCNF [[0, 2], [4, 8], [5, 6], [7, 11], [0, 3, 4], [2, 8, 9], [3, 5, 7], [6, 9, 11]] 8 false = [[4], [0, 2], [2, 9], [5, 6], [7, 11], [3, 5, 7], [6, 9, 11]] := rfl
  have hn0_8 : isNormCNF [[4], [0, 2], [2, 9], [5, 6], [7, 11], [3, 5, 7], [6, 9, 11]] = true := rfl
  have hr1_8 : restrictCNF [[0, 2], [4, 8], [5, 6], [7, 11], [0, 3, 4], [2, 8, 9], [3, 5, 7], [6, 9, 11]] 8 true = [[0, 2], [5, 6], [7, 11], [0, 3, 4], [3, 5, 7], [6, 9, 11]] := rfl
  have hn1_8 : isNormCNF [[0, 2], [5, 6], [7, 11], [0, 3, 4], [3, 5, 7], [6, 9, 11]] = true := rfl
  have hr0_9 : restrictCNF [[0, 2], [4, 8], [5, 6], [7, 11], [0, 3, 4], [2, 8, 9], [3, 5, 7], [6, 9, 11]] 9 false = [[0, 2], [2, 8], [4, 8], [5, 6], [6, 11], [7, 11], [0, 3, 4], [3, 5, 7]] := rfl
  have hn0_9 : isNormCNF [[0, 2], [2, 8], [4, 8], [5, 6], [6, 11], [7, 11], [0, 3, 4], [3, 5, 7]] = true := rfl
  have hr1_9 : restrictCNF [[0, 2], [4, 8], [5, 6], [7, 11], [0, 3, 4], [2, 8, 9], [3, 5, 7], [6, 9, 11]] 9 true = [[0, 2], [4, 8], [5, 6], [7, 11], [0, 3, 4], [3, 5, 7]] := rfl
  have hn1_9 : isNormCNF [[0, 2], [4, 8], [5, 6], [7, 11], [0, 3, 4], [3, 5, 7]] = true := rfl
  have hr0_11 : restrictCNF [[0, 2], [4, 8], [5, 6], [7, 11], [0, 3, 4], [2, 8, 9], [3, 5, 7], [6, 9, 11]] 11 false = [[7], [0, 2], [4, 8], [5, 6], [6, 9], [0, 3, 4], [2, 8, 9]] := rfl
  have hn0_11 : isNormCNF [[7], [0, 2], [4, 8], [5, 6], [6, 9], [0, 3, 4], [2, 8, 9]] = true := rfl
  have hr1_11 : restrictCNF [[0, 2], [4, 8], [5, 6], [7, 11], [0, 3, 4], [2, 8, 9], [3, 5, 7], [6, 9, 11]] 11 true = [[0, 2], [4, 8], [5, 6], [0, 3, 4], [2, 8, 9], [3, 5, 7]] := rfl
  have hn1_11 : isNormCNF [[0, 2], [4, 8], [5, 6], [0, 3, 4], [2, 8, 9], [3, 5, 7]] = true := rfl
  cnf_first_gate (vs := [0, 2, 3, 4, 5, 6, 7, 8, 9, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_662) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_662) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1354) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1354)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_662) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_662) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1354) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1354)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_662) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_662) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1354) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1354)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_662) (fg_km1_d2 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_662) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1354) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1354)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_662) (fg_km1_d2 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_662) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1354) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1354)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_662) (fg_km1_d2 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_662) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1354) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1354)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_662) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_662) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1354) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1354)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_662) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_662) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1354) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1354)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_662) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_662) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1354) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1354)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1355) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1355) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1356) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1356)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1355) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1355) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1356) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1356)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1355) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1355) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1356) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1356)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1355) (fg_km1_d2 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1355) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1356) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1356)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1355) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1355) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1356) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1356)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1355) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1355) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1356) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1356)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1355) (fg_km1_d2 hn hn1_9 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1355) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1356) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1356)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1355) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1355) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1356) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1356)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_967) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_967) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1369) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1369)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_967) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_967) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1369) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1369)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_967) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_967) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1369) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1369)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_967) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_967) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1369) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1369)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_967) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_967) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1369) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1369)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_967) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_967) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1369) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1369)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_967) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_967) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1369) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1369)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1123) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1123) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1371) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1371)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1123) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1123) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1371) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1371)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1123) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1123) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1371) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1371)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1123) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1123) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1371) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1371)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1123) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1123) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1371) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1371)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1123) (fg_km1_d2 hn hn1_11 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1123) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1371) (fg_km1_d2 hn hn1_11 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1371)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1379) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1379) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1388) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1388)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1379) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1379) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1388) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1388)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1379) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1379) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1388) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1388)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1379) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1379) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1388) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1388)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1379) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1379) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1388) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1388)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1389) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1389) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1390) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1390)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1389) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1389) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1390) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1390)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1389) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1389) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1390) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1390)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1389) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1389) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1390) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1390)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1230) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1230) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1397) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1397)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1230) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1230) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1397) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1397)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1230) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1230) (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1397) (fg_km1_d2 hn hn1_11 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1397)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1265) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1265) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1398) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1398)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1265) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1265) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1398) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1398)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1323) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1323) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1410) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1410)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_Q3_19_1412 : FcLB (evalCNF [[5, 6], [5, 7], [6, 9], [7, 10], [8, 9], [4, 8, 10]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_797

theorem s_COVER_Q3_19_1413 : FcLB (evalCNF [[5, 6], [6, 9], [7, 10], [8, 9], [3, 5, 7], [4, 8, 10]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1412

theorem s_COVER_Q3_19_1414 : FcLB (evalCNF [[5, 6], [6, 9], [7, 10], [2, 8, 9], [3, 5, 7], [4, 8, 10]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1413

theorem s_COVER_Q3_19_1415 : FcLB (evalCNF [[0], [5, 6], [6, 9], [7, 10], [8, 9], [3, 5, 7], [4, 8, 10]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1413

theorem s_COVER_Q3_19_1416 : FcLB (evalCNF [[5, 6], [6, 9], [7, 10], [0, 3, 4], [3, 5, 7], [4, 8, 10]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_697

theorem s_COVER_Q3_19_1417 : FcLB (evalCNF [[0, 2], [0, 3], [3, 7], [7, 10], [8, 10], [2, 8, 9]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1043

theorem s_COVER_Q3_19_1418 : FcLB (evalCNF [[0, 2], [3, 7], [7, 10], [0, 3, 4], [2, 8, 9], [4, 8, 10]]) 10 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1417

theorem s_COVER_Q3_19_1419 : FcLB (evalCNF [[6], [0, 2], [3, 7], [7, 10], [0, 3, 4], [2, 8, 9], [4, 8, 10]]) 11 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1418

theorem s_COVER_Q3_19_1420 : FcLB (evalCNF [[0, 2], [6, 9], [7, 10], [0, 3, 4], [2, 8, 9], [4, 8, 10]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1001

theorem s_COVER_Q3_19_1421 : FcLB (evalCNF [[0, 2], [7, 10], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_862

theorem s_COVER_Q3_19_1422 : FcLB (evalCNF [[0, 2], [5, 6], [6, 9], [0, 3, 4], [2, 8, 9], [4, 8, 10]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_868

theorem s_COVER_Q3_19_1423 : FcLB (evalCNF [[0, 2], [5, 6], [7, 10], [0, 3, 4], [3, 5, 7], [4, 8, 10]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_772

theorem s_COVER_Q3_19_1424 : FcLB (evalCNF [[0, 2], [4, 8], [5, 6], [6, 9], [0, 3, 4], [2, 8, 9]]) 10 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1395

theorem s_COVER_Q3_19_1425 : FcLB (evalCNF [[7], [0, 2], [4, 8], [5, 6], [6, 9], [0, 3, 4], [2, 8, 9]]) 11 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1424

theorem s_COVER_Q3_19_1426 : FcLB (evalCNF [[0, 2], [0, 3], [5, 6], [6, 9], [2, 8, 9], [3, 5, 7]]) 10 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1232

theorem s_COVER_Q3_19_1427 : FcLB (evalCNF [[0, 2], [5, 6], [6, 9], [0, 3, 4], [2, 8, 9], [3, 5, 7]]) 11 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1426

set_option maxHeartbeats 4000000 in
theorem s_COVER_Q3_19_1428 : FcLB (evalCNF [[0, 2], [5, 6], [6, 9], [7, 10], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10]]) 14 :=
  have hn : isNormCNF [[0, 2], [5, 6], [6, 9], [7, 10], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10]] = true := rfl
  have hr0_0 : restrictCNF [[0, 2], [5, 6], [6, 9], [7, 10], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10]] 0 false = [[2], [3, 4], [5, 6], [6, 9], [7, 10], [3, 5, 7], [4, 8, 10]] := rfl
  have hr1_0 : restrictCNF [[0, 2], [5, 6], [6, 9], [7, 10], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10]] 0 true = [[5, 6], [6, 9], [7, 10], [2, 8, 9], [3, 5, 7], [4, 8, 10]] := rfl
  have hr0_2 : restrictCNF [[0, 2], [5, 6], [6, 9], [7, 10], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10]] 2 false = [[0], [5, 6], [6, 9], [7, 10], [8, 9], [3, 5, 7], [4, 8, 10]] := rfl
  have hn0_2 : isNormCNF [[0], [5, 6], [6, 9], [7, 10], [8, 9], [3, 5, 7], [4, 8, 10]] = true := rfl
  have hr1_2 : restrictCNF [[0, 2], [5, 6], [6, 9], [7, 10], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10]] 2 true = [[5, 6], [6, 9], [7, 10], [0, 3, 4], [3, 5, 7], [4, 8, 10]] := rfl
  have hn1_2 : isNormCNF [[5, 6], [6, 9], [7, 10], [0, 3, 4], [3, 5, 7], [4, 8, 10]] = true := rfl
  have hr0_3 : restrictCNF [[0, 2], [5, 6], [6, 9], [7, 10], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10]] 3 false = [[0, 2], [0, 4], [5, 6], [5, 7], [6, 9], [7, 10], [2, 8, 9], [4, 8, 10]] := rfl
  have hn0_3 : isNormCNF [[0, 2], [0, 4], [5, 6], [5, 7], [6, 9], [7, 10], [2, 8, 9], [4, 8, 10]] = true := rfl
  have hr1_3 : restrictCNF [[0, 2], [5, 6], [6, 9], [7, 10], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10]] 3 true = [[0, 2], [5, 6], [6, 9], [7, 10], [2, 8, 9], [4, 8, 10]] := rfl
  have hn1_3 : isNormCNF [[0, 2], [5, 6], [6, 9], [7, 10], [2, 8, 9], [4, 8, 10]] = true := rfl
  have hr0_4 : restrictCNF [[0, 2], [5, 6], [6, 9], [7, 10], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10]] 4 false = [[0, 2], [0, 3], [5, 6], [6, 9], [7, 10], [8, 10], [2, 8, 9], [3, 5, 7]] := rfl
  have hn0_4 : isNormCNF [[0, 2], [0, 3], [5, 6], [6, 9], [7, 10], [8, 10], [2, 8, 9], [3, 5, 7]] = true := rfl
  have hr1_4 : restrictCNF [[0, 2], [5, 6], [6, 9], [7, 10], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10]] 4 true = [[0, 2], [5, 6], [6, 9], [7, 10], [2, 8, 9], [3, 5, 7]] := rfl
  have hn1_4 : isNormCNF [[0, 2], [5, 6], [6, 9], [7, 10], [2, 8, 9], [3, 5, 7]] = true := rfl
  have hr0_5 : restrictCNF [[0, 2], [5, 6], [6, 9], [7, 10], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10]] 5 false = [[6], [0, 2], [3, 7], [7, 10], [0, 3, 4], [2, 8, 9], [4, 8, 10]] := rfl
  have hn0_5 : isNormCNF [[6], [0, 2], [3, 7], [7, 10], [0, 3, 4], [2, 8, 9], [4, 8, 10]] = true := rfl
  have hr1_5 : restrictCNF [[0, 2], [5, 6], [6, 9], [7, 10], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10]] 5 true = [[0, 2], [6, 9], [7, 10], [0, 3, 4], [2, 8, 9], [4, 8, 10]] := rfl
  have hn1_5 : isNormCNF [[0, 2], [6, 9], [7, 10], [0, 3, 4], [2, 8, 9], [4, 8, 10]] = true := rfl
  have hr0_6 : restrictCNF [[0, 2], [5, 6], [6, 9], [7, 10], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10]] 6 false = [[5], [9], [0, 2], [7, 10], [0, 3, 4], [4, 8, 10]] := rfl
  have hn0_6 : isNormCNF [[5], [9], [0, 2], [7, 10], [0, 3, 4], [4, 8, 10]] = true := rfl
  have hr1_6 : restrictCNF [[0, 2], [5, 6], [6, 9], [7, 10], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10]] 6 true = [[0, 2], [7, 10], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10]] := rfl
  have hn1_6 : isNormCNF [[0, 2], [7, 10], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10]] = true := rfl
  have hr0_7 : restrictCNF [[0, 2], [5, 6], [6, 9], [7, 10], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10]] 7 false = [[10], [0, 2], [3, 5], [5, 6], [6, 9], [0, 3, 4], [2, 8, 9]] := rfl
  have hn0_7 : isNormCNF [[10], [0, 2], [3, 5], [5, 6], [6, 9], [0, 3, 4], [2, 8, 9]] = true := rfl
  have hr1_7 : restrictCNF [[0, 2], [5, 6], [6, 9], [7, 10], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10]] 7 true = [[0, 2], [5, 6], [6, 9], [0, 3, 4], [2, 8, 9], [4, 8, 10]] := rfl
  have hn1_7 : isNormCNF [[0, 2], [5, 6], [6, 9], [0, 3, 4], [2, 8, 9], [4, 8, 10]] = true := rfl
  have hr0_8 : restrictCNF [[0, 2], [5, 6], [6, 9], [7, 10], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10]] 8 false = [[0, 2], [2, 9], [4, 10], [5, 6], [6, 9], [7, 10], [0, 3, 4], [3, 5, 7]] := rfl
  have hn0_8 : isNormCNF [[0, 2], [2, 9], [4, 10], [5, 6], [6, 9], [7, 10], [0, 3, 4], [3, 5, 7]] = true := rfl
  have hr1_8 : restrictCNF [[0, 2], [5, 6], [6, 9], [7, 10], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10]] 8 true = [[0, 2], [5, 6], [6, 9], [7, 10], [0, 3, 4], [3, 5, 7]] := rfl
  have hn1_8 : isNormCNF [[0, 2], [5, 6], [6, 9], [7, 10], [0, 3, 4], [3, 5, 7]] = true := rfl
  have hr0_9 : restrictCNF [[0, 2], [5, 6], [6, 9], [7, 10], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10]] 9 false = [[6], [0, 2], [2, 8], [7, 10], [0, 3, 4], [3, 5, 7], [4, 8, 10]] := rfl
  have hn0_9 : isNormCNF [[6], [0, 2], [2, 8], [7, 10], [0, 3, 4], [3, 5, 7], [4, 8, 10]] = true := rfl
  have hr1_9 : restrictCNF [[0, 2], [5, 6], [6, 9], [7, 10], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10]] 9 true = [[0, 2], [5, 6], [7, 10], [0, 3, 4], [3, 5, 7], [4, 8, 10]] := rfl
  have hn1_9 : isNormCNF [[0, 2], [5, 6], [7, 10], [0, 3, 4], [3, 5, 7], [4, 8, 10]] = true := rfl
  have hr0_10 : restrictCNF [[0, 2], [5, 6], [6, 9], [7, 10], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10]] 10 false = [[7], [0, 2], [4, 8], [5, 6], [6, 9], [0, 3, 4], [2, 8, 9]] := rfl
  have hn0_10 : isNormCNF [[7], [0, 2], [4, 8], [5, 6], [6, 9], [0, 3, 4], [2, 8, 9]] = true := rfl
  have hr1_10 : restrictCNF [[0, 2], [5, 6], [6, 9], [7, 10], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10]] 10 true = [[0, 2], [5, 6], [6, 9], [0, 3, 4], [2, 8, 9], [3, 5, 7]] := rfl
  have hn1_10 : isNormCNF [[0, 2], [5, 6], [6, 9], [0, 3, 4], [2, 8, 9], [3, 5, 7]] = true := rfl
  cnf_first_gate (vs := [0, 2, 3, 4, 5, 6, 7, 8, 9, 10]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_698) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_698) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1414) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1414)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_698) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_698) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1414) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1414)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_698) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_698) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1414) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1414)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_698) (fg_km1_d2 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_698) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1414) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1414)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_698) (fg_km1_d2 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_698) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1414) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1414)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_698) (fg_km1_d2 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_698) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1414) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1414)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_698) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_698) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1414) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1414)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_698) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_698) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1414) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1414)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_698) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_698) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1414) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1414)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1415) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1415) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1416) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1416)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1415) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1415) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1416) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1416)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1415) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1415) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1416) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1416)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1415) (fg_km1_d2 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1415) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1416) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1416)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1415) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1415) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1416) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1416)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1415) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1415) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1416) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1416)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1415) (fg_km1_d2 hn hn1_9 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1415) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1416) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1416)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1415) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1415) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1416) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1416)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_971) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_971) (fg_km2_d2 hn hn1_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1140) (fg_km3 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_971)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_971) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_971) (fg_km2_d2 hn hn1_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1419) (fg_km2_d2 hn hn1_3 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1420)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_971) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_971) (fg_km3 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_971) (fg_km2_d2 hn hn1_3 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1421)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_971) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_971) (fg_km2_d2 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1234) (fg_km2_d2 hn hn1_3 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1422)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_971) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_971) (fg_km2_d2 hn hn1_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1267) (fg_km3 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_971)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_971) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_971) (fg_km2_d2 hn hn1_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1332) (fg_km2_d2 hn hn1_3 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1423)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_971) (fg_km1_d2 hn hn1_10 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_971) (fg_km2_d2 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1425) (fg_km2_d2 hn hn1_3 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1427)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1140) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1140) (fg_km2_d2 hn hn1_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1419) (fg_km2_d2 hn hn1_4 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1420)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1140) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1140) (fg_km3 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1140) (fg_km2_d2 hn hn1_4 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1421)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1140) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1140) (fg_km2_d2 hn hn1_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1234) (fg_km2_d2 hn hn1_4 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1422)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1140) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1140) (fg_km2_d2 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1267) (fg_km3 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1140)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1140) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1140) (fg_km2_d2 hn hn1_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1332) (fg_km2_d2 hn hn1_4 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1423)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1140) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1140) (fg_km2_d2 hn hn1_4 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1425) (fg_km2_d2 hn hn1_4 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1427)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1419) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1419) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1420) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1420)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1419) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1419) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1420) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1420)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1419) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1419) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1420) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1420)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1419) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1419) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1420) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1420)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1419) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1419) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1420) (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1420)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1234) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1422) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1421) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1421)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1267) (fg_km4 hn hn0_6 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1267) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1421) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1421)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1332) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1423) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1421) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1421)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1425) (fg_km2_d2 hn hn0_6 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1427) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1421) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1421)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1234) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1234) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1422) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1422)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1234) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1234) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1422) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1422)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1234) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1234) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1422) (fg_km1_d2 hn hn1_10 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1422)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1267) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1267) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1332) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1423)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1267) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1267) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1425) (fg_km2_d2 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1427)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1332) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1332) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1423) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1423)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem s_COVER_Q3_19_1429_hn : isNormCNF [[0, 2], [5, 6], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] = true := rfl
private theorem s_COVER_Q3_19_1429_hr0_0 : restrictCNF [[0, 2], [5, 6], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 0 false = [[2], [3, 4], [5, 6], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] := rfl
private theorem s_COVER_Q3_19_1429_hr1_0 : restrictCNF [[0, 2], [5, 6], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 0 true = [[5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] := rfl
private theorem s_COVER_Q3_19_1429_hr0_2 : restrictCNF [[0, 2], [5, 6], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 2 false = [[0], [5, 6], [8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] := rfl
private theorem s_COVER_Q3_19_1429_hn0_2 : isNormCNF [[0], [5, 6], [8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] = true := rfl
private theorem s_COVER_Q3_19_1429_hr1_2 : restrictCNF [[0, 2], [5, 6], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 2 true = [[5, 6], [0, 3, 4], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] := rfl
private theorem s_COVER_Q3_19_1429_hn1_2 : isNormCNF [[5, 6], [0, 3, 4], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] = true := rfl
private theorem s_COVER_Q3_19_1429_hr0_3 : restrictCNF [[0, 2], [5, 6], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 3 false = [[0, 2], [0, 4], [5, 6], [5, 7], [2, 8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]] := rfl
private theorem s_COVER_Q3_19_1429_hn0_3 : isNormCNF [[0, 2], [0, 4], [5, 6], [5, 7], [2, 8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]] = true := rfl
private theorem s_COVER_Q3_19_1429_hr1_3 : restrictCNF [[0, 2], [5, 6], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 3 true = [[0, 2], [5, 6], [2, 8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]] := rfl
private theorem s_COVER_Q3_19_1429_hn1_3 : isNormCNF [[0, 2], [5, 6], [2, 8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]] = true := rfl
private theorem s_COVER_Q3_19_1429_hr0_4 : restrictCNF [[0, 2], [5, 6], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 4 false = [[0, 2], [0, 3], [5, 6], [8, 10], [2, 8, 9], [3, 5, 7], [6, 9, 11], [7, 10, 11]] := rfl
private theorem s_COVER_Q3_19_1429_hn0_4 : isNormCNF [[0, 2], [0, 3], [5, 6], [8, 10], [2, 8, 9], [3, 5, 7], [6, 9, 11], [7, 10, 11]] = true := rfl
private theorem s_COVER_Q3_19_1429_hr1_4 : restrictCNF [[0, 2], [5, 6], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 4 true = [[0, 2], [5, 6], [2, 8, 9], [3, 5, 7], [6, 9, 11], [7, 10, 11]] := rfl
private theorem s_COVER_Q3_19_1429_hn1_4 : isNormCNF [[0, 2], [5, 6], [2, 8, 9], [3, 5, 7], [6, 9, 11], [7, 10, 11]] = true := rfl
private theorem s_COVER_Q3_19_1429_hr0_5 : restrictCNF [[0, 2], [5, 6], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 5 false = [[6], [0, 2], [3, 7], [0, 3, 4], [2, 8, 9], [4, 8, 10], [7, 10, 11]] := rfl
private theorem s_COVER_Q3_19_1429_hn0_5 : isNormCNF [[6], [0, 2], [3, 7], [0, 3, 4], [2, 8, 9], [4, 8, 10], [7, 10, 11]] = true := rfl
private theorem s_COVER_Q3_19_1429_hr1_5 : restrictCNF [[0, 2], [5, 6], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 5 true = [[0, 2], [0, 3, 4], [2, 8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]] := rfl
private theorem s_COVER_Q3_19_1429_hn1_5 : isNormCNF [[0, 2], [0, 3, 4], [2, 8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]] = true := rfl
private theorem s_COVER_Q3_19_1429_hr0_6 : restrictCNF [[0, 2], [5, 6], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 6 false = [[5], [0, 2], [9, 11], [0, 3, 4], [2, 8, 9], [4, 8, 10], [7, 10, 11]] := rfl
private theorem s_COVER_Q3_19_1429_hn0_6 : isNormCNF [[5], [0, 2], [9, 11], [0, 3, 4], [2, 8, 9], [4, 8, 10], [7, 10, 11]] = true := rfl
private theorem s_COVER_Q3_19_1429_hr1_6 : restrictCNF [[0, 2], [5, 6], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 6 true = [[0, 2], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10], [7, 10, 11]] := rfl
private theorem s_COVER_Q3_19_1429_hn1_6 : isNormCNF [[0, 2], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10], [7, 10, 11]] = true := rfl
private theorem s_COVER_Q3_19_1429_hr0_7 : restrictCNF [[0, 2], [5, 6], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 7 false = [[0, 2], [3, 5], [5, 6], [10, 11], [0, 3, 4], [2, 8, 9], [4, 8, 10], [6, 9, 11]] := rfl
private theorem s_COVER_Q3_19_1429_hn0_7 : isNormCNF [[0, 2], [3, 5], [5, 6], [10, 11], [0, 3, 4], [2, 8, 9], [4, 8, 10], [6, 9, 11]] = true := rfl
private theorem s_COVER_Q3_19_1429_hr1_7 : restrictCNF [[0, 2], [5, 6], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 7 true = [[0, 2], [5, 6], [0, 3, 4], [2, 8, 9], [4, 8, 10], [6, 9, 11]] := rfl
private theorem s_COVER_Q3_19_1429_hn1_7 : isNormCNF [[0, 2], [5, 6], [0, 3, 4], [2, 8, 9], [4, 8, 10], [6, 9, 11]] = true := rfl
private theorem s_COVER_Q3_19_1429_hr0_8 : restrictCNF [[0, 2], [5, 6], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 8 false = [[0, 2], [2, 9], [4, 10], [5, 6], [0, 3, 4], [3, 5, 7], [6, 9, 11], [7, 10, 11]] := rfl
private theorem s_COVER_Q3_19_1429_hn0_8 : isNormCNF [[0, 2], [2, 9], [4, 10], [5, 6], [0, 3, 4], [3, 5, 7], [6, 9, 11], [7, 10, 11]] = true := rfl
private theorem s_COVER_Q3_19_1429_hr1_8 : restrictCNF [[0, 2], [5, 6], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 8 true = [[0, 2], [5, 6], [0, 3, 4], [3, 5, 7], [6, 9, 11], [7, 10, 11]] := rfl
private theorem s_COVER_Q3_19_1429_hn1_8 : isNormCNF [[0, 2], [5, 6], [0, 3, 4], [3, 5, 7], [6, 9, 11], [7, 10, 11]] = true := rfl
private theorem s_COVER_Q3_19_1429_hr0_9 : restrictCNF [[0, 2], [5, 6], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 9 false = [[0, 2], [2, 8], [5, 6], [6, 11], [0, 3, 4], [3, 5, 7], [4, 8, 10], [7, 10, 11]] := rfl
private theorem s_COVER_Q3_19_1429_hn0_9 : isNormCNF [[0, 2], [2, 8], [5, 6], [6, 11], [0, 3, 4], [3, 5, 7], [4, 8, 10], [7, 10, 11]] = true := rfl
private theorem s_COVER_Q3_19_1429_hr1_9 : restrictCNF [[0, 2], [5, 6], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 9 true = [[0, 2], [5, 6], [0, 3, 4], [3, 5, 7], [4, 8, 10], [7, 10, 11]] := rfl
private theorem s_COVER_Q3_19_1429_hn1_9 : isNormCNF [[0, 2], [5, 6], [0, 3, 4], [3, 5, 7], [4, 8, 10], [7, 10, 11]] = true := rfl
private theorem s_COVER_Q3_19_1429_hr0_10 : restrictCNF [[0, 2], [5, 6], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 10 false = [[0, 2], [4, 8], [5, 6], [7, 11], [0, 3, 4], [2, 8, 9], [3, 5, 7], [6, 9, 11]] := rfl
private theorem s_COVER_Q3_19_1429_hn0_10 : isNormCNF [[0, 2], [4, 8], [5, 6], [7, 11], [0, 3, 4], [2, 8, 9], [3, 5, 7], [6, 9, 11]] = true := rfl
private theorem s_COVER_Q3_19_1429_hr1_10 : restrictCNF [[0, 2], [5, 6], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 10 true = [[0, 2], [5, 6], [0, 3, 4], [2, 8, 9], [3, 5, 7], [6, 9, 11]] := rfl
private theorem s_COVER_Q3_19_1429_hn1_10 : isNormCNF [[0, 2], [5, 6], [0, 3, 4], [2, 8, 9], [3, 5, 7], [6, 9, 11]] = true := rfl
private theorem s_COVER_Q3_19_1429_hr0_11 : restrictCNF [[0, 2], [5, 6], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 11 false = [[0, 2], [5, 6], [6, 9], [7, 10], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10]] := rfl
private theorem s_COVER_Q3_19_1429_hn0_11 : isNormCNF [[0, 2], [5, 6], [6, 9], [7, 10], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10]] = true := rfl
private theorem s_COVER_Q3_19_1429_hr1_11 : restrictCNF [[0, 2], [5, 6], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 11 true = [[0, 2], [5, 6], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10]] := rfl
private theorem s_COVER_Q3_19_1429_hn1_11 : isNormCNF [[0, 2], [5, 6], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10]] = true := rfl
set_option maxHeartbeats 4000000 in
private theorem s_COVER_Q3_19_1429_row_0 : ∀ y ∈ ([2, 3, 4, 5, 6, 7, 8, 9, 10, 11] : List Nat), ∀ a b : Bool, FirstGateKill (evalCNF [[0, 2], [5, 6], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 16 0 y a b :=
  (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn0_2 s_COVER_Q3_19_1429_hr0_0 s_COVER_Q3_19_1429_hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_43) (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_2 s_COVER_Q3_19_1429_hr0_0 s_COVER_Q3_19_1429_hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_43) (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn0_2 s_COVER_Q3_19_1429_hr1_0 s_COVER_Q3_19_1429_hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_816) (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_2 s_COVER_Q3_19_1429_hr1_0 s_COVER_Q3_19_1429_hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_816)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn0_3 s_COVER_Q3_19_1429_hr0_0 s_COVER_Q3_19_1429_hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_43) (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_3 s_COVER_Q3_19_1429_hr0_0 s_COVER_Q3_19_1429_hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_43) (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn0_3 s_COVER_Q3_19_1429_hr1_0 s_COVER_Q3_19_1429_hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_816) (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_3 s_COVER_Q3_19_1429_hr1_0 s_COVER_Q3_19_1429_hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_816)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn0_4 s_COVER_Q3_19_1429_hr0_0 s_COVER_Q3_19_1429_hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_43) (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_4 s_COVER_Q3_19_1429_hr0_0 s_COVER_Q3_19_1429_hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_43) (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn0_4 s_COVER_Q3_19_1429_hr1_0 s_COVER_Q3_19_1429_hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_816) (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_4 s_COVER_Q3_19_1429_hr1_0 s_COVER_Q3_19_1429_hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_816)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn0_5 s_COVER_Q3_19_1429_hr0_0 s_COVER_Q3_19_1429_hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_43) (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_5 s_COVER_Q3_19_1429_hr0_0 s_COVER_Q3_19_1429_hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_43) (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn0_5 s_COVER_Q3_19_1429_hr1_0 s_COVER_Q3_19_1429_hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_816) (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_5 s_COVER_Q3_19_1429_hr1_0 s_COVER_Q3_19_1429_hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_816)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn0_6 s_COVER_Q3_19_1429_hr0_0 s_COVER_Q3_19_1429_hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_43) (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_6 s_COVER_Q3_19_1429_hr0_0 s_COVER_Q3_19_1429_hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_43) (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn0_6 s_COVER_Q3_19_1429_hr1_0 s_COVER_Q3_19_1429_hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_816) (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_6 s_COVER_Q3_19_1429_hr1_0 s_COVER_Q3_19_1429_hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_816)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn0_7 s_COVER_Q3_19_1429_hr0_0 s_COVER_Q3_19_1429_hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_43) (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_7 s_COVER_Q3_19_1429_hr0_0 s_COVER_Q3_19_1429_hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_43) (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn0_7 s_COVER_Q3_19_1429_hr1_0 s_COVER_Q3_19_1429_hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_816) (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_7 s_COVER_Q3_19_1429_hr1_0 s_COVER_Q3_19_1429_hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_816)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn0_8 s_COVER_Q3_19_1429_hr0_0 s_COVER_Q3_19_1429_hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_43) (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_8 s_COVER_Q3_19_1429_hr0_0 s_COVER_Q3_19_1429_hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_43) (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn0_8 s_COVER_Q3_19_1429_hr1_0 s_COVER_Q3_19_1429_hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_816) (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_8 s_COVER_Q3_19_1429_hr1_0 s_COVER_Q3_19_1429_hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_816)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn0_9 s_COVER_Q3_19_1429_hr0_0 s_COVER_Q3_19_1429_hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_43) (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_9 s_COVER_Q3_19_1429_hr0_0 s_COVER_Q3_19_1429_hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_43) (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn0_9 s_COVER_Q3_19_1429_hr1_0 s_COVER_Q3_19_1429_hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_816) (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_9 s_COVER_Q3_19_1429_hr1_0 s_COVER_Q3_19_1429_hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_816)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn0_10 s_COVER_Q3_19_1429_hr0_0 s_COVER_Q3_19_1429_hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_43) (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_10 s_COVER_Q3_19_1429_hr0_0 s_COVER_Q3_19_1429_hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_43) (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn0_10 s_COVER_Q3_19_1429_hr1_0 s_COVER_Q3_19_1429_hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_816) (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_10 s_COVER_Q3_19_1429_hr1_0 s_COVER_Q3_19_1429_hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_816)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn0_11 s_COVER_Q3_19_1429_hr0_0 s_COVER_Q3_19_1429_hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_43) (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_11 s_COVER_Q3_19_1429_hr0_0 s_COVER_Q3_19_1429_hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_43) (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn0_11 s_COVER_Q3_19_1429_hr1_0 s_COVER_Q3_19_1429_hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_816) (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_11 s_COVER_Q3_19_1429_hr1_0 s_COVER_Q3_19_1429_hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_816)) forall_mem_nil))))))))))
set_option maxHeartbeats 4000000 in
private theorem s_COVER_Q3_19_1429_row_1 : ∀ y ∈ ([3, 4, 5, 6, 7, 8, 9, 10, 11] : List Nat), ∀ a b : Bool, FirstGateKill (evalCNF [[0, 2], [5, 6], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 16 2 y a b :=
  (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn0_3 s_COVER_Q3_19_1429_hr0_2 s_COVER_Q3_19_1429_hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_818) (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_3 s_COVER_Q3_19_1429_hr0_2 s_COVER_Q3_19_1429_hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_818) (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn0_3 s_COVER_Q3_19_1429_hr1_2 s_COVER_Q3_19_1429_hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_819) (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_3 s_COVER_Q3_19_1429_hr1_2 s_COVER_Q3_19_1429_hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_819)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn0_4 s_COVER_Q3_19_1429_hr0_2 s_COVER_Q3_19_1429_hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_818) (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_4 s_COVER_Q3_19_1429_hr0_2 s_COVER_Q3_19_1429_hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_818) (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn0_4 s_COVER_Q3_19_1429_hr1_2 s_COVER_Q3_19_1429_hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_819) (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_4 s_COVER_Q3_19_1429_hr1_2 s_COVER_Q3_19_1429_hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_819)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn0_5 s_COVER_Q3_19_1429_hr0_2 s_COVER_Q3_19_1429_hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_818) (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_5 s_COVER_Q3_19_1429_hr0_2 s_COVER_Q3_19_1429_hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_818) (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn0_5 s_COVER_Q3_19_1429_hr1_2 s_COVER_Q3_19_1429_hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_819) (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_5 s_COVER_Q3_19_1429_hr1_2 s_COVER_Q3_19_1429_hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_819)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn0_6 s_COVER_Q3_19_1429_hr0_2 s_COVER_Q3_19_1429_hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_818) (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_6 s_COVER_Q3_19_1429_hr0_2 s_COVER_Q3_19_1429_hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_818) (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn0_6 s_COVER_Q3_19_1429_hr1_2 s_COVER_Q3_19_1429_hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_819) (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_6 s_COVER_Q3_19_1429_hr1_2 s_COVER_Q3_19_1429_hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_819)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn0_7 s_COVER_Q3_19_1429_hr0_2 s_COVER_Q3_19_1429_hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_818) (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_7 s_COVER_Q3_19_1429_hr0_2 s_COVER_Q3_19_1429_hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_818) (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn0_7 s_COVER_Q3_19_1429_hr1_2 s_COVER_Q3_19_1429_hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_819) (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_7 s_COVER_Q3_19_1429_hr1_2 s_COVER_Q3_19_1429_hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_819)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn0_8 s_COVER_Q3_19_1429_hr0_2 s_COVER_Q3_19_1429_hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_818) (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_8 s_COVER_Q3_19_1429_hr0_2 s_COVER_Q3_19_1429_hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_818) (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn0_8 s_COVER_Q3_19_1429_hr1_2 s_COVER_Q3_19_1429_hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_819) (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_8 s_COVER_Q3_19_1429_hr1_2 s_COVER_Q3_19_1429_hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_819)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn0_9 s_COVER_Q3_19_1429_hr0_2 s_COVER_Q3_19_1429_hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_818) (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_9 s_COVER_Q3_19_1429_hr0_2 s_COVER_Q3_19_1429_hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_818) (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn0_9 s_COVER_Q3_19_1429_hr1_2 s_COVER_Q3_19_1429_hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_819) (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_9 s_COVER_Q3_19_1429_hr1_2 s_COVER_Q3_19_1429_hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_819)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn0_10 s_COVER_Q3_19_1429_hr0_2 s_COVER_Q3_19_1429_hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_818) (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_10 s_COVER_Q3_19_1429_hr0_2 s_COVER_Q3_19_1429_hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_818) (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn0_10 s_COVER_Q3_19_1429_hr1_2 s_COVER_Q3_19_1429_hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_819) (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_10 s_COVER_Q3_19_1429_hr1_2 s_COVER_Q3_19_1429_hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_819)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn0_11 s_COVER_Q3_19_1429_hr0_2 s_COVER_Q3_19_1429_hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_818) (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_11 s_COVER_Q3_19_1429_hr0_2 s_COVER_Q3_19_1429_hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_818) (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn0_11 s_COVER_Q3_19_1429_hr1_2 s_COVER_Q3_19_1429_hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_819) (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_11 s_COVER_Q3_19_1429_hr1_2 s_COVER_Q3_19_1429_hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_819)) forall_mem_nil)))))))))
set_option maxHeartbeats 4000000 in
private theorem s_COVER_Q3_19_1429_row_2 : ∀ y ∈ ([4, 5, 6, 7, 8, 9, 10, 11] : List Nat), ∀ a b : Bool, FirstGateKill (evalCNF [[0, 2], [5, 6], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 16 3 y a b :=
  (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn0_4 s_COVER_Q3_19_1429_hr0_3 s_COVER_Q3_19_1429_hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1002) (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_4 s_COVER_Q3_19_1429_hr0_3 s_COVER_Q3_19_1429_hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1002) (fg_km2_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_3 s_COVER_Q3_19_1429_hr1_3 s_COVER_Q3_19_1429_hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1141) (fg_km3 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_4 s_COVER_Q3_19_1429_hr0_3 s_COVER_Q3_19_1429_hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1002)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn0_5 s_COVER_Q3_19_1429_hr0_3 s_COVER_Q3_19_1429_hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1002) (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_5 s_COVER_Q3_19_1429_hr0_3 s_COVER_Q3_19_1429_hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1002) (fg_km2_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_3 s_COVER_Q3_19_1429_hr1_3 s_COVER_Q3_19_1429_hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1160) (fg_km2_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_3 s_COVER_Q3_19_1429_hr1_3 s_COVER_Q3_19_1429_hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1163)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn0_6 s_COVER_Q3_19_1429_hr0_3 s_COVER_Q3_19_1429_hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1002) (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_6 s_COVER_Q3_19_1429_hr0_3 s_COVER_Q3_19_1429_hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1002) (fg_km2_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_3 s_COVER_Q3_19_1429_hr1_3 s_COVER_Q3_19_1429_hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1164) (fg_km2_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_3 s_COVER_Q3_19_1429_hr1_3 s_COVER_Q3_19_1429_hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1165)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn0_7 s_COVER_Q3_19_1429_hr0_3 s_COVER_Q3_19_1429_hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1002) (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_7 s_COVER_Q3_19_1429_hr0_3 s_COVER_Q3_19_1429_hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1002) (fg_km2_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_3 s_COVER_Q3_19_1429_hr1_3 s_COVER_Q3_19_1429_hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1237) (fg_km3 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_7 s_COVER_Q3_19_1429_hr0_3 s_COVER_Q3_19_1429_hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1002)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn0_8 s_COVER_Q3_19_1429_hr0_3 s_COVER_Q3_19_1429_hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1002) (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_8 s_COVER_Q3_19_1429_hr0_3 s_COVER_Q3_19_1429_hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1002) (fg_km2_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_3 s_COVER_Q3_19_1429_hr1_3 s_COVER_Q3_19_1429_hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1268) (fg_km3 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_8 s_COVER_Q3_19_1429_hr0_3 s_COVER_Q3_19_1429_hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1002)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn0_9 s_COVER_Q3_19_1429_hr0_3 s_COVER_Q3_19_1429_hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1002) (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_9 s_COVER_Q3_19_1429_hr0_3 s_COVER_Q3_19_1429_hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1002) (fg_km2_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_3 s_COVER_Q3_19_1429_hr1_3 s_COVER_Q3_19_1429_hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1340) (fg_km3 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_9 s_COVER_Q3_19_1429_hr0_3 s_COVER_Q3_19_1429_hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1002)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn0_10 s_COVER_Q3_19_1429_hr0_3 s_COVER_Q3_19_1429_hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1002) (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_10 s_COVER_Q3_19_1429_hr0_3 s_COVER_Q3_19_1429_hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1002) (fg_km2_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_3 s_COVER_Q3_19_1429_hr1_3 s_COVER_Q3_19_1429_hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1411) (fg_km3 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_10 s_COVER_Q3_19_1429_hr0_3 s_COVER_Q3_19_1429_hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1002)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn0_11 s_COVER_Q3_19_1429_hr0_3 s_COVER_Q3_19_1429_hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1002) (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_11 s_COVER_Q3_19_1429_hr0_3 s_COVER_Q3_19_1429_hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1002) (fg_km2_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_3 s_COVER_Q3_19_1429_hr1_3 s_COVER_Q3_19_1429_hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1428) (fg_km3 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_11 s_COVER_Q3_19_1429_hr0_3 s_COVER_Q3_19_1429_hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1002)) forall_mem_nil))))))))
set_option maxHeartbeats 4000000 in
private theorem s_COVER_Q3_19_1429_row_3 : ∀ y ∈ ([5, 6, 7, 8, 9, 10, 11] : List Nat), ∀ a b : Bool, FirstGateKill (evalCNF [[0, 2], [5, 6], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 16 4 y a b :=
  (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn0_5 s_COVER_Q3_19_1429_hr0_4 s_COVER_Q3_19_1429_hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1141) (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_5 s_COVER_Q3_19_1429_hr0_4 s_COVER_Q3_19_1429_hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1141) (fg_km2_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_4 s_COVER_Q3_19_1429_hr1_4 s_COVER_Q3_19_1429_hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1160) (fg_km2_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_4 s_COVER_Q3_19_1429_hr1_4 s_COVER_Q3_19_1429_hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1163)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn0_6 s_COVER_Q3_19_1429_hr0_4 s_COVER_Q3_19_1429_hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1141) (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_6 s_COVER_Q3_19_1429_hr0_4 s_COVER_Q3_19_1429_hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1141) (fg_km2_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_4 s_COVER_Q3_19_1429_hr1_4 s_COVER_Q3_19_1429_hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1164) (fg_km2_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_4 s_COVER_Q3_19_1429_hr1_4 s_COVER_Q3_19_1429_hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1165)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn0_7 s_COVER_Q3_19_1429_hr0_4 s_COVER_Q3_19_1429_hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1141) (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_7 s_COVER_Q3_19_1429_hr0_4 s_COVER_Q3_19_1429_hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1141) (fg_km2_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_4 s_COVER_Q3_19_1429_hr1_4 s_COVER_Q3_19_1429_hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1237) (fg_km3 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_7 s_COVER_Q3_19_1429_hr0_4 s_COVER_Q3_19_1429_hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1141)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn0_8 s_COVER_Q3_19_1429_hr0_4 s_COVER_Q3_19_1429_hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1141) (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_8 s_COVER_Q3_19_1429_hr0_4 s_COVER_Q3_19_1429_hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1141) (fg_km2_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_4 s_COVER_Q3_19_1429_hr1_4 s_COVER_Q3_19_1429_hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1268) (fg_km3 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_8 s_COVER_Q3_19_1429_hr0_4 s_COVER_Q3_19_1429_hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1141)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn0_9 s_COVER_Q3_19_1429_hr0_4 s_COVER_Q3_19_1429_hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1141) (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_9 s_COVER_Q3_19_1429_hr0_4 s_COVER_Q3_19_1429_hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1141) (fg_km2_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_4 s_COVER_Q3_19_1429_hr1_4 s_COVER_Q3_19_1429_hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1340) (fg_km3 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_9 s_COVER_Q3_19_1429_hr0_4 s_COVER_Q3_19_1429_hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1141)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn0_10 s_COVER_Q3_19_1429_hr0_4 s_COVER_Q3_19_1429_hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1141) (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_10 s_COVER_Q3_19_1429_hr0_4 s_COVER_Q3_19_1429_hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1141) (fg_km2_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_4 s_COVER_Q3_19_1429_hr1_4 s_COVER_Q3_19_1429_hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1411) (fg_km3 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_10 s_COVER_Q3_19_1429_hr0_4 s_COVER_Q3_19_1429_hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1141)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn0_11 s_COVER_Q3_19_1429_hr0_4 s_COVER_Q3_19_1429_hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1141) (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_11 s_COVER_Q3_19_1429_hr0_4 s_COVER_Q3_19_1429_hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1141) (fg_km2_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_4 s_COVER_Q3_19_1429_hr1_4 s_COVER_Q3_19_1429_hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1428) (fg_km3 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_11 s_COVER_Q3_19_1429_hr0_4 s_COVER_Q3_19_1429_hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1141)) forall_mem_nil)))))))
set_option maxHeartbeats 4000000 in
private theorem s_COVER_Q3_19_1429_row_4 : ∀ y ∈ ([6, 7, 8, 9, 10, 11] : List Nat), ∀ a b : Bool, FirstGateKill (evalCNF [[0, 2], [5, 6], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 16 5 y a b :=
  (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn0_6 s_COVER_Q3_19_1429_hr0_5 s_COVER_Q3_19_1429_hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1160) (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_6 s_COVER_Q3_19_1429_hr0_5 s_COVER_Q3_19_1429_hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1160) (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn0_6 s_COVER_Q3_19_1429_hr1_5 s_COVER_Q3_19_1429_hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1163) (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_6 s_COVER_Q3_19_1429_hr1_5 s_COVER_Q3_19_1429_hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1163)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn0_7 s_COVER_Q3_19_1429_hr0_5 s_COVER_Q3_19_1429_hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1160) (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_7 s_COVER_Q3_19_1429_hr0_5 s_COVER_Q3_19_1429_hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1160) (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn0_7 s_COVER_Q3_19_1429_hr1_5 s_COVER_Q3_19_1429_hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1163) (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_7 s_COVER_Q3_19_1429_hr1_5 s_COVER_Q3_19_1429_hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1163)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn0_8 s_COVER_Q3_19_1429_hr0_5 s_COVER_Q3_19_1429_hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1160) (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_8 s_COVER_Q3_19_1429_hr0_5 s_COVER_Q3_19_1429_hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1160) (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn0_8 s_COVER_Q3_19_1429_hr1_5 s_COVER_Q3_19_1429_hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1163) (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_8 s_COVER_Q3_19_1429_hr1_5 s_COVER_Q3_19_1429_hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1163)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn0_9 s_COVER_Q3_19_1429_hr0_5 s_COVER_Q3_19_1429_hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1160) (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_9 s_COVER_Q3_19_1429_hr0_5 s_COVER_Q3_19_1429_hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1160) (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn0_9 s_COVER_Q3_19_1429_hr1_5 s_COVER_Q3_19_1429_hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1163) (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_9 s_COVER_Q3_19_1429_hr1_5 s_COVER_Q3_19_1429_hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1163)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn0_10 s_COVER_Q3_19_1429_hr0_5 s_COVER_Q3_19_1429_hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1160) (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_10 s_COVER_Q3_19_1429_hr0_5 s_COVER_Q3_19_1429_hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1160) (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn0_10 s_COVER_Q3_19_1429_hr1_5 s_COVER_Q3_19_1429_hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1163) (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_10 s_COVER_Q3_19_1429_hr1_5 s_COVER_Q3_19_1429_hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1163)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn0_11 s_COVER_Q3_19_1429_hr0_5 s_COVER_Q3_19_1429_hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1160) (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_11 s_COVER_Q3_19_1429_hr0_5 s_COVER_Q3_19_1429_hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1160) (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn0_11 s_COVER_Q3_19_1429_hr1_5 s_COVER_Q3_19_1429_hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1163) (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_11 s_COVER_Q3_19_1429_hr1_5 s_COVER_Q3_19_1429_hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1163)) forall_mem_nil))))))
set_option maxHeartbeats 4000000 in
private theorem s_COVER_Q3_19_1429_row_5 : ∀ y ∈ ([7, 8, 9, 10, 11] : List Nat), ∀ a b : Bool, FirstGateKill (evalCNF [[0, 2], [5, 6], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 16 6 y a b :=
  (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn0_7 s_COVER_Q3_19_1429_hr0_6 s_COVER_Q3_19_1429_hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1164) (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_7 s_COVER_Q3_19_1429_hr0_6 s_COVER_Q3_19_1429_hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1164) (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn0_7 s_COVER_Q3_19_1429_hr1_6 s_COVER_Q3_19_1429_hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1165) (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_7 s_COVER_Q3_19_1429_hr1_6 s_COVER_Q3_19_1429_hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1165)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn0_8 s_COVER_Q3_19_1429_hr0_6 s_COVER_Q3_19_1429_hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1164) (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_8 s_COVER_Q3_19_1429_hr0_6 s_COVER_Q3_19_1429_hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1164) (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn0_8 s_COVER_Q3_19_1429_hr1_6 s_COVER_Q3_19_1429_hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1165) (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_8 s_COVER_Q3_19_1429_hr1_6 s_COVER_Q3_19_1429_hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1165)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn0_9 s_COVER_Q3_19_1429_hr0_6 s_COVER_Q3_19_1429_hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1164) (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_9 s_COVER_Q3_19_1429_hr0_6 s_COVER_Q3_19_1429_hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1164) (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn0_9 s_COVER_Q3_19_1429_hr1_6 s_COVER_Q3_19_1429_hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1165) (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_9 s_COVER_Q3_19_1429_hr1_6 s_COVER_Q3_19_1429_hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1165)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn0_10 s_COVER_Q3_19_1429_hr0_6 s_COVER_Q3_19_1429_hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1164) (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_10 s_COVER_Q3_19_1429_hr0_6 s_COVER_Q3_19_1429_hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1164) (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn0_10 s_COVER_Q3_19_1429_hr1_6 s_COVER_Q3_19_1429_hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1165) (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_10 s_COVER_Q3_19_1429_hr1_6 s_COVER_Q3_19_1429_hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1165)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn0_11 s_COVER_Q3_19_1429_hr0_6 s_COVER_Q3_19_1429_hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1164) (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_11 s_COVER_Q3_19_1429_hr0_6 s_COVER_Q3_19_1429_hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1164) (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn0_11 s_COVER_Q3_19_1429_hr1_6 s_COVER_Q3_19_1429_hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1165) (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_11 s_COVER_Q3_19_1429_hr1_6 s_COVER_Q3_19_1429_hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1165)) forall_mem_nil)))))
set_option maxHeartbeats 4000000 in
private theorem s_COVER_Q3_19_1429_row_6 : ∀ y ∈ ([8, 9, 10, 11] : List Nat), ∀ a b : Bool, FirstGateKill (evalCNF [[0, 2], [5, 6], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 16 7 y a b :=
  (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn0_8 s_COVER_Q3_19_1429_hr0_7 s_COVER_Q3_19_1429_hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1237) (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_8 s_COVER_Q3_19_1429_hr0_7 s_COVER_Q3_19_1429_hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1237) (fg_km2_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_7 s_COVER_Q3_19_1429_hr1_7 s_COVER_Q3_19_1429_hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1268) (fg_km3 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_8 s_COVER_Q3_19_1429_hr0_7 s_COVER_Q3_19_1429_hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1237)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn0_9 s_COVER_Q3_19_1429_hr0_7 s_COVER_Q3_19_1429_hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1237) (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_9 s_COVER_Q3_19_1429_hr0_7 s_COVER_Q3_19_1429_hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1237) (fg_km2_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_7 s_COVER_Q3_19_1429_hr1_7 s_COVER_Q3_19_1429_hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1340) (fg_km3 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_9 s_COVER_Q3_19_1429_hr0_7 s_COVER_Q3_19_1429_hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1237)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn0_10 s_COVER_Q3_19_1429_hr0_7 s_COVER_Q3_19_1429_hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1237) (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_10 s_COVER_Q3_19_1429_hr0_7 s_COVER_Q3_19_1429_hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1237) (fg_km2_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_7 s_COVER_Q3_19_1429_hr1_7 s_COVER_Q3_19_1429_hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1411) (fg_km3 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_10 s_COVER_Q3_19_1429_hr0_7 s_COVER_Q3_19_1429_hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1237)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn0_11 s_COVER_Q3_19_1429_hr0_7 s_COVER_Q3_19_1429_hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1237) (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_11 s_COVER_Q3_19_1429_hr0_7 s_COVER_Q3_19_1429_hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1237) (fg_km2_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_7 s_COVER_Q3_19_1429_hr1_7 s_COVER_Q3_19_1429_hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1428) (fg_km3 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_11 s_COVER_Q3_19_1429_hr0_7 s_COVER_Q3_19_1429_hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1237)) forall_mem_nil))))
set_option maxHeartbeats 4000000 in
private theorem s_COVER_Q3_19_1429_row_7 : ∀ y ∈ ([9, 10, 11] : List Nat), ∀ a b : Bool, FirstGateKill (evalCNF [[0, 2], [5, 6], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 16 8 y a b :=
  (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn0_9 s_COVER_Q3_19_1429_hr0_8 s_COVER_Q3_19_1429_hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1268) (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_9 s_COVER_Q3_19_1429_hr0_8 s_COVER_Q3_19_1429_hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1268) (fg_km2_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_8 s_COVER_Q3_19_1429_hr1_8 s_COVER_Q3_19_1429_hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1340) (fg_km3 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_9 s_COVER_Q3_19_1429_hr0_8 s_COVER_Q3_19_1429_hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1268)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn0_10 s_COVER_Q3_19_1429_hr0_8 s_COVER_Q3_19_1429_hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1268) (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_10 s_COVER_Q3_19_1429_hr0_8 s_COVER_Q3_19_1429_hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1268) (fg_km2_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_8 s_COVER_Q3_19_1429_hr1_8 s_COVER_Q3_19_1429_hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1411) (fg_km3 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_10 s_COVER_Q3_19_1429_hr0_8 s_COVER_Q3_19_1429_hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1268)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn0_11 s_COVER_Q3_19_1429_hr0_8 s_COVER_Q3_19_1429_hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1268) (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_11 s_COVER_Q3_19_1429_hr0_8 s_COVER_Q3_19_1429_hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1268) (fg_km2_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_8 s_COVER_Q3_19_1429_hr1_8 s_COVER_Q3_19_1429_hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1428) (fg_km3 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_11 s_COVER_Q3_19_1429_hr0_8 s_COVER_Q3_19_1429_hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1268)) forall_mem_nil)))
set_option maxHeartbeats 4000000 in
private theorem s_COVER_Q3_19_1429_row_8 : ∀ y ∈ ([10, 11] : List Nat), ∀ a b : Bool, FirstGateKill (evalCNF [[0, 2], [5, 6], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 16 9 y a b :=
  (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn0_10 s_COVER_Q3_19_1429_hr0_9 s_COVER_Q3_19_1429_hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1340) (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_10 s_COVER_Q3_19_1429_hr0_9 s_COVER_Q3_19_1429_hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1340) (fg_km2_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_9 s_COVER_Q3_19_1429_hr1_9 s_COVER_Q3_19_1429_hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1411) (fg_km3 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_10 s_COVER_Q3_19_1429_hr0_9 s_COVER_Q3_19_1429_hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1340)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn0_11 s_COVER_Q3_19_1429_hr0_9 s_COVER_Q3_19_1429_hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1340) (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_11 s_COVER_Q3_19_1429_hr0_9 s_COVER_Q3_19_1429_hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1340) (fg_km2_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_9 s_COVER_Q3_19_1429_hr1_9 s_COVER_Q3_19_1429_hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1428) (fg_km3 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_11 s_COVER_Q3_19_1429_hr0_9 s_COVER_Q3_19_1429_hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1340)) forall_mem_nil))
set_option maxHeartbeats 4000000 in
private theorem s_COVER_Q3_19_1429_row_9 : ∀ y ∈ ([11] : List Nat), ∀ a b : Bool, FirstGateKill (evalCNF [[0, 2], [5, 6], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 16 10 y a b :=
  (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn0_11 s_COVER_Q3_19_1429_hr0_10 s_COVER_Q3_19_1429_hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1411) (fg_km1_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_11 s_COVER_Q3_19_1429_hr0_10 s_COVER_Q3_19_1429_hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1411) (fg_km2_d2 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_10 s_COVER_Q3_19_1429_hr1_10 s_COVER_Q3_19_1429_hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1428) (fg_km3 s_COVER_Q3_19_1429_hn s_COVER_Q3_19_1429_hn1_11 s_COVER_Q3_19_1429_hr0_10 s_COVER_Q3_19_1429_hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1411)) forall_mem_nil)
set_option maxHeartbeats 4000000 in
private theorem s_COVER_Q3_19_1429_row_10 : ∀ y ∈ ([] : List Nat), ∀ a b : Bool, FirstGateKill (evalCNF [[0, 2], [5, 6], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 16 11 y a b :=
  forall_mem_nil
theorem s_COVER_Q3_19_1429 : FcLB (evalCNF [[0, 2], [5, 6], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 16 :=
  cnf_first_gate (vs := [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]) s_COVER_Q3_19_1429_hn rfl (le_of_ble rfl) ⟨s_COVER_Q3_19_1429_row_0, ⟨s_COVER_Q3_19_1429_row_1, ⟨s_COVER_Q3_19_1429_row_2, ⟨s_COVER_Q3_19_1429_row_3, ⟨s_COVER_Q3_19_1429_row_4, ⟨s_COVER_Q3_19_1429_row_5, ⟨s_COVER_Q3_19_1429_row_6, ⟨s_COVER_Q3_19_1429_row_7, ⟨s_COVER_Q3_19_1429_row_8, ⟨s_COVER_Q3_19_1429_row_9, ⟨s_COVER_Q3_19_1429_row_10, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_Q3_19_1430 : FcLB (evalCNF [[0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_87

theorem s_COVER_Q3_19_1431 : FcLB (evalCNF [[8, 9], [1, 5, 6], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 13 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_815

theorem s_COVER_Q3_19_1432 : FcLB (evalCNF [[8, 9], [0, 3, 4], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 13 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_86

theorem s_COVER_Q3_19_1433 : FcLB (evalCNF [[0, 4], [8, 9], [9, 11], [10, 11], [4, 8, 10]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_69 s_COVER_Q3_19_70

theorem s_COVER_Q3_19_1434 : FcLB (evalCNF [[0, 4], [10, 11], [4, 8, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1435 : FcLB (evalCNF [[0], [10, 11]]) 2 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_75

theorem s_COVER_Q3_19_1436 : FcLB (evalCNF [[0, 4], [10, 11]]) 3 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1435

theorem s_COVER_Q3_19_1437 : FcLB (evalCNF [[8], [0, 4], [10, 11]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1436

theorem s_COVER_Q3_19_1438 : FcLB (evalCNF [[0, 4], [8, 9], [10, 11], [4, 8, 10]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 9) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_19_72 s_COVER_Q3_19_1434 s_COVER_Q3_19_78 s_COVER_Q3_19_1437 s_COVER_Q3_19_82

theorem s_COVER_Q3_19_1439 : FcLB (evalCNF [[0, 4], [8, 9], [10, 11], [4, 8, 10], [6, 9, 11]]) 9 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_1433 s_COVER_Q3_19_1438

theorem s_COVER_Q3_19_1440 : FcLB (evalCNF [[0, 4], [8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1439

theorem s_COVER_Q3_19_1441 : FcLB (evalCNF [[0, 4], [5, 7], [8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1440

theorem s_COVER_Q3_19_1442 : FcLB (evalCNF [[5, 7], [8, 9], [1, 5, 6], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_799

theorem s_COVER_Q3_19_1443 : FcLB (evalCNF [[5, 7], [8, 9], [8, 10], [1, 5, 6], [6, 9, 11], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_798

theorem s_COVER_Q3_19_1444 : FcLB (evalCNF [[0], [5, 7], [8, 9], [8, 10], [1, 5, 6], [6, 9, 11], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1443

theorem s_COVER_Q3_19_1445 : FcLB (evalCNF [[0, 1], [5, 7], [6, 11], [7, 11], [1, 5, 6]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_114 s_COVER_Q3_19_115

theorem s_COVER_Q3_19_1446 : FcLB (evalCNF [[0, 1], [6, 11], [1, 5, 6]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1447 : FcLB (evalCNF [[0], [6, 11]]) 2 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_120

theorem s_COVER_Q3_19_1448 : FcLB (evalCNF [[0, 1], [6, 11]]) 3 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1447

theorem s_COVER_Q3_19_1449 : FcLB (evalCNF [[5], [0, 1], [6, 11]]) 4 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1448

theorem s_COVER_Q3_19_1450 : FcLB (evalCNF [[0, 1], [5, 7], [6, 11], [1, 5, 6]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 7) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_19_117 s_COVER_Q3_19_1446 s_COVER_Q3_19_123 s_COVER_Q3_19_1449 s_COVER_Q3_19_127

theorem s_COVER_Q3_19_1451 : FcLB (evalCNF [[0, 1], [5, 7], [6, 11], [1, 5, 6], [7, 10, 11]]) 9 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_1445 s_COVER_Q3_19_1450

theorem s_COVER_Q3_19_1452 : FcLB (evalCNF [[0, 1], [5, 7], [1, 5, 6], [6, 9, 11], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1451

theorem s_COVER_Q3_19_1453 : FcLB (evalCNF [[0, 1], [5, 7], [8, 9], [1, 5, 6], [6, 9, 11], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1452

theorem s_COVER_Q3_19_1454 : FcLB (evalCNF [[4], [6, 9], [8, 9]]) 3 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_788

theorem s_COVER_Q3_19_1455 : FcLB (evalCNF [[1], [4], [6, 9], [8, 9]]) 4 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1454

theorem s_COVER_Q3_19_1456 : FcLB (evalCNF [[1, 6], [4, 8], [6, 9], [8, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1457 : FcLB (evalCNF [[0, 4], [4, 8], [6, 9], [8, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1458 : FcLB (evalCNF [[0, 1], [1, 6], [6, 9], [8, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1459 : FcLB (evalCNF [[0, 1], [0, 4], [4, 8], [8, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1460 : FcLB (evalCNF [[0, 1], [0, 4], [1, 6], [6, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1461 : FcLB (evalCNF [[0, 1], [0, 4], [1, 6], [4, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1462 : FcLB (evalCNF [[6], [4, 8], [8, 9]]) 3 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_56

theorem s_COVER_Q3_19_1463 : FcLB (evalCNF [[0], [6], [4, 8], [8, 9]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1462

theorem s_COVER_Q3_19_1464 : FcLB (evalCNF [[1, 6], [6, 9]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_19_1465 : FcLB (evalCNF [[8], [1, 6], [6, 9]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1464

theorem s_COVER_Q3_19_1466 : FcLB (evalCNF [[0], [8], [1, 6], [6, 9]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1465

theorem s_COVER_Q3_19_1467 : FcLB (evalCNF [[0, 4], [4, 8]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_19_1468 : FcLB (evalCNF [[9], [0, 4], [4, 8]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1467

theorem s_COVER_Q3_19_1469 : FcLB (evalCNF [[1], [9], [0, 4], [4, 8]]) 4 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1468

theorem s_COVER_Q3_19_1470 : FcLB (evalCNF [[0, 1], [1, 6]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_19_1471 : FcLB (evalCNF [[9], [0, 1], [1, 6]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1470

theorem s_COVER_Q3_19_1472 : FcLB (evalCNF [[4], [9], [0, 1], [1, 6]]) 4 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1471

theorem s_COVER_Q3_19_1473 : FcLB (evalCNF [[0, 1], [0, 4], [1, 6], [4, 8], [6, 9], [8, 9]]) 8 :=
  have hn : isNormCNF [[0, 1], [0, 4], [1, 6], [4, 8], [6, 9], [8, 9]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [0, 4], [1, 6], [4, 8], [6, 9], [8, 9]] 0 false = [[1], [4], [6, 9], [8, 9]] := rfl
  have hn0_0 : isNormCNF [[1], [4], [6, 9], [8, 9]] = true := rfl
  have hr1_0 : restrictCNF [[0, 1], [0, 4], [1, 6], [4, 8], [6, 9], [8, 9]] 0 true = [[1, 6], [4, 8], [6, 9], [8, 9]] := rfl
  have hr0_1 : restrictCNF [[0, 1], [0, 4], [1, 6], [4, 8], [6, 9], [8, 9]] 1 false = [[0], [6], [4, 8], [8, 9]] := rfl
  have hn0_1 : isNormCNF [[0], [6], [4, 8], [8, 9]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [0, 4], [1, 6], [4, 8], [6, 9], [8, 9]] 1 true = [[0, 4], [4, 8], [6, 9], [8, 9]] := rfl
  have hn1_1 : isNormCNF [[0, 4], [4, 8], [6, 9], [8, 9]] = true := rfl
  have hr0_4 : restrictCNF [[0, 1], [0, 4], [1, 6], [4, 8], [6, 9], [8, 9]] 4 false = [[0], [8], [1, 6], [6, 9]] := rfl
  have hn0_4 : isNormCNF [[0], [8], [1, 6], [6, 9]] = true := rfl
  have hr1_4 : restrictCNF [[0, 1], [0, 4], [1, 6], [4, 8], [6, 9], [8, 9]] 4 true = [[0, 1], [1, 6], [6, 9], [8, 9]] := rfl
  have hn1_4 : isNormCNF [[0, 1], [1, 6], [6, 9], [8, 9]] = true := rfl
  have hr0_6 : restrictCNF [[0, 1], [0, 4], [1, 6], [4, 8], [6, 9], [8, 9]] 6 false = [[1], [9], [0, 4], [4, 8]] := rfl
  have hn0_6 : isNormCNF [[1], [9], [0, 4], [4, 8]] = true := rfl
  have hr1_6 : restrictCNF [[0, 1], [0, 4], [1, 6], [4, 8], [6, 9], [8, 9]] 6 true = [[0, 1], [0, 4], [4, 8], [8, 9]] := rfl
  have hn1_6 : isNormCNF [[0, 1], [0, 4], [4, 8], [8, 9]] = true := rfl
  have hr0_8 : restrictCNF [[0, 1], [0, 4], [1, 6], [4, 8], [6, 9], [8, 9]] 8 false = [[4], [9], [0, 1], [1, 6]] := rfl
  have hn0_8 : isNormCNF [[4], [9], [0, 1], [1, 6]] = true := rfl
  have hr1_8 : restrictCNF [[0, 1], [0, 4], [1, 6], [4, 8], [6, 9], [8, 9]] 8 true = [[0, 1], [0, 4], [1, 6], [6, 9]] := rfl
  have hn1_8 : isNormCNF [[0, 1], [0, 4], [1, 6], [6, 9]] = true := rfl
  have hr0_9 : restrictCNF [[0, 1], [0, 4], [1, 6], [4, 8], [6, 9], [8, 9]] 9 false = [[6], [8], [0, 1], [0, 4]] := rfl
  have hn0_9 : isNormCNF [[6], [8], [0, 1], [0, 4]] = true := rfl
  have hr1_9 : restrictCNF [[0, 1], [0, 4], [1, 6], [4, 8], [6, 9], [8, 9]] 9 true = [[0, 1], [0, 4], [1, 6], [4, 8]] := rfl
  have hn1_9 : isNormCNF [[0, 1], [0, 4], [1, 6], [4, 8]] = true := rfl
  cnf_first_gate (vs := [0, 1, 4, 6, 8, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_1 hr0_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1455 rfl (le_of_ble rfl) s_COVER_Q3_19_1456) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1457) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1456) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1456)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1455 rfl (le_of_ble rfl) s_COVER_Q3_19_1456) (fg_km2_d2 hn hn0_0 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1458) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1456) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1456)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1455 rfl (le_of_ble rfl) s_COVER_Q3_19_1456) (fg_km2_d2 hn hn0_0 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1459) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1456) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1456)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1455 rfl (le_of_ble rfl) s_COVER_Q3_19_1456) (fg_km2_d2 hn hn0_0 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1460) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1456) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1456)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1455 rfl (le_of_ble rfl) s_COVER_Q3_19_1456) (fg_km2_d2 hn hn0_0 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1461) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1456) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1456)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1463 rfl (le_of_ble rfl) s_COVER_Q3_19_1457) (fg_km2_d2 hn hn0_1 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1458) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1457) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1457)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1463 rfl (le_of_ble rfl) s_COVER_Q3_19_1457) (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1459) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1457) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1457)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1463 rfl (le_of_ble rfl) s_COVER_Q3_19_1457) (fg_km2_d2 hn hn0_1 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1460) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1457) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1457)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1463 rfl (le_of_ble rfl) s_COVER_Q3_19_1457) (fg_km2_d2 hn hn0_1 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1461) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1457) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1457)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1466 rfl (le_of_ble rfl) s_COVER_Q3_19_1458) (fg_km2_d2 hn hn0_4 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1459) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1458) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1458)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1466 rfl (le_of_ble rfl) s_COVER_Q3_19_1458) (fg_km2_d2 hn hn0_4 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1460) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1458) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1458)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1466 rfl (le_of_ble rfl) s_COVER_Q3_19_1458) (fg_km2_d2 hn hn0_4 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1461) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1458) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1458)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1469 rfl (le_of_ble rfl) s_COVER_Q3_19_1459) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1460) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1459) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1459)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1469 rfl (le_of_ble rfl) s_COVER_Q3_19_1459) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1461) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1459) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1459)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1472 rfl (le_of_ble rfl) s_COVER_Q3_19_1460) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1461) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1460) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1460)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_COVER_Q3_19_1474 : FcLB (evalCNF [[0, 1], [0, 4], [1, 6], [4, 8], [8, 9], [6, 9, 11]]) 9 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1473

theorem s_COVER_Q3_19_1475 : FcLB (evalCNF [[0, 1], [0, 4], [1, 6], [8, 9], [4, 8, 10], [6, 9, 11]]) 10 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1474

theorem s_COVER_Q3_19_1476 : FcLB (evalCNF [[7], [0, 1], [0, 4], [1, 6], [8, 9], [4, 8, 10], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1475

theorem s_COVER_Q3_19_1477 : FcLB (evalCNF [[0, 1], [0, 4], [8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1440

theorem s_COVER_Q3_19_1478 : FcLB (evalCNF [[5, 7], [7, 11], [8, 9], [9, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1479 : FcLB (evalCNF [[4], [5, 7], [7, 11], [8, 9], [9, 11]]) 6 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1478

theorem s_COVER_Q3_19_1480 : FcLB (evalCNF [[1], [4], [5, 7], [7, 11], [8, 9], [9, 11]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1479

theorem s_COVER_Q3_19_1481 : FcLB (evalCNF [[5, 7], [7, 11], [9, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1482 : FcLB (evalCNF [[8], [5, 7], [7, 11], [9, 11]]) 5 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1481

theorem s_COVER_Q3_19_1483 : FcLB (evalCNF [[4, 8], [5, 7], [7, 11], [8, 9], [9, 11]]) 7 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_1482 s_COVER_Q3_19_1478

theorem s_COVER_Q3_19_1484 : FcLB (evalCNF [[1, 5], [4, 8], [5, 7], [7, 11], [8, 9], [9, 11]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1483

theorem s_COVER_Q3_19_1485 : FcLB (evalCNF [[0, 4], [4, 8], [5, 7], [7, 11], [8, 9], [9, 11]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1483

theorem s_COVER_Q3_19_1486 : FcLB (evalCNF [[7, 11], [8, 9], [9, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1487 : FcLB (evalCNF [[5], [7, 11], [8, 9], [9, 11]]) 5 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1486

theorem s_COVER_Q3_19_1488 : FcLB (evalCNF [[1, 5], [5, 7], [7, 11], [8, 9], [9, 11]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_1487 s_COVER_Q3_19_1478

theorem s_COVER_Q3_19_1489 : FcLB (evalCNF [[0, 1], [1, 5], [5, 7], [7, 11], [8, 9], [9, 11]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1488

theorem s_COVER_Q3_19_1490 : FcLB (evalCNF [[4], [7, 11], [8, 9], [9, 11]]) 5 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1486

theorem s_COVER_Q3_19_1491 : FcLB (evalCNF [[0, 4], [4, 8], [7, 11], [8, 9], [9, 11]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_1490 s_COVER_Q3_19_47

theorem s_COVER_Q3_19_1492 : FcLB (evalCNF [[0, 1], [0, 4], [4, 8], [7, 11], [8, 9], [9, 11]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1491

theorem s_COVER_Q3_19_1493 : FcLB (evalCNF [[4, 8], [8, 9], [9, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1494 : FcLB (evalCNF [[0], [4, 8], [8, 9], [9, 11]]) 5 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1493

theorem s_COVER_Q3_19_1495 : FcLB (evalCNF [[0, 4], [4, 8], [8, 9], [9, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_1496 : FcLB (evalCNF [[0, 1], [0, 4], [4, 8], [8, 9], [9, 11]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_1494 s_COVER_Q3_19_1495

theorem s_COVER_Q3_19_1497 : FcLB (evalCNF [[0, 1], [0, 4], [1, 5], [4, 8], [8, 9], [9, 11]]) 8 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1496

theorem s_COVER_Q3_19_1498 : FcLB (evalCNF [[1], [5, 7], [7, 11], [9, 11]]) 5 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_1481

theorem s_COVER_Q3_19_1499 : FcLB (evalCNF [[0, 1], [1, 5], [5, 7], [7, 11], [9, 11]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_1498 s_COVER_Q3_19_93

end FcKernel.Certs
