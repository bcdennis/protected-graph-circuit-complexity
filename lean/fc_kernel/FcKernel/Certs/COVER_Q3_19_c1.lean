import FcKernel.DagDescent
import FcKernel.Certs.COVER_Q3_19_c0

namespace FcKernel.Certs

theorem s_COVER_Q3_19_250 : FcLB (evalCNF [[2, 8], [3, 4], [3, 7], [4, 8], [7, 11]]) 7 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_249 s_COVER_Q3_19_51

theorem s_COVER_Q3_19_251 : FcLB (evalCNF [[1, 2], [2, 8], [3, 4], [3, 7], [4, 8], [7, 11]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_250

theorem s_COVER_Q3_19_252 : FcLB (evalCNF [[1, 2], [1, 6], [6, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_253 : FcLB (evalCNF [[8], [1, 2], [1, 6], [6, 11]]) 5 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_252

theorem s_COVER_Q3_19_254 : FcLB (evalCNF [[1, 2], [1, 6], [2, 8], [4, 8], [6, 11]]) 7 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_253 s_COVER_Q3_19_140

theorem s_COVER_Q3_19_255 : FcLB (evalCNF [[1, 2], [1, 6], [2, 8], [3, 4], [4, 8], [6, 11]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_254

theorem s_COVER_Q3_19_256 : FcLB (evalCNF [[1, 2], [1, 6], [3, 4], [3, 7], [6, 11], [7, 11]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_233

theorem s_COVER_Q3_19_257 : FcLB (evalCNF [[2], [3, 4], [3, 7], [4, 8]]) 5 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_239

theorem s_COVER_Q3_19_258 : FcLB (evalCNF [[2, 8], [3, 4], [3, 7], [4, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_259 : FcLB (evalCNF [[1, 2], [2, 8], [3, 4], [3, 7], [4, 8]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_257 s_COVER_Q3_19_258

theorem s_COVER_Q3_19_260 : FcLB (evalCNF [[1, 2], [1, 6], [2, 8], [3, 4], [3, 7], [4, 8]]) 8 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_259

theorem s_COVER_Q3_19_261 : FcLB (evalCNF [[8], [3, 4], [3, 7], [6, 11], [7, 11]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_232

theorem s_COVER_Q3_19_262 : FcLB (evalCNF [[1], [8], [3, 4], [3, 7], [6, 11], [7, 11]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_261

theorem s_COVER_Q3_19_263 : FcLB (evalCNF [[7], [1, 2], [1, 6], [2, 8], [6, 11]]) 6 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_140

theorem s_COVER_Q3_19_264 : FcLB (evalCNF [[4], [7], [1, 2], [1, 6], [2, 8], [6, 11]]) 7 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_263

theorem s_COVER_Q3_19_265 : FcLB (evalCNF [[1, 2], [1, 6], [6, 11], [7, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_266 : FcLB (evalCNF [[8], [1, 2], [1, 6], [6, 11], [7, 11]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_265

theorem s_COVER_Q3_19_267 : FcLB (evalCNF [[3], [8], [1, 2], [1, 6], [6, 11], [7, 11]]) 7 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_266

theorem s_COVER_Q3_19_268 : FcLB (evalCNF [[11], [2, 8], [3, 4], [3, 7], [4, 8]]) 6 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_258

theorem s_COVER_Q3_19_269 : FcLB (evalCNF [[1], [11], [2, 8], [3, 4], [3, 7], [4, 8]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_268

theorem s_COVER_Q3_19_270 : FcLB (evalCNF [[1, 2], [1, 6], [2, 8], [4, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_271 : FcLB (evalCNF [[11], [1, 2], [1, 6], [2, 8], [4, 8]]) 6 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_270

theorem s_COVER_Q3_19_272 : FcLB (evalCNF [[3], [11], [1, 2], [1, 6], [2, 8], [4, 8]]) 7 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_271

theorem s_COVER_Q3_19_273 : FcLB (evalCNF [[1, 6], [3, 7], [6, 11], [7, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_274 : FcLB (evalCNF [[4], [1, 6], [3, 7], [6, 11], [7, 11]]) 6 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_273

theorem s_COVER_Q3_19_275 : FcLB (evalCNF [[2], [4], [1, 6], [3, 7], [6, 11], [7, 11]]) 7 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_274

set_option maxHeartbeats 4000000 in
theorem s_COVER_Q3_19_276 : FcLB (evalCNF [[1, 2], [1, 6], [2, 8], [3, 4], [3, 7], [4, 8], [6, 11], [7, 11]]) 11 :=
  have hn : isNormCNF [[1, 2], [1, 6], [2, 8], [3, 4], [3, 7], [4, 8], [6, 11], [7, 11]] = true := rfl
  have hr0_1 : restrictCNF [[1, 2], [1, 6], [2, 8], [3, 4], [3, 7], [4, 8], [6, 11], [7, 11]] 1 false = [[2], [6], [3, 4], [3, 7], [4, 8], [7, 11]] := rfl
  have hn0_1 : isNormCNF [[2], [6], [3, 4], [3, 7], [4, 8], [7, 11]] = true := rfl
  have hr1_1 : restrictCNF [[1, 2], [1, 6], [2, 8], [3, 4], [3, 7], [4, 8], [6, 11], [7, 11]] 1 true = [[2, 8], [3, 4], [3, 7], [4, 8], [6, 11], [7, 11]] := rfl
  have hr0_2 : restrictCNF [[1, 2], [1, 6], [2, 8], [3, 4], [3, 7], [4, 8], [6, 11], [7, 11]] 2 false = [[1], [8], [3, 4], [3, 7], [6, 11], [7, 11]] := rfl
  have hn0_2 : isNormCNF [[1], [8], [3, 4], [3, 7], [6, 11], [7, 11]] = true := rfl
  have hr1_2 : restrictCNF [[1, 2], [1, 6], [2, 8], [3, 4], [3, 7], [4, 8], [6, 11], [7, 11]] 2 true = [[1, 6], [3, 4], [3, 7], [4, 8], [6, 11], [7, 11]] := rfl
  have hn1_2 : isNormCNF [[1, 6], [3, 4], [3, 7], [4, 8], [6, 11], [7, 11]] = true := rfl
  have hr0_3 : restrictCNF [[1, 2], [1, 6], [2, 8], [3, 4], [3, 7], [4, 8], [6, 11], [7, 11]] 3 false = [[4], [7], [1, 2], [1, 6], [2, 8], [6, 11]] := rfl
  have hn0_3 : isNormCNF [[4], [7], [1, 2], [1, 6], [2, 8], [6, 11]] = true := rfl
  have hr1_3 : restrictCNF [[1, 2], [1, 6], [2, 8], [3, 4], [3, 7], [4, 8], [6, 11], [7, 11]] 3 true = [[1, 2], [1, 6], [2, 8], [4, 8], [6, 11], [7, 11]] := rfl
  have hn1_3 : isNormCNF [[1, 2], [1, 6], [2, 8], [4, 8], [6, 11], [7, 11]] = true := rfl
  have hr0_4 : restrictCNF [[1, 2], [1, 6], [2, 8], [3, 4], [3, 7], [4, 8], [6, 11], [7, 11]] 4 false = [[3], [8], [1, 2], [1, 6], [6, 11], [7, 11]] := rfl
  have hn0_4 : isNormCNF [[3], [8], [1, 2], [1, 6], [6, 11], [7, 11]] = true := rfl
  have hr1_4 : restrictCNF [[1, 2], [1, 6], [2, 8], [3, 4], [3, 7], [4, 8], [6, 11], [7, 11]] 4 true = [[1, 2], [1, 6], [2, 8], [3, 7], [6, 11], [7, 11]] := rfl
  have hn1_4 : isNormCNF [[1, 2], [1, 6], [2, 8], [3, 7], [6, 11], [7, 11]] = true := rfl
  have hr0_6 : restrictCNF [[1, 2], [1, 6], [2, 8], [3, 4], [3, 7], [4, 8], [6, 11], [7, 11]] 6 false = [[1], [11], [2, 8], [3, 4], [3, 7], [4, 8]] := rfl
  have hn0_6 : isNormCNF [[1], [11], [2, 8], [3, 4], [3, 7], [4, 8]] = true := rfl
  have hr1_6 : restrictCNF [[1, 2], [1, 6], [2, 8], [3, 4], [3, 7], [4, 8], [6, 11], [7, 11]] 6 true = [[1, 2], [2, 8], [3, 4], [3, 7], [4, 8], [7, 11]] := rfl
  have hn1_6 : isNormCNF [[1, 2], [2, 8], [3, 4], [3, 7], [4, 8], [7, 11]] = true := rfl
  have hr0_7 : restrictCNF [[1, 2], [1, 6], [2, 8], [3, 4], [3, 7], [4, 8], [6, 11], [7, 11]] 7 false = [[3], [11], [1, 2], [1, 6], [2, 8], [4, 8]] := rfl
  have hn0_7 : isNormCNF [[3], [11], [1, 2], [1, 6], [2, 8], [4, 8]] = true := rfl
  have hr1_7 : restrictCNF [[1, 2], [1, 6], [2, 8], [3, 4], [3, 7], [4, 8], [6, 11], [7, 11]] 7 true = [[1, 2], [1, 6], [2, 8], [3, 4], [4, 8], [6, 11]] := rfl
  have hn1_7 : isNormCNF [[1, 2], [1, 6], [2, 8], [3, 4], [4, 8], [6, 11]] = true := rfl
  have hr0_8 : restrictCNF [[1, 2], [1, 6], [2, 8], [3, 4], [3, 7], [4, 8], [6, 11], [7, 11]] 8 false = [[2], [4], [1, 6], [3, 7], [6, 11], [7, 11]] := rfl
  have hn0_8 : isNormCNF [[2], [4], [1, 6], [3, 7], [6, 11], [7, 11]] = true := rfl
  have hr1_8 : restrictCNF [[1, 2], [1, 6], [2, 8], [3, 4], [3, 7], [4, 8], [6, 11], [7, 11]] 8 true = [[1, 2], [1, 6], [3, 4], [3, 7], [6, 11], [7, 11]] := rfl
  have hn1_8 : isNormCNF [[1, 2], [1, 6], [3, 4], [3, 7], [6, 11], [7, 11]] = true := rfl
  have hr0_11 : restrictCNF [[1, 2], [1, 6], [2, 8], [3, 4], [3, 7], [4, 8], [6, 11], [7, 11]] 11 false = [[6], [7], [1, 2], [2, 8], [3, 4], [4, 8]] := rfl
  have hn0_11 : isNormCNF [[6], [7], [1, 2], [2, 8], [3, 4], [4, 8]] = true := rfl
  have hr1_11 : restrictCNF [[1, 2], [1, 6], [2, 8], [3, 4], [3, 7], [4, 8], [6, 11], [7, 11]] 11 true = [[1, 2], [1, 6], [2, 8], [3, 4], [3, 7], [4, 8]] := rfl
  have hn1_11 : isNormCNF [[1, 2], [1, 6], [2, 8], [3, 4], [3, 7], [4, 8]] = true := rfl
  cnf_first_gate (vs := [1, 2, 3, 4, 6, 7, 8, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_2 hr0_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_238 rfl (le_of_ble rfl) s_COVER_Q3_19_242) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_243) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_242) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_242)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_238 rfl (le_of_ble rfl) s_COVER_Q3_19_242) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_247) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_242) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_242)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_238 rfl (le_of_ble rfl) s_COVER_Q3_19_242) (fg_km2_d2 hn hn0_1 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_248) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_242) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_242)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_238 rfl (le_of_ble rfl) s_COVER_Q3_19_242) (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_251) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_242) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_242)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_238 rfl (le_of_ble rfl) s_COVER_Q3_19_242) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_255) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_242) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_242)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_238 rfl (le_of_ble rfl) s_COVER_Q3_19_242) (fg_km2_d2 hn hn0_1 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_256) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_242) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_242)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_238 rfl (le_of_ble rfl) s_COVER_Q3_19_242) (fg_km2_d2 hn hn0_1 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_260) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_242) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_242)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_262 rfl (le_of_ble rfl) s_COVER_Q3_19_243) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_247) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_243) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_243)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_262 rfl (le_of_ble rfl) s_COVER_Q3_19_243) (fg_km2_d2 hn hn0_2 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_248) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_243) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_243)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_262 rfl (le_of_ble rfl) s_COVER_Q3_19_243) (fg_km2_d2 hn hn0_2 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_251) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_243) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_243)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_262 rfl (le_of_ble rfl) s_COVER_Q3_19_243) (fg_km2_d2 hn hn0_2 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_255) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_243) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_243)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_262 rfl (le_of_ble rfl) s_COVER_Q3_19_243) (fg_km2_d2 hn hn0_2 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_256) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_243) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_243)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_2 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_262 rfl (le_of_ble rfl) s_COVER_Q3_19_243) (fg_km2_d2 hn hn0_2 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_260) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_243) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_243)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_264 rfl (le_of_ble rfl) s_COVER_Q3_19_247) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_248) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_247) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_247)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_264 rfl (le_of_ble rfl) s_COVER_Q3_19_247) (fg_km2_d2 hn hn0_3 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_251) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_247) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_247)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_264 rfl (le_of_ble rfl) s_COVER_Q3_19_247) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_255) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_247) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_247)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_264 rfl (le_of_ble rfl) s_COVER_Q3_19_247) (fg_km2_d2 hn hn0_3 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_256) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_247) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_247)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_3 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_264 rfl (le_of_ble rfl) s_COVER_Q3_19_247) (fg_km2_d2 hn hn0_3 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_260) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_247) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_247)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_267 rfl (le_of_ble rfl) s_COVER_Q3_19_248) (fg_km2_d2 hn hn0_4 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_251) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_248) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_248)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_267 rfl (le_of_ble rfl) s_COVER_Q3_19_248) (fg_km2_d2 hn hn0_4 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_255) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_248) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_248)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_267 rfl (le_of_ble rfl) s_COVER_Q3_19_248) (fg_km2_d2 hn hn0_4 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_256) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_248) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_248)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_267 rfl (le_of_ble rfl) s_COVER_Q3_19_248) (fg_km2_d2 hn hn0_4 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_260) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_248) (fg_km1_d2 hn hn1_11 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_248)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_269 rfl (le_of_ble rfl) s_COVER_Q3_19_251) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_255) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_251) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_251)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_269 rfl (le_of_ble rfl) s_COVER_Q3_19_251) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_256) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_251) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_251)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_269 rfl (le_of_ble rfl) s_COVER_Q3_19_251) (fg_km2_d2 hn hn0_6 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_260) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_251) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_251)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_272 rfl (le_of_ble rfl) s_COVER_Q3_19_255) (fg_km2_d2 hn hn0_7 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_256) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_255) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_255)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_272 rfl (le_of_ble rfl) s_COVER_Q3_19_255) (fg_km2_d2 hn hn0_7 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_260) (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_255) (fg_km1_d2 hn hn1_11 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_255)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_275 rfl (le_of_ble rfl) s_COVER_Q3_19_256) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_260) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_256) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_256)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_Q3_19_277 : FcLB (evalCNF [[1, 2], [1, 6], [2, 8], [3, 4], [3, 7], [6, 11], [4, 8, 10], [7, 10, 11]]) 12 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_276

theorem s_COVER_Q3_19_278 : FcLB (evalCNF [[3, 4], [3, 7], [6, 11], [7, 10, 11]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_279 : FcLB (evalCNF [[8], [3, 4], [3, 7], [6, 11], [7, 10, 11]]) 7 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_278

theorem s_COVER_Q3_19_280 : FcLB (evalCNF [[2], [3, 4], [3, 7], [4, 10], [6, 11], [7, 10, 11]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_222

theorem s_COVER_Q3_19_281 : FcLB (evalCNF [[2, 8], [6, 11], [8, 10], [7, 10, 11]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_282 : FcLB (evalCNF [[3], [2, 8], [6, 11], [8, 10], [7, 10, 11]]) 7 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_281

theorem s_COVER_Q3_19_283 : FcLB (evalCNF [[3, 7], [6, 11], [7, 10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_284 : FcLB (evalCNF [[2], [3, 7], [6, 11], [7, 10, 11]]) 6 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_283

theorem s_COVER_Q3_19_285 : FcLB (evalCNF [[2, 8], [3, 7], [6, 11], [7, 10, 11]]) 7 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_284

theorem s_COVER_Q3_19_286 : FcLB (evalCNF [[2, 8], [6, 11], [4, 8, 10], [7, 10, 11]]) 7 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_287 : FcLB (evalCNF [[2, 8], [3, 4], [3, 7], [4, 8, 10]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_288 : FcLB (evalCNF [[11], [2, 8], [3, 4], [3, 7], [4, 8, 10]]) 7 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_287

theorem s_COVER_Q3_19_289 : FcLB (evalCNF [[2, 8], [6, 11], [10, 11], [4, 8, 10]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_290 : FcLB (evalCNF [[3], [2, 8], [6, 11], [10, 11], [4, 8, 10]]) 7 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_289

theorem s_COVER_Q3_19_291 : FcLB (evalCNF [[2, 8], [3, 4], [4, 8, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_292 : FcLB (evalCNF [[6], [2, 8], [3, 4], [4, 8, 10]]) 6 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_291

theorem s_COVER_Q3_19_293 : FcLB (evalCNF [[2, 8], [3, 4], [6, 11], [4, 8, 10]]) 7 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_292

theorem s_COVER_Q3_19_294 : FcLB (evalCNF [[2], [6, 11]]) 2 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_120

theorem s_COVER_Q3_19_295 : FcLB (evalCNF [[2, 8], [6, 11]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_294

theorem s_COVER_Q3_19_296 : FcLB (evalCNF [[7], [2, 8], [6, 11]]) 4 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_295

theorem s_COVER_Q3_19_297 : FcLB (evalCNF [[4], [7], [2, 8], [6, 11]]) 5 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_296

theorem s_COVER_Q3_19_298 : FcLB (evalCNF [[8], [3, 4], [3, 7], [7, 10]]) 5 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_180

theorem s_COVER_Q3_19_299 : FcLB (evalCNF [[3, 4], [3, 7], [7, 10], [4, 8, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_300 : FcLB (evalCNF [[2, 8], [3, 4], [3, 7], [7, 10], [4, 8, 10]]) 7 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_298 s_COVER_Q3_19_299

theorem s_COVER_Q3_19_301 : FcLB (evalCNF [[6], [2, 8], [3, 4], [3, 7], [7, 10], [4, 8, 10]]) 8 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_300

set_option maxHeartbeats 4000000 in
theorem s_COVER_Q3_19_302 : FcLB (evalCNF [[2, 8], [3, 4], [3, 7], [6, 11], [4, 8, 10], [7, 10, 11]]) 10 :=
  have hn : isNormCNF [[2, 8], [3, 4], [3, 7], [6, 11], [4, 8, 10], [7, 10, 11]] = true := rfl
  have hr0_2 : restrictCNF [[2, 8], [3, 4], [3, 7], [6, 11], [4, 8, 10], [7, 10, 11]] 2 false = [[8], [3, 4], [3, 7], [6, 11], [7, 10, 11]] := rfl
  have hn0_2 : isNormCNF [[8], [3, 4], [3, 7], [6, 11], [7, 10, 11]] = true := rfl
  have hr1_2 : restrictCNF [[2, 8], [3, 4], [3, 7], [6, 11], [4, 8, 10], [7, 10, 11]] 2 true = [[3, 4], [3, 7], [6, 11], [4, 8, 10], [7, 10, 11]] := rfl
  have hr0_3 : restrictCNF [[2, 8], [3, 4], [3, 7], [6, 11], [4, 8, 10], [7, 10, 11]] 3 false = [[4], [7], [2, 8], [6, 11]] := rfl
  have hn0_3 : isNormCNF [[4], [7], [2, 8], [6, 11]] = true := rfl
  have hr1_3 : restrictCNF [[2, 8], [3, 4], [3, 7], [6, 11], [4, 8, 10], [7, 10, 11]] 3 true = [[2, 8], [6, 11], [4, 8, 10], [7, 10, 11]] := rfl
  have hn1_3 : isNormCNF [[2, 8], [6, 11], [4, 8, 10], [7, 10, 11]] = true := rfl
  have hr0_4 : restrictCNF [[2, 8], [3, 4], [3, 7], [6, 11], [4, 8, 10], [7, 10, 11]] 4 false = [[3], [2, 8], [6, 11], [8, 10], [7, 10, 11]] := rfl
  have hn0_4 : isNormCNF [[3], [2, 8], [6, 11], [8, 10], [7, 10, 11]] = true := rfl
  have hr1_4 : restrictCNF [[2, 8], [3, 4], [3, 7], [6, 11], [4, 8, 10], [7, 10, 11]] 4 true = [[2, 8], [3, 7], [6, 11], [7, 10, 11]] := rfl
  have hn1_4 : isNormCNF [[2, 8], [3, 7], [6, 11], [7, 10, 11]] = true := rfl
  have hr0_6 : restrictCNF [[2, 8], [3, 4], [3, 7], [6, 11], [4, 8, 10], [7, 10, 11]] 6 false = [[11], [2, 8], [3, 4], [3, 7], [4, 8, 10]] := rfl
  have hn0_6 : isNormCNF [[11], [2, 8], [3, 4], [3, 7], [4, 8, 10]] = true := rfl
  have hr1_6 : restrictCNF [[2, 8], [3, 4], [3, 7], [6, 11], [4, 8, 10], [7, 10, 11]] 6 true = [[2, 8], [3, 4], [3, 7], [4, 8, 10], [7, 10, 11]] := rfl
  have hn1_6 : isNormCNF [[2, 8], [3, 4], [3, 7], [4, 8, 10], [7, 10, 11]] = true := rfl
  have hr0_7 : restrictCNF [[2, 8], [3, 4], [3, 7], [6, 11], [4, 8, 10], [7, 10, 11]] 7 false = [[3], [2, 8], [6, 11], [10, 11], [4, 8, 10]] := rfl
  have hn0_7 : isNormCNF [[3], [2, 8], [6, 11], [10, 11], [4, 8, 10]] = true := rfl
  have hr1_7 : restrictCNF [[2, 8], [3, 4], [3, 7], [6, 11], [4, 8, 10], [7, 10, 11]] 7 true = [[2, 8], [3, 4], [6, 11], [4, 8, 10]] := rfl
  have hn1_7 : isNormCNF [[2, 8], [3, 4], [6, 11], [4, 8, 10]] = true := rfl
  have hr0_8 : restrictCNF [[2, 8], [3, 4], [3, 7], [6, 11], [4, 8, 10], [7, 10, 11]] 8 false = [[2], [3, 4], [3, 7], [4, 10], [6, 11], [7, 10, 11]] := rfl
  have hn0_8 : isNormCNF [[2], [3, 4], [3, 7], [4, 10], [6, 11], [7, 10, 11]] = true := rfl
  have hr1_8 : restrictCNF [[2, 8], [3, 4], [3, 7], [6, 11], [4, 8, 10], [7, 10, 11]] 8 true = [[3, 4], [3, 7], [6, 11], [7, 10, 11]] := rfl
  have hn1_8 : isNormCNF [[3, 4], [3, 7], [6, 11], [7, 10, 11]] = true := rfl
  have hr0_10 : restrictCNF [[2, 8], [3, 4], [3, 7], [6, 11], [4, 8, 10], [7, 10, 11]] 10 false = [[2, 8], [3, 4], [3, 7], [4, 8], [6, 11], [7, 11]] := rfl
  have hn0_10 : isNormCNF [[2, 8], [3, 4], [3, 7], [4, 8], [6, 11], [7, 11]] = true := rfl
  have hr1_10 : restrictCNF [[2, 8], [3, 4], [3, 7], [6, 11], [4, 8, 10], [7, 10, 11]] 10 true = [[2, 8], [3, 4], [3, 7], [6, 11]] := rfl
  have hn1_10 : isNormCNF [[2, 8], [3, 4], [3, 7], [6, 11]] = true := rfl
  have hr0_11 : restrictCNF [[2, 8], [3, 4], [3, 7], [6, 11], [4, 8, 10], [7, 10, 11]] 11 false = [[6], [2, 8], [3, 4], [3, 7], [7, 10], [4, 8, 10]] := rfl
  have hn0_11 : isNormCNF [[6], [2, 8], [3, 4], [3, 7], [7, 10], [4, 8, 10]] = true := rfl
  have hr1_11 : restrictCNF [[2, 8], [3, 4], [3, 7], [6, 11], [4, 8, 10], [7, 10, 11]] 11 true = [[2, 8], [3, 4], [3, 7], [4, 8, 10]] := rfl
  have hn1_11 : isNormCNF [[2, 8], [3, 4], [3, 7], [4, 8, 10]] = true := rfl
  cnf_first_gate_ext (vs := [2, 3, 4, 6, 7, 8, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_279)) (fg_ext_base (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_279)) (fg_ext_base (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_184)) (fg_ext_base (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_184))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_279)) (fg_ext_base (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_279)) (fg_ext_base (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_184)) (fg_ext_base (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_184))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_279)) (fg_ext_base (fg_km1_d2 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_279)) (fg_ext_base (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_184)) (fg_ext_base (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_184))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_279)) (fg_ext_base (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_279)) (fg_ext_base (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_184)) (fg_ext_base (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_184))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_279)) (fg_ext_base (fg_km4 hn hn0_2 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_280)) (fg_ext_base (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_184)) (fg_ext_base (fg_km1_d1 hn hr1_2 rfl (le_of_ble rfl) s_COVER_Q3_19_184))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_279)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_279)) (fg_ext_base (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_184)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_184))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_279)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_279)) (fg_ext_base (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_184)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_184))) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d2 hn hn0_3 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_282)) (fg_ext_base (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_285)) (fg_ext_base (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_286)) (fg_ext_base (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_286))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d2 hn hn0_3 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_288)) (fg_ext_base (fg_km2_d2 hn hn0_3 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_208)) (fg_ext_base (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_286)) (fg_ext_base (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_286))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d2 hn hn0_3 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_290)) (fg_ext_base (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_293)) (fg_ext_base (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_286)) (fg_ext_base (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_286))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d2 hn hn0_3 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_280)) (fg_ext_base (fg_km4 hn hn0_3 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_280)) (fg_ext_base (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_286)) (fg_ext_base (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_286))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d1 hn hr0_10 rfl (le_of_ble rfl) s_COVER_Q3_19_242)) (fg_km13 (U := [(2, false), (6, false), (8, true), (10, true), (11, true)]) (R := [(8, true), (11, true)]) hn hn1_10 hr0_3 hr1_3 hr1_10 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_242 rfl (le_of_ble rfl) s_COVER_Q3_19_286 rfl (le_of_ble rfl) s_COVER_Q3_19_297 rfl (forall_mem_cons (f1Mem_of_cnf (v := 2) (c := false) hn rfl hr1_2 rfl (le_of_ble rfl) s_COVER_Q3_19_184) (forall_mem_cons (f1Mem_of_cnf (v := 6) (c := false) hn rfl hr1_6 rfl (le_of_ble rfl) s_COVER_Q3_19_208) (forall_mem_cons (f1Mem_of_cnf (v := 8) (c := true) hn rfl hr0_8 rfl (le_of_ble rfl) s_COVER_Q3_19_280) (forall_mem_cons (f1Mem_of_cnf (v := 10) (c := true) hn rfl hr0_10 rfl (le_of_ble rfl) s_COVER_Q3_19_242) (forall_mem_cons (f1Mem_of_cnf (v := 11) (c := true) hn rfl hr0_11 rfl (le_of_ble rfl) s_COVER_Q3_19_301) forall_mem_nil))))) rfl rfl (le_of_ble rfl) s_COVER_Q3_19_62) (fg_ext_base (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_286)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_286))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d2 hn hn0_3 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_301)) (fg_ext_base (fg_km4 hn hn0_3 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_301)) (fg_ext_base (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_286)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_286))) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_282)) (fg_ext_base (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_282)) (fg_ext_base (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_285)) (fg_ext_base (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_285))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_282)) (fg_ext_base (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_282)) (fg_ext_base (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_285)) (fg_ext_base (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_285))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_282)) (fg_ext_base (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_282)) (fg_ext_base (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_285)) (fg_ext_base (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_285))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_282)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_282)) (fg_ext_base (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_285)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_285))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_282)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_282)) (fg_ext_base (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_285)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_285))) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_288)) (fg_ext_base (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_288)) (fg_ext_base (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_208)) (fg_ext_base (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_208))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_288)) (fg_ext_base (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_288)) (fg_ext_base (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_208)) (fg_ext_base (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_208))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_288)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_288)) (fg_ext_base (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_208)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_208))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_288)) (fg_ext_base (fg_km4 hn hn0_6 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_301)) (fg_ext_base (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_208)) (fg_ext_base (fg_km1_d1 hn hr1_6 rfl (le_of_ble rfl) s_COVER_Q3_19_208))) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_290)) (fg_ext_base (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_290)) (fg_ext_base (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_293)) (fg_ext_base (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_293))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_290)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_290)) (fg_ext_base (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_293)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_293))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_290)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_290)) (fg_ext_base (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_293)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_293))) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_280)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_280)) (fg_ext_base (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_242)) (fg_ext_base (fg_km3 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_280))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_280)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_280)) (fg_ext_base (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_301)) (fg_ext_base (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_280))) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_242)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_242)) (fg_ext_base (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_301)) (fg_ext_base (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_242))) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_Q3_19_303 : FcLB (evalCNF [[1, 2], [1, 6], [3, 4], [3, 7], [4, 8], [7, 11], [2, 8, 9], [6, 9, 11]]) 12 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_276

theorem s_COVER_Q3_19_304 : FcLB (evalCNF [[3, 4], [3, 7], [7, 10], [8, 9], [4, 8, 10]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_298 s_COVER_Q3_19_299

theorem s_COVER_Q3_19_305 : FcLB (evalCNF [[3, 4], [3, 7], [6, 9], [7, 10], [8, 9], [4, 8, 10]]) 8 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_304

theorem s_COVER_Q3_19_306 : FcLB (evalCNF [[1], [3, 4], [3, 7], [6, 9], [7, 10], [8, 9], [4, 8, 10]]) 9 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_305

theorem s_COVER_Q3_19_307 : FcLB (evalCNF [[1, 2], [2, 8], [3, 4], [3, 7], [7, 10], [4, 8, 10]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_300

theorem s_COVER_Q3_19_308 : FcLB (evalCNF [[6], [1, 2], [2, 8], [3, 4], [3, 7], [7, 10], [4, 8, 10]]) 9 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_307

theorem s_COVER_Q3_19_309 : FcLB (evalCNF [[1, 6], [3, 4], [3, 7], [6, 9], [7, 10], [4, 8, 10]]) 8 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_310 : FcLB (evalCNF [[1, 2], [1, 6], [3, 4], [3, 7], [7, 10], [4, 8, 10]]) 8 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_311 : FcLB (evalCNF [[1], [3, 4], [3, 7], [7, 10], [4, 8, 10]]) 6 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_299

theorem s_COVER_Q3_19_312 : FcLB (evalCNF [[1, 6], [3, 4], [3, 7], [7, 10], [4, 8, 10]]) 7 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_311

theorem s_COVER_Q3_19_313 : FcLB (evalCNF [[1, 2], [1, 6], [3, 4], [3, 7], [6, 9], [7, 10], [2, 8, 9], [4, 8, 10]]) 11 :=
  cnf_f1_pair_cc (v1 := 2) (v2 := 9) (a1 := true) (a2 := true)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_19_306 s_COVER_Q3_19_308 s_COVER_Q3_19_309 s_COVER_Q3_19_310 s_COVER_Q3_19_312

theorem s_COVER_Q3_19_314 : FcLB (evalCNF [[1, 2], [2, 8], [3, 4], [3, 7], [4, 8, 10]]) 8 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_259

theorem s_COVER_Q3_19_315 : FcLB (evalCNF [[1, 2], [3, 4], [3, 7], [2, 8, 9], [4, 8, 10]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_314

theorem s_COVER_Q3_19_316 : FcLB (evalCNF [[1, 2], [1, 6], [3, 4], [3, 7], [2, 8, 9], [4, 8, 10]]) 10 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_315

theorem s_COVER_Q3_19_317 : FcLB (evalCNF [[4], [7], [1, 2], [1, 6], [2, 8, 9], [6, 9, 11]]) 9 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_201

theorem s_COVER_Q3_19_318 : FcLB (evalCNF [[4, 8], [7, 11], [8, 9], [6, 9, 11]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_319 : FcLB (evalCNF [[1], [4, 8], [7, 11], [8, 9], [6, 9, 11]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_318

theorem s_COVER_Q3_19_320 : FcLB (evalCNF [[1, 6], [7, 11], [6, 9, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_321 : FcLB (evalCNF [[4], [1, 6], [7, 11], [6, 9, 11]]) 6 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_320

theorem s_COVER_Q3_19_322 : FcLB (evalCNF [[1, 6], [4, 8], [7, 11], [6, 9, 11]]) 7 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_321

theorem s_COVER_Q3_19_323 : FcLB (evalCNF [[4, 8], [7, 11], [2, 8, 9], [6, 9, 11]]) 7 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_324 : FcLB (evalCNF [[1, 2], [1, 6], [7, 11], [6, 9, 11]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_325 : FcLB (evalCNF [[8], [1, 2], [1, 6], [7, 11], [6, 9, 11]]) 7 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_324

theorem s_COVER_Q3_19_326 : FcLB (evalCNF [[4, 8], [7, 11], [9, 11], [2, 8, 9]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_327 : FcLB (evalCNF [[1], [4, 8], [7, 11], [9, 11], [2, 8, 9]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_326

theorem s_COVER_Q3_19_328 : FcLB (evalCNF [[1, 2], [4, 8], [2, 8, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_329 : FcLB (evalCNF [[7], [1, 2], [4, 8], [2, 8, 9]]) 6 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_328

theorem s_COVER_Q3_19_330 : FcLB (evalCNF [[1, 2], [4, 8], [7, 11], [2, 8, 9]]) 7 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_329

theorem s_COVER_Q3_19_331 : FcLB (evalCNF [[1, 2], [1, 6], [4, 8], [2, 8, 9]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_332 : FcLB (evalCNF [[11], [1, 2], [1, 6], [4, 8], [2, 8, 9]]) 7 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_331

theorem s_COVER_Q3_19_333 : FcLB (evalCNF [[1, 2], [1, 6], [2, 9]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_334 : FcLB (evalCNF [[11], [1, 2], [1, 6], [2, 9]]) 5 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_333

theorem s_COVER_Q3_19_335 : FcLB (evalCNF [[1, 2], [1, 6], [2, 9], [7, 11], [6, 9, 11]]) 7 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_334 s_COVER_Q3_19_197

theorem s_COVER_Q3_19_336 : FcLB (evalCNF [[4], [1, 2], [1, 6], [2, 9], [7, 11], [6, 9, 11]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_335

theorem s_COVER_Q3_19_337 : FcLB (evalCNF [[4], [7, 11]]) 2 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_31

theorem s_COVER_Q3_19_338 : FcLB (evalCNF [[4, 8], [7, 11]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_337

theorem s_COVER_Q3_19_339 : FcLB (evalCNF [[6], [4, 8], [7, 11]]) 4 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_338

theorem s_COVER_Q3_19_340 : FcLB (evalCNF [[2], [6], [4, 8], [7, 11]]) 5 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_339

theorem s_COVER_Q3_19_341 : FcLB (evalCNF [[8], [1, 2], [1, 6], [6, 9]]) 5 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_198

theorem s_COVER_Q3_19_342 : FcLB (evalCNF [[1, 2], [1, 6], [6, 9], [2, 8, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_343 : FcLB (evalCNF [[1, 2], [1, 6], [4, 8], [6, 9], [2, 8, 9]]) 7 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_341 s_COVER_Q3_19_342

theorem s_COVER_Q3_19_344 : FcLB (evalCNF [[7], [1, 2], [1, 6], [4, 8], [6, 9], [2, 8, 9]]) 8 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_343

set_option maxHeartbeats 4000000 in
theorem s_COVER_Q3_19_345 : FcLB (evalCNF [[1, 2], [1, 6], [4, 8], [7, 11], [2, 8, 9], [6, 9, 11]]) 10 :=
  have hn : isNormCNF [[1, 2], [1, 6], [4, 8], [7, 11], [2, 8, 9], [6, 9, 11]] = true := rfl
  have hr0_1 : restrictCNF [[1, 2], [1, 6], [4, 8], [7, 11], [2, 8, 9], [6, 9, 11]] 1 false = [[2], [6], [4, 8], [7, 11]] := rfl
  have hn0_1 : isNormCNF [[2], [6], [4, 8], [7, 11]] = true := rfl
  have hr1_1 : restrictCNF [[1, 2], [1, 6], [4, 8], [7, 11], [2, 8, 9], [6, 9, 11]] 1 true = [[4, 8], [7, 11], [2, 8, 9], [6, 9, 11]] := rfl
  have hr0_2 : restrictCNF [[1, 2], [1, 6], [4, 8], [7, 11], [2, 8, 9], [6, 9, 11]] 2 false = [[1], [4, 8], [7, 11], [8, 9], [6, 9, 11]] := rfl
  have hn0_2 : isNormCNF [[1], [4, 8], [7, 11], [8, 9], [6, 9, 11]] = true := rfl
  have hr1_2 : restrictCNF [[1, 2], [1, 6], [4, 8], [7, 11], [2, 8, 9], [6, 9, 11]] 2 true = [[1, 6], [4, 8], [7, 11], [6, 9, 11]] := rfl
  have hn1_2 : isNormCNF [[1, 6], [4, 8], [7, 11], [6, 9, 11]] = true := rfl
  have hr0_4 : restrictCNF [[1, 2], [1, 6], [4, 8], [7, 11], [2, 8, 9], [6, 9, 11]] 4 false = [[8], [1, 2], [1, 6], [7, 11], [6, 9, 11]] := rfl
  have hn0_4 : isNormCNF [[8], [1, 2], [1, 6], [7, 11], [6, 9, 11]] = true := rfl
  have hr1_4 : restrictCNF [[1, 2], [1, 6], [4, 8], [7, 11], [2, 8, 9], [6, 9, 11]] 4 true = [[1, 2], [1, 6], [7, 11], [2, 8, 9], [6, 9, 11]] := rfl
  have hn1_4 : isNormCNF [[1, 2], [1, 6], [7, 11], [2, 8, 9], [6, 9, 11]] = true := rfl
  have hr0_6 : restrictCNF [[1, 2], [1, 6], [4, 8], [7, 11], [2, 8, 9], [6, 9, 11]] 6 false = [[1], [4, 8], [7, 11], [9, 11], [2, 8, 9]] := rfl
  have hn0_6 : isNormCNF [[1], [4, 8], [7, 11], [9, 11], [2, 8, 9]] = true := rfl
  have hr1_6 : restrictCNF [[1, 2], [1, 6], [4, 8], [7, 11], [2, 8, 9], [6, 9, 11]] 6 true = [[1, 2], [4, 8], [7, 11], [2, 8, 9]] := rfl
  have hn1_6 : isNormCNF [[1, 2], [4, 8], [7, 11], [2, 8, 9]] = true := rfl
  have hr0_7 : restrictCNF [[1, 2], [1, 6], [4, 8], [7, 11], [2, 8, 9], [6, 9, 11]] 7 false = [[11], [1, 2], [1, 6], [4, 8], [2, 8, 9]] := rfl
  have hn0_7 : isNormCNF [[11], [1, 2], [1, 6], [4, 8], [2, 8, 9]] = true := rfl
  have hr1_7 : restrictCNF [[1, 2], [1, 6], [4, 8], [7, 11], [2, 8, 9], [6, 9, 11]] 7 true = [[1, 2], [1, 6], [4, 8], [2, 8, 9], [6, 9, 11]] := rfl
  have hn1_7 : isNormCNF [[1, 2], [1, 6], [4, 8], [2, 8, 9], [6, 9, 11]] = true := rfl
  have hr0_8 : restrictCNF [[1, 2], [1, 6], [4, 8], [7, 11], [2, 8, 9], [6, 9, 11]] 8 false = [[4], [1, 2], [1, 6], [2, 9], [7, 11], [6, 9, 11]] := rfl
  have hn0_8 : isNormCNF [[4], [1, 2], [1, 6], [2, 9], [7, 11], [6, 9, 11]] = true := rfl
  have hr1_8 : restrictCNF [[1, 2], [1, 6], [4, 8], [7, 11], [2, 8, 9], [6, 9, 11]] 8 true = [[1, 2], [1, 6], [7, 11], [6, 9, 11]] := rfl
  have hn1_8 : isNormCNF [[1, 2], [1, 6], [7, 11], [6, 9, 11]] = true := rfl
  have hr0_9 : restrictCNF [[1, 2], [1, 6], [4, 8], [7, 11], [2, 8, 9], [6, 9, 11]] 9 false = [[1, 2], [1, 6], [2, 8], [4, 8], [6, 11], [7, 11]] := rfl
  have hn0_9 : isNormCNF [[1, 2], [1, 6], [2, 8], [4, 8], [6, 11], [7, 11]] = true := rfl
  have hr1_9 : restrictCNF [[1, 2], [1, 6], [4, 8], [7, 11], [2, 8, 9], [6, 9, 11]] 9 true = [[1, 2], [1, 6], [4, 8], [7, 11]] := rfl
  have hn1_9 : isNormCNF [[1, 2], [1, 6], [4, 8], [7, 11]] = true := rfl
  have hr0_11 : restrictCNF [[1, 2], [1, 6], [4, 8], [7, 11], [2, 8, 9], [6, 9, 11]] 11 false = [[7], [1, 2], [1, 6], [4, 8], [6, 9], [2, 8, 9]] := rfl
  have hn0_11 : isNormCNF [[7], [1, 2], [1, 6], [4, 8], [6, 9], [2, 8, 9]] = true := rfl
  have hr1_11 : restrictCNF [[1, 2], [1, 6], [4, 8], [7, 11], [2, 8, 9], [6, 9, 11]] 11 true = [[1, 2], [1, 6], [4, 8], [2, 8, 9]] := rfl
  have hn1_11 : isNormCNF [[1, 2], [1, 6], [4, 8], [2, 8, 9]] = true := rfl
  cnf_first_gate_ext (vs := [1, 2, 4, 6, 7, 8, 9, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d2 hn hn0_1 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_319)) (fg_ext_base (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_322)) (fg_ext_base (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_323)) (fg_ext_base (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_323))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d2 hn hn0_1 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_325)) (fg_ext_base (fg_km2_d2 hn hn0_1 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_202)) (fg_ext_base (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_323)) (fg_ext_base (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_323))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d2 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_327)) (fg_ext_base (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_330)) (fg_ext_base (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_323)) (fg_ext_base (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_323))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d2 hn hn0_1 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_332)) (fg_ext_base (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_214)) (fg_ext_base (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_323)) (fg_ext_base (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_323))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d2 hn hn0_1 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_336)) (fg_ext_base (fg_km4 hn hn0_1 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_336)) (fg_ext_base (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_323)) (fg_ext_base (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_323))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d1 hn hr0_9 rfl (le_of_ble rfl) s_COVER_Q3_19_247)) (fg_km13 (U := [(4, false), (7, false), (8, true), (9, true), (11, true)]) (R := [(8, true), (11, true)]) hn hn1_9 hr0_1 hr1_1 hr1_9 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_247 rfl (le_of_ble rfl) s_COVER_Q3_19_323 rfl (le_of_ble rfl) s_COVER_Q3_19_340 rfl (forall_mem_cons (f1Mem_of_cnf (v := 4) (c := false) hn rfl hr1_4 rfl (le_of_ble rfl) s_COVER_Q3_19_202) (forall_mem_cons (f1Mem_of_cnf (v := 7) (c := false) hn rfl hr1_7 rfl (le_of_ble rfl) s_COVER_Q3_19_214) (forall_mem_cons (f1Mem_of_cnf (v := 8) (c := true) hn rfl hr0_8 rfl (le_of_ble rfl) s_COVER_Q3_19_336) (forall_mem_cons (f1Mem_of_cnf (v := 9) (c := true) hn rfl hr0_9 rfl (le_of_ble rfl) s_COVER_Q3_19_247) (forall_mem_cons (f1Mem_of_cnf (v := 11) (c := true) hn rfl hr0_11 rfl (le_of_ble rfl) s_COVER_Q3_19_344) forall_mem_nil))))) rfl rfl (le_of_ble rfl) s_COVER_Q3_19_150) (fg_ext_base (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_323)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_323))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d2 hn hn0_1 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_344)) (fg_ext_base (fg_km4 hn hn0_1 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_344)) (fg_ext_base (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_323)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_323))) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_319)) (fg_ext_base (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_319)) (fg_ext_base (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_322)) (fg_ext_base (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_322))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_319)) (fg_ext_base (fg_km1_d2 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_319)) (fg_ext_base (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_322)) (fg_ext_base (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_322))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_319)) (fg_ext_base (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_319)) (fg_ext_base (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_322)) (fg_ext_base (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_322))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_319)) (fg_ext_base (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_319)) (fg_ext_base (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_322)) (fg_ext_base (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_322))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_319)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_319)) (fg_ext_base (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_322)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_322))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_319)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_319)) (fg_ext_base (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_322)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_322))) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_325)) (fg_ext_base (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_325)) (fg_ext_base (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_202)) (fg_ext_base (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_202))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_325)) (fg_ext_base (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_325)) (fg_ext_base (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_202)) (fg_ext_base (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_202))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_325)) (fg_ext_base (fg_km4 hn hn0_4 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_336)) (fg_ext_base (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_202)) (fg_ext_base (fg_km1_d1 hn hr1_4 rfl (le_of_ble rfl) s_COVER_Q3_19_202))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_325)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_325)) (fg_ext_base (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_202)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_202))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_325)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_325)) (fg_ext_base (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_202)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_202))) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_327)) (fg_ext_base (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_327)) (fg_ext_base (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_330)) (fg_ext_base (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_330))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_327)) (fg_ext_base (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_327)) (fg_ext_base (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_330)) (fg_ext_base (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_330))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_327)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_327)) (fg_ext_base (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_330)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_330))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_327)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_327)) (fg_ext_base (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_330)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_330))) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_332)) (fg_ext_base (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_332)) (fg_ext_base (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_214)) (fg_ext_base (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_214))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_332)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_332)) (fg_ext_base (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_214)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_214))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_332)) (fg_ext_base (fg_km4 hn hn0_7 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_344)) (fg_ext_base (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_214)) (fg_ext_base (fg_km1_d1 hn hr1_7 rfl (le_of_ble rfl) s_COVER_Q3_19_214))) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_336)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_336)) (fg_ext_base (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_247)) (fg_ext_base (fg_km3 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_336))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_336)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_336)) (fg_ext_base (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_344)) (fg_ext_base (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_336))) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_247)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_247)) (fg_ext_base (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_344)) (fg_ext_base (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_247))) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
theorem s_COVER_Q3_19_346 : FcLB (evalCNF [[1, 2], [1, 6], [3, 4], [3, 7], [2, 8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 14 :=
  have hn : isNormCNF [[1, 2], [1, 6], [3, 4], [3, 7], [2, 8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr0_1 : restrictCNF [[1, 2], [1, 6], [3, 4], [3, 7], [2, 8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 1 false = [[2], [6], [3, 4], [3, 7], [4, 8, 10], [7, 10, 11]] := rfl
  have hn0_1 : isNormCNF [[2], [6], [3, 4], [3, 7], [4, 8, 10], [7, 10, 11]] = true := rfl
  have hr1_1 : restrictCNF [[1, 2], [1, 6], [3, 4], [3, 7], [2, 8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 1 true = [[3, 4], [3, 7], [2, 8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]] := rfl
  have hn1_1 : isNormCNF [[3, 4], [3, 7], [2, 8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr0_2 : restrictCNF [[1, 2], [1, 6], [3, 4], [3, 7], [2, 8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 2 false = [[1], [3, 4], [3, 7], [8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]] := rfl
  have hn0_2 : isNormCNF [[1], [3, 4], [3, 7], [8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr1_2 : restrictCNF [[1, 2], [1, 6], [3, 4], [3, 7], [2, 8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 2 true = [[1, 6], [3, 4], [3, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] := rfl
  have hn1_2 : isNormCNF [[1, 6], [3, 4], [3, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr0_3 : restrictCNF [[1, 2], [1, 6], [3, 4], [3, 7], [2, 8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 3 false = [[4], [7], [1, 2], [1, 6], [2, 8, 9], [6, 9, 11]] := rfl
  have hn0_3 : isNormCNF [[4], [7], [1, 2], [1, 6], [2, 8, 9], [6, 9, 11]] = true := rfl
  have hr1_3 : restrictCNF [[1, 2], [1, 6], [3, 4], [3, 7], [2, 8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 3 true = [[1, 2], [1, 6], [2, 8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]] := rfl
  have hn1_3 : isNormCNF [[1, 2], [1, 6], [2, 8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr0_4 : restrictCNF [[1, 2], [1, 6], [3, 4], [3, 7], [2, 8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 4 false = [[3], [1, 2], [1, 6], [8, 10], [2, 8, 9], [6, 9, 11], [7, 10, 11]] := rfl
  have hn0_4 : isNormCNF [[3], [1, 2], [1, 6], [8, 10], [2, 8, 9], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr1_4 : restrictCNF [[1, 2], [1, 6], [3, 4], [3, 7], [2, 8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 4 true = [[1, 2], [1, 6], [3, 7], [2, 8, 9], [6, 9, 11], [7, 10, 11]] := rfl
  have hn1_4 : isNormCNF [[1, 2], [1, 6], [3, 7], [2, 8, 9], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr0_6 : restrictCNF [[1, 2], [1, 6], [3, 4], [3, 7], [2, 8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 6 false = [[1], [3, 4], [3, 7], [9, 11], [2, 8, 9], [4, 8, 10], [7, 10, 11]] := rfl
  have hn0_6 : isNormCNF [[1], [3, 4], [3, 7], [9, 11], [2, 8, 9], [4, 8, 10], [7, 10, 11]] = true := rfl
  have hr1_6 : restrictCNF [[1, 2], [1, 6], [3, 4], [3, 7], [2, 8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 6 true = [[1, 2], [3, 4], [3, 7], [2, 8, 9], [4, 8, 10], [7, 10, 11]] := rfl
  have hn1_6 : isNormCNF [[1, 2], [3, 4], [3, 7], [2, 8, 9], [4, 8, 10], [7, 10, 11]] = true := rfl
  have hr0_7 : restrictCNF [[1, 2], [1, 6], [3, 4], [3, 7], [2, 8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 7 false = [[3], [1, 2], [1, 6], [10, 11], [2, 8, 9], [4, 8, 10], [6, 9, 11]] := rfl
  have hn0_7 : isNormCNF [[3], [1, 2], [1, 6], [10, 11], [2, 8, 9], [4, 8, 10], [6, 9, 11]] = true := rfl
  have hr1_7 : restrictCNF [[1, 2], [1, 6], [3, 4], [3, 7], [2, 8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 7 true = [[1, 2], [1, 6], [3, 4], [2, 8, 9], [4, 8, 10], [6, 9, 11]] := rfl
  have hn1_7 : isNormCNF [[1, 2], [1, 6], [3, 4], [2, 8, 9], [4, 8, 10], [6, 9, 11]] = true := rfl
  have hr0_8 : restrictCNF [[1, 2], [1, 6], [3, 4], [3, 7], [2, 8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 8 false = [[1, 2], [1, 6], [2, 9], [3, 4], [3, 7], [4, 10], [6, 9, 11], [7, 10, 11]] := rfl
  have hn0_8 : isNormCNF [[1, 2], [1, 6], [2, 9], [3, 4], [3, 7], [4, 10], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr1_8 : restrictCNF [[1, 2], [1, 6], [3, 4], [3, 7], [2, 8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 8 true = [[1, 2], [1, 6], [3, 4], [3, 7], [6, 9, 11], [7, 10, 11]] := rfl
  have hn1_8 : isNormCNF [[1, 2], [1, 6], [3, 4], [3, 7], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr0_9 : restrictCNF [[1, 2], [1, 6], [3, 4], [3, 7], [2, 8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 9 false = [[1, 2], [1, 6], [2, 8], [3, 4], [3, 7], [6, 11], [4, 8, 10], [7, 10, 11]] := rfl
  have hn0_9 : isNormCNF [[1, 2], [1, 6], [2, 8], [3, 4], [3, 7], [6, 11], [4, 8, 10], [7, 10, 11]] = true := rfl
  have hr1_9 : restrictCNF [[1, 2], [1, 6], [3, 4], [3, 7], [2, 8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 9 true = [[1, 2], [1, 6], [3, 4], [3, 7], [4, 8, 10], [7, 10, 11]] := rfl
  have hn1_9 : isNormCNF [[1, 2], [1, 6], [3, 4], [3, 7], [4, 8, 10], [7, 10, 11]] = true := rfl
  have hr0_10 : restrictCNF [[1, 2], [1, 6], [3, 4], [3, 7], [2, 8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 10 false = [[1, 2], [1, 6], [3, 4], [3, 7], [4, 8], [7, 11], [2, 8, 9], [6, 9, 11]] := rfl
  have hn0_10 : isNormCNF [[1, 2], [1, 6], [3, 4], [3, 7], [4, 8], [7, 11], [2, 8, 9], [6, 9, 11]] = true := rfl
  have hr1_10 : restrictCNF [[1, 2], [1, 6], [3, 4], [3, 7], [2, 8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 10 true = [[1, 2], [1, 6], [3, 4], [3, 7], [2, 8, 9], [6, 9, 11]] := rfl
  have hn1_10 : isNormCNF [[1, 2], [1, 6], [3, 4], [3, 7], [2, 8, 9], [6, 9, 11]] = true := rfl
  have hr0_11 : restrictCNF [[1, 2], [1, 6], [3, 4], [3, 7], [2, 8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 11 false = [[1, 2], [1, 6], [3, 4], [3, 7], [6, 9], [7, 10], [2, 8, 9], [4, 8, 10]] := rfl
  have hn0_11 : isNormCNF [[1, 2], [1, 6], [3, 4], [3, 7], [6, 9], [7, 10], [2, 8, 9], [4, 8, 10]] = true := rfl
  have hr1_11 : restrictCNF [[1, 2], [1, 6], [3, 4], [3, 7], [2, 8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 11 true = [[1, 2], [1, 6], [3, 4], [3, 7], [2, 8, 9], [4, 8, 10]] := rfl
  have hn1_11 : isNormCNF [[1, 2], [1, 6], [3, 4], [3, 7], [2, 8, 9], [4, 8, 10]] = true := rfl
  cnf_first_gate_ext (vs := [1, 2, 3, 4, 6, 7, 8, 9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d2 hn hn0_1 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_178)) (fg_ext_base (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_186)) (fg_ext_base (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_187)) (fg_ext_base (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_187))) (forall_mem_cons (forall_bool2 (fg_km10_s0 hn hn0_1 hn0_3 hn1_1 hr0_1 hr1_1 hr0_3 hr1_3 rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_187 rfl (le_of_ble rfl) s_COVER_Q3_19_188 rfl (le_of_ble rfl) s_COVER_Q3_19_194 rfl (le_of_ble rfl) s_COVER_Q3_19_195) (fg_ext_base (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_188)) (fg_ext_base (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_187)) (fg_ext_base (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_187))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d2 hn hn0_1 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_196)) (fg_ext_base (fg_km2_d2 hn hn0_1 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_204)) (fg_ext_base (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_187)) (fg_ext_base (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_187))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d2 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_206)) (fg_ext_base (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_210)) (fg_ext_base (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_187)) (fg_ext_base (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_187))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d2 hn hn0_1 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_212)) (fg_ext_base (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_216)) (fg_ext_base (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_187)) (fg_ext_base (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_187))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d2 hn hn0_1 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_229)) (fg_ext_base (fg_km6 hn hn0_1 hr0_1 hr1_8 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_236 rfl (le_of_ble rfl) s_COVER_Q3_19_229)) (fg_ext_base (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_187)) (fg_ext_base (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_187))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d1 hn hr0_9 rfl (le_of_ble rfl) s_COVER_Q3_19_277)) (fg_km11 hn hn1_9 hn1_1 hr0_1 hr1_1 hr1_9 hr0_9 rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_277 rfl (le_of_ble rfl) s_COVER_Q3_19_187 rfl (le_of_ble rfl) s_COVER_Q3_19_195 rfl (le_of_ble rfl) s_COVER_Q3_19_302) (fg_ext_base (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_187)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_187))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d2 hn hn0_1 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_303)) (fg_ext_base (fg_km4 hn hn0_1 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_303)) (fg_ext_base (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_187)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_187))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d2 hn hn0_1 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_313)) (fg_ext_base (fg_km6 hn hn0_1 hr0_1 hr1_11 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_316 rfl (le_of_ble rfl) s_COVER_Q3_19_313)) (fg_ext_base (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_187)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_187))) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_178)) (fg_ext_base (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_178)) (fg_ext_base (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_186)) (fg_ext_base (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_186))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_178)) (fg_ext_base (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_178)) (fg_ext_base (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_186)) (fg_ext_base (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_186))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_178)) (fg_ext_base (fg_km1_d2 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_178)) (fg_ext_base (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_186)) (fg_ext_base (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_186))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_178)) (fg_ext_base (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_178)) (fg_ext_base (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_186)) (fg_ext_base (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_186))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_178)) (fg_ext_base (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_178)) (fg_ext_base (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_186)) (fg_ext_base (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_186))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_178)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_178)) (fg_ext_base (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_186)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_186))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_178)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_178)) (fg_ext_base (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_186)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_186))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_178)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_178)) (fg_ext_base (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_186)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_186))) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d2 hn hn0_3 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_196)) (fg_ext_base (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_204)) (fg_ext_base (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_188)) (fg_ext_base (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_188))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d2 hn hn0_3 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_206)) (fg_ext_base (fg_km2_d2 hn hn0_3 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_210)) (fg_ext_base (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_188)) (fg_ext_base (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_188))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d2 hn hn0_3 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_212)) (fg_ext_base (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_216)) (fg_ext_base (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_188)) (fg_ext_base (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_188))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d2 hn hn0_3 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_229)) (fg_ext_base (fg_km6 hn hn0_3 hr0_3 hr1_8 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_236 rfl (le_of_ble rfl) s_COVER_Q3_19_229)) (fg_ext_base (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_188)) (fg_ext_base (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_188))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d2 hn hn0_3 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_277)) (fg_ext_base (fg_km4 hn hn0_3 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_277)) (fg_ext_base (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_188)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_188))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d1 hn hr0_10 rfl (le_of_ble rfl) s_COVER_Q3_19_303)) (fg_km11 hn hn1_10 hn1_3 hr0_3 hr1_3 hr1_10 hr0_10 rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_303 rfl (le_of_ble rfl) s_COVER_Q3_19_188 rfl (le_of_ble rfl) s_COVER_Q3_19_317 rfl (le_of_ble rfl) s_COVER_Q3_19_345) (fg_ext_base (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_188)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_188))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d2 hn hn0_3 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_313)) (fg_ext_base (fg_km6 hn hn0_3 hr0_3 hr1_11 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_316 rfl (le_of_ble rfl) s_COVER_Q3_19_313)) (fg_ext_base (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_188)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_188))) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_196)) (fg_ext_base (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_196)) (fg_ext_base (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_204)) (fg_ext_base (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_204))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_196)) (fg_ext_base (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_196)) (fg_ext_base (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_204)) (fg_ext_base (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_204))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_196)) (fg_ext_base (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_196)) (fg_ext_base (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_204)) (fg_ext_base (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_204))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_196)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_196)) (fg_ext_base (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_204)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_204))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_196)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_196)) (fg_ext_base (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_204)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_204))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_196)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_196)) (fg_ext_base (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_204)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_204))) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_206)) (fg_ext_base (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_206)) (fg_ext_base (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_210)) (fg_ext_base (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_210))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_206)) (fg_ext_base (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_206)) (fg_ext_base (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_210)) (fg_ext_base (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_210))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_206)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_206)) (fg_ext_base (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_210)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_210))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_206)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_206)) (fg_ext_base (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_210)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_210))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_206)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_206)) (fg_ext_base (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_210)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_210))) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_212)) (fg_ext_base (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_212)) (fg_ext_base (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_216)) (fg_ext_base (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_216))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_212)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_212)) (fg_ext_base (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_216)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_216))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_212)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_212)) (fg_ext_base (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_216)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_216))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_212)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_212)) (fg_ext_base (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_216)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_216))) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_229)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_229)) (fg_ext_base (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_277)) (fg_ext_base (fg_km4 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_277))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_229)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_229)) (fg_ext_base (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_303)) (fg_ext_base (fg_km4 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_303))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_229)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_229)) (fg_ext_base (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_313)) (fg_ext_base (fg_km5 hn hn1_11 hr1_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_236 rfl (le_of_ble rfl) s_COVER_Q3_19_229))) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_277)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_277)) (fg_ext_base (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_303)) (fg_ext_base (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_277))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_277)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_277)) (fg_ext_base (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_313)) (fg_ext_base (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_277))) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_303)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_303)) (fg_ext_base (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_313)) (fg_ext_base (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_303))) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_Q3_19_347 : FcLB (evalCNF [[3, 4], [8, 9], [9, 11], [3, 5, 7], [4, 8, 10], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_66

theorem s_COVER_Q3_19_348 : FcLB (evalCNF [[1], [3, 4], [8, 9], [9, 11], [3, 5, 7], [4, 8, 10], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_347

theorem s_COVER_Q3_19_349 : FcLB (evalCNF [[3, 4], [4, 10], [9, 11], [7, 10, 11]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_350 : FcLB (evalCNF [[5], [3, 4], [4, 10], [9, 11], [7, 10, 11]]) 7 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_349

theorem s_COVER_Q3_19_351 : FcLB (evalCNF [[3, 4], [4, 10], [9, 11], [3, 5, 7], [7, 10, 11]]) 8 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_219

theorem s_COVER_Q3_19_352 : FcLB (evalCNF [[1], [3, 4], [3, 7], [4, 10], [9, 11], [7, 10, 11]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_219

theorem s_COVER_Q3_19_353 : FcLB (evalCNF [[1, 5], [5, 7], [9, 11], [7, 10, 11]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_354 : FcLB (evalCNF [[4], [1, 5], [5, 7], [9, 11], [7, 10, 11]]) 7 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_353

theorem s_COVER_Q3_19_355 : FcLB (evalCNF [[4, 10], [9, 11], [7, 10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_356 : FcLB (evalCNF [[1], [4, 10], [9, 11], [7, 10, 11]]) 6 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_355

theorem s_COVER_Q3_19_357 : FcLB (evalCNF [[1, 5], [4, 10], [9, 11], [7, 10, 11]]) 7 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_356

theorem s_COVER_Q3_19_358 : FcLB (evalCNF [[1, 5], [9, 11], [3, 5, 7], [7, 10, 11]]) 7 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_359 : FcLB (evalCNF [[4, 10], [9, 11], [10, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_360 : FcLB (evalCNF [[3], [4, 10], [9, 11], [10, 11]]) 5 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_359

theorem s_COVER_Q3_19_361 : FcLB (evalCNF [[3, 4], [4, 10], [9, 11], [10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_362 : FcLB (evalCNF [[3, 4], [3, 5], [4, 10], [9, 11], [10, 11]]) 7 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_360 s_COVER_Q3_19_361

theorem s_COVER_Q3_19_363 : FcLB (evalCNF [[1, 5], [3, 4], [3, 5], [4, 10], [9, 11], [10, 11]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_362

theorem s_COVER_Q3_19_364 : FcLB (evalCNF [[1, 5], [9, 11]]) 3 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_167

theorem s_COVER_Q3_19_365 : FcLB (evalCNF [[10], [1, 5], [9, 11]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_364

theorem s_COVER_Q3_19_366 : FcLB (evalCNF [[3], [10], [1, 5], [9, 11]]) 5 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_365

theorem s_COVER_Q3_19_367 : FcLB (evalCNF [[3, 4], [4, 10], [7, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_368 : FcLB (evalCNF [[3, 4], [4, 10], [7, 10, 11]]) 5 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_367

theorem s_COVER_Q3_19_369 : FcLB (evalCNF [[3, 4], [4, 10], [3, 5, 7], [7, 10, 11]]) 7 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_179 s_COVER_Q3_19_368

theorem s_COVER_Q3_19_370 : FcLB (evalCNF [[1, 5], [3, 4], [4, 10], [3, 5, 7], [7, 10, 11]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_369

theorem s_COVER_Q3_19_371 : FcLB (evalCNF [[5], [3, 4], [4, 10], [7, 10]]) 5 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_367

theorem s_COVER_Q3_19_372 : FcLB (evalCNF [[3, 4], [4, 10], [7, 10], [3, 5, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_373 : FcLB (evalCNF [[1, 5], [3, 4], [4, 10], [7, 10], [3, 5, 7]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_371 s_COVER_Q3_19_372

theorem s_COVER_Q3_19_374 : FcLB (evalCNF [[9], [1, 5], [3, 4], [4, 10], [7, 10], [3, 5, 7]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_373

theorem s_COVER_Q3_19_375 : FcLB (evalCNF [[1, 5], [3, 4], [4, 10], [3, 5, 7]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_376 : FcLB (evalCNF [[11], [1, 5], [3, 4], [4, 10], [3, 5, 7]]) 7 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_375

theorem s_COVER_Q3_19_377 : FcLB (evalCNF [[1, 5], [7, 11], [9, 11], [3, 5, 7]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_378 : FcLB (evalCNF [[4], [1, 5], [7, 11], [9, 11], [3, 5, 7]]) 7 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_377

theorem s_COVER_Q3_19_379 : FcLB (evalCNF [[1, 5], [3, 4], [3, 5, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_380 : FcLB (evalCNF [[9], [1, 5], [3, 4], [3, 5, 7]]) 6 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_379

theorem s_COVER_Q3_19_381 : FcLB (evalCNF [[1, 5], [3, 4], [9, 11], [3, 5, 7]]) 7 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_380

set_option maxHeartbeats 4000000 in
theorem s_COVER_Q3_19_382 : FcLB (evalCNF [[1, 5], [3, 4], [4, 10], [9, 11], [3, 5, 7], [7, 10, 11]]) 10 :=
  have hn : isNormCNF [[1, 5], [3, 4], [4, 10], [9, 11], [3, 5, 7], [7, 10, 11]] = true := rfl
  have hr0_1 : restrictCNF [[1, 5], [3, 4], [4, 10], [9, 11], [3, 5, 7], [7, 10, 11]] 1 false = [[5], [3, 4], [4, 10], [9, 11], [7, 10, 11]] := rfl
  have hn0_1 : isNormCNF [[5], [3, 4], [4, 10], [9, 11], [7, 10, 11]] = true := rfl
  have hr1_1 : restrictCNF [[1, 5], [3, 4], [4, 10], [9, 11], [3, 5, 7], [7, 10, 11]] 1 true = [[3, 4], [4, 10], [9, 11], [3, 5, 7], [7, 10, 11]] := rfl
  have hr0_3 : restrictCNF [[1, 5], [3, 4], [4, 10], [9, 11], [3, 5, 7], [7, 10, 11]] 3 false = [[4], [1, 5], [5, 7], [9, 11], [7, 10, 11]] := rfl
  have hn0_3 : isNormCNF [[4], [1, 5], [5, 7], [9, 11], [7, 10, 11]] = true := rfl
  have hr1_3 : restrictCNF [[1, 5], [3, 4], [4, 10], [9, 11], [3, 5, 7], [7, 10, 11]] 3 true = [[1, 5], [4, 10], [9, 11], [7, 10, 11]] := rfl
  have hn1_3 : isNormCNF [[1, 5], [4, 10], [9, 11], [7, 10, 11]] = true := rfl
  have hr0_4 : restrictCNF [[1, 5], [3, 4], [4, 10], [9, 11], [3, 5, 7], [7, 10, 11]] 4 false = [[3], [10], [1, 5], [9, 11]] := rfl
  have hn0_4 : isNormCNF [[3], [10], [1, 5], [9, 11]] = true := rfl
  have hr1_4 : restrictCNF [[1, 5], [3, 4], [4, 10], [9, 11], [3, 5, 7], [7, 10, 11]] 4 true = [[1, 5], [9, 11], [3, 5, 7], [7, 10, 11]] := rfl
  have hn1_4 : isNormCNF [[1, 5], [9, 11], [3, 5, 7], [7, 10, 11]] = true := rfl
  have hr0_5 : restrictCNF [[1, 5], [3, 4], [4, 10], [9, 11], [3, 5, 7], [7, 10, 11]] 5 false = [[1], [3, 4], [3, 7], [4, 10], [9, 11], [7, 10, 11]] := rfl
  have hn0_5 : isNormCNF [[1], [3, 4], [3, 7], [4, 10], [9, 11], [7, 10, 11]] = true := rfl
  have hr1_5 : restrictCNF [[1, 5], [3, 4], [4, 10], [9, 11], [3, 5, 7], [7, 10, 11]] 5 true = [[3, 4], [4, 10], [9, 11], [7, 10, 11]] := rfl
  have hn1_5 : isNormCNF [[3, 4], [4, 10], [9, 11], [7, 10, 11]] = true := rfl
  have hr0_7 : restrictCNF [[1, 5], [3, 4], [4, 10], [9, 11], [3, 5, 7], [7, 10, 11]] 7 false = [[1, 5], [3, 4], [3, 5], [4, 10], [9, 11], [10, 11]] := rfl
  have hn0_7 : isNormCNF [[1, 5], [3, 4], [3, 5], [4, 10], [9, 11], [10, 11]] = true := rfl
  have hr1_7 : restrictCNF [[1, 5], [3, 4], [4, 10], [9, 11], [3, 5, 7], [7, 10, 11]] 7 true = [[1, 5], [3, 4], [4, 10], [9, 11]] := rfl
  have hn1_7 : isNormCNF [[1, 5], [3, 4], [4, 10], [9, 11]] = true := rfl
  have hr0_9 : restrictCNF [[1, 5], [3, 4], [4, 10], [9, 11], [3, 5, 7], [7, 10, 11]] 9 false = [[11], [1, 5], [3, 4], [4, 10], [3, 5, 7]] := rfl
  have hn0_9 : isNormCNF [[11], [1, 5], [3, 4], [4, 10], [3, 5, 7]] = true := rfl
  have hr1_9 : restrictCNF [[1, 5], [3, 4], [4, 10], [9, 11], [3, 5, 7], [7, 10, 11]] 9 true = [[1, 5], [3, 4], [4, 10], [3, 5, 7], [7, 10, 11]] := rfl
  have hn1_9 : isNormCNF [[1, 5], [3, 4], [4, 10], [3, 5, 7], [7, 10, 11]] = true := rfl
  have hr0_10 : restrictCNF [[1, 5], [3, 4], [4, 10], [9, 11], [3, 5, 7], [7, 10, 11]] 10 false = [[4], [1, 5], [7, 11], [9, 11], [3, 5, 7]] := rfl
  have hn0_10 : isNormCNF [[4], [1, 5], [7, 11], [9, 11], [3, 5, 7]] = true := rfl
  have hr1_10 : restrictCNF [[1, 5], [3, 4], [4, 10], [9, 11], [3, 5, 7], [7, 10, 11]] 10 true = [[1, 5], [3, 4], [9, 11], [3, 5, 7]] := rfl
  have hn1_10 : isNormCNF [[1, 5], [3, 4], [9, 11], [3, 5, 7]] = true := rfl
  have hr0_11 : restrictCNF [[1, 5], [3, 4], [4, 10], [9, 11], [3, 5, 7], [7, 10, 11]] 11 false = [[9], [1, 5], [3, 4], [4, 10], [7, 10], [3, 5, 7]] := rfl
  have hn0_11 : isNormCNF [[9], [1, 5], [3, 4], [4, 10], [7, 10], [3, 5, 7]] = true := rfl
  have hr1_11 : restrictCNF [[1, 5], [3, 4], [4, 10], [9, 11], [3, 5, 7], [7, 10, 11]] 11 true = [[1, 5], [3, 4], [4, 10], [3, 5, 7]] := rfl
  have hn1_11 : isNormCNF [[1, 5], [3, 4], [4, 10], [3, 5, 7]] = true := rfl
  cnf_first_gate_ext (vs := [1, 3, 4, 5, 7, 9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_350)) (fg_ext_base (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_350)) (fg_ext_base (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_351)) (fg_ext_base (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_351))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_350)) (fg_ext_base (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_350)) (fg_ext_base (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_351)) (fg_ext_base (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_351))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_350)) (fg_ext_base (fg_km4 hn hn0_1 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_352)) (fg_ext_base (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_351)) (fg_ext_base (fg_km1_d1 hn hr1_1 rfl (le_of_ble rfl) s_COVER_Q3_19_351))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_350)) (fg_ext_base (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_350)) (fg_ext_base (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_351)) (fg_ext_base (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_351))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_350)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_350)) (fg_ext_base (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_351)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_351))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_350)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_350)) (fg_ext_base (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_351)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_351))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_350)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_350)) (fg_ext_base (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_351)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_351))) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_354)) (fg_ext_base (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_354)) (fg_ext_base (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_357)) (fg_ext_base (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_357))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_354)) (fg_ext_base (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_354)) (fg_ext_base (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_357)) (fg_ext_base (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_357))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_354)) (fg_ext_base (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_354)) (fg_ext_base (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_357)) (fg_ext_base (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_357))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_354)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_354)) (fg_ext_base (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_357)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_357))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_354)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_354)) (fg_ext_base (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_357)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_357))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_354)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_354)) (fg_ext_base (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_357)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_357))) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d2 hn hn0_4 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_352)) (fg_ext_base (fg_km4 hn hn0_4 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_352)) (fg_ext_base (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_358)) (fg_ext_base (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_358))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d1 hn hr0_7 rfl (le_of_ble rfl) s_COVER_Q3_19_363)) (fg_km13 (U := [(1, false), (5, true), (7, true), (9, false), (11, true)]) (R := [(5, true), (11, true)]) hn hn1_7 hr0_4 hr1_4 hr1_7 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_363 rfl (le_of_ble rfl) s_COVER_Q3_19_358 rfl (le_of_ble rfl) s_COVER_Q3_19_366 rfl (forall_mem_cons (f1Mem_of_cnf (v := 1) (c := false) hn rfl hr1_1 rfl (le_of_ble rfl) s_COVER_Q3_19_351) (forall_mem_cons (f1Mem_of_cnf (v := 5) (c := true) hn rfl hr0_5 rfl (le_of_ble rfl) s_COVER_Q3_19_352) (forall_mem_cons (f1Mem_of_cnf (v := 7) (c := true) hn rfl hr0_7 rfl (le_of_ble rfl) s_COVER_Q3_19_363) (forall_mem_cons (f1Mem_of_cnf (v := 9) (c := false) hn rfl hr1_9 rfl (le_of_ble rfl) s_COVER_Q3_19_370) (forall_mem_cons (f1Mem_of_cnf (v := 11) (c := true) hn rfl hr0_11 rfl (le_of_ble rfl) s_COVER_Q3_19_374) forall_mem_nil))))) rfl rfl (le_of_ble rfl) s_COVER_Q3_19_15) (fg_ext_base (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_358)) (fg_ext_base (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_358))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d2 hn hn0_4 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_376)) (fg_ext_base (fg_km2_d2 hn hn0_4 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_370)) (fg_ext_base (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_358)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_358))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d2 hn hn0_4 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_378)) (fg_ext_base (fg_km2_d2 hn hn0_4 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_381)) (fg_ext_base (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_358)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_358))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d2 hn hn0_4 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_374)) (fg_ext_base (fg_km4 hn hn0_4 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_374)) (fg_ext_base (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_358)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_358))) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_352)) (fg_ext_base (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_352)) (fg_ext_base (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_363)) (fg_ext_base (fg_km3 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_352))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_352)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_352)) (fg_ext_base (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_376)) (fg_ext_base (fg_km2_d2 hn hn1_5 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_370))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_352)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_352)) (fg_ext_base (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_378)) (fg_ext_base (fg_km2_d2 hn hn1_5 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_381))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_352)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_352)) (fg_ext_base (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_374)) (fg_ext_base (fg_km3 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_352))) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_363)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_363)) (fg_ext_base (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_376)) (fg_ext_base (fg_km2_d2 hn hn1_7 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_370))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_363)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_363)) (fg_ext_base (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_378)) (fg_ext_base (fg_km2_d2 hn hn1_7 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_381))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_363)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_363)) (fg_ext_base (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_374)) (fg_ext_base (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_363))) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_376)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_376)) (fg_ext_base (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_370)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_370))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_376)) (fg_ext_base (fg_km4 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_374)) (fg_ext_base (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_370)) (fg_ext_base (fg_km1_d1 hn hr1_9 rfl (le_of_ble rfl) s_COVER_Q3_19_370))) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_378)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_378)) (fg_ext_base (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_381)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_381))) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_Q3_19_383 : FcLB (evalCNF [[1, 5], [3, 4], [9, 11], [3, 5, 7], [4, 8, 10], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_382

theorem s_COVER_Q3_19_384 : FcLB (evalCNF [[3, 4], [9, 11], [2, 8, 9], [3, 5, 7], [4, 8, 10], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_347

theorem s_COVER_Q3_19_385 : FcLB (evalCNF [[1, 2], [1, 5], [5, 7], [9, 11], [2, 8, 9], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_111

theorem s_COVER_Q3_19_386 : FcLB (evalCNF [[4], [1, 2], [1, 5], [5, 7], [9, 11], [2, 8, 9], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_385

theorem s_COVER_Q3_19_387 : FcLB (evalCNF [[1, 2], [1, 5], [8, 10], [9, 11], [2, 8, 9], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_172

theorem s_COVER_Q3_19_388 : FcLB (evalCNF [[1, 2], [1, 5], [9, 11], [2, 8, 9], [4, 8, 10], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_387

theorem s_COVER_Q3_19_389 : FcLB (evalCNF [[3], [1, 2], [1, 5], [8, 10], [9, 11], [2, 8, 9], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_387

theorem s_COVER_Q3_19_390 : FcLB (evalCNF [[1, 2], [1, 5], [9, 11], [2, 8, 9], [3, 5, 7], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_385

theorem s_COVER_Q3_19_391 : FcLB (evalCNF [[1, 2], [9, 11], [2, 8, 9], [4, 8, 10], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_172

theorem s_COVER_Q3_19_392 : FcLB (evalCNF [[1, 2], [3, 4], [9, 11], [2, 8, 9], [4, 8, 10], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_391

theorem s_COVER_Q3_19_393 : FcLB (evalCNF [[5], [3, 4], [4, 10], [9, 11], [10, 11]]) 6 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_361

theorem s_COVER_Q3_19_394 : FcLB (evalCNF [[2], [5], [3, 4], [4, 10], [9, 11], [10, 11]]) 7 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_393

theorem s_COVER_Q3_19_395 : FcLB (evalCNF [[2, 9], [3, 4], [3, 5], [4, 10], [9, 11], [10, 11]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_362

theorem s_COVER_Q3_19_396 : FcLB (evalCNF [[2, 9], [9, 11], [10, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_397 : FcLB (evalCNF [[1], [2, 9], [9, 11], [10, 11]]) 5 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_396

theorem s_COVER_Q3_19_398 : FcLB (evalCNF [[1, 2], [2, 9], [9, 11], [10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_399 : FcLB (evalCNF [[1, 2], [1, 5], [2, 9], [9, 11], [10, 11]]) 7 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_397 s_COVER_Q3_19_398

theorem s_COVER_Q3_19_400 : FcLB (evalCNF [[1, 2], [1, 5], [2, 9], [4, 10], [9, 11], [10, 11]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_399

theorem s_COVER_Q3_19_401 : FcLB (evalCNF [[1, 2], [1, 5], [2, 9], [3, 5], [9, 11], [10, 11]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_399

theorem s_COVER_Q3_19_402 : FcLB (evalCNF [[3, 4], [4, 10], [10, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_403 : FcLB (evalCNF [[9], [3, 4], [4, 10], [10, 11]]) 5 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_402

theorem s_COVER_Q3_19_404 : FcLB (evalCNF [[2, 9], [3, 4], [4, 10], [9, 11], [10, 11]]) 7 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_403 s_COVER_Q3_19_361

theorem s_COVER_Q3_19_405 : FcLB (evalCNF [[1, 2], [2, 9], [3, 4], [4, 10], [9, 11], [10, 11]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_404

theorem s_COVER_Q3_19_406 : FcLB (evalCNF [[5], [3, 4], [4, 10], [10, 11]]) 5 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_402

theorem s_COVER_Q3_19_407 : FcLB (evalCNF [[1, 5], [3, 4], [3, 5], [4, 10], [10, 11]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_406 s_COVER_Q3_19_6

theorem s_COVER_Q3_19_408 : FcLB (evalCNF [[1, 2], [1, 5], [3, 4], [3, 5], [4, 10], [10, 11]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_407

theorem s_COVER_Q3_19_409 : FcLB (evalCNF [[1, 2], [2, 9], [9, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_410 : FcLB (evalCNF [[5], [1, 2], [2, 9], [9, 11]]) 5 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_409

theorem s_COVER_Q3_19_411 : FcLB (evalCNF [[1, 2], [1, 5], [2, 9], [3, 5], [9, 11]]) 7 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_410 s_COVER_Q3_19_95

theorem s_COVER_Q3_19_412 : FcLB (evalCNF [[1, 2], [1, 5], [2, 9], [3, 4], [3, 5], [9, 11]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_411

theorem s_COVER_Q3_19_413 : FcLB (evalCNF [[3, 4], [3, 5], [4, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_414 : FcLB (evalCNF [[1], [3, 4], [3, 5], [4, 10]]) 5 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_413

theorem s_COVER_Q3_19_415 : FcLB (evalCNF [[1, 5], [3, 4], [3, 5], [4, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_416 : FcLB (evalCNF [[1, 2], [1, 5], [3, 4], [3, 5], [4, 10]]) 7 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_414 s_COVER_Q3_19_415

theorem s_COVER_Q3_19_417 : FcLB (evalCNF [[1, 2], [1, 5], [2, 9], [3, 4], [3, 5], [4, 10]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_416

theorem s_COVER_Q3_19_418 : FcLB (evalCNF [[9], [3, 4], [3, 5], [4, 10], [10, 11]]) 6 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_6

theorem s_COVER_Q3_19_419 : FcLB (evalCNF [[1], [9], [3, 4], [3, 5], [4, 10], [10, 11]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_418

theorem s_COVER_Q3_19_420 : FcLB (evalCNF [[5], [1, 2], [2, 9], [9, 11], [10, 11]]) 6 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_398

theorem s_COVER_Q3_19_421 : FcLB (evalCNF [[4], [5], [1, 2], [2, 9], [9, 11], [10, 11]]) 7 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_420

theorem s_COVER_Q3_19_422 : FcLB (evalCNF [[10], [1, 2], [1, 5], [2, 9], [9, 11]]) 6 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_95

theorem s_COVER_Q3_19_423 : FcLB (evalCNF [[3], [10], [1, 2], [1, 5], [2, 9], [9, 11]]) 7 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_422

theorem s_COVER_Q3_19_424 : FcLB (evalCNF [[2, 9], [4, 10], [9, 11], [10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_425 : FcLB (evalCNF [[3], [2, 9], [4, 10], [9, 11], [10, 11]]) 6 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_424

theorem s_COVER_Q3_19_426 : FcLB (evalCNF [[1], [3], [2, 9], [4, 10], [9, 11], [10, 11]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_425

theorem s_COVER_Q3_19_427 : FcLB (evalCNF [[11], [1, 5], [3, 4], [3, 5], [4, 10]]) 6 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_415

theorem s_COVER_Q3_19_428 : FcLB (evalCNF [[2], [11], [1, 5], [3, 4], [3, 5], [4, 10]]) 7 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_427

theorem s_COVER_Q3_19_429 : FcLB (evalCNF [[1, 2], [1, 5], [2, 9], [3, 5]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_430 : FcLB (evalCNF [[11], [1, 2], [1, 5], [2, 9], [3, 5]]) 6 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_429

theorem s_COVER_Q3_19_431 : FcLB (evalCNF [[4], [11], [1, 2], [1, 5], [2, 9], [3, 5]]) 7 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_430

set_option maxHeartbeats 4000000 in
theorem s_COVER_Q3_19_432 : FcLB (evalCNF [[1, 2], [1, 5], [2, 9], [3, 4], [3, 5], [4, 10], [9, 11], [10, 11]]) 11 :=
  have hn : isNormCNF [[1, 2], [1, 5], [2, 9], [3, 4], [3, 5], [4, 10], [9, 11], [10, 11]] = true := rfl
  have hr0_1 : restrictCNF [[1, 2], [1, 5], [2, 9], [3, 4], [3, 5], [4, 10], [9, 11], [10, 11]] 1 false = [[2], [5], [3, 4], [4, 10], [9, 11], [10, 11]] := rfl
  have hn0_1 : isNormCNF [[2], [5], [3, 4], [4, 10], [9, 11], [10, 11]] = true := rfl
  have hr1_1 : restrictCNF [[1, 2], [1, 5], [2, 9], [3, 4], [3, 5], [4, 10], [9, 11], [10, 11]] 1 true = [[2, 9], [3, 4], [3, 5], [4, 10], [9, 11], [10, 11]] := rfl
  have hr0_2 : restrictCNF [[1, 2], [1, 5], [2, 9], [3, 4], [3, 5], [4, 10], [9, 11], [10, 11]] 2 false = [[1], [9], [3, 4], [3, 5], [4, 10], [10, 11]] := rfl
  have hn0_2 : isNormCNF [[1], [9], [3, 4], [3, 5], [4, 10], [10, 11]] = true := rfl
  have hr1_2 : restrictCNF [[1, 2], [1, 5], [2, 9], [3, 4], [3, 5], [4, 10], [9, 11], [10, 11]] 2 true = [[1, 5], [3, 4], [3, 5], [4, 10], [9, 11], [10, 11]] := rfl
  have hn1_2 : isNormCNF [[1, 5], [3, 4], [3, 5], [4, 10], [9, 11], [10, 11]] = true := rfl
  have hr0_3 : restrictCNF [[1, 2], [1, 5], [2, 9], [3, 4], [3, 5], [4, 10], [9, 11], [10, 11]] 3 false = [[4], [5], [1, 2], [2, 9], [9, 11], [10, 11]] := rfl
  have hn0_3 : isNormCNF [[4], [5], [1, 2], [2, 9], [9, 11], [10, 11]] = true := rfl
  have hr1_3 : restrictCNF [[1, 2], [1, 5], [2, 9], [3, 4], [3, 5], [4, 10], [9, 11], [10, 11]] 3 true = [[1, 2], [1, 5], [2, 9], [4, 10], [9, 11], [10, 11]] := rfl
  have hn1_3 : isNormCNF [[1, 2], [1, 5], [2, 9], [4, 10], [9, 11], [10, 11]] = true := rfl
  have hr0_4 : restrictCNF [[1, 2], [1, 5], [2, 9], [3, 4], [3, 5], [4, 10], [9, 11], [10, 11]] 4 false = [[3], [10], [1, 2], [1, 5], [2, 9], [9, 11]] := rfl
  have hn0_4 : isNormCNF [[3], [10], [1, 2], [1, 5], [2, 9], [9, 11]] = true := rfl
  have hr1_4 : restrictCNF [[1, 2], [1, 5], [2, 9], [3, 4], [3, 5], [4, 10], [9, 11], [10, 11]] 4 true = [[1, 2], [1, 5], [2, 9], [3, 5], [9, 11], [10, 11]] := rfl
  have hn1_4 : isNormCNF [[1, 2], [1, 5], [2, 9], [3, 5], [9, 11], [10, 11]] = true := rfl
  have hr0_5 : restrictCNF [[1, 2], [1, 5], [2, 9], [3, 4], [3, 5], [4, 10], [9, 11], [10, 11]] 5 false = [[1], [3], [2, 9], [4, 10], [9, 11], [10, 11]] := rfl
  have hn0_5 : isNormCNF [[1], [3], [2, 9], [4, 10], [9, 11], [10, 11]] = true := rfl
  have hr1_5 : restrictCNF [[1, 2], [1, 5], [2, 9], [3, 4], [3, 5], [4, 10], [9, 11], [10, 11]] 5 true = [[1, 2], [2, 9], [3, 4], [4, 10], [9, 11], [10, 11]] := rfl
  have hn1_5 : isNormCNF [[1, 2], [2, 9], [3, 4], [4, 10], [9, 11], [10, 11]] = true := rfl
  have hr0_9 : restrictCNF [[1, 2], [1, 5], [2, 9], [3, 4], [3, 5], [4, 10], [9, 11], [10, 11]] 9 false = [[2], [11], [1, 5], [3, 4], [3, 5], [4, 10]] := rfl
  have hn0_9 : isNormCNF [[2], [11], [1, 5], [3, 4], [3, 5], [4, 10]] = true := rfl
  have hr1_9 : restrictCNF [[1, 2], [1, 5], [2, 9], [3, 4], [3, 5], [4, 10], [9, 11], [10, 11]] 9 true = [[1, 2], [1, 5], [3, 4], [3, 5], [4, 10], [10, 11]] := rfl
  have hn1_9 : isNormCNF [[1, 2], [1, 5], [3, 4], [3, 5], [4, 10], [10, 11]] = true := rfl
  have hr0_10 : restrictCNF [[1, 2], [1, 5], [2, 9], [3, 4], [3, 5], [4, 10], [9, 11], [10, 11]] 10 false = [[4], [11], [1, 2], [1, 5], [2, 9], [3, 5]] := rfl
  have hn0_10 : isNormCNF [[4], [11], [1, 2], [1, 5], [2, 9], [3, 5]] = true := rfl
  have hr1_10 : restrictCNF [[1, 2], [1, 5], [2, 9], [3, 4], [3, 5], [4, 10], [9, 11], [10, 11]] 10 true = [[1, 2], [1, 5], [2, 9], [3, 4], [3, 5], [9, 11]] := rfl
  have hn1_10 : isNormCNF [[1, 2], [1, 5], [2, 9], [3, 4], [3, 5], [9, 11]] = true := rfl
  have hr0_11 : restrictCNF [[1, 2], [1, 5], [2, 9], [3, 4], [3, 5], [4, 10], [9, 11], [10, 11]] 11 false = [[9], [10], [1, 2], [1, 5], [3, 4], [3, 5]] := rfl
  have hn0_11 : isNormCNF [[9], [10], [1, 2], [1, 5], [3, 4], [3, 5]] = true := rfl
  have hr1_11 : restrictCNF [[1, 2], [1, 5], [2, 9], [3, 4], [3, 5], [4, 10], [9, 11], [10, 11]] 11 true = [[1, 2], [1, 5], [2, 9], [3, 4], [3, 5], [4, 10]] := rfl
  have hn1_11 : isNormCNF [[1, 2], [1, 5], [2, 9], [3, 4], [3, 5], [4, 10]] = true := rfl
  cnf_first_gate (vs := [1, 2, 3, 4, 5, 9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_2 hr0_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_394 rfl (le_of_ble rfl) s_COVER_Q3_19_395) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_363) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_395) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_395)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_394 rfl (le_of_ble rfl) s_COVER_Q3_19_395) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_400) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_395) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_395)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_394 rfl (le_of_ble rfl) s_COVER_Q3_19_395) (fg_km2_d2 hn hn0_1 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_401) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_395) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_395)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_394 rfl (le_of_ble rfl) s_COVER_Q3_19_395) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_405) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_395) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_395)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_394 rfl (le_of_ble rfl) s_COVER_Q3_19_395) (fg_km2_d2 hn hn0_1 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_408) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_395) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_395)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_394 rfl (le_of_ble rfl) s_COVER_Q3_19_395) (fg_km2_d2 hn hn0_1 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_412) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_395) (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_395)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_394 rfl (le_of_ble rfl) s_COVER_Q3_19_395) (fg_km2_d2 hn hn0_1 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_417) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_395) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_395)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_419 rfl (le_of_ble rfl) s_COVER_Q3_19_363) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_400) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_363) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_363)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_419 rfl (le_of_ble rfl) s_COVER_Q3_19_363) (fg_km2_d2 hn hn0_2 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_401) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_363) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_363)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_419 rfl (le_of_ble rfl) s_COVER_Q3_19_363) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_405) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_363) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_363)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_419 rfl (le_of_ble rfl) s_COVER_Q3_19_363) (fg_km2_d2 hn hn0_2 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_408) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_363) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_363)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_2 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_419 rfl (le_of_ble rfl) s_COVER_Q3_19_363) (fg_km2_d2 hn hn0_2 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_412) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_363) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_363)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_2 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_419 rfl (le_of_ble rfl) s_COVER_Q3_19_363) (fg_km2_d2 hn hn0_2 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_417) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_363) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_363)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_421 rfl (le_of_ble rfl) s_COVER_Q3_19_400) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_401) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_400) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_400)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_421 rfl (le_of_ble rfl) s_COVER_Q3_19_400) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_405) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_400) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_400)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_421 rfl (le_of_ble rfl) s_COVER_Q3_19_400) (fg_km2_d2 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_408) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_400) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_400)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_421 rfl (le_of_ble rfl) s_COVER_Q3_19_400) (fg_km2_d2 hn hn0_3 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_412) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_400) (fg_km1_d2 hn hn1_10 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_400)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_3 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_421 rfl (le_of_ble rfl) s_COVER_Q3_19_400) (fg_km2_d2 hn hn0_3 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_417) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_400) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_400)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_423 rfl (le_of_ble rfl) s_COVER_Q3_19_401) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_405) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_401) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_401)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_423 rfl (le_of_ble rfl) s_COVER_Q3_19_401) (fg_km2_d2 hn hn0_4 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_408) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_401) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_401)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_4 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_423 rfl (le_of_ble rfl) s_COVER_Q3_19_401) (fg_km2_d2 hn hn0_4 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_412) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_401) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_401)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_423 rfl (le_of_ble rfl) s_COVER_Q3_19_401) (fg_km2_d2 hn hn0_4 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_417) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_401) (fg_km1_d2 hn hn1_11 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_401)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_426 rfl (le_of_ble rfl) s_COVER_Q3_19_405) (fg_km2_d2 hn hn0_5 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_408) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_405) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_405)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_426 rfl (le_of_ble rfl) s_COVER_Q3_19_405) (fg_km2_d2 hn hn0_5 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_412) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_405) (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_405)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_426 rfl (le_of_ble rfl) s_COVER_Q3_19_405) (fg_km2_d2 hn hn0_5 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_417) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_405) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_405)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_428 rfl (le_of_ble rfl) s_COVER_Q3_19_408) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_412) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_408) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_408)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_428 rfl (le_of_ble rfl) s_COVER_Q3_19_408) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_417) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_408) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_408)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_431 rfl (le_of_ble rfl) s_COVER_Q3_19_412) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_417) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_412) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_412)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_Q3_19_433 : FcLB (evalCNF [[1, 2], [1, 5], [3, 4], [3, 5], [9, 11], [10, 11], [2, 8, 9], [4, 8, 10]]) 12 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_432

theorem s_COVER_Q3_19_434 : FcLB (evalCNF [[1, 2], [1, 5], [2, 9], [3, 4], [4, 10], [9, 11], [3, 5, 7], [7, 10, 11]]) 12 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_432

theorem s_COVER_Q3_19_435 : FcLB (evalCNF [[3, 4], [4, 8]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_19_436 : FcLB (evalCNF [[5], [3, 4], [4, 8]]) 3 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_435

theorem s_COVER_Q3_19_437 : FcLB (evalCNF [[2], [5], [3, 4], [4, 8]]) 4 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_436

theorem s_COVER_Q3_19_438 : FcLB (evalCNF [[2, 8], [3, 4], [3, 5], [4, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_439 : FcLB (evalCNF [[1, 5], [3, 4], [3, 5], [4, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_440 : FcLB (evalCNF [[1, 2], [1, 5], [2, 8], [4, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_441 : FcLB (evalCNF [[1, 2], [1, 5], [2, 8], [3, 5]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_442 : FcLB (evalCNF [[1, 2], [2, 8], [3, 4], [4, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_443 : FcLB (evalCNF [[1, 2], [1, 5], [3, 4], [3, 5]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_444 : FcLB (evalCNF [[3, 4], [3, 5]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_19_445 : FcLB (evalCNF [[8], [3, 4], [3, 5]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_444

theorem s_COVER_Q3_19_446 : FcLB (evalCNF [[1], [8], [3, 4], [3, 5]]) 4 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_445

theorem s_COVER_Q3_19_447 : FcLB (evalCNF [[1, 2], [2, 8]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_19_448 : FcLB (evalCNF [[5], [1, 2], [2, 8]]) 3 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_447

theorem s_COVER_Q3_19_449 : FcLB (evalCNF [[4], [5], [1, 2], [2, 8]]) 4 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_448

theorem s_COVER_Q3_19_450 : FcLB (evalCNF [[1, 2], [1, 5]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_19_451 : FcLB (evalCNF [[8], [1, 2], [1, 5]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_450

theorem s_COVER_Q3_19_452 : FcLB (evalCNF [[3], [8], [1, 2], [1, 5]]) 4 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_451

theorem s_COVER_Q3_19_453 : FcLB (evalCNF [[2, 8], [4, 8]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_19_454 : FcLB (evalCNF [[3], [2, 8], [4, 8]]) 3 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_453

theorem s_COVER_Q3_19_455 : FcLB (evalCNF [[1], [3], [2, 8], [4, 8]]) 4 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_454

theorem s_COVER_Q3_19_456 : FcLB (evalCNF [[1, 2], [1, 5], [2, 8], [3, 4], [3, 5], [4, 8]]) 8 :=
  have hn : isNormCNF [[1, 2], [1, 5], [2, 8], [3, 4], [3, 5], [4, 8]] = true := rfl
  have hr0_1 : restrictCNF [[1, 2], [1, 5], [2, 8], [3, 4], [3, 5], [4, 8]] 1 false = [[2], [5], [3, 4], [4, 8]] := rfl
  have hn0_1 : isNormCNF [[2], [5], [3, 4], [4, 8]] = true := rfl
  have hr1_1 : restrictCNF [[1, 2], [1, 5], [2, 8], [3, 4], [3, 5], [4, 8]] 1 true = [[2, 8], [3, 4], [3, 5], [4, 8]] := rfl
  have hr0_2 : restrictCNF [[1, 2], [1, 5], [2, 8], [3, 4], [3, 5], [4, 8]] 2 false = [[1], [8], [3, 4], [3, 5]] := rfl
  have hn0_2 : isNormCNF [[1], [8], [3, 4], [3, 5]] = true := rfl
  have hr1_2 : restrictCNF [[1, 2], [1, 5], [2, 8], [3, 4], [3, 5], [4, 8]] 2 true = [[1, 5], [3, 4], [3, 5], [4, 8]] := rfl
  have hn1_2 : isNormCNF [[1, 5], [3, 4], [3, 5], [4, 8]] = true := rfl
  have hr0_3 : restrictCNF [[1, 2], [1, 5], [2, 8], [3, 4], [3, 5], [4, 8]] 3 false = [[4], [5], [1, 2], [2, 8]] := rfl
  have hn0_3 : isNormCNF [[4], [5], [1, 2], [2, 8]] = true := rfl
  have hr1_3 : restrictCNF [[1, 2], [1, 5], [2, 8], [3, 4], [3, 5], [4, 8]] 3 true = [[1, 2], [1, 5], [2, 8], [4, 8]] := rfl
  have hn1_3 : isNormCNF [[1, 2], [1, 5], [2, 8], [4, 8]] = true := rfl
  have hr0_4 : restrictCNF [[1, 2], [1, 5], [2, 8], [3, 4], [3, 5], [4, 8]] 4 false = [[3], [8], [1, 2], [1, 5]] := rfl
  have hn0_4 : isNormCNF [[3], [8], [1, 2], [1, 5]] = true := rfl
  have hr1_4 : restrictCNF [[1, 2], [1, 5], [2, 8], [3, 4], [3, 5], [4, 8]] 4 true = [[1, 2], [1, 5], [2, 8], [3, 5]] := rfl
  have hn1_4 : isNormCNF [[1, 2], [1, 5], [2, 8], [3, 5]] = true := rfl
  have hr0_5 : restrictCNF [[1, 2], [1, 5], [2, 8], [3, 4], [3, 5], [4, 8]] 5 false = [[1], [3], [2, 8], [4, 8]] := rfl
  have hn0_5 : isNormCNF [[1], [3], [2, 8], [4, 8]] = true := rfl
  have hr1_5 : restrictCNF [[1, 2], [1, 5], [2, 8], [3, 4], [3, 5], [4, 8]] 5 true = [[1, 2], [2, 8], [3, 4], [4, 8]] := rfl
  have hn1_5 : isNormCNF [[1, 2], [2, 8], [3, 4], [4, 8]] = true := rfl
  have hr0_8 : restrictCNF [[1, 2], [1, 5], [2, 8], [3, 4], [3, 5], [4, 8]] 8 false = [[2], [4], [1, 5], [3, 5]] := rfl
  have hn0_8 : isNormCNF [[2], [4], [1, 5], [3, 5]] = true := rfl
  have hr1_8 : restrictCNF [[1, 2], [1, 5], [2, 8], [3, 4], [3, 5], [4, 8]] 8 true = [[1, 2], [1, 5], [3, 4], [3, 5]] := rfl
  have hn1_8 : isNormCNF [[1, 2], [1, 5], [3, 4], [3, 5]] = true := rfl
  cnf_first_gate (vs := [1, 2, 3, 4, 5, 8]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_2 hr0_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_437 rfl (le_of_ble rfl) s_COVER_Q3_19_438) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_439) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_438) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_438)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_437 rfl (le_of_ble rfl) s_COVER_Q3_19_438) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_440) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_438) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_438)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_437 rfl (le_of_ble rfl) s_COVER_Q3_19_438) (fg_km2_d2 hn hn0_1 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_441) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_438) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_438)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_437 rfl (le_of_ble rfl) s_COVER_Q3_19_438) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_442) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_438) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_438)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_437 rfl (le_of_ble rfl) s_COVER_Q3_19_438) (fg_km2_d2 hn hn0_1 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_443) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_438) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_438)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_446 rfl (le_of_ble rfl) s_COVER_Q3_19_439) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_440) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_439) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_439)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_446 rfl (le_of_ble rfl) s_COVER_Q3_19_439) (fg_km2_d2 hn hn0_2 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_441) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_439) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_439)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_446 rfl (le_of_ble rfl) s_COVER_Q3_19_439) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_442) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_439) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_439)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_446 rfl (le_of_ble rfl) s_COVER_Q3_19_439) (fg_km2_d2 hn hn0_2 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_443) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_439) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_439)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_449 rfl (le_of_ble rfl) s_COVER_Q3_19_440) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_441) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_440) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_440)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_449 rfl (le_of_ble rfl) s_COVER_Q3_19_440) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_442) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_440) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_440)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_449 rfl (le_of_ble rfl) s_COVER_Q3_19_440) (fg_km2_d2 hn hn0_3 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_443) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_440) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_440)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_452 rfl (le_of_ble rfl) s_COVER_Q3_19_441) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_442) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_441) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_441)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_452 rfl (le_of_ble rfl) s_COVER_Q3_19_441) (fg_km2_d2 hn hn0_4 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_443) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_441) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_441)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_455 rfl (le_of_ble rfl) s_COVER_Q3_19_442) (fg_km2_d2 hn hn0_5 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_443) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_442) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_442)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_COVER_Q3_19_457 : FcLB (evalCNF [[1, 2], [1, 5], [2, 8], [3, 4], [3, 5], [4, 8, 10]]) 9 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_456

theorem s_COVER_Q3_19_458 : FcLB (evalCNF [[1, 2], [1, 5], [2, 8], [3, 4], [3, 5, 7], [4, 8, 10]]) 10 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_457

theorem s_COVER_Q3_19_459 : FcLB (evalCNF [[11], [1, 2], [1, 5], [2, 8], [3, 4], [3, 5, 7], [4, 8, 10]]) 11 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_458

theorem s_COVER_Q3_19_460 : FcLB (evalCNF [[3, 4], [7, 10], [3, 5, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_461 : FcLB (evalCNF [[1, 5], [7, 10], [3, 5, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_462 : FcLB (evalCNF [[7]]) 0 :=
  cnf_triv [[7]]

theorem s_COVER_Q3_19_463 : FcLB (evalCNF [[7, 10]]) 1 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_462

theorem s_COVER_Q3_19_464 : FcLB (evalCNF [[3], [7, 10]]) 2 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_463

theorem s_COVER_Q3_19_465 : FcLB (evalCNF [[3, 4], [7, 10]]) 3 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_464

theorem s_COVER_Q3_19_466 : FcLB (evalCNF [[5], [3, 4], [7, 10]]) 4 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_465

theorem s_COVER_Q3_19_467 : FcLB (evalCNF [[1], [7, 10]]) 2 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_463

theorem s_COVER_Q3_19_468 : FcLB (evalCNF [[1, 5], [7, 10]]) 3 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_467

theorem s_COVER_Q3_19_469 : FcLB (evalCNF [[3], [1, 5], [7, 10]]) 4 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_468

theorem s_COVER_Q3_19_470 : FcLB (evalCNF [[5], [7, 10]]) 2 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_463

theorem s_COVER_Q3_19_471 : FcLB (evalCNF [[3], [5], [7, 10]]) 3 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_470

theorem s_COVER_Q3_19_472 : FcLB (evalCNF [[1, 5], [3, 4], [7, 10], [3, 5, 7]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 4) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_19_460 s_COVER_Q3_19_461 s_COVER_Q3_19_466 s_COVER_Q3_19_469 s_COVER_Q3_19_471

theorem s_COVER_Q3_19_473 : FcLB (evalCNF [[1, 5], [3, 4], [7, 10], [3, 5, 7], [4, 8, 10]]) 9 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_373 s_COVER_Q3_19_472

theorem s_COVER_Q3_19_474 : FcLB (evalCNF [[1, 5], [3, 4], [3, 5, 7], [4, 8, 10], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_473

theorem s_COVER_Q3_19_475 : FcLB (evalCNF [[1, 2], [1, 5], [3, 4], [3, 5, 7], [4, 8, 10], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_474

theorem s_COVER_Q3_19_476 : FcLB (evalCNF [[3, 4], [4, 8], [7, 11], [8, 9], [9, 11], [3, 5, 7]]) 9 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_65

theorem s_COVER_Q3_19_477 : FcLB (evalCNF [[1], [3, 4], [4, 8], [7, 11], [8, 9], [9, 11], [3, 5, 7]]) 10 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_476

theorem s_COVER_Q3_19_478 : FcLB (evalCNF [[1, 2], [1, 5], [2, 9], [7, 11], [9, 11], [3, 5, 7]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_110

theorem s_COVER_Q3_19_479 : FcLB (evalCNF [[4], [1, 2], [1, 5], [2, 9], [7, 11], [9, 11], [3, 5, 7]]) 10 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_478

theorem s_COVER_Q3_19_480 : FcLB (evalCNF [[3, 7], [7, 11], [9, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_481 : FcLB (evalCNF [[4], [3, 7], [7, 11], [9, 11]]) 5 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_480

theorem s_COVER_Q3_19_482 : FcLB (evalCNF [[3, 4], [3, 7], [4, 8], [7, 11], [9, 11]]) 7 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_481 s_COVER_Q3_19_50

theorem s_COVER_Q3_19_483 : FcLB (evalCNF [[3, 4], [4, 8], [7, 11], [9, 11], [3, 5, 7]]) 8 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_482

theorem s_COVER_Q3_19_484 : FcLB (evalCNF [[1, 5], [3, 4], [4, 8], [7, 11], [9, 11], [3, 5, 7]]) 9 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_483

theorem s_COVER_Q3_19_485 : FcLB (evalCNF [[1, 5], [7, 11], [3, 5, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_486 : FcLB (evalCNF [[1], [7, 11]]) 2 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_31

theorem s_COVER_Q3_19_487 : FcLB (evalCNF [[1, 5], [7, 11]]) 3 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_486

theorem s_COVER_Q3_19_488 : FcLB (evalCNF [[3], [1, 5], [7, 11]]) 4 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_487

theorem s_COVER_Q3_19_489 : FcLB (evalCNF [[1, 5], [3, 4], [7, 11], [3, 5, 7]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 4) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_19_29 s_COVER_Q3_19_485 s_COVER_Q3_19_37 s_COVER_Q3_19_488 s_COVER_Q3_19_38

theorem s_COVER_Q3_19_490 : FcLB (evalCNF [[1, 5], [3, 4], [7, 11], [9, 11], [3, 5, 7]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_489

theorem s_COVER_Q3_19_491 : FcLB (evalCNF [[1, 2], [1, 5], [3, 4], [7, 11], [9, 11], [3, 5, 7]]) 9 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_490

theorem s_COVER_Q3_19_492 : FcLB (evalCNF [[1, 2], [1, 5], [3, 4], [4, 8], [7, 11], [9, 11], [2, 8, 9], [3, 5, 7]]) 12 :=
  cnf_f1_pair_cc (v1 := 2) (v2 := 8) (a1 := true) (a2 := true)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_19_477 s_COVER_Q3_19_479 s_COVER_Q3_19_484 s_COVER_Q3_19_491 s_COVER_Q3_19_490

theorem s_COVER_Q3_19_493 : FcLB (evalCNF [[1, 2], [1, 5], [3, 4], [7, 10], [3, 5, 7], [4, 8, 10]]) 10 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_473

theorem s_COVER_Q3_19_494 : FcLB (evalCNF [[9], [1, 2], [1, 5], [3, 4], [7, 10], [3, 5, 7], [4, 8, 10]]) 11 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_493

theorem s_COVER_Q3_19_495 : FcLB (evalCNF [[1, 2], [1, 5], [3, 4], [3, 5], [2, 8, 9], [4, 8, 10]]) 10 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_457

theorem s_COVER_Q3_19_496 : FcLB (evalCNF [[1, 2], [1, 5], [3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10]]) 11 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_495

set_option maxHeartbeats 4000000 in
theorem s_COVER_Q3_19_497 : FcLB (evalCNF [[1, 2], [1, 5], [3, 4], [9, 11], [2, 8, 9], [3, 5, 7], [4, 8, 10], [7, 10, 11]]) 14 :=
  have hn : isNormCNF [[1, 2], [1, 5], [3, 4], [9, 11], [2, 8, 9], [3, 5, 7], [4, 8, 10], [7, 10, 11]] = true := rfl
  have hr0_1 : restrictCNF [[1, 2], [1, 5], [3, 4], [9, 11], [2, 8, 9], [3, 5, 7], [4, 8, 10], [7, 10, 11]] 1 false = [[2], [5], [3, 4], [9, 11], [4, 8, 10], [7, 10, 11]] := rfl
  have hn0_1 : isNormCNF [[2], [5], [3, 4], [9, 11], [4, 8, 10], [7, 10, 11]] = true := rfl
  have hr1_1 : restrictCNF [[1, 2], [1, 5], [3, 4], [9, 11], [2, 8, 9], [3, 5, 7], [4, 8, 10], [7, 10, 11]] 1 true = [[3, 4], [9, 11], [2, 8, 9], [3, 5, 7], [4, 8, 10], [7, 10, 11]] := rfl
  have hr0_2 : restrictCNF [[1, 2], [1, 5], [3, 4], [9, 11], [2, 8, 9], [3, 5, 7], [4, 8, 10], [7, 10, 11]] 2 false = [[1], [3, 4], [8, 9], [9, 11], [3, 5, 7], [4, 8, 10], [7, 10, 11]] := rfl
  have hn0_2 : isNormCNF [[1], [3, 4], [8, 9], [9, 11], [3, 5, 7], [4, 8, 10], [7, 10, 11]] = true := rfl
  have hr1_2 : restrictCNF [[1, 2], [1, 5], [3, 4], [9, 11], [2, 8, 9], [3, 5, 7], [4, 8, 10], [7, 10, 11]] 2 true = [[1, 5], [3, 4], [9, 11], [3, 5, 7], [4, 8, 10], [7, 10, 11]] := rfl
  have hn1_2 : isNormCNF [[1, 5], [3, 4], [9, 11], [3, 5, 7], [4, 8, 10], [7, 10, 11]] = true := rfl
  have hr0_3 : restrictCNF [[1, 2], [1, 5], [3, 4], [9, 11], [2, 8, 9], [3, 5, 7], [4, 8, 10], [7, 10, 11]] 3 false = [[4], [1, 2], [1, 5], [5, 7], [9, 11], [2, 8, 9], [7, 10, 11]] := rfl
  have hn0_3 : isNormCNF [[4], [1, 2], [1, 5], [5, 7], [9, 11], [2, 8, 9], [7, 10, 11]] = true := rfl
  have hr1_3 : restrictCNF [[1, 2], [1, 5], [3, 4], [9, 11], [2, 8, 9], [3, 5, 7], [4, 8, 10], [7, 10, 11]] 3 true = [[1, 2], [1, 5], [9, 11], [2, 8, 9], [4, 8, 10], [7, 10, 11]] := rfl
  have hn1_3 : isNormCNF [[1, 2], [1, 5], [9, 11], [2, 8, 9], [4, 8, 10], [7, 10, 11]] = true := rfl
  have hr0_4 : restrictCNF [[1, 2], [1, 5], [3, 4], [9, 11], [2, 8, 9], [3, 5, 7], [4, 8, 10], [7, 10, 11]] 4 false = [[3], [1, 2], [1, 5], [8, 10], [9, 11], [2, 8, 9], [7, 10, 11]] := rfl
  have hn0_4 : isNormCNF [[3], [1, 2], [1, 5], [8, 10], [9, 11], [2, 8, 9], [7, 10, 11]] = true := rfl
  have hr1_4 : restrictCNF [[1, 2], [1, 5], [3, 4], [9, 11], [2, 8, 9], [3, 5, 7], [4, 8, 10], [7, 10, 11]] 4 true = [[1, 2], [1, 5], [9, 11], [2, 8, 9], [3, 5, 7], [7, 10, 11]] := rfl
  have hn1_4 : isNormCNF [[1, 2], [1, 5], [9, 11], [2, 8, 9], [3, 5, 7], [7, 10, 11]] = true := rfl
  have hr0_5 : restrictCNF [[1, 2], [1, 5], [3, 4], [9, 11], [2, 8, 9], [3, 5, 7], [4, 8, 10], [7, 10, 11]] 5 false = [[1], [3, 4], [3, 7], [9, 11], [2, 8, 9], [4, 8, 10], [7, 10, 11]] := rfl
  have hn0_5 : isNormCNF [[1], [3, 4], [3, 7], [9, 11], [2, 8, 9], [4, 8, 10], [7, 10, 11]] = true := rfl
  have hr1_5 : restrictCNF [[1, 2], [1, 5], [3, 4], [9, 11], [2, 8, 9], [3, 5, 7], [4, 8, 10], [7, 10, 11]] 5 true = [[1, 2], [3, 4], [9, 11], [2, 8, 9], [4, 8, 10], [7, 10, 11]] := rfl
  have hn1_5 : isNormCNF [[1, 2], [3, 4], [9, 11], [2, 8, 9], [4, 8, 10], [7, 10, 11]] = true := rfl
  have hr0_7 : restrictCNF [[1, 2], [1, 5], [3, 4], [9, 11], [2, 8, 9], [3, 5, 7], [4, 8, 10], [7, 10, 11]] 7 false = [[1, 2], [1, 5], [3, 4], [3, 5], [9, 11], [10, 11], [2, 8, 9], [4, 8, 10]] := rfl
  have hn0_7 : isNormCNF [[1, 2], [1, 5], [3, 4], [3, 5], [9, 11], [10, 11], [2, 8, 9], [4, 8, 10]] = true := rfl
  have hr1_7 : restrictCNF [[1, 2], [1, 5], [3, 4], [9, 11], [2, 8, 9], [3, 5, 7], [4, 8, 10], [7, 10, 11]] 7 true = [[1, 2], [1, 5], [3, 4], [9, 11], [2, 8, 9], [4, 8, 10]] := rfl
  have hn1_7 : isNormCNF [[1, 2], [1, 5], [3, 4], [9, 11], [2, 8, 9], [4, 8, 10]] = true := rfl
  have hr0_8 : restrictCNF [[1, 2], [1, 5], [3, 4], [9, 11], [2, 8, 9], [3, 5, 7], [4, 8, 10], [7, 10, 11]] 8 false = [[1, 2], [1, 5], [2, 9], [3, 4], [4, 10], [9, 11], [3, 5, 7], [7, 10, 11]] := rfl
  have hn0_8 : isNormCNF [[1, 2], [1, 5], [2, 9], [3, 4], [4, 10], [9, 11], [3, 5, 7], [7, 10, 11]] = true := rfl
  have hr1_8 : restrictCNF [[1, 2], [1, 5], [3, 4], [9, 11], [2, 8, 9], [3, 5, 7], [4, 8, 10], [7, 10, 11]] 8 true = [[1, 2], [1, 5], [3, 4], [9, 11], [3, 5, 7], [7, 10, 11]] := rfl
  have hn1_8 : isNormCNF [[1, 2], [1, 5], [3, 4], [9, 11], [3, 5, 7], [7, 10, 11]] = true := rfl
  have hr0_9 : restrictCNF [[1, 2], [1, 5], [3, 4], [9, 11], [2, 8, 9], [3, 5, 7], [4, 8, 10], [7, 10, 11]] 9 false = [[11], [1, 2], [1, 5], [2, 8], [3, 4], [3, 5, 7], [4, 8, 10]] := rfl
  have hn0_9 : isNormCNF [[11], [1, 2], [1, 5], [2, 8], [3, 4], [3, 5, 7], [4, 8, 10]] = true := rfl
  have hr1_9 : restrictCNF [[1, 2], [1, 5], [3, 4], [9, 11], [2, 8, 9], [3, 5, 7], [4, 8, 10], [7, 10, 11]] 9 true = [[1, 2], [1, 5], [3, 4], [3, 5, 7], [4, 8, 10], [7, 10, 11]] := rfl
  have hn1_9 : isNormCNF [[1, 2], [1, 5], [3, 4], [3, 5, 7], [4, 8, 10], [7, 10, 11]] = true := rfl
  have hr0_10 : restrictCNF [[1, 2], [1, 5], [3, 4], [9, 11], [2, 8, 9], [3, 5, 7], [4, 8, 10], [7, 10, 11]] 10 false = [[1, 2], [1, 5], [3, 4], [4, 8], [7, 11], [9, 11], [2, 8, 9], [3, 5, 7]] := rfl
  have hn0_10 : isNormCNF [[1, 2], [1, 5], [3, 4], [4, 8], [7, 11], [9, 11], [2, 8, 9], [3, 5, 7]] = true := rfl
  have hr1_10 : restrictCNF [[1, 2], [1, 5], [3, 4], [9, 11], [2, 8, 9], [3, 5, 7], [4, 8, 10], [7, 10, 11]] 10 true = [[1, 2], [1, 5], [3, 4], [9, 11], [2, 8, 9], [3, 5, 7]] := rfl
  have hn1_10 : isNormCNF [[1, 2], [1, 5], [3, 4], [9, 11], [2, 8, 9], [3, 5, 7]] = true := rfl
  have hr0_11 : restrictCNF [[1, 2], [1, 5], [3, 4], [9, 11], [2, 8, 9], [3, 5, 7], [4, 8, 10], [7, 10, 11]] 11 false = [[9], [1, 2], [1, 5], [3, 4], [7, 10], [3, 5, 7], [4, 8, 10]] := rfl
  have hn0_11 : isNormCNF [[9], [1, 2], [1, 5], [3, 4], [7, 10], [3, 5, 7], [4, 8, 10]] = true := rfl
  have hr1_11 : restrictCNF [[1, 2], [1, 5], [3, 4], [9, 11], [2, 8, 9], [3, 5, 7], [4, 8, 10], [7, 10, 11]] 11 true = [[1, 2], [1, 5], [3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10]] := rfl
  have hn1_11 : isNormCNF [[1, 2], [1, 5], [3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10]] = true := rfl
  cnf_first_gate (vs := [1, 2, 3, 4, 5, 7, 8, 9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_348) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_383) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_384) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_384)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_386) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_388) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_384) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_384)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_389) (fg_km2_d2 hn hn0_1 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_390) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_384) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_384)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_206) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_392) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_384) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_384)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_433) (fg_km4 hn hn0_1 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_433) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_384) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_384)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_434) (fg_km4 hn hn0_1 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_434) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_384) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_384)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_459) (fg_km2_d2 hn hn0_1 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_475) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_384) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_384)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_492) (fg_km4 hn hn0_1 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_492) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_384) (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_384)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_494) (fg_km2_d2 hn hn0_1 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_496) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_384) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_384)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_348) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_348) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_383) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_383)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_348) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_348) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_383) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_383)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_348) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_348) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_383) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_383)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_348) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_348) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_383) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_383)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_348) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_348) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_383) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_383)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_348) (fg_km1_d2 hn hn1_9 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_348) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_383) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_383)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_348) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_348) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_383) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_383)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_348) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_348) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_383) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_383)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_386) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_386) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_388) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_388)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_386) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_386) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_388) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_388)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_386) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_386) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_388) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_388)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_386) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_386) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_388) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_388)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_386) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_386) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_388) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_388)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_386) (fg_km1_d2 hn hn1_10 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_386) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_388) (fg_km1_d2 hn hn1_10 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_388)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_386) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_386) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_388) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_388)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_389) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_389) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_390) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_390)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_389) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_389) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_390) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_390)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_389) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_389) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_390) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_390)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_389) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_389) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_390) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_390)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_389) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_389) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_390) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_390)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_389) (fg_km1_d2 hn hn1_11 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_389) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_390) (fg_km1_d2 hn hn1_11 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_390)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_206) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_206) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_392) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_392)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_206) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_206) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_392) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_392)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_206) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_206) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_392) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_392)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_206) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_206) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_392) (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_392)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_206) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_206) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_392) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_392)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_433) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_433) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_434) (fg_km3 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_433)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_433) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_433) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_459) (fg_km2_d2 hn hn1_7 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_475)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_433) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_433) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_492) (fg_km3 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_433)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_433) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_433) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_494) (fg_km2_d2 hn hn1_7 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_496)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_434) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_434) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_459) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_475)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_434) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_434) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_492) (fg_km3 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_434)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_434) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_434) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_494) (fg_km2_d2 hn hn1_8 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_496)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_459) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_459) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_475) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_475)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_459) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_459) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_475) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_475)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_492) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_492) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_494) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_496)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_Q3_19_498 : FcLB (evalCNF [[3, 4], [3, 5], [5, 6], [10, 11], [4, 8, 10], [6, 9, 11]]) 10 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_22

theorem s_COVER_Q3_19_499 : FcLB (evalCNF [[2], [3, 4], [3, 5], [5, 6], [10, 11], [4, 8, 10], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_498

end FcKernel.Certs
