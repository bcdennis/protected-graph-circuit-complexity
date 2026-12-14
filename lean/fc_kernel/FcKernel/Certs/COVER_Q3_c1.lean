import FcKernel.CertHelpers
import FcKernel.Certs.COVER_Q3_c0

namespace FcKernel.Certs

theorem s_COVER_Q3_250 : FcLB (evalCNF [[1, 2], [1, 5], [9, 11], [2, 8, 9], [4, 8, 10], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_249

theorem s_COVER_Q3_251 : FcLB (evalCNF [[3], [1, 2], [1, 5], [8, 10], [9, 11], [2, 8, 9], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_249

theorem s_COVER_Q3_252 : FcLB (evalCNF [[1, 2], [1, 5], [9, 11], [2, 8, 9], [3, 5, 7], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_247

theorem s_COVER_Q3_253 : FcLB (evalCNF [[3, 4], [3, 7], [9, 11], [2, 8, 9], [4, 8, 10], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_66

theorem s_COVER_Q3_254 : FcLB (evalCNF [[1], [3, 4], [3, 7], [9, 11], [2, 8, 9], [4, 8, 10], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_253

theorem s_COVER_Q3_255 : FcLB (evalCNF [[1, 2], [9, 11], [2, 8, 9], [4, 8, 10], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_172

theorem s_COVER_Q3_256 : FcLB (evalCNF [[1, 2], [3, 4], [9, 11], [2, 8, 9], [4, 8, 10], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_255

theorem s_COVER_Q3_257 : FcLB (evalCNF [[3, 4], [4, 10], [9, 11], [10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_258 : FcLB (evalCNF [[5], [3, 4], [4, 10], [9, 11], [10, 11]]) 6 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_257

theorem s_COVER_Q3_259 : FcLB (evalCNF [[2], [5], [3, 4], [4, 10], [9, 11], [10, 11]]) 7 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_258

theorem s_COVER_Q3_260 : FcLB (evalCNF [[4, 10], [9, 11], [10, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_261 : FcLB (evalCNF [[3], [4, 10], [9, 11], [10, 11]]) 5 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_260

theorem s_COVER_Q3_262 : FcLB (evalCNF [[3, 4], [3, 5], [4, 10], [9, 11], [10, 11]]) 7 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_261 s_COVER_Q3_257

theorem s_COVER_Q3_263 : FcLB (evalCNF [[2, 9], [3, 4], [3, 5], [4, 10], [9, 11], [10, 11]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_262

theorem s_COVER_Q3_264 : FcLB (evalCNF [[1, 5], [3, 4], [3, 5], [4, 10], [9, 11], [10, 11]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_262

theorem s_COVER_Q3_265 : FcLB (evalCNF [[2, 9], [9, 11], [10, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_266 : FcLB (evalCNF [[1], [2, 9], [9, 11], [10, 11]]) 5 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_265

theorem s_COVER_Q3_267 : FcLB (evalCNF [[1, 2], [2, 9], [9, 11], [10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_268 : FcLB (evalCNF [[1, 2], [1, 5], [2, 9], [9, 11], [10, 11]]) 7 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_266 s_COVER_Q3_267

theorem s_COVER_Q3_269 : FcLB (evalCNF [[1, 2], [1, 5], [2, 9], [4, 10], [9, 11], [10, 11]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_268

theorem s_COVER_Q3_270 : FcLB (evalCNF [[1, 2], [1, 5], [2, 9], [3, 5], [9, 11], [10, 11]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_268

theorem s_COVER_Q3_271 : FcLB (evalCNF [[3, 4], [4, 10], [10, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_272 : FcLB (evalCNF [[9], [3, 4], [4, 10], [10, 11]]) 5 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_271

theorem s_COVER_Q3_273 : FcLB (evalCNF [[2, 9], [3, 4], [4, 10], [9, 11], [10, 11]]) 7 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_272 s_COVER_Q3_257

theorem s_COVER_Q3_274 : FcLB (evalCNF [[1, 2], [2, 9], [3, 4], [4, 10], [9, 11], [10, 11]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_273

theorem s_COVER_Q3_275 : FcLB (evalCNF [[5], [3, 4], [4, 10], [10, 11]]) 5 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_271

theorem s_COVER_Q3_276 : FcLB (evalCNF [[1, 5], [3, 4], [3, 5], [4, 10], [10, 11]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_275 s_COVER_Q3_6

theorem s_COVER_Q3_277 : FcLB (evalCNF [[1, 2], [1, 5], [3, 4], [3, 5], [4, 10], [10, 11]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_276

theorem s_COVER_Q3_278 : FcLB (evalCNF [[1, 2], [2, 9], [9, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_279 : FcLB (evalCNF [[5], [1, 2], [2, 9], [9, 11]]) 5 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_278

theorem s_COVER_Q3_280 : FcLB (evalCNF [[1, 2], [1, 5], [2, 9], [3, 5], [9, 11]]) 7 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_279 s_COVER_Q3_95

theorem s_COVER_Q3_281 : FcLB (evalCNF [[1, 2], [1, 5], [2, 9], [3, 4], [3, 5], [9, 11]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_280

theorem s_COVER_Q3_282 : FcLB (evalCNF [[3, 4], [3, 5], [4, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_283 : FcLB (evalCNF [[1], [3, 4], [3, 5], [4, 10]]) 5 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_282

theorem s_COVER_Q3_284 : FcLB (evalCNF [[1, 5], [3, 4], [3, 5], [4, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_285 : FcLB (evalCNF [[1, 2], [1, 5], [3, 4], [3, 5], [4, 10]]) 7 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_283 s_COVER_Q3_284

theorem s_COVER_Q3_286 : FcLB (evalCNF [[1, 2], [1, 5], [2, 9], [3, 4], [3, 5], [4, 10]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_285

theorem s_COVER_Q3_287 : FcLB (evalCNF [[9], [3, 4], [3, 5], [4, 10], [10, 11]]) 6 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_6

theorem s_COVER_Q3_288 : FcLB (evalCNF [[1], [9], [3, 4], [3, 5], [4, 10], [10, 11]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_287

theorem s_COVER_Q3_289 : FcLB (evalCNF [[5], [1, 2], [2, 9], [9, 11], [10, 11]]) 6 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_267

theorem s_COVER_Q3_290 : FcLB (evalCNF [[4], [5], [1, 2], [2, 9], [9, 11], [10, 11]]) 7 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_289

theorem s_COVER_Q3_291 : FcLB (evalCNF [[10], [1, 2], [1, 5], [2, 9], [9, 11]]) 6 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_95

theorem s_COVER_Q3_292 : FcLB (evalCNF [[3], [10], [1, 2], [1, 5], [2, 9], [9, 11]]) 7 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_291

theorem s_COVER_Q3_293 : FcLB (evalCNF [[2, 9], [4, 10], [9, 11], [10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_294 : FcLB (evalCNF [[3], [2, 9], [4, 10], [9, 11], [10, 11]]) 6 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_293

theorem s_COVER_Q3_295 : FcLB (evalCNF [[1], [3], [2, 9], [4, 10], [9, 11], [10, 11]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_294

theorem s_COVER_Q3_296 : FcLB (evalCNF [[11], [1, 5], [3, 4], [3, 5], [4, 10]]) 6 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_284

theorem s_COVER_Q3_297 : FcLB (evalCNF [[2], [11], [1, 5], [3, 4], [3, 5], [4, 10]]) 7 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_296

theorem s_COVER_Q3_298 : FcLB (evalCNF [[1, 2], [1, 5], [2, 9], [3, 5]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_299 : FcLB (evalCNF [[11], [1, 2], [1, 5], [2, 9], [3, 5]]) 6 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_298

theorem s_COVER_Q3_300 : FcLB (evalCNF [[4], [11], [1, 2], [1, 5], [2, 9], [3, 5]]) 7 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_299

theorem s_COVER_Q3_301 : FcLB (evalCNF [[1, 2], [1, 5], [2, 9], [3, 4], [3, 5], [4, 10], [9, 11], [10, 11]]) 11 :=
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
  cnf_first_gate (vs := [1, 2, 3, 4, 5, 9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_2 hr0_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_259 rfl (le_of_ble rfl) s_COVER_Q3_263) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_264) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_263) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_263)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_259 rfl (le_of_ble rfl) s_COVER_Q3_263) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_269) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_263) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_263)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_259 rfl (le_of_ble rfl) s_COVER_Q3_263) (fg_km2_d2 hn hn0_1 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_270) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_263) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_263)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_259 rfl (le_of_ble rfl) s_COVER_Q3_263) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_274) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_263) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_263)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_259 rfl (le_of_ble rfl) s_COVER_Q3_263) (fg_km2_d2 hn hn0_1 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_277) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_263) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_263)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_259 rfl (le_of_ble rfl) s_COVER_Q3_263) (fg_km2_d2 hn hn0_1 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_281) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_263) (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_263)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_259 rfl (le_of_ble rfl) s_COVER_Q3_263) (fg_km2_d2 hn hn0_1 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_286) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_263) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_263)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_288 rfl (le_of_ble rfl) s_COVER_Q3_264) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_269) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_264) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_264)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_288 rfl (le_of_ble rfl) s_COVER_Q3_264) (fg_km2_d2 hn hn0_2 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_270) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_264) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_264)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_288 rfl (le_of_ble rfl) s_COVER_Q3_264) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_274) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_264) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_264)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_288 rfl (le_of_ble rfl) s_COVER_Q3_264) (fg_km2_d2 hn hn0_2 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_277) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_264) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_264)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_2 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_288 rfl (le_of_ble rfl) s_COVER_Q3_264) (fg_km2_d2 hn hn0_2 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_281) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_264) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_264)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_2 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_288 rfl (le_of_ble rfl) s_COVER_Q3_264) (fg_km2_d2 hn hn0_2 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_286) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_264) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_264)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_290 rfl (le_of_ble rfl) s_COVER_Q3_269) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_270) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_269) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_269)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_290 rfl (le_of_ble rfl) s_COVER_Q3_269) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_274) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_269) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_269)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_290 rfl (le_of_ble rfl) s_COVER_Q3_269) (fg_km2_d2 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_277) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_269) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_269)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_290 rfl (le_of_ble rfl) s_COVER_Q3_269) (fg_km2_d2 hn hn0_3 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_281) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_269) (fg_km1_d2 hn hn1_10 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_269)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_3 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_290 rfl (le_of_ble rfl) s_COVER_Q3_269) (fg_km2_d2 hn hn0_3 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_286) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_269) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_269)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_292 rfl (le_of_ble rfl) s_COVER_Q3_270) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_274) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_270) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_270)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_292 rfl (le_of_ble rfl) s_COVER_Q3_270) (fg_km2_d2 hn hn0_4 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_277) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_270) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_270)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_4 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_292 rfl (le_of_ble rfl) s_COVER_Q3_270) (fg_km2_d2 hn hn0_4 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_281) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_270) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_270)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_292 rfl (le_of_ble rfl) s_COVER_Q3_270) (fg_km2_d2 hn hn0_4 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_286) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_270) (fg_km1_d2 hn hn1_11 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_270)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_295 rfl (le_of_ble rfl) s_COVER_Q3_274) (fg_km2_d2 hn hn0_5 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_277) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_274) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_274)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_295 rfl (le_of_ble rfl) s_COVER_Q3_274) (fg_km2_d2 hn hn0_5 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_281) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_274) (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_274)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_295 rfl (le_of_ble rfl) s_COVER_Q3_274) (fg_km2_d2 hn hn0_5 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_286) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_274) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_274)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_297 rfl (le_of_ble rfl) s_COVER_Q3_277) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_281) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_277) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_277)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_297 rfl (le_of_ble rfl) s_COVER_Q3_277) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_286) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_277) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_277)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_300 rfl (le_of_ble rfl) s_COVER_Q3_281) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_286) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_281) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_281)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_Q3_302 : FcLB (evalCNF [[1, 2], [1, 5], [3, 4], [3, 5], [9, 11], [10, 11], [2, 8, 9], [4, 8, 10]]) 12 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_301

theorem s_COVER_Q3_303 : FcLB (evalCNF [[1, 2], [1, 5], [2, 9], [3, 4], [4, 10], [9, 11], [3, 5, 7], [7, 10, 11]]) 12 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_301

theorem s_COVER_Q3_304 : FcLB (evalCNF [[3, 4], [4, 8]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_305 : FcLB (evalCNF [[5], [3, 4], [4, 8]]) 3 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_304

theorem s_COVER_Q3_306 : FcLB (evalCNF [[2], [5], [3, 4], [4, 8]]) 4 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_305

theorem s_COVER_Q3_307 : FcLB (evalCNF [[2, 8], [3, 4], [3, 5], [4, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_308 : FcLB (evalCNF [[1, 5], [3, 4], [3, 5], [4, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_309 : FcLB (evalCNF [[1, 2], [1, 5], [2, 8], [4, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_310 : FcLB (evalCNF [[1, 2], [1, 5], [2, 8], [3, 5]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_311 : FcLB (evalCNF [[1, 2], [2, 8], [3, 4], [4, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_312 : FcLB (evalCNF [[1, 2], [1, 5], [3, 4], [3, 5]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_313 : FcLB (evalCNF [[3, 4], [3, 5]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_314 : FcLB (evalCNF [[8], [3, 4], [3, 5]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_313

theorem s_COVER_Q3_315 : FcLB (evalCNF [[1], [8], [3, 4], [3, 5]]) 4 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_314

theorem s_COVER_Q3_316 : FcLB (evalCNF [[1, 2], [2, 8]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_317 : FcLB (evalCNF [[5], [1, 2], [2, 8]]) 3 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_316

theorem s_COVER_Q3_318 : FcLB (evalCNF [[4], [5], [1, 2], [2, 8]]) 4 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_317

theorem s_COVER_Q3_319 : FcLB (evalCNF [[1, 2], [1, 5]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_320 : FcLB (evalCNF [[8], [1, 2], [1, 5]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_319

theorem s_COVER_Q3_321 : FcLB (evalCNF [[3], [8], [1, 2], [1, 5]]) 4 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_320

theorem s_COVER_Q3_322 : FcLB (evalCNF [[2, 8], [4, 8]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_323 : FcLB (evalCNF [[3], [2, 8], [4, 8]]) 3 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_322

theorem s_COVER_Q3_324 : FcLB (evalCNF [[1], [3], [2, 8], [4, 8]]) 4 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_323

theorem s_COVER_Q3_325 : FcLB (evalCNF [[1, 2], [1, 5], [2, 8], [3, 4], [3, 5], [4, 8]]) 8 :=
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
  cnf_first_gate (vs := [1, 2, 3, 4, 5, 8]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_2 hr0_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_306 rfl (le_of_ble rfl) s_COVER_Q3_307) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_308) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_307) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_307)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_306 rfl (le_of_ble rfl) s_COVER_Q3_307) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_309) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_307) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_307)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_306 rfl (le_of_ble rfl) s_COVER_Q3_307) (fg_km2_d2 hn hn0_1 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_310) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_307) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_307)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_306 rfl (le_of_ble rfl) s_COVER_Q3_307) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_311) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_307) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_307)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_306 rfl (le_of_ble rfl) s_COVER_Q3_307) (fg_km2_d2 hn hn0_1 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_312) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_307) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_307)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_315 rfl (le_of_ble rfl) s_COVER_Q3_308) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_309) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_308) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_308)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_315 rfl (le_of_ble rfl) s_COVER_Q3_308) (fg_km2_d2 hn hn0_2 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_310) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_308) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_308)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_315 rfl (le_of_ble rfl) s_COVER_Q3_308) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_311) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_308) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_308)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_315 rfl (le_of_ble rfl) s_COVER_Q3_308) (fg_km2_d2 hn hn0_2 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_312) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_308) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_308)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_318 rfl (le_of_ble rfl) s_COVER_Q3_309) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_310) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_309) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_309)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_318 rfl (le_of_ble rfl) s_COVER_Q3_309) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_311) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_309) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_309)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_318 rfl (le_of_ble rfl) s_COVER_Q3_309) (fg_km2_d2 hn hn0_3 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_312) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_309) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_309)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_321 rfl (le_of_ble rfl) s_COVER_Q3_310) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_311) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_310) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_310)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_321 rfl (le_of_ble rfl) s_COVER_Q3_310) (fg_km2_d2 hn hn0_4 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_312) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_310) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_310)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_324 rfl (le_of_ble rfl) s_COVER_Q3_311) (fg_km2_d2 hn hn0_5 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_312) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_311) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_311)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_COVER_Q3_326 : FcLB (evalCNF [[1, 2], [1, 5], [2, 8], [3, 4], [3, 5], [4, 8, 10]]) 9 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_325

theorem s_COVER_Q3_327 : FcLB (evalCNF [[1, 2], [1, 5], [2, 8], [3, 4], [3, 5, 7], [4, 8, 10]]) 10 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_326

theorem s_COVER_Q3_328 : FcLB (evalCNF [[11], [1, 2], [1, 5], [2, 8], [3, 4], [3, 5, 7], [4, 8, 10]]) 11 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_327

theorem s_COVER_Q3_329 : FcLB (evalCNF [[1, 2], [1, 5], [3, 4], [3, 5, 7], [4, 8, 10], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_244

theorem s_COVER_Q3_330 : FcLB (evalCNF [[3, 4], [4, 8], [7, 11], [8, 9], [9, 11], [3, 5, 7]]) 9 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_65

theorem s_COVER_Q3_331 : FcLB (evalCNF [[1], [3, 4], [4, 8], [7, 11], [8, 9], [9, 11], [3, 5, 7]]) 10 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_330

theorem s_COVER_Q3_332 : FcLB (evalCNF [[1, 2], [1, 5], [2, 9], [7, 11], [9, 11], [3, 5, 7]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_110

theorem s_COVER_Q3_333 : FcLB (evalCNF [[4], [1, 2], [1, 5], [2, 9], [7, 11], [9, 11], [3, 5, 7]]) 10 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_332

theorem s_COVER_Q3_334 : FcLB (evalCNF [[3, 7], [7, 11], [9, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_335 : FcLB (evalCNF [[4], [3, 7], [7, 11], [9, 11]]) 5 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_334

theorem s_COVER_Q3_336 : FcLB (evalCNF [[3, 4], [3, 7], [4, 8], [7, 11], [9, 11]]) 7 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_335 s_COVER_Q3_50

theorem s_COVER_Q3_337 : FcLB (evalCNF [[3, 4], [4, 8], [7, 11], [9, 11], [3, 5, 7]]) 8 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_336

theorem s_COVER_Q3_338 : FcLB (evalCNF [[1, 5], [3, 4], [4, 8], [7, 11], [9, 11], [3, 5, 7]]) 9 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_337

theorem s_COVER_Q3_339 : FcLB (evalCNF [[1, 5], [7, 11], [3, 5, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_340 : FcLB (evalCNF [[1], [7, 11]]) 2 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_31

theorem s_COVER_Q3_341 : FcLB (evalCNF [[1, 5], [7, 11]]) 3 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_340

theorem s_COVER_Q3_342 : FcLB (evalCNF [[3], [1, 5], [7, 11]]) 4 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_341

theorem s_COVER_Q3_343 : FcLB (evalCNF [[1, 5], [3, 4], [7, 11], [3, 5, 7]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 4) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_29 s_COVER_Q3_339 s_COVER_Q3_37 s_COVER_Q3_342 s_COVER_Q3_38

theorem s_COVER_Q3_344 : FcLB (evalCNF [[1, 5], [3, 4], [7, 11], [9, 11], [3, 5, 7]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_343

theorem s_COVER_Q3_345 : FcLB (evalCNF [[1, 2], [1, 5], [3, 4], [7, 11], [9, 11], [3, 5, 7]]) 9 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_344

theorem s_COVER_Q3_346 : FcLB (evalCNF [[1, 2], [1, 5], [3, 4], [4, 8], [7, 11], [9, 11], [2, 8, 9], [3, 5, 7]]) 12 :=
  cnf_f1_pair_cc (v1 := 2) (v2 := 8) (a1 := true) (a2 := true)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_331 s_COVER_Q3_333 s_COVER_Q3_338 s_COVER_Q3_345 s_COVER_Q3_344

theorem s_COVER_Q3_347 : FcLB (evalCNF [[1, 2], [1, 5], [3, 4], [7, 10], [3, 5, 7], [4, 8, 10]]) 10 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_243

theorem s_COVER_Q3_348 : FcLB (evalCNF [[9], [1, 2], [1, 5], [3, 4], [7, 10], [3, 5, 7], [4, 8, 10]]) 11 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_347

theorem s_COVER_Q3_349 : FcLB (evalCNF [[1, 2], [1, 5], [3, 4], [3, 5], [2, 8, 9], [4, 8, 10]]) 10 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_326

theorem s_COVER_Q3_350 : FcLB (evalCNF [[1, 2], [1, 5], [3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10]]) 11 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_349

theorem s_COVER_Q3_351 : FcLB (evalCNF [[1, 2], [1, 5], [3, 4], [9, 11], [2, 8, 9], [3, 5, 7], [4, 8, 10], [7, 10, 11]]) 14 :=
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
  cnf_first_gate (vs := [1, 2, 3, 4, 5, 7, 8, 9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_225) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_245) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_246) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_246)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_248) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_250) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_246) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_246)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_251) (fg_km2_d2 hn hn0_1 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_252) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_246) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_246)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_254) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_256) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_246) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_246)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_302) (fg_km4 hn hn0_1 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_302) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_246) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_246)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_303) (fg_km4 hn hn0_1 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_303) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_246) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_246)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_328) (fg_km2_d2 hn hn0_1 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_329) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_246) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_246)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_346) (fg_km4 hn hn0_1 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_346) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_246) (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_246)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_348) (fg_km2_d2 hn hn0_1 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_350) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_246) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_246)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_225) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_225) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_245) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_245)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_225) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_225) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_245) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_245)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_225) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_225) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_245) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_245)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_225) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_225) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_245) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_245)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_225) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_225) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_245) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_245)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_225) (fg_km1_d2 hn hn1_9 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_225) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_245) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_245)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_225) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_225) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_245) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_245)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_225) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_225) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_245) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_245)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_248) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_248) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_250) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_250)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_248) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_248) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_250) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_250)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_248) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_248) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_250) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_250)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_248) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_248) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_250) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_250)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_248) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_248) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_250) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_250)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_248) (fg_km1_d2 hn hn1_10 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_248) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_250) (fg_km1_d2 hn hn1_10 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_250)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_248) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_248) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_250) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_250)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_251) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_251) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_252) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_252)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_251) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_251) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_252) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_252)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_251) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_251) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_252) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_252)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_251) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_251) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_252) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_252)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_251) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_251) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_252) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_252)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_251) (fg_km1_d2 hn hn1_11 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_251) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_252) (fg_km1_d2 hn hn1_11 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_252)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_254) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_254) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_256) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_256)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_254) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_254) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_256) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_256)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_254) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_254) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_256) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_256)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_254) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_254) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_256) (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_256)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_254) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_254) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_256) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_256)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_302) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_302) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_303) (fg_km3 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_302)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_302) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_302) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_328) (fg_km2_d2 hn hn1_7 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_329)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_302) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_302) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_346) (fg_km3 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_302)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_302) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_302) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_348) (fg_km2_d2 hn hn1_7 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_350)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_303) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_303) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_328) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_329)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_303) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_303) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_346) (fg_km3 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_303)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_303) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_303) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_348) (fg_km2_d2 hn hn1_8 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_350)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_328) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_328) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_329) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_329)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_328) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_328) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_329) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_329)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_346) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_346) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_348) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_350)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_Q3_352 : FcLB (evalCNF [[3, 4], [3, 5], [5, 6], [10, 11], [4, 8, 10], [6, 9, 11]]) 10 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_22

theorem s_COVER_Q3_353 : FcLB (evalCNF [[2], [3, 4], [3, 5], [5, 6], [10, 11], [4, 8, 10], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_352

theorem s_COVER_Q3_354 : FcLB (evalCNF [[3, 4], [3, 5], [8, 9], [10, 11], [4, 8, 10], [6, 9, 11]]) 10 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_84

theorem s_COVER_Q3_355 : FcLB (evalCNF [[3, 4], [3, 5], [10, 11], [2, 8, 9], [4, 8, 10], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_354

theorem s_COVER_Q3_356 : FcLB (evalCNF [[1], [3, 4], [3, 5], [8, 9], [10, 11], [4, 8, 10], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_354

theorem s_COVER_Q3_357 : FcLB (evalCNF [[3, 4], [3, 5], [10, 11], [1, 5, 6], [4, 8, 10], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_352

theorem s_COVER_Q3_358 : FcLB (evalCNF [[1, 2], [8, 10], [10, 11], [1, 5, 6], [2, 8, 9], [6, 9, 11]]) 10 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_154

theorem s_COVER_Q3_359 : FcLB (evalCNF [[3], [1, 2], [8, 10], [10, 11], [1, 5, 6], [2, 8, 9], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_358

theorem s_COVER_Q3_360 : FcLB (evalCNF [[1, 2], [2, 9], [6, 9]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_361 : FcLB (evalCNF [[5], [1, 2], [2, 9], [6, 9]]) 5 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_360

theorem s_COVER_Q3_362 : FcLB (evalCNF [[1, 2], [2, 9], [6, 9], [1, 5, 6]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_363 : FcLB (evalCNF [[1, 2], [2, 9], [3, 5], [6, 9], [1, 5, 6]]) 7 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_361 s_COVER_Q3_362

theorem s_COVER_Q3_364 : FcLB (evalCNF [[3, 5], [6, 9], [1, 5, 6]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_365 : FcLB (evalCNF [[1, 2], [6, 9], [1, 5, 6]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_366 : FcLB (evalCNF [[6]]) 0 :=
  cnf_triv [[6]]

theorem s_COVER_Q3_367 : FcLB (evalCNF [[6, 9]]) 1 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_366

theorem s_COVER_Q3_368 : FcLB (evalCNF [[3], [6, 9]]) 2 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_367

theorem s_COVER_Q3_369 : FcLB (evalCNF [[3, 5], [6, 9]]) 3 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_368

theorem s_COVER_Q3_370 : FcLB (evalCNF [[1], [3, 5], [6, 9]]) 4 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_369

theorem s_COVER_Q3_371 : FcLB (evalCNF [[1], [6, 9]]) 2 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_367

theorem s_COVER_Q3_372 : FcLB (evalCNF [[1, 2], [6, 9]]) 3 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_371

theorem s_COVER_Q3_373 : FcLB (evalCNF [[5], [1, 2], [6, 9]]) 4 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_372

theorem s_COVER_Q3_374 : FcLB (evalCNF [[5], [6, 9]]) 2 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_367

theorem s_COVER_Q3_375 : FcLB (evalCNF [[1], [5], [6, 9]]) 3 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_374

theorem s_COVER_Q3_376 : FcLB (evalCNF [[1, 2], [3, 5], [6, 9], [1, 5, 6]]) 7 :=
  cnf_f1_pair_cc (v1 := 2) (v2 := 3) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_364 s_COVER_Q3_365 s_COVER_Q3_370 s_COVER_Q3_373 s_COVER_Q3_375

theorem s_COVER_Q3_377 : FcLB (evalCNF [[1, 2], [3, 5], [6, 9], [1, 5, 6], [2, 8, 9]]) 9 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_363 s_COVER_Q3_376

theorem s_COVER_Q3_378 : FcLB (evalCNF [[1, 2], [3, 5], [1, 5, 6], [2, 8, 9], [6, 9, 11]]) 10 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_377

theorem s_COVER_Q3_379 : FcLB (evalCNF [[1, 2], [3, 5], [10, 11], [1, 5, 6], [2, 8, 9], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_378

theorem s_COVER_Q3_380 : FcLB (evalCNF [[1, 2], [10, 11], [1, 5, 6], [2, 8, 9], [4, 8, 10], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_358

theorem s_COVER_Q3_381 : FcLB (evalCNF [[1, 2], [1, 6], [10, 11], [2, 8, 9], [4, 8, 10], [6, 9, 11]]) 10 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_154

theorem s_COVER_Q3_382 : FcLB (evalCNF [[3], [1, 2], [1, 6], [10, 11], [2, 8, 9], [4, 8, 10], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_381

theorem s_COVER_Q3_383 : FcLB (evalCNF [[3, 4], [10, 11], [2, 8, 9], [4, 8, 10], [6, 9, 11]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_84

theorem s_COVER_Q3_384 : FcLB (evalCNF [[1, 2], [3, 4], [10, 11], [2, 8, 9], [4, 8, 10], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_383

theorem s_COVER_Q3_385 : FcLB (evalCNF [[1, 2], [2, 9], [3, 4], [3, 5], [4, 10], [10, 11], [1, 5, 6], [6, 9, 11]]) 12 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_301

theorem s_COVER_Q3_386 : FcLB (evalCNF [[3, 4], [3, 5], [5, 6], [6, 11], [10, 11], [4, 8, 10]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_21

theorem s_COVER_Q3_387 : FcLB (evalCNF [[2], [3, 4], [3, 5], [5, 6], [6, 11], [10, 11], [4, 8, 10]]) 10 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_386

theorem s_COVER_Q3_388 : FcLB (evalCNF [[1, 2], [1, 6], [2, 8], [6, 11], [10, 11], [4, 8, 10]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_153

theorem s_COVER_Q3_389 : FcLB (evalCNF [[3], [1, 2], [1, 6], [2, 8], [6, 11], [10, 11], [4, 8, 10]]) 10 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_388

theorem s_COVER_Q3_390 : FcLB (evalCNF [[4, 10], [6, 11], [10, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_391 : FcLB (evalCNF [[3], [4, 10], [6, 11], [10, 11]]) 5 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_390

theorem s_COVER_Q3_392 : FcLB (evalCNF [[3, 4], [3, 5], [4, 10], [6, 11], [10, 11]]) 7 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_391 s_COVER_Q3_5

theorem s_COVER_Q3_393 : FcLB (evalCNF [[3, 4], [3, 5], [6, 11], [10, 11], [4, 8, 10]]) 8 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_392

theorem s_COVER_Q3_394 : FcLB (evalCNF [[2, 8], [3, 4], [3, 5], [6, 11], [10, 11], [4, 8, 10]]) 9 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_393

theorem s_COVER_Q3_395 : FcLB (evalCNF [[2, 8], [10, 11], [4, 8, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_396 : FcLB (evalCNF [[2], [10, 11]]) 2 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_75

theorem s_COVER_Q3_397 : FcLB (evalCNF [[2, 8], [10, 11]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_396

theorem s_COVER_Q3_398 : FcLB (evalCNF [[4], [2, 8], [10, 11]]) 4 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_397

theorem s_COVER_Q3_399 : FcLB (evalCNF [[2, 8], [3, 4], [10, 11], [4, 8, 10]]) 7 :=
  cnf_f1_pair_cc (v1 := 2) (v2 := 3) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_73 s_COVER_Q3_395 s_COVER_Q3_81 s_COVER_Q3_398 s_COVER_Q3_82

theorem s_COVER_Q3_400 : FcLB (evalCNF [[2, 8], [3, 4], [6, 11], [10, 11], [4, 8, 10]]) 8 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_399

theorem s_COVER_Q3_401 : FcLB (evalCNF [[1, 2], [2, 8], [3, 4], [6, 11], [10, 11], [4, 8, 10]]) 9 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_400

theorem s_COVER_Q3_402 : FcLB (evalCNF [[1, 2], [2, 8], [3, 4], [3, 5], [6, 11], [10, 11], [1, 5, 6], [4, 8, 10]]) 12 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 5) (a1 := true) (a2 := true)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_387 s_COVER_Q3_389 s_COVER_Q3_394 s_COVER_Q3_401 s_COVER_Q3_400

theorem s_COVER_Q3_403 : FcLB (evalCNF [[1, 2], [1, 5], [3, 4], [3, 5], [4, 8], [2, 8, 9]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_325

theorem s_COVER_Q3_404 : FcLB (evalCNF [[1, 2], [3, 4], [3, 5], [4, 8], [1, 5, 6], [2, 8, 9]]) 10 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_403

theorem s_COVER_Q3_405 : FcLB (evalCNF [[11], [1, 2], [3, 4], [3, 5], [4, 8], [1, 5, 6], [2, 8, 9]]) 11 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_404

theorem s_COVER_Q3_406 : FcLB (evalCNF [[1, 2], [3, 4], [3, 5], [1, 5, 6], [2, 8, 9], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_378

theorem s_COVER_Q3_407 : FcLB (evalCNF [[1, 2], [3, 4], [3, 5], [6, 9], [1, 5, 6], [2, 8, 9]]) 10 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_377

theorem s_COVER_Q3_408 : FcLB (evalCNF [[10], [1, 2], [3, 4], [3, 5], [6, 9], [1, 5, 6], [2, 8, 9]]) 11 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_407

theorem s_COVER_Q3_409 : FcLB (evalCNF [[1, 2], [3, 4], [3, 5], [1, 5, 6], [2, 8, 9], [4, 8, 10]]) 11 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_349

theorem s_COVER_Q3_410 : FcLB (evalCNF [[1, 2], [3, 4], [3, 5], [10, 11], [1, 5, 6], [2, 8, 9], [4, 8, 10], [6, 9, 11]]) 14 :=
  have hn : isNormCNF [[1, 2], [3, 4], [3, 5], [10, 11], [1, 5, 6], [2, 8, 9], [4, 8, 10], [6, 9, 11]] = true := rfl
  have hr0_1 : restrictCNF [[1, 2], [3, 4], [3, 5], [10, 11], [1, 5, 6], [2, 8, 9], [4, 8, 10], [6, 9, 11]] 1 false = [[2], [3, 4], [3, 5], [5, 6], [10, 11], [4, 8, 10], [6, 9, 11]] := rfl
  have hr1_1 : restrictCNF [[1, 2], [3, 4], [3, 5], [10, 11], [1, 5, 6], [2, 8, 9], [4, 8, 10], [6, 9, 11]] 1 true = [[3, 4], [3, 5], [10, 11], [2, 8, 9], [4, 8, 10], [6, 9, 11]] := rfl
  have hr0_2 : restrictCNF [[1, 2], [3, 4], [3, 5], [10, 11], [1, 5, 6], [2, 8, 9], [4, 8, 10], [6, 9, 11]] 2 false = [[1], [3, 4], [3, 5], [8, 9], [10, 11], [4, 8, 10], [6, 9, 11]] := rfl
  have hn0_2 : isNormCNF [[1], [3, 4], [3, 5], [8, 9], [10, 11], [4, 8, 10], [6, 9, 11]] = true := rfl
  have hr1_2 : restrictCNF [[1, 2], [3, 4], [3, 5], [10, 11], [1, 5, 6], [2, 8, 9], [4, 8, 10], [6, 9, 11]] 2 true = [[3, 4], [3, 5], [10, 11], [1, 5, 6], [4, 8, 10], [6, 9, 11]] := rfl
  have hn1_2 : isNormCNF [[3, 4], [3, 5], [10, 11], [1, 5, 6], [4, 8, 10], [6, 9, 11]] = true := rfl
  have hr0_3 : restrictCNF [[1, 2], [3, 4], [3, 5], [10, 11], [1, 5, 6], [2, 8, 9], [4, 8, 10], [6, 9, 11]] 3 false = [[4], [5], [1, 2], [10, 11], [2, 8, 9], [6, 9, 11]] := rfl
  have hn0_3 : isNormCNF [[4], [5], [1, 2], [10, 11], [2, 8, 9], [6, 9, 11]] = true := rfl
  have hr1_3 : restrictCNF [[1, 2], [3, 4], [3, 5], [10, 11], [1, 5, 6], [2, 8, 9], [4, 8, 10], [6, 9, 11]] 3 true = [[1, 2], [10, 11], [1, 5, 6], [2, 8, 9], [4, 8, 10], [6, 9, 11]] := rfl
  have hn1_3 : isNormCNF [[1, 2], [10, 11], [1, 5, 6], [2, 8, 9], [4, 8, 10], [6, 9, 11]] = true := rfl
  have hr0_4 : restrictCNF [[1, 2], [3, 4], [3, 5], [10, 11], [1, 5, 6], [2, 8, 9], [4, 8, 10], [6, 9, 11]] 4 false = [[3], [1, 2], [8, 10], [10, 11], [1, 5, 6], [2, 8, 9], [6, 9, 11]] := rfl
  have hn0_4 : isNormCNF [[3], [1, 2], [8, 10], [10, 11], [1, 5, 6], [2, 8, 9], [6, 9, 11]] = true := rfl
  have hr1_4 : restrictCNF [[1, 2], [3, 4], [3, 5], [10, 11], [1, 5, 6], [2, 8, 9], [4, 8, 10], [6, 9, 11]] 4 true = [[1, 2], [3, 5], [10, 11], [1, 5, 6], [2, 8, 9], [6, 9, 11]] := rfl
  have hn1_4 : isNormCNF [[1, 2], [3, 5], [10, 11], [1, 5, 6], [2, 8, 9], [6, 9, 11]] = true := rfl
  have hr0_5 : restrictCNF [[1, 2], [3, 4], [3, 5], [10, 11], [1, 5, 6], [2, 8, 9], [4, 8, 10], [6, 9, 11]] 5 false = [[3], [1, 2], [1, 6], [10, 11], [2, 8, 9], [4, 8, 10], [6, 9, 11]] := rfl
  have hn0_5 : isNormCNF [[3], [1, 2], [1, 6], [10, 11], [2, 8, 9], [4, 8, 10], [6, 9, 11]] = true := rfl
  have hr1_5 : restrictCNF [[1, 2], [3, 4], [3, 5], [10, 11], [1, 5, 6], [2, 8, 9], [4, 8, 10], [6, 9, 11]] 5 true = [[1, 2], [3, 4], [10, 11], [2, 8, 9], [4, 8, 10], [6, 9, 11]] := rfl
  have hn1_5 : isNormCNF [[1, 2], [3, 4], [10, 11], [2, 8, 9], [4, 8, 10], [6, 9, 11]] = true := rfl
  have hr0_6 : restrictCNF [[1, 2], [3, 4], [3, 5], [10, 11], [1, 5, 6], [2, 8, 9], [4, 8, 10], [6, 9, 11]] 6 false = [[1, 2], [1, 5], [3, 4], [3, 5], [9, 11], [10, 11], [2, 8, 9], [4, 8, 10]] := rfl
  have hn0_6 : isNormCNF [[1, 2], [1, 5], [3, 4], [3, 5], [9, 11], [10, 11], [2, 8, 9], [4, 8, 10]] = true := rfl
  have hr1_6 : restrictCNF [[1, 2], [3, 4], [3, 5], [10, 11], [1, 5, 6], [2, 8, 9], [4, 8, 10], [6, 9, 11]] 6 true = [[1, 2], [3, 4], [3, 5], [10, 11], [2, 8, 9], [4, 8, 10]] := rfl
  have hn1_6 : isNormCNF [[1, 2], [3, 4], [3, 5], [10, 11], [2, 8, 9], [4, 8, 10]] = true := rfl
  have hr0_8 : restrictCNF [[1, 2], [3, 4], [3, 5], [10, 11], [1, 5, 6], [2, 8, 9], [4, 8, 10], [6, 9, 11]] 8 false = [[1, 2], [2, 9], [3, 4], [3, 5], [4, 10], [10, 11], [1, 5, 6], [6, 9, 11]] := rfl
  have hn0_8 : isNormCNF [[1, 2], [2, 9], [3, 4], [3, 5], [4, 10], [10, 11], [1, 5, 6], [6, 9, 11]] = true := rfl
  have hr1_8 : restrictCNF [[1, 2], [3, 4], [3, 5], [10, 11], [1, 5, 6], [2, 8, 9], [4, 8, 10], [6, 9, 11]] 8 true = [[1, 2], [3, 4], [3, 5], [10, 11], [1, 5, 6], [6, 9, 11]] := rfl
  have hn1_8 : isNormCNF [[1, 2], [3, 4], [3, 5], [10, 11], [1, 5, 6], [6, 9, 11]] = true := rfl
  have hr0_9 : restrictCNF [[1, 2], [3, 4], [3, 5], [10, 11], [1, 5, 6], [2, 8, 9], [4, 8, 10], [6, 9, 11]] 9 false = [[1, 2], [2, 8], [3, 4], [3, 5], [6, 11], [10, 11], [1, 5, 6], [4, 8, 10]] := rfl
  have hn0_9 : isNormCNF [[1, 2], [2, 8], [3, 4], [3, 5], [6, 11], [10, 11], [1, 5, 6], [4, 8, 10]] = true := rfl
  have hr1_9 : restrictCNF [[1, 2], [3, 4], [3, 5], [10, 11], [1, 5, 6], [2, 8, 9], [4, 8, 10], [6, 9, 11]] 9 true = [[1, 2], [3, 4], [3, 5], [10, 11], [1, 5, 6], [4, 8, 10]] := rfl
  have hn1_9 : isNormCNF [[1, 2], [3, 4], [3, 5], [10, 11], [1, 5, 6], [4, 8, 10]] = true := rfl
  have hr0_10 : restrictCNF [[1, 2], [3, 4], [3, 5], [10, 11], [1, 5, 6], [2, 8, 9], [4, 8, 10], [6, 9, 11]] 10 false = [[11], [1, 2], [3, 4], [3, 5], [4, 8], [1, 5, 6], [2, 8, 9]] := rfl
  have hn0_10 : isNormCNF [[11], [1, 2], [3, 4], [3, 5], [4, 8], [1, 5, 6], [2, 8, 9]] = true := rfl
  have hr1_10 : restrictCNF [[1, 2], [3, 4], [3, 5], [10, 11], [1, 5, 6], [2, 8, 9], [4, 8, 10], [6, 9, 11]] 10 true = [[1, 2], [3, 4], [3, 5], [1, 5, 6], [2, 8, 9], [6, 9, 11]] := rfl
  have hn1_10 : isNormCNF [[1, 2], [3, 4], [3, 5], [1, 5, 6], [2, 8, 9], [6, 9, 11]] = true := rfl
  have hr0_11 : restrictCNF [[1, 2], [3, 4], [3, 5], [10, 11], [1, 5, 6], [2, 8, 9], [4, 8, 10], [6, 9, 11]] 11 false = [[10], [1, 2], [3, 4], [3, 5], [6, 9], [1, 5, 6], [2, 8, 9]] := rfl
  have hn0_11 : isNormCNF [[10], [1, 2], [3, 4], [3, 5], [6, 9], [1, 5, 6], [2, 8, 9]] = true := rfl
  have hr1_11 : restrictCNF [[1, 2], [3, 4], [3, 5], [10, 11], [1, 5, 6], [2, 8, 9], [4, 8, 10], [6, 9, 11]] 11 true = [[1, 2], [3, 4], [3, 5], [1, 5, 6], [2, 8, 9], [4, 8, 10]] := rfl
  have hn1_11 : isNormCNF [[1, 2], [3, 4], [3, 5], [1, 5, 6], [2, 8, 9], [4, 8, 10]] = true := rfl
  cnf_first_gate (vs := [1, 2, 3, 4, 5, 6, 8, 9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_353) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_353) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_355) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_355)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_353) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_353) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_355) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_355)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_353) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_353) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_355) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_355)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_353) (fg_km1_d2 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_353) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_355) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_355)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_353) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_353) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_355) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_355)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_353) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_353) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_355) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_355)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_353) (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_353) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_355) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_355)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_353) (fg_km1_d2 hn hn1_10 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_353) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_355) (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_355)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_353) (fg_km1_d2 hn hn1_11 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_353) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_355) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_355)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_356) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_356) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_357) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_357)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_356) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_356) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_357) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_357)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_356) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_356) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_357) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_357)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_356) (fg_km1_d2 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_356) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_357) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_357)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_356) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_356) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_357) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_357)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_356) (fg_km1_d2 hn hn1_9 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_356) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_357) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_357)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_356) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_356) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_357) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_357)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_356) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_356) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_357) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_357)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_359) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_379) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_380) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_380)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_382) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_384) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_380) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_380)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_302) (fg_km4 hn hn0_3 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_302) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_380) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_380)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_385) (fg_km4 hn hn0_3 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_385) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_380) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_380)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_402) (fg_km4 hn hn0_3 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_402) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_380) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_380)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_405) (fg_km2_d2 hn hn0_3 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_406) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_380) (fg_km1_d2 hn hn1_10 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_380)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_408) (fg_km2_d2 hn hn0_3 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_409) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_380) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_380)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_359) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_359) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_379) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_379)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_359) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_359) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_379) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_379)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_359) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_359) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_379) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_379)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_359) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_359) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_379) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_379)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_359) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_359) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_379) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_379)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_359) (fg_km1_d2 hn hn1_11 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_359) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_379) (fg_km1_d2 hn hn1_11 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_379)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_382) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_382) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_384) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_384)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_382) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_382) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_384) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_384)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_382) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_382) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_384) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_384)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_382) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_382) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_384) (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_384)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_382) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_382) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_384) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_384)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_302) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_302) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_385) (fg_km3 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_302)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_302) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_302) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_402) (fg_km3 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_302)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_302) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_302) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_405) (fg_km2_d2 hn hn1_6 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_406)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_302) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_302) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_408) (fg_km2_d2 hn hn1_6 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_409)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_385) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_385) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_402) (fg_km3 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_385)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_385) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_385) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_405) (fg_km2_d2 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_406)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_385) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_385) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_408) (fg_km2_d2 hn hn1_8 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_409)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_402) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_402) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_405) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_406)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_402) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_402) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_408) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_409)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_405) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_405) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_406) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_406)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_Q3_411 : FcLB (evalCNF [[1, 2], [2, 9], [3, 4], [4, 10], [1, 5, 6], [3, 5, 7], [6, 9, 11], [7, 10, 11]]) 13 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_303

theorem s_COVER_Q3_412 : FcLB (evalCNF [[3, 4], [2, 8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_85

theorem s_COVER_Q3_413 : FcLB (evalCNF [[1, 2], [3, 4], [2, 8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 12 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_412

theorem s_COVER_Q3_414 : FcLB (evalCNF [[3, 4], [5, 6], [6, 11], [3, 5, 7], [4, 8, 10], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_386

theorem s_COVER_Q3_415 : FcLB (evalCNF [[2], [3, 4], [5, 6], [6, 11], [3, 5, 7], [4, 8, 10], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_414

theorem s_COVER_Q3_416 : FcLB (evalCNF [[3, 4], [3, 7], [7, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_417 : FcLB (evalCNF [[8], [3, 4], [3, 7], [7, 10]]) 5 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_416

theorem s_COVER_Q3_418 : FcLB (evalCNF [[3, 4], [3, 7], [7, 10], [4, 8, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_419 : FcLB (evalCNF [[2, 8], [3, 4], [3, 7], [7, 10], [4, 8, 10]]) 7 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_417 s_COVER_Q3_418

theorem s_COVER_Q3_420 : FcLB (evalCNF [[3, 4], [7, 10], [4, 8, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_421 : FcLB (evalCNF [[2, 8], [7, 10], [4, 8, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_422 : FcLB (evalCNF [[8], [3, 4], [7, 10]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_235

theorem s_COVER_Q3_423 : FcLB (evalCNF [[2], [7, 10]]) 2 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_233

theorem s_COVER_Q3_424 : FcLB (evalCNF [[2, 8], [7, 10]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_423

theorem s_COVER_Q3_425 : FcLB (evalCNF [[4], [2, 8], [7, 10]]) 4 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_424

theorem s_COVER_Q3_426 : FcLB (evalCNF [[8], [7, 10]]) 2 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_233

theorem s_COVER_Q3_427 : FcLB (evalCNF [[4], [8], [7, 10]]) 3 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_426

theorem s_COVER_Q3_428 : FcLB (evalCNF [[2, 8], [3, 4], [7, 10], [4, 8, 10]]) 7 :=
  cnf_f1_pair_cc (v1 := 2) (v2 := 3) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_420 s_COVER_Q3_421 s_COVER_Q3_422 s_COVER_Q3_425 s_COVER_Q3_427

theorem s_COVER_Q3_429 : FcLB (evalCNF [[2, 8], [3, 4], [7, 10], [3, 5, 7], [4, 8, 10]]) 9 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_419 s_COVER_Q3_428

theorem s_COVER_Q3_430 : FcLB (evalCNF [[2, 8], [3, 4], [3, 5, 7], [4, 8, 10], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_429

theorem s_COVER_Q3_431 : FcLB (evalCNF [[2, 8], [3, 4], [6, 11], [3, 5, 7], [4, 8, 10], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_430

theorem s_COVER_Q3_432 : FcLB (evalCNF [[1, 2], [2, 8], [5, 7], [6, 11], [1, 5, 6], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_129

theorem s_COVER_Q3_433 : FcLB (evalCNF [[4], [1, 2], [2, 8], [5, 7], [6, 11], [1, 5, 6], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_432

theorem s_COVER_Q3_434 : FcLB (evalCNF [[1, 2], [1, 6], [2, 8], [6, 11], [8, 10], [7, 10, 11]]) 9 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_153

theorem s_COVER_Q3_435 : FcLB (evalCNF [[1, 2], [2, 8], [6, 11], [8, 10], [1, 5, 6], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_434

theorem s_COVER_Q3_436 : FcLB (evalCNF [[1, 2], [2, 8], [6, 11], [1, 5, 6], [4, 8, 10], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_435

theorem s_COVER_Q3_437 : FcLB (evalCNF [[3, 4], [6, 11], [1, 5, 6], [3, 5, 7], [4, 8, 10], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_414

theorem s_COVER_Q3_438 : FcLB (evalCNF [[3], [1, 2], [2, 8], [6, 11], [8, 10], [1, 5, 6], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_435

theorem s_COVER_Q3_439 : FcLB (evalCNF [[1, 2], [2, 8], [6, 11], [1, 5, 6], [3, 5, 7], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_432

theorem s_COVER_Q3_440 : FcLB (evalCNF [[1, 2], [2, 8], [3, 4], [3, 5, 7], [4, 8, 10], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_430

theorem s_COVER_Q3_441 : FcLB (evalCNF [[3, 4], [4, 10], [5, 6], [6, 11], [3, 5, 7], [7, 10, 11]]) 9 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_21

theorem s_COVER_Q3_442 : FcLB (evalCNF [[3, 4], [4, 10], [6, 11], [1, 5, 6], [3, 5, 7], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_441

theorem s_COVER_Q3_443 : FcLB (evalCNF [[2], [3, 4], [4, 10], [6, 11], [1, 5, 6], [3, 5, 7], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_442

theorem s_COVER_Q3_444 : FcLB (evalCNF [[4], [1, 2], [5, 7], [6, 11], [1, 5, 6], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_129

theorem s_COVER_Q3_445 : FcLB (evalCNF [[1, 2], [3, 4], [6, 11], [1, 5, 6], [3, 5, 7], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_444

theorem s_COVER_Q3_446 : FcLB (evalCNF [[1, 2], [2, 8], [3, 4], [4, 8], [6, 11], [7, 11], [1, 5, 6], [3, 5, 7]]) 12 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_221

theorem s_COVER_Q3_447 : FcLB (evalCNF [[1, 2], [2, 8], [3, 4], [7, 10], [3, 5, 7], [4, 8, 10]]) 10 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_429

theorem s_COVER_Q3_448 : FcLB (evalCNF [[6], [1, 2], [2, 8], [3, 4], [7, 10], [3, 5, 7], [4, 8, 10]]) 11 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_447

theorem s_COVER_Q3_449 : FcLB (evalCNF [[1, 2], [2, 8], [3, 4], [1, 5, 6], [3, 5, 7], [4, 8, 10]]) 11 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_327

theorem s_COVER_Q3_450 : FcLB (evalCNF [[1, 2], [2, 8], [3, 4], [6, 11], [1, 5, 6], [3, 5, 7], [4, 8, 10], [7, 10, 11]]) 14 :=
  have hn : isNormCNF [[1, 2], [2, 8], [3, 4], [6, 11], [1, 5, 6], [3, 5, 7], [4, 8, 10], [7, 10, 11]] = true := rfl
  have hr0_1 : restrictCNF [[1, 2], [2, 8], [3, 4], [6, 11], [1, 5, 6], [3, 5, 7], [4, 8, 10], [7, 10, 11]] 1 false = [[2], [3, 4], [5, 6], [6, 11], [3, 5, 7], [4, 8, 10], [7, 10, 11]] := rfl
  have hr1_1 : restrictCNF [[1, 2], [2, 8], [3, 4], [6, 11], [1, 5, 6], [3, 5, 7], [4, 8, 10], [7, 10, 11]] 1 true = [[2, 8], [3, 4], [6, 11], [3, 5, 7], [4, 8, 10], [7, 10, 11]] := rfl
  have hr0_2 : restrictCNF [[1, 2], [2, 8], [3, 4], [6, 11], [1, 5, 6], [3, 5, 7], [4, 8, 10], [7, 10, 11]] 2 false = [[1], [8], [3, 4], [6, 11], [3, 5, 7], [7, 10, 11]] := rfl
  have hn0_2 : isNormCNF [[1], [8], [3, 4], [6, 11], [3, 5, 7], [7, 10, 11]] = true := rfl
  have hr1_2 : restrictCNF [[1, 2], [2, 8], [3, 4], [6, 11], [1, 5, 6], [3, 5, 7], [4, 8, 10], [7, 10, 11]] 2 true = [[3, 4], [6, 11], [1, 5, 6], [3, 5, 7], [4, 8, 10], [7, 10, 11]] := rfl
  have hn1_2 : isNormCNF [[3, 4], [6, 11], [1, 5, 6], [3, 5, 7], [4, 8, 10], [7, 10, 11]] = true := rfl
  have hr0_3 : restrictCNF [[1, 2], [2, 8], [3, 4], [6, 11], [1, 5, 6], [3, 5, 7], [4, 8, 10], [7, 10, 11]] 3 false = [[4], [1, 2], [2, 8], [5, 7], [6, 11], [1, 5, 6], [7, 10, 11]] := rfl
  have hn0_3 : isNormCNF [[4], [1, 2], [2, 8], [5, 7], [6, 11], [1, 5, 6], [7, 10, 11]] = true := rfl
  have hr1_3 : restrictCNF [[1, 2], [2, 8], [3, 4], [6, 11], [1, 5, 6], [3, 5, 7], [4, 8, 10], [7, 10, 11]] 3 true = [[1, 2], [2, 8], [6, 11], [1, 5, 6], [4, 8, 10], [7, 10, 11]] := rfl
  have hn1_3 : isNormCNF [[1, 2], [2, 8], [6, 11], [1, 5, 6], [4, 8, 10], [7, 10, 11]] = true := rfl
  have hr0_4 : restrictCNF [[1, 2], [2, 8], [3, 4], [6, 11], [1, 5, 6], [3, 5, 7], [4, 8, 10], [7, 10, 11]] 4 false = [[3], [1, 2], [2, 8], [6, 11], [8, 10], [1, 5, 6], [7, 10, 11]] := rfl
  have hn0_4 : isNormCNF [[3], [1, 2], [2, 8], [6, 11], [8, 10], [1, 5, 6], [7, 10, 11]] = true := rfl
  have hr1_4 : restrictCNF [[1, 2], [2, 8], [3, 4], [6, 11], [1, 5, 6], [3, 5, 7], [4, 8, 10], [7, 10, 11]] 4 true = [[1, 2], [2, 8], [6, 11], [1, 5, 6], [3, 5, 7], [7, 10, 11]] := rfl
  have hn1_4 : isNormCNF [[1, 2], [2, 8], [6, 11], [1, 5, 6], [3, 5, 7], [7, 10, 11]] = true := rfl
  have hr0_5 : restrictCNF [[1, 2], [2, 8], [3, 4], [6, 11], [1, 5, 6], [3, 5, 7], [4, 8, 10], [7, 10, 11]] 5 false = [[1, 2], [1, 6], [2, 8], [3, 4], [3, 7], [6, 11], [4, 8, 10], [7, 10, 11]] := rfl
  have hn0_5 : isNormCNF [[1, 2], [1, 6], [2, 8], [3, 4], [3, 7], [6, 11], [4, 8, 10], [7, 10, 11]] = true := rfl
  have hr1_5 : restrictCNF [[1, 2], [2, 8], [3, 4], [6, 11], [1, 5, 6], [3, 5, 7], [4, 8, 10], [7, 10, 11]] 5 true = [[1, 2], [2, 8], [3, 4], [6, 11], [4, 8, 10], [7, 10, 11]] := rfl
  have hn1_5 : isNormCNF [[1, 2], [2, 8], [3, 4], [6, 11], [4, 8, 10], [7, 10, 11]] = true := rfl
  have hr0_6 : restrictCNF [[1, 2], [2, 8], [3, 4], [6, 11], [1, 5, 6], [3, 5, 7], [4, 8, 10], [7, 10, 11]] 6 false = [[11], [1, 2], [1, 5], [2, 8], [3, 4], [3, 5, 7], [4, 8, 10]] := rfl
  have hn0_6 : isNormCNF [[11], [1, 2], [1, 5], [2, 8], [3, 4], [3, 5, 7], [4, 8, 10]] = true := rfl
  have hr1_6 : restrictCNF [[1, 2], [2, 8], [3, 4], [6, 11], [1, 5, 6], [3, 5, 7], [4, 8, 10], [7, 10, 11]] 6 true = [[1, 2], [2, 8], [3, 4], [3, 5, 7], [4, 8, 10], [7, 10, 11]] := rfl
  have hn1_6 : isNormCNF [[1, 2], [2, 8], [3, 4], [3, 5, 7], [4, 8, 10], [7, 10, 11]] = true := rfl
  have hr0_7 : restrictCNF [[1, 2], [2, 8], [3, 4], [6, 11], [1, 5, 6], [3, 5, 7], [4, 8, 10], [7, 10, 11]] 7 false = [[1, 2], [2, 8], [3, 4], [3, 5], [6, 11], [10, 11], [1, 5, 6], [4, 8, 10]] := rfl
  have hn0_7 : isNormCNF [[1, 2], [2, 8], [3, 4], [3, 5], [6, 11], [10, 11], [1, 5, 6], [4, 8, 10]] = true := rfl
  have hr1_7 : restrictCNF [[1, 2], [2, 8], [3, 4], [6, 11], [1, 5, 6], [3, 5, 7], [4, 8, 10], [7, 10, 11]] 7 true = [[1, 2], [2, 8], [3, 4], [6, 11], [1, 5, 6], [4, 8, 10]] := rfl
  have hn1_7 : isNormCNF [[1, 2], [2, 8], [3, 4], [6, 11], [1, 5, 6], [4, 8, 10]] = true := rfl
  have hr0_8 : restrictCNF [[1, 2], [2, 8], [3, 4], [6, 11], [1, 5, 6], [3, 5, 7], [4, 8, 10], [7, 10, 11]] 8 false = [[2], [3, 4], [4, 10], [6, 11], [1, 5, 6], [3, 5, 7], [7, 10, 11]] := rfl
  have hn0_8 : isNormCNF [[2], [3, 4], [4, 10], [6, 11], [1, 5, 6], [3, 5, 7], [7, 10, 11]] = true := rfl
  have hr1_8 : restrictCNF [[1, 2], [2, 8], [3, 4], [6, 11], [1, 5, 6], [3, 5, 7], [4, 8, 10], [7, 10, 11]] 8 true = [[1, 2], [3, 4], [6, 11], [1, 5, 6], [3, 5, 7], [7, 10, 11]] := rfl
  have hn1_8 : isNormCNF [[1, 2], [3, 4], [6, 11], [1, 5, 6], [3, 5, 7], [7, 10, 11]] = true := rfl
  have hr0_10 : restrictCNF [[1, 2], [2, 8], [3, 4], [6, 11], [1, 5, 6], [3, 5, 7], [4, 8, 10], [7, 10, 11]] 10 false = [[1, 2], [2, 8], [3, 4], [4, 8], [6, 11], [7, 11], [1, 5, 6], [3, 5, 7]] := rfl
  have hn0_10 : isNormCNF [[1, 2], [2, 8], [3, 4], [4, 8], [6, 11], [7, 11], [1, 5, 6], [3, 5, 7]] = true := rfl
  have hr1_10 : restrictCNF [[1, 2], [2, 8], [3, 4], [6, 11], [1, 5, 6], [3, 5, 7], [4, 8, 10], [7, 10, 11]] 10 true = [[1, 2], [2, 8], [3, 4], [6, 11], [1, 5, 6], [3, 5, 7]] := rfl
  have hn1_10 : isNormCNF [[1, 2], [2, 8], [3, 4], [6, 11], [1, 5, 6], [3, 5, 7]] = true := rfl
  have hr0_11 : restrictCNF [[1, 2], [2, 8], [3, 4], [6, 11], [1, 5, 6], [3, 5, 7], [4, 8, 10], [7, 10, 11]] 11 false = [[6], [1, 2], [2, 8], [3, 4], [7, 10], [3, 5, 7], [4, 8, 10]] := rfl
  have hn0_11 : isNormCNF [[6], [1, 2], [2, 8], [3, 4], [7, 10], [3, 5, 7], [4, 8, 10]] = true := rfl
  have hr1_11 : restrictCNF [[1, 2], [2, 8], [3, 4], [6, 11], [1, 5, 6], [3, 5, 7], [4, 8, 10], [7, 10, 11]] 11 true = [[1, 2], [2, 8], [3, 4], [1, 5, 6], [3, 5, 7], [4, 8, 10]] := rfl
  have hn1_11 : isNormCNF [[1, 2], [2, 8], [3, 4], [1, 5, 6], [3, 5, 7], [4, 8, 10]] = true := rfl
  cnf_first_gate (vs := [1, 2, 3, 4, 5, 6, 7, 8, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_415) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_415) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_431) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_431)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_415) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_415) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_431) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_431)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_415) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_415) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_431) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_431)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_415) (fg_km1_d2 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_415) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_431) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_431)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_415) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_415) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_431) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_431)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_415) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_415) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_431) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_431)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_415) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_415) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_431) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_431)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_415) (fg_km1_d2 hn hn1_10 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_415) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_431) (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_431)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_415) (fg_km1_d2 hn hn1_11 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_415) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_431) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_431)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_433) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_436) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_437) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_437)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_438) (fg_km2_d2 hn hn0_2 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_439) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_437) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_437)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_222) (fg_km4 hn hn0_2 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_222) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_437) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_437)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_328) (fg_km2_d2 hn hn0_2 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_440) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_437) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_437)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_402) (fg_km4 hn hn0_2 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_402) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_437) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_437)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_443) (fg_km2_d2 hn hn0_2 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_445) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_437) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_437)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_446) (fg_km4 hn hn0_2 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_446) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_437) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_437)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_448) (fg_km2_d2 hn hn0_2 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_449) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_437) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_437)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_433) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_433) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_436) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_436)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_433) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_433) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_436) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_436)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_433) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_433) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_436) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_436)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_433) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_433) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_436) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_436)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_433) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_433) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_436) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_436)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_433) (fg_km1_d2 hn hn1_10 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_433) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_436) (fg_km1_d2 hn hn1_10 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_436)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_433) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_433) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_436) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_436)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_438) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_438) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_439) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_439)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_438) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_438) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_439) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_439)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_438) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_438) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_439) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_439)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_438) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_438) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_439) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_439)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_438) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_438) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_439) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_439)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_438) (fg_km1_d2 hn hn1_11 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_438) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_439) (fg_km1_d2 hn hn1_11 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_439)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_222) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_222) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_328) (fg_km2_d2 hn hn1_5 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_440)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_222) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_222) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_402) (fg_km3 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_222)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_222) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_222) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_443) (fg_km2_d2 hn hn1_5 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_445)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_222) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_222) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_446) (fg_km3 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_222)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_222) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_222) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_448) (fg_km2_d2 hn hn1_5 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_449)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_328) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_328) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_440) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_440)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_328) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_328) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_440) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_440)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_328) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_328) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_440) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_440)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_328) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_328) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_440) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_440)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_402) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_402) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_443) (fg_km2_d2 hn hn1_7 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_445)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_402) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_402) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_446) (fg_km3 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_402)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_402) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_402) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_448) (fg_km2_d2 hn hn1_7 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_449)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_443) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_443) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_445) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_445)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_443) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_443) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_445) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_445)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_446) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_446) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_448) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_449)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_Q3_451 : FcLB (evalCNF [[3, 4], [4, 8], [5, 6], [7, 11], [3, 5, 7], [6, 9, 11]]) 10 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_40

theorem s_COVER_Q3_452 : FcLB (evalCNF [[2], [3, 4], [4, 8], [5, 6], [7, 11], [3, 5, 7], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_451

theorem s_COVER_Q3_453 : FcLB (evalCNF [[3, 4], [3, 7], [4, 8], [7, 11], [8, 9], [6, 9, 11]]) 9 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_65

theorem s_COVER_Q3_454 : FcLB (evalCNF [[3, 4], [4, 8], [7, 11], [8, 9], [3, 5, 7], [6, 9, 11]]) 10 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_453

theorem s_COVER_Q3_455 : FcLB (evalCNF [[3, 4], [4, 8], [7, 11], [2, 8, 9], [3, 5, 7], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_454

theorem s_COVER_Q3_456 : FcLB (evalCNF [[1], [3, 4], [4, 8], [7, 11], [8, 9], [3, 5, 7], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_454

theorem s_COVER_Q3_457 : FcLB (evalCNF [[3, 4], [4, 8], [7, 11], [1, 5, 6], [3, 5, 7], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_451

theorem s_COVER_Q3_458 : FcLB (evalCNF [[1, 2], [1, 5], [5, 7], [7, 11], [9, 11], [2, 8, 9]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_110

theorem s_COVER_Q3_459 : FcLB (evalCNF [[1, 2], [5, 7], [7, 11], [1, 5, 6], [2, 8, 9], [6, 9, 11]]) 10 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_458

theorem s_COVER_Q3_460 : FcLB (evalCNF [[4], [1, 2], [5, 7], [7, 11], [1, 5, 6], [2, 8, 9], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_459

theorem s_COVER_Q3_461 : FcLB (evalCNF [[1, 2], [1, 6], [6, 9]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_462 : FcLB (evalCNF [[8], [1, 2], [1, 6], [6, 9]]) 5 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_461

theorem s_COVER_Q3_463 : FcLB (evalCNF [[1, 2], [1, 6], [6, 9], [2, 8, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_464 : FcLB (evalCNF [[1, 2], [1, 6], [4, 8], [6, 9], [2, 8, 9]]) 7 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_462 s_COVER_Q3_463

theorem s_COVER_Q3_465 : FcLB (evalCNF [[4, 8], [6, 9], [2, 8, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_466 : FcLB (evalCNF [[1, 2], [6, 9], [2, 8, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_467 : FcLB (evalCNF [[4], [6, 9]]) 2 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_367

theorem s_COVER_Q3_468 : FcLB (evalCNF [[4, 8], [6, 9]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_467

theorem s_COVER_Q3_469 : FcLB (evalCNF [[2], [4, 8], [6, 9]]) 4 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_468

theorem s_COVER_Q3_470 : FcLB (evalCNF [[8], [1, 2], [6, 9]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_372

theorem s_COVER_Q3_471 : FcLB (evalCNF [[8], [6, 9]]) 2 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_367

theorem s_COVER_Q3_472 : FcLB (evalCNF [[2], [8], [6, 9]]) 3 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_471

theorem s_COVER_Q3_473 : FcLB (evalCNF [[1, 2], [4, 8], [6, 9], [2, 8, 9]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 4) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_465 s_COVER_Q3_466 s_COVER_Q3_469 s_COVER_Q3_470 s_COVER_Q3_472

theorem s_COVER_Q3_474 : FcLB (evalCNF [[1, 2], [4, 8], [6, 9], [1, 5, 6], [2, 8, 9]]) 9 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_464 s_COVER_Q3_473

theorem s_COVER_Q3_475 : FcLB (evalCNF [[1, 2], [4, 8], [1, 5, 6], [2, 8, 9], [6, 9, 11]]) 10 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_474

theorem s_COVER_Q3_476 : FcLB (evalCNF [[1, 2], [4, 8], [7, 11], [1, 5, 6], [2, 8, 9], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_475

theorem s_COVER_Q3_477 : FcLB (evalCNF [[1, 2], [1, 6], [3, 4], [3, 7], [4, 8], [7, 11], [2, 8, 9], [6, 9, 11]]) 12 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_221

theorem s_COVER_Q3_478 : FcLB (evalCNF [[1, 2], [7, 11], [1, 5, 6], [2, 8, 9], [3, 5, 7], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_459

theorem s_COVER_Q3_479 : FcLB (evalCNF [[1, 2], [3, 4], [4, 8], [1, 5, 6], [2, 8, 9], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_475

theorem s_COVER_Q3_480 : FcLB (evalCNF [[1, 2], [2, 9], [5, 7], [7, 11], [1, 5, 6], [6, 9, 11]]) 9 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_110

theorem s_COVER_Q3_481 : FcLB (evalCNF [[1, 2], [2, 9], [7, 11], [1, 5, 6], [3, 5, 7], [6, 9, 11]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_480

theorem s_COVER_Q3_482 : FcLB (evalCNF [[4], [1, 2], [2, 9], [7, 11], [1, 5, 6], [3, 5, 7], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_481

theorem s_COVER_Q3_483 : FcLB (evalCNF [[2], [3, 4], [5, 6], [7, 11], [3, 5, 7], [6, 9, 11]]) 10 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_40

theorem s_COVER_Q3_484 : FcLB (evalCNF [[1, 2], [3, 4], [7, 11], [1, 5, 6], [3, 5, 7], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_483

theorem s_COVER_Q3_485 : FcLB (evalCNF [[1, 2], [3, 4], [4, 8], [6, 9], [1, 5, 6], [2, 8, 9]]) 10 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_474

theorem s_COVER_Q3_486 : FcLB (evalCNF [[7], [1, 2], [3, 4], [4, 8], [6, 9], [1, 5, 6], [2, 8, 9]]) 11 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_485

theorem s_COVER_Q3_487 : FcLB (evalCNF [[1, 2], [1, 5], [3, 4], [4, 8], [2, 8, 9], [3, 5, 7]]) 10 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_403

theorem s_COVER_Q3_488 : FcLB (evalCNF [[1, 2], [3, 4], [4, 8], [1, 5, 6], [2, 8, 9], [3, 5, 7]]) 11 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_487

theorem s_COVER_Q3_489 : FcLB (evalCNF [[1, 2], [3, 4], [4, 8], [7, 11], [1, 5, 6], [2, 8, 9], [3, 5, 7], [6, 9, 11]]) 14 :=
  have hn : isNormCNF [[1, 2], [3, 4], [4, 8], [7, 11], [1, 5, 6], [2, 8, 9], [3, 5, 7], [6, 9, 11]] = true := rfl
  have hr0_1 : restrictCNF [[1, 2], [3, 4], [4, 8], [7, 11], [1, 5, 6], [2, 8, 9], [3, 5, 7], [6, 9, 11]] 1 false = [[2], [3, 4], [4, 8], [5, 6], [7, 11], [3, 5, 7], [6, 9, 11]] := rfl
  have hr1_1 : restrictCNF [[1, 2], [3, 4], [4, 8], [7, 11], [1, 5, 6], [2, 8, 9], [3, 5, 7], [6, 9, 11]] 1 true = [[3, 4], [4, 8], [7, 11], [2, 8, 9], [3, 5, 7], [6, 9, 11]] := rfl
  have hr0_2 : restrictCNF [[1, 2], [3, 4], [4, 8], [7, 11], [1, 5, 6], [2, 8, 9], [3, 5, 7], [6, 9, 11]] 2 false = [[1], [3, 4], [4, 8], [7, 11], [8, 9], [3, 5, 7], [6, 9, 11]] := rfl
  have hn0_2 : isNormCNF [[1], [3, 4], [4, 8], [7, 11], [8, 9], [3, 5, 7], [6, 9, 11]] = true := rfl
  have hr1_2 : restrictCNF [[1, 2], [3, 4], [4, 8], [7, 11], [1, 5, 6], [2, 8, 9], [3, 5, 7], [6, 9, 11]] 2 true = [[3, 4], [4, 8], [7, 11], [1, 5, 6], [3, 5, 7], [6, 9, 11]] := rfl
  have hn1_2 : isNormCNF [[3, 4], [4, 8], [7, 11], [1, 5, 6], [3, 5, 7], [6, 9, 11]] = true := rfl
  have hr0_3 : restrictCNF [[1, 2], [3, 4], [4, 8], [7, 11], [1, 5, 6], [2, 8, 9], [3, 5, 7], [6, 9, 11]] 3 false = [[4], [1, 2], [5, 7], [7, 11], [1, 5, 6], [2, 8, 9], [6, 9, 11]] := rfl
  have hn0_3 : isNormCNF [[4], [1, 2], [5, 7], [7, 11], [1, 5, 6], [2, 8, 9], [6, 9, 11]] = true := rfl
  have hr1_3 : restrictCNF [[1, 2], [3, 4], [4, 8], [7, 11], [1, 5, 6], [2, 8, 9], [3, 5, 7], [6, 9, 11]] 3 true = [[1, 2], [4, 8], [7, 11], [1, 5, 6], [2, 8, 9], [6, 9, 11]] := rfl
  have hn1_3 : isNormCNF [[1, 2], [4, 8], [7, 11], [1, 5, 6], [2, 8, 9], [6, 9, 11]] = true := rfl
  have hr0_4 : restrictCNF [[1, 2], [3, 4], [4, 8], [7, 11], [1, 5, 6], [2, 8, 9], [3, 5, 7], [6, 9, 11]] 4 false = [[3], [8], [1, 2], [7, 11], [1, 5, 6], [6, 9, 11]] := rfl
  have hn0_4 : isNormCNF [[3], [8], [1, 2], [7, 11], [1, 5, 6], [6, 9, 11]] = true := rfl
  have hr1_4 : restrictCNF [[1, 2], [3, 4], [4, 8], [7, 11], [1, 5, 6], [2, 8, 9], [3, 5, 7], [6, 9, 11]] 4 true = [[1, 2], [7, 11], [1, 5, 6], [2, 8, 9], [3, 5, 7], [6, 9, 11]] := rfl
  have hn1_4 : isNormCNF [[1, 2], [7, 11], [1, 5, 6], [2, 8, 9], [3, 5, 7], [6, 9, 11]] = true := rfl
  have hr0_5 : restrictCNF [[1, 2], [3, 4], [4, 8], [7, 11], [1, 5, 6], [2, 8, 9], [3, 5, 7], [6, 9, 11]] 5 false = [[1, 2], [1, 6], [3, 4], [3, 7], [4, 8], [7, 11], [2, 8, 9], [6, 9, 11]] := rfl
  have hn0_5 : isNormCNF [[1, 2], [1, 6], [3, 4], [3, 7], [4, 8], [7, 11], [2, 8, 9], [6, 9, 11]] = true := rfl
  have hr1_5 : restrictCNF [[1, 2], [3, 4], [4, 8], [7, 11], [1, 5, 6], [2, 8, 9], [3, 5, 7], [6, 9, 11]] 5 true = [[1, 2], [3, 4], [4, 8], [7, 11], [2, 8, 9], [6, 9, 11]] := rfl
  have hn1_5 : isNormCNF [[1, 2], [3, 4], [4, 8], [7, 11], [2, 8, 9], [6, 9, 11]] = true := rfl
  have hr0_6 : restrictCNF [[1, 2], [3, 4], [4, 8], [7, 11], [1, 5, 6], [2, 8, 9], [3, 5, 7], [6, 9, 11]] 6 false = [[1, 2], [1, 5], [3, 4], [4, 8], [7, 11], [9, 11], [2, 8, 9], [3, 5, 7]] := rfl
  have hn0_6 : isNormCNF [[1, 2], [1, 5], [3, 4], [4, 8], [7, 11], [9, 11], [2, 8, 9], [3, 5, 7]] = true := rfl
  have hr1_6 : restrictCNF [[1, 2], [3, 4], [4, 8], [7, 11], [1, 5, 6], [2, 8, 9], [3, 5, 7], [6, 9, 11]] 6 true = [[1, 2], [3, 4], [4, 8], [7, 11], [2, 8, 9], [3, 5, 7]] := rfl
  have hn1_6 : isNormCNF [[1, 2], [3, 4], [4, 8], [7, 11], [2, 8, 9], [3, 5, 7]] = true := rfl
  have hr0_7 : restrictCNF [[1, 2], [3, 4], [4, 8], [7, 11], [1, 5, 6], [2, 8, 9], [3, 5, 7], [6, 9, 11]] 7 false = [[11], [1, 2], [3, 4], [3, 5], [4, 8], [1, 5, 6], [2, 8, 9]] := rfl
  have hn0_7 : isNormCNF [[11], [1, 2], [3, 4], [3, 5], [4, 8], [1, 5, 6], [2, 8, 9]] = true := rfl
  have hr1_7 : restrictCNF [[1, 2], [3, 4], [4, 8], [7, 11], [1, 5, 6], [2, 8, 9], [3, 5, 7], [6, 9, 11]] 7 true = [[1, 2], [3, 4], [4, 8], [1, 5, 6], [2, 8, 9], [6, 9, 11]] := rfl
  have hn1_7 : isNormCNF [[1, 2], [3, 4], [4, 8], [1, 5, 6], [2, 8, 9], [6, 9, 11]] = true := rfl
  have hr0_8 : restrictCNF [[1, 2], [3, 4], [4, 8], [7, 11], [1, 5, 6], [2, 8, 9], [3, 5, 7], [6, 9, 11]] 8 false = [[4], [1, 2], [2, 9], [7, 11], [1, 5, 6], [3, 5, 7], [6, 9, 11]] := rfl
  have hn0_8 : isNormCNF [[4], [1, 2], [2, 9], [7, 11], [1, 5, 6], [3, 5, 7], [6, 9, 11]] = true := rfl
  have hr1_8 : restrictCNF [[1, 2], [3, 4], [4, 8], [7, 11], [1, 5, 6], [2, 8, 9], [3, 5, 7], [6, 9, 11]] 8 true = [[1, 2], [3, 4], [7, 11], [1, 5, 6], [3, 5, 7], [6, 9, 11]] := rfl
  have hn1_8 : isNormCNF [[1, 2], [3, 4], [7, 11], [1, 5, 6], [3, 5, 7], [6, 9, 11]] = true := rfl
  have hr0_9 : restrictCNF [[1, 2], [3, 4], [4, 8], [7, 11], [1, 5, 6], [2, 8, 9], [3, 5, 7], [6, 9, 11]] 9 false = [[1, 2], [2, 8], [3, 4], [4, 8], [6, 11], [7, 11], [1, 5, 6], [3, 5, 7]] := rfl
  have hn0_9 : isNormCNF [[1, 2], [2, 8], [3, 4], [4, 8], [6, 11], [7, 11], [1, 5, 6], [3, 5, 7]] = true := rfl
  have hr1_9 : restrictCNF [[1, 2], [3, 4], [4, 8], [7, 11], [1, 5, 6], [2, 8, 9], [3, 5, 7], [6, 9, 11]] 9 true = [[1, 2], [3, 4], [4, 8], [7, 11], [1, 5, 6], [3, 5, 7]] := rfl
  have hn1_9 : isNormCNF [[1, 2], [3, 4], [4, 8], [7, 11], [1, 5, 6], [3, 5, 7]] = true := rfl
  have hr0_11 : restrictCNF [[1, 2], [3, 4], [4, 8], [7, 11], [1, 5, 6], [2, 8, 9], [3, 5, 7], [6, 9, 11]] 11 false = [[7], [1, 2], [3, 4], [4, 8], [6, 9], [1, 5, 6], [2, 8, 9]] := rfl
  have hn0_11 : isNormCNF [[7], [1, 2], [3, 4], [4, 8], [6, 9], [1, 5, 6], [2, 8, 9]] = true := rfl
  have hr1_11 : restrictCNF [[1, 2], [3, 4], [4, 8], [7, 11], [1, 5, 6], [2, 8, 9], [3, 5, 7], [6, 9, 11]] 11 true = [[1, 2], [3, 4], [4, 8], [1, 5, 6], [2, 8, 9], [3, 5, 7]] := rfl
  have hn1_11 : isNormCNF [[1, 2], [3, 4], [4, 8], [1, 5, 6], [2, 8, 9], [3, 5, 7]] = true := rfl
  cnf_first_gate (vs := [1, 2, 3, 4, 5, 6, 7, 8, 9, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_452) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_452) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_455) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_455)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_452) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_452) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_455) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_455)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_452) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_452) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_455) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_455)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_452) (fg_km1_d2 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_452) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_455) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_455)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_452) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_452) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_455) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_455)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_452) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_452) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_455) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_455)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_452) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_452) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_455) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_455)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_452) (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_452) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_455) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_455)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_452) (fg_km1_d2 hn hn1_11 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_452) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_455) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_455)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_456) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_456) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_457) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_457)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_456) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_456) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_457) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_457)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_456) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_456) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_457) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_457)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_456) (fg_km1_d2 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_456) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_457) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_457)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_456) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_456) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_457) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_457)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_456) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_456) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_457) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_457)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_456) (fg_km1_d2 hn hn1_9 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_456) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_457) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_457)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_456) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_456) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_457) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_457)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_460) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_460) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_476) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_476)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_460) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_460) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_476) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_476)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_460) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_460) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_476) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_476)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_460) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_460) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_476) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_476)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_460) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_460) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_476) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_476)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_460) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_460) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_476) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_476)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_460) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_460) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_476) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_476)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_477) (fg_km4 hn hn0_4 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_477) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_478) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_478)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_346) (fg_km4 hn hn0_4 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_346) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_478) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_478)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_405) (fg_km2_d2 hn hn0_4 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_479) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_478) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_478)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_482) (fg_km2_d2 hn hn0_4 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_484) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_478) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_478)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_446) (fg_km4 hn hn0_4 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_446) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_478) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_478)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_486) (fg_km2_d2 hn hn0_4 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_488) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_478) (fg_km1_d2 hn hn1_11 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_478)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_477) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_477) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_346) (fg_km3 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_477)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_477) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_477) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_405) (fg_km2_d2 hn hn1_5 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_479)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_477) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_477) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_482) (fg_km2_d2 hn hn1_5 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_484)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_477) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_477) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_446) (fg_km3 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_477)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_477) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_477) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_486) (fg_km2_d2 hn hn1_5 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_488)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_346) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_346) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_405) (fg_km2_d2 hn hn1_6 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_479)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_346) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_346) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_482) (fg_km2_d2 hn hn1_6 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_484)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_346) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_346) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_446) (fg_km3 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_346)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_346) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_346) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_486) (fg_km2_d2 hn hn1_6 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_488)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_405) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_405) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_479) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_479)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_405) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_405) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_479) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_479)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_405) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_405) (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_479) (fg_km1_d2 hn hn1_11 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_479)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_482) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_482) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_484) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_484)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_482) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_482) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_484) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_484)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_446) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_446) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_486) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_488)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_Q3_490 : FcLB (evalCNF [[3, 4], [4, 10], [5, 6], [7, 10], [3, 5, 7]]) 7 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_227 s_COVER_Q3_228

theorem s_COVER_Q3_491 : FcLB (evalCNF [[5, 6], [7, 10], [3, 5, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_492 : FcLB (evalCNF [[5, 6], [7, 10]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_240

theorem s_COVER_Q3_493 : FcLB (evalCNF [[3], [5, 6], [7, 10]]) 4 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_492

theorem s_COVER_Q3_494 : FcLB (evalCNF [[3, 4], [5, 6], [7, 10], [3, 5, 7]]) 7 :=
  cnf_f1_pair_cc (v1 := 4) (v2 := 6) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_491 s_COVER_Q3_230 s_COVER_Q3_493 s_COVER_Q3_236 s_COVER_Q3_241

theorem s_COVER_Q3_495 : FcLB (evalCNF [[3, 4], [5, 6], [7, 10], [3, 5, 7], [4, 8, 10]]) 9 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_490 s_COVER_Q3_494

theorem s_COVER_Q3_496 : FcLB (evalCNF [[3, 4], [5, 6], [6, 9], [7, 10], [3, 5, 7], [4, 8, 10]]) 10 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_495

theorem s_COVER_Q3_497 : FcLB (evalCNF [[2], [3, 4], [5, 6], [6, 9], [7, 10], [3, 5, 7], [4, 8, 10]]) 11 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_496

theorem s_COVER_Q3_498 : FcLB (evalCNF [[3, 4], [3, 7], [7, 10], [8, 9], [4, 8, 10]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_417 s_COVER_Q3_418

theorem s_COVER_Q3_499 : FcLB (evalCNF [[7, 10], [8, 9], [4, 8, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

end FcKernel.Certs
