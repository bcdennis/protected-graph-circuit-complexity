import FcKernel.CertHelpers
import FcKernel.Certs.COVER_Q3_e_c0

namespace FcKernel.Certs

theorem s_COVER_Q3_e_250 : FcLB (evalCNF [[0, 1], [0, 4], [8, 10], [1, 7, 8], [3, 7, 9], [6, 9, 10]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_249

theorem s_COVER_Q3_e_251 : FcLB (evalCNF [[2], [0, 1], [0, 4], [7, 9], [8, 10], [1, 7, 8], [6, 9, 10]]) 11 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_249

theorem s_COVER_Q3_e_252 : FcLB (evalCNF [[0, 1], [0, 4], [8, 10], [1, 7, 8], [2, 4, 6], [6, 9, 10]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_247

theorem s_COVER_Q3_e_253 : FcLB (evalCNF [[2, 3], [2, 6], [8, 10], [1, 7, 8], [3, 7, 9], [6, 9, 10]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_66

theorem s_COVER_Q3_e_254 : FcLB (evalCNF [[0], [2, 3], [2, 6], [8, 10], [1, 7, 8], [3, 7, 9], [6, 9, 10]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_253

theorem s_COVER_Q3_e_255 : FcLB (evalCNF [[0, 1], [8, 10], [1, 7, 8], [3, 7, 9], [6, 9, 10]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_172

theorem s_COVER_Q3_e_256 : FcLB (evalCNF [[0, 1], [2, 3], [8, 10], [1, 7, 8], [3, 7, 9], [6, 9, 10]]) 11 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_255

theorem s_COVER_Q3_e_257 : FcLB (evalCNF [[2, 3], [3, 9], [8, 10], [9, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_e_258 : FcLB (evalCNF [[4], [2, 3], [3, 9], [8, 10], [9, 10]]) 6 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_257

theorem s_COVER_Q3_e_259 : FcLB (evalCNF [[1], [4], [2, 3], [3, 9], [8, 10], [9, 10]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_258

theorem s_COVER_Q3_e_260 : FcLB (evalCNF [[3, 9], [8, 10], [9, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_e_261 : FcLB (evalCNF [[2], [3, 9], [8, 10], [9, 10]]) 5 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_260

theorem s_COVER_Q3_e_262 : FcLB (evalCNF [[2, 3], [2, 4], [3, 9], [8, 10], [9, 10]]) 7 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_e_261 s_COVER_Q3_e_257

theorem s_COVER_Q3_e_263 : FcLB (evalCNF [[1, 8], [2, 3], [2, 4], [3, 9], [8, 10], [9, 10]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_262

theorem s_COVER_Q3_e_264 : FcLB (evalCNF [[0, 4], [2, 3], [2, 4], [3, 9], [8, 10], [9, 10]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_262

theorem s_COVER_Q3_e_265 : FcLB (evalCNF [[1, 8], [8, 10], [9, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_e_266 : FcLB (evalCNF [[0], [1, 8], [8, 10], [9, 10]]) 5 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_265

theorem s_COVER_Q3_e_267 : FcLB (evalCNF [[0, 1], [1, 8], [8, 10], [9, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_e_268 : FcLB (evalCNF [[0, 1], [0, 4], [1, 8], [8, 10], [9, 10]]) 7 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_e_266 s_COVER_Q3_e_267

theorem s_COVER_Q3_e_269 : FcLB (evalCNF [[0, 1], [0, 4], [1, 8], [3, 9], [8, 10], [9, 10]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_268

theorem s_COVER_Q3_e_270 : FcLB (evalCNF [[0, 1], [0, 4], [1, 8], [2, 4], [8, 10], [9, 10]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_268

theorem s_COVER_Q3_e_271 : FcLB (evalCNF [[2, 3], [3, 9], [9, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_e_272 : FcLB (evalCNF [[8], [2, 3], [3, 9], [9, 10]]) 5 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_271

theorem s_COVER_Q3_e_273 : FcLB (evalCNF [[1, 8], [2, 3], [3, 9], [8, 10], [9, 10]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_e_272 s_COVER_Q3_e_257

theorem s_COVER_Q3_e_274 : FcLB (evalCNF [[0, 1], [1, 8], [2, 3], [3, 9], [8, 10], [9, 10]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_273

theorem s_COVER_Q3_e_275 : FcLB (evalCNF [[4], [2, 3], [3, 9], [9, 10]]) 5 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_271

theorem s_COVER_Q3_e_276 : FcLB (evalCNF [[0, 4], [2, 3], [2, 4], [3, 9], [9, 10]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_e_275 s_COVER_Q3_e_6

theorem s_COVER_Q3_e_277 : FcLB (evalCNF [[0, 1], [0, 4], [2, 3], [2, 4], [3, 9], [9, 10]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_276

theorem s_COVER_Q3_e_278 : FcLB (evalCNF [[0, 1], [1, 8], [8, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_e_279 : FcLB (evalCNF [[4], [0, 1], [1, 8], [8, 10]]) 5 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_278

theorem s_COVER_Q3_e_280 : FcLB (evalCNF [[0, 1], [0, 4], [1, 8], [2, 4], [8, 10]]) 7 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_e_279 s_COVER_Q3_e_95

theorem s_COVER_Q3_e_281 : FcLB (evalCNF [[0, 1], [0, 4], [1, 8], [2, 3], [2, 4], [8, 10]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_280

theorem s_COVER_Q3_e_282 : FcLB (evalCNF [[2, 3], [2, 4], [3, 9]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_e_283 : FcLB (evalCNF [[0], [2, 3], [2, 4], [3, 9]]) 5 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_282

theorem s_COVER_Q3_e_284 : FcLB (evalCNF [[0, 4], [2, 3], [2, 4], [3, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_e_285 : FcLB (evalCNF [[0, 1], [0, 4], [2, 3], [2, 4], [3, 9]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_e_283 s_COVER_Q3_e_284

theorem s_COVER_Q3_e_286 : FcLB (evalCNF [[0, 1], [0, 4], [1, 8], [2, 3], [2, 4], [3, 9]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_285

theorem s_COVER_Q3_e_287 : FcLB (evalCNF [[8], [2, 3], [2, 4], [3, 9], [9, 10]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_6

theorem s_COVER_Q3_e_288 : FcLB (evalCNF [[0], [8], [2, 3], [2, 4], [3, 9], [9, 10]]) 7 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_287

theorem s_COVER_Q3_e_289 : FcLB (evalCNF [[4], [0, 1], [1, 8], [8, 10], [9, 10]]) 6 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_267

theorem s_COVER_Q3_e_290 : FcLB (evalCNF [[3], [4], [0, 1], [1, 8], [8, 10], [9, 10]]) 7 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_289

theorem s_COVER_Q3_e_291 : FcLB (evalCNF [[9], [0, 1], [0, 4], [1, 8], [8, 10]]) 6 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_95

theorem s_COVER_Q3_e_292 : FcLB (evalCNF [[2], [9], [0, 1], [0, 4], [1, 8], [8, 10]]) 7 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_291

theorem s_COVER_Q3_e_293 : FcLB (evalCNF [[1, 8], [3, 9], [8, 10], [9, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_e_294 : FcLB (evalCNF [[2], [1, 8], [3, 9], [8, 10], [9, 10]]) 6 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_293

theorem s_COVER_Q3_e_295 : FcLB (evalCNF [[0], [2], [1, 8], [3, 9], [8, 10], [9, 10]]) 7 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_294

theorem s_COVER_Q3_e_296 : FcLB (evalCNF [[10], [0, 4], [2, 3], [2, 4], [3, 9]]) 6 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_284

theorem s_COVER_Q3_e_297 : FcLB (evalCNF [[1], [10], [0, 4], [2, 3], [2, 4], [3, 9]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_296

theorem s_COVER_Q3_e_298 : FcLB (evalCNF [[0, 1], [0, 4], [1, 8], [2, 4]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_e_299 : FcLB (evalCNF [[10], [0, 1], [0, 4], [1, 8], [2, 4]]) 6 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_298

theorem s_COVER_Q3_e_300 : FcLB (evalCNF [[3], [10], [0, 1], [0, 4], [1, 8], [2, 4]]) 7 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_299

theorem s_COVER_Q3_e_301 : FcLB (evalCNF [[0, 1], [0, 4], [1, 8], [2, 3], [2, 4], [3, 9], [8, 10], [9, 10]]) 11 :=
  have hn : isNormCNF [[0, 1], [0, 4], [1, 8], [2, 3], [2, 4], [3, 9], [8, 10], [9, 10]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [0, 4], [1, 8], [2, 3], [2, 4], [3, 9], [8, 10], [9, 10]] 0 false = [[1], [4], [2, 3], [3, 9], [8, 10], [9, 10]] := rfl
  have hn0_0 : isNormCNF [[1], [4], [2, 3], [3, 9], [8, 10], [9, 10]] = true := rfl
  have hr1_0 : restrictCNF [[0, 1], [0, 4], [1, 8], [2, 3], [2, 4], [3, 9], [8, 10], [9, 10]] 0 true = [[1, 8], [2, 3], [2, 4], [3, 9], [8, 10], [9, 10]] := rfl
  have hr0_1 : restrictCNF [[0, 1], [0, 4], [1, 8], [2, 3], [2, 4], [3, 9], [8, 10], [9, 10]] 1 false = [[0], [8], [2, 3], [2, 4], [3, 9], [9, 10]] := rfl
  have hn0_1 : isNormCNF [[0], [8], [2, 3], [2, 4], [3, 9], [9, 10]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [0, 4], [1, 8], [2, 3], [2, 4], [3, 9], [8, 10], [9, 10]] 1 true = [[0, 4], [2, 3], [2, 4], [3, 9], [8, 10], [9, 10]] := rfl
  have hn1_1 : isNormCNF [[0, 4], [2, 3], [2, 4], [3, 9], [8, 10], [9, 10]] = true := rfl
  have hr0_2 : restrictCNF [[0, 1], [0, 4], [1, 8], [2, 3], [2, 4], [3, 9], [8, 10], [9, 10]] 2 false = [[3], [4], [0, 1], [1, 8], [8, 10], [9, 10]] := rfl
  have hn0_2 : isNormCNF [[3], [4], [0, 1], [1, 8], [8, 10], [9, 10]] = true := rfl
  have hr1_2 : restrictCNF [[0, 1], [0, 4], [1, 8], [2, 3], [2, 4], [3, 9], [8, 10], [9, 10]] 2 true = [[0, 1], [0, 4], [1, 8], [3, 9], [8, 10], [9, 10]] := rfl
  have hn1_2 : isNormCNF [[0, 1], [0, 4], [1, 8], [3, 9], [8, 10], [9, 10]] = true := rfl
  have hr0_3 : restrictCNF [[0, 1], [0, 4], [1, 8], [2, 3], [2, 4], [3, 9], [8, 10], [9, 10]] 3 false = [[2], [9], [0, 1], [0, 4], [1, 8], [8, 10]] := rfl
  have hn0_3 : isNormCNF [[2], [9], [0, 1], [0, 4], [1, 8], [8, 10]] = true := rfl
  have hr1_3 : restrictCNF [[0, 1], [0, 4], [1, 8], [2, 3], [2, 4], [3, 9], [8, 10], [9, 10]] 3 true = [[0, 1], [0, 4], [1, 8], [2, 4], [8, 10], [9, 10]] := rfl
  have hn1_3 : isNormCNF [[0, 1], [0, 4], [1, 8], [2, 4], [8, 10], [9, 10]] = true := rfl
  have hr0_4 : restrictCNF [[0, 1], [0, 4], [1, 8], [2, 3], [2, 4], [3, 9], [8, 10], [9, 10]] 4 false = [[0], [2], [1, 8], [3, 9], [8, 10], [9, 10]] := rfl
  have hn0_4 : isNormCNF [[0], [2], [1, 8], [3, 9], [8, 10], [9, 10]] = true := rfl
  have hr1_4 : restrictCNF [[0, 1], [0, 4], [1, 8], [2, 3], [2, 4], [3, 9], [8, 10], [9, 10]] 4 true = [[0, 1], [1, 8], [2, 3], [3, 9], [8, 10], [9, 10]] := rfl
  have hn1_4 : isNormCNF [[0, 1], [1, 8], [2, 3], [3, 9], [8, 10], [9, 10]] = true := rfl
  have hr0_8 : restrictCNF [[0, 1], [0, 4], [1, 8], [2, 3], [2, 4], [3, 9], [8, 10], [9, 10]] 8 false = [[1], [10], [0, 4], [2, 3], [2, 4], [3, 9]] := rfl
  have hn0_8 : isNormCNF [[1], [10], [0, 4], [2, 3], [2, 4], [3, 9]] = true := rfl
  have hr1_8 : restrictCNF [[0, 1], [0, 4], [1, 8], [2, 3], [2, 4], [3, 9], [8, 10], [9, 10]] 8 true = [[0, 1], [0, 4], [2, 3], [2, 4], [3, 9], [9, 10]] := rfl
  have hn1_8 : isNormCNF [[0, 1], [0, 4], [2, 3], [2, 4], [3, 9], [9, 10]] = true := rfl
  have hr0_9 : restrictCNF [[0, 1], [0, 4], [1, 8], [2, 3], [2, 4], [3, 9], [8, 10], [9, 10]] 9 false = [[3], [10], [0, 1], [0, 4], [1, 8], [2, 4]] := rfl
  have hn0_9 : isNormCNF [[3], [10], [0, 1], [0, 4], [1, 8], [2, 4]] = true := rfl
  have hr1_9 : restrictCNF [[0, 1], [0, 4], [1, 8], [2, 3], [2, 4], [3, 9], [8, 10], [9, 10]] 9 true = [[0, 1], [0, 4], [1, 8], [2, 3], [2, 4], [8, 10]] := rfl
  have hn1_9 : isNormCNF [[0, 1], [0, 4], [1, 8], [2, 3], [2, 4], [8, 10]] = true := rfl
  have hr0_10 : restrictCNF [[0, 1], [0, 4], [1, 8], [2, 3], [2, 4], [3, 9], [8, 10], [9, 10]] 10 false = [[8], [9], [0, 1], [0, 4], [2, 3], [2, 4]] := rfl
  have hn0_10 : isNormCNF [[8], [9], [0, 1], [0, 4], [2, 3], [2, 4]] = true := rfl
  have hr1_10 : restrictCNF [[0, 1], [0, 4], [1, 8], [2, 3], [2, 4], [3, 9], [8, 10], [9, 10]] 10 true = [[0, 1], [0, 4], [1, 8], [2, 3], [2, 4], [3, 9]] := rfl
  have hn1_10 : isNormCNF [[0, 1], [0, 4], [1, 8], [2, 3], [2, 4], [3, 9]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 4, 8, 9, 10]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_1 hr0_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_259 rfl (le_of_ble rfl) s_COVER_Q3_e_263) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_264) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_263) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_263)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_2 hr0_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_259 rfl (le_of_ble rfl) s_COVER_Q3_e_263) (fg_km2_d2 hn hn0_0 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_269) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_263) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_263)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_259 rfl (le_of_ble rfl) s_COVER_Q3_e_263) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_270) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_263) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_263)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_259 rfl (le_of_ble rfl) s_COVER_Q3_e_263) (fg_km2_d2 hn hn0_0 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_274) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_263) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_263)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_259 rfl (le_of_ble rfl) s_COVER_Q3_e_263) (fg_km2_d2 hn hn0_0 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_277) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_263) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_263)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_259 rfl (le_of_ble rfl) s_COVER_Q3_e_263) (fg_km2_d2 hn hn0_0 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_281) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_263) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_263)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_0 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_259 rfl (le_of_ble rfl) s_COVER_Q3_e_263) (fg_km2_d2 hn hn0_0 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_286) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_263) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_263)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_2 hr0_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_288 rfl (le_of_ble rfl) s_COVER_Q3_e_264) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_269) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_264) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_264)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_288 rfl (le_of_ble rfl) s_COVER_Q3_e_264) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_270) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_264) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_264)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_288 rfl (le_of_ble rfl) s_COVER_Q3_e_264) (fg_km2_d2 hn hn0_1 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_274) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_264) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_264)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_288 rfl (le_of_ble rfl) s_COVER_Q3_e_264) (fg_km2_d2 hn hn0_1 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_277) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_264) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_264)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_288 rfl (le_of_ble rfl) s_COVER_Q3_e_264) (fg_km2_d2 hn hn0_1 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_281) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_264) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_264)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_288 rfl (le_of_ble rfl) s_COVER_Q3_e_264) (fg_km2_d2 hn hn0_1 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_286) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_264) (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_264)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_290 rfl (le_of_ble rfl) s_COVER_Q3_e_269) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_270) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_269) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_269)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_290 rfl (le_of_ble rfl) s_COVER_Q3_e_269) (fg_km2_d2 hn hn0_2 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_274) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_269) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_269)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_290 rfl (le_of_ble rfl) s_COVER_Q3_e_269) (fg_km2_d2 hn hn0_2 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_277) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_269) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_269)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_290 rfl (le_of_ble rfl) s_COVER_Q3_e_269) (fg_km2_d2 hn hn0_2 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_281) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_269) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_269)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_2 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_290 rfl (le_of_ble rfl) s_COVER_Q3_e_269) (fg_km2_d2 hn hn0_2 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_286) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_269) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_269)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_292 rfl (le_of_ble rfl) s_COVER_Q3_e_270) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_274) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_270) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_270)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_292 rfl (le_of_ble rfl) s_COVER_Q3_e_270) (fg_km2_d2 hn hn0_3 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_277) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_270) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_270)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_292 rfl (le_of_ble rfl) s_COVER_Q3_e_270) (fg_km2_d2 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_281) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_270) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_270)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_292 rfl (le_of_ble rfl) s_COVER_Q3_e_270) (fg_km2_d2 hn hn0_3 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_286) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_270) (fg_km1_d2 hn hn1_10 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_270)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_295 rfl (le_of_ble rfl) s_COVER_Q3_e_274) (fg_km2_d2 hn hn0_4 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_277) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_274) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_274)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_295 rfl (le_of_ble rfl) s_COVER_Q3_e_274) (fg_km2_d2 hn hn0_4 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_281) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_274) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_274)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_4 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_295 rfl (le_of_ble rfl) s_COVER_Q3_e_274) (fg_km2_d2 hn hn0_4 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_286) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_274) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_274)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_297 rfl (le_of_ble rfl) s_COVER_Q3_e_277) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_281) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_277) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_277)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_297 rfl (le_of_ble rfl) s_COVER_Q3_e_277) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_286) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_277) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_277)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_300 rfl (le_of_ble rfl) s_COVER_Q3_e_281) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_286) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_281) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_281)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_Q3_e_302 : FcLB (evalCNF [[0, 1], [0, 4], [2, 3], [2, 4], [8, 10], [9, 10], [1, 7, 8], [3, 7, 9]]) 12 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_301

theorem s_COVER_Q3_e_303 : FcLB (evalCNF [[0, 1], [0, 4], [1, 8], [2, 3], [3, 9], [8, 10], [2, 4, 6], [6, 9, 10]]) 12 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_301

theorem s_COVER_Q3_e_304 : FcLB (evalCNF [[2, 3], [3, 7]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_e_305 : FcLB (evalCNF [[4], [2, 3], [3, 7]]) 3 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_304

theorem s_COVER_Q3_e_306 : FcLB (evalCNF [[1], [4], [2, 3], [3, 7]]) 4 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_305

theorem s_COVER_Q3_e_307 : FcLB (evalCNF [[1, 7], [2, 3], [2, 4], [3, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_e_308 : FcLB (evalCNF [[0, 4], [2, 3], [2, 4], [3, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_e_309 : FcLB (evalCNF [[0, 1], [0, 4], [1, 7], [3, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_e_310 : FcLB (evalCNF [[0, 1], [0, 4], [1, 7], [2, 4]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_e_311 : FcLB (evalCNF [[0, 1], [1, 7], [2, 3], [3, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_e_312 : FcLB (evalCNF [[0, 1], [0, 4], [2, 3], [2, 4]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_e_313 : FcLB (evalCNF [[2, 3], [2, 4]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_e_314 : FcLB (evalCNF [[7], [2, 3], [2, 4]]) 3 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_313

theorem s_COVER_Q3_e_315 : FcLB (evalCNF [[0], [7], [2, 3], [2, 4]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_314

theorem s_COVER_Q3_e_316 : FcLB (evalCNF [[0, 1], [1, 7]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_e_317 : FcLB (evalCNF [[4], [0, 1], [1, 7]]) 3 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_316

theorem s_COVER_Q3_e_318 : FcLB (evalCNF [[3], [4], [0, 1], [1, 7]]) 4 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_317

theorem s_COVER_Q3_e_319 : FcLB (evalCNF [[0, 1], [0, 4]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_e_320 : FcLB (evalCNF [[7], [0, 1], [0, 4]]) 3 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_319

theorem s_COVER_Q3_e_321 : FcLB (evalCNF [[2], [7], [0, 1], [0, 4]]) 4 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_320

theorem s_COVER_Q3_e_322 : FcLB (evalCNF [[1, 7], [3, 7]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_e_323 : FcLB (evalCNF [[2], [1, 7], [3, 7]]) 3 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_322

theorem s_COVER_Q3_e_324 : FcLB (evalCNF [[0], [2], [1, 7], [3, 7]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_323

theorem s_COVER_Q3_e_325 : FcLB (evalCNF [[0, 1], [0, 4], [1, 7], [2, 3], [2, 4], [3, 7]]) 8 :=
  have hn : isNormCNF [[0, 1], [0, 4], [1, 7], [2, 3], [2, 4], [3, 7]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [0, 4], [1, 7], [2, 3], [2, 4], [3, 7]] 0 false = [[1], [4], [2, 3], [3, 7]] := rfl
  have hn0_0 : isNormCNF [[1], [4], [2, 3], [3, 7]] = true := rfl
  have hr1_0 : restrictCNF [[0, 1], [0, 4], [1, 7], [2, 3], [2, 4], [3, 7]] 0 true = [[1, 7], [2, 3], [2, 4], [3, 7]] := rfl
  have hr0_1 : restrictCNF [[0, 1], [0, 4], [1, 7], [2, 3], [2, 4], [3, 7]] 1 false = [[0], [7], [2, 3], [2, 4]] := rfl
  have hn0_1 : isNormCNF [[0], [7], [2, 3], [2, 4]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [0, 4], [1, 7], [2, 3], [2, 4], [3, 7]] 1 true = [[0, 4], [2, 3], [2, 4], [3, 7]] := rfl
  have hn1_1 : isNormCNF [[0, 4], [2, 3], [2, 4], [3, 7]] = true := rfl
  have hr0_2 : restrictCNF [[0, 1], [0, 4], [1, 7], [2, 3], [2, 4], [3, 7]] 2 false = [[3], [4], [0, 1], [1, 7]] := rfl
  have hn0_2 : isNormCNF [[3], [4], [0, 1], [1, 7]] = true := rfl
  have hr1_2 : restrictCNF [[0, 1], [0, 4], [1, 7], [2, 3], [2, 4], [3, 7]] 2 true = [[0, 1], [0, 4], [1, 7], [3, 7]] := rfl
  have hn1_2 : isNormCNF [[0, 1], [0, 4], [1, 7], [3, 7]] = true := rfl
  have hr0_3 : restrictCNF [[0, 1], [0, 4], [1, 7], [2, 3], [2, 4], [3, 7]] 3 false = [[2], [7], [0, 1], [0, 4]] := rfl
  have hn0_3 : isNormCNF [[2], [7], [0, 1], [0, 4]] = true := rfl
  have hr1_3 : restrictCNF [[0, 1], [0, 4], [1, 7], [2, 3], [2, 4], [3, 7]] 3 true = [[0, 1], [0, 4], [1, 7], [2, 4]] := rfl
  have hn1_3 : isNormCNF [[0, 1], [0, 4], [1, 7], [2, 4]] = true := rfl
  have hr0_4 : restrictCNF [[0, 1], [0, 4], [1, 7], [2, 3], [2, 4], [3, 7]] 4 false = [[0], [2], [1, 7], [3, 7]] := rfl
  have hn0_4 : isNormCNF [[0], [2], [1, 7], [3, 7]] = true := rfl
  have hr1_4 : restrictCNF [[0, 1], [0, 4], [1, 7], [2, 3], [2, 4], [3, 7]] 4 true = [[0, 1], [1, 7], [2, 3], [3, 7]] := rfl
  have hn1_4 : isNormCNF [[0, 1], [1, 7], [2, 3], [3, 7]] = true := rfl
  have hr0_7 : restrictCNF [[0, 1], [0, 4], [1, 7], [2, 3], [2, 4], [3, 7]] 7 false = [[1], [3], [0, 4], [2, 4]] := rfl
  have hn0_7 : isNormCNF [[1], [3], [0, 4], [2, 4]] = true := rfl
  have hr1_7 : restrictCNF [[0, 1], [0, 4], [1, 7], [2, 3], [2, 4], [3, 7]] 7 true = [[0, 1], [0, 4], [2, 3], [2, 4]] := rfl
  have hn1_7 : isNormCNF [[0, 1], [0, 4], [2, 3], [2, 4]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 4, 7]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_1 hr0_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_306 rfl (le_of_ble rfl) s_COVER_Q3_e_307) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_308) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_307) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_307)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_2 hr0_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_306 rfl (le_of_ble rfl) s_COVER_Q3_e_307) (fg_km2_d2 hn hn0_0 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_309) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_307) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_307)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_306 rfl (le_of_ble rfl) s_COVER_Q3_e_307) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_310) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_307) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_307)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_306 rfl (le_of_ble rfl) s_COVER_Q3_e_307) (fg_km2_d2 hn hn0_0 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_311) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_307) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_307)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_306 rfl (le_of_ble rfl) s_COVER_Q3_e_307) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_312) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_307) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_307)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_2 hr0_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_315 rfl (le_of_ble rfl) s_COVER_Q3_e_308) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_309) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_308) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_308)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_315 rfl (le_of_ble rfl) s_COVER_Q3_e_308) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_310) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_308) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_308)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_315 rfl (le_of_ble rfl) s_COVER_Q3_e_308) (fg_km2_d2 hn hn0_1 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_311) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_308) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_308)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_315 rfl (le_of_ble rfl) s_COVER_Q3_e_308) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_312) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_308) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_308)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_318 rfl (le_of_ble rfl) s_COVER_Q3_e_309) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_310) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_309) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_309)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_318 rfl (le_of_ble rfl) s_COVER_Q3_e_309) (fg_km2_d2 hn hn0_2 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_311) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_309) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_309)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_318 rfl (le_of_ble rfl) s_COVER_Q3_e_309) (fg_km2_d2 hn hn0_2 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_312) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_309) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_309)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_321 rfl (le_of_ble rfl) s_COVER_Q3_e_310) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_311) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_310) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_310)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_321 rfl (le_of_ble rfl) s_COVER_Q3_e_310) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_312) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_310) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_310)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_324 rfl (le_of_ble rfl) s_COVER_Q3_e_311) (fg_km2_d2 hn hn0_4 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_312) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_311) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_311)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_COVER_Q3_e_326 : FcLB (evalCNF [[0, 1], [0, 4], [1, 7], [2, 3], [2, 4], [3, 7, 9]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_325

theorem s_COVER_Q3_e_327 : FcLB (evalCNF [[0, 1], [0, 4], [1, 7], [2, 3], [2, 4, 6], [3, 7, 9]]) 10 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_326

theorem s_COVER_Q3_e_328 : FcLB (evalCNF [[10], [0, 1], [0, 4], [1, 7], [2, 3], [2, 4, 6], [3, 7, 9]]) 11 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_327

theorem s_COVER_Q3_e_329 : FcLB (evalCNF [[0, 1], [0, 4], [2, 3], [2, 4, 6], [3, 7, 9], [6, 9, 10]]) 11 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_244

theorem s_COVER_Q3_e_330 : FcLB (evalCNF [[2, 3], [3, 7], [6, 10], [7, 8], [8, 10], [2, 4, 6]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_65

theorem s_COVER_Q3_e_331 : FcLB (evalCNF [[0], [2, 3], [3, 7], [6, 10], [7, 8], [8, 10], [2, 4, 6]]) 10 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_330

theorem s_COVER_Q3_e_332 : FcLB (evalCNF [[0, 1], [0, 4], [1, 8], [6, 10], [8, 10], [2, 4, 6]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_110

theorem s_COVER_Q3_e_333 : FcLB (evalCNF [[3], [0, 1], [0, 4], [1, 8], [6, 10], [8, 10], [2, 4, 6]]) 10 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_332

theorem s_COVER_Q3_e_334 : FcLB (evalCNF [[2, 6], [6, 10], [8, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_e_335 : FcLB (evalCNF [[3], [2, 6], [6, 10], [8, 10]]) 5 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_334

theorem s_COVER_Q3_e_336 : FcLB (evalCNF [[2, 3], [2, 6], [3, 7], [6, 10], [8, 10]]) 7 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_e_335 s_COVER_Q3_e_50

theorem s_COVER_Q3_e_337 : FcLB (evalCNF [[2, 3], [3, 7], [6, 10], [8, 10], [2, 4, 6]]) 8 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_336

theorem s_COVER_Q3_e_338 : FcLB (evalCNF [[0, 4], [2, 3], [3, 7], [6, 10], [8, 10], [2, 4, 6]]) 9 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_337

theorem s_COVER_Q3_e_339 : FcLB (evalCNF [[0, 4], [6, 10], [2, 4, 6]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_e_340 : FcLB (evalCNF [[0], [6, 10]]) 2 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_31

theorem s_COVER_Q3_e_341 : FcLB (evalCNF [[0, 4], [6, 10]]) 3 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_340

theorem s_COVER_Q3_e_342 : FcLB (evalCNF [[2], [0, 4], [6, 10]]) 4 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_341

theorem s_COVER_Q3_e_343 : FcLB (evalCNF [[0, 4], [2, 3], [6, 10], [2, 4, 6]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 3) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_e_29 s_COVER_Q3_e_339 s_COVER_Q3_e_37 s_COVER_Q3_e_342 s_COVER_Q3_e_38

theorem s_COVER_Q3_e_344 : FcLB (evalCNF [[0, 4], [2, 3], [6, 10], [8, 10], [2, 4, 6]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_343

theorem s_COVER_Q3_e_345 : FcLB (evalCNF [[0, 1], [0, 4], [2, 3], [6, 10], [8, 10], [2, 4, 6]]) 9 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_344

theorem s_COVER_Q3_e_346 : FcLB (evalCNF [[0, 1], [0, 4], [2, 3], [3, 7], [6, 10], [8, 10], [1, 7, 8], [2, 4, 6]]) 12 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 7) (a1 := true) (a2 := true)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_e_331 s_COVER_Q3_e_333 s_COVER_Q3_e_338 s_COVER_Q3_e_345 s_COVER_Q3_e_344

theorem s_COVER_Q3_e_347 : FcLB (evalCNF [[0, 1], [0, 4], [2, 3], [6, 9], [2, 4, 6], [3, 7, 9]]) 10 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_243

theorem s_COVER_Q3_e_348 : FcLB (evalCNF [[8], [0, 1], [0, 4], [2, 3], [6, 9], [2, 4, 6], [3, 7, 9]]) 11 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_347

theorem s_COVER_Q3_e_349 : FcLB (evalCNF [[0, 1], [0, 4], [2, 3], [2, 4], [1, 7, 8], [3, 7, 9]]) 10 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_326

theorem s_COVER_Q3_e_350 : FcLB (evalCNF [[0, 1], [0, 4], [2, 3], [1, 7, 8], [2, 4, 6], [3, 7, 9]]) 11 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_349

theorem s_COVER_Q3_e_351 : FcLB (evalCNF [[0, 1], [0, 4], [2, 3], [8, 10], [1, 7, 8], [2, 4, 6], [3, 7, 9], [6, 9, 10]]) 14 :=
  have hn : isNormCNF [[0, 1], [0, 4], [2, 3], [8, 10], [1, 7, 8], [2, 4, 6], [3, 7, 9], [6, 9, 10]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [0, 4], [2, 3], [8, 10], [1, 7, 8], [2, 4, 6], [3, 7, 9], [6, 9, 10]] 0 false = [[1], [4], [2, 3], [8, 10], [3, 7, 9], [6, 9, 10]] := rfl
  have hn0_0 : isNormCNF [[1], [4], [2, 3], [8, 10], [3, 7, 9], [6, 9, 10]] = true := rfl
  have hr1_0 : restrictCNF [[0, 1], [0, 4], [2, 3], [8, 10], [1, 7, 8], [2, 4, 6], [3, 7, 9], [6, 9, 10]] 0 true = [[2, 3], [8, 10], [1, 7, 8], [2, 4, 6], [3, 7, 9], [6, 9, 10]] := rfl
  have hr0_1 : restrictCNF [[0, 1], [0, 4], [2, 3], [8, 10], [1, 7, 8], [2, 4, 6], [3, 7, 9], [6, 9, 10]] 1 false = [[0], [2, 3], [7, 8], [8, 10], [2, 4, 6], [3, 7, 9], [6, 9, 10]] := rfl
  have hn0_1 : isNormCNF [[0], [2, 3], [7, 8], [8, 10], [2, 4, 6], [3, 7, 9], [6, 9, 10]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [0, 4], [2, 3], [8, 10], [1, 7, 8], [2, 4, 6], [3, 7, 9], [6, 9, 10]] 1 true = [[0, 4], [2, 3], [8, 10], [2, 4, 6], [3, 7, 9], [6, 9, 10]] := rfl
  have hn1_1 : isNormCNF [[0, 4], [2, 3], [8, 10], [2, 4, 6], [3, 7, 9], [6, 9, 10]] = true := rfl
  have hr0_2 : restrictCNF [[0, 1], [0, 4], [2, 3], [8, 10], [1, 7, 8], [2, 4, 6], [3, 7, 9], [6, 9, 10]] 2 false = [[3], [0, 1], [0, 4], [4, 6], [8, 10], [1, 7, 8], [6, 9, 10]] := rfl
  have hn0_2 : isNormCNF [[3], [0, 1], [0, 4], [4, 6], [8, 10], [1, 7, 8], [6, 9, 10]] = true := rfl
  have hr1_2 : restrictCNF [[0, 1], [0, 4], [2, 3], [8, 10], [1, 7, 8], [2, 4, 6], [3, 7, 9], [6, 9, 10]] 2 true = [[0, 1], [0, 4], [8, 10], [1, 7, 8], [3, 7, 9], [6, 9, 10]] := rfl
  have hn1_2 : isNormCNF [[0, 1], [0, 4], [8, 10], [1, 7, 8], [3, 7, 9], [6, 9, 10]] = true := rfl
  have hr0_3 : restrictCNF [[0, 1], [0, 4], [2, 3], [8, 10], [1, 7, 8], [2, 4, 6], [3, 7, 9], [6, 9, 10]] 3 false = [[2], [0, 1], [0, 4], [7, 9], [8, 10], [1, 7, 8], [6, 9, 10]] := rfl
  have hn0_3 : isNormCNF [[2], [0, 1], [0, 4], [7, 9], [8, 10], [1, 7, 8], [6, 9, 10]] = true := rfl
  have hr1_3 : restrictCNF [[0, 1], [0, 4], [2, 3], [8, 10], [1, 7, 8], [2, 4, 6], [3, 7, 9], [6, 9, 10]] 3 true = [[0, 1], [0, 4], [8, 10], [1, 7, 8], [2, 4, 6], [6, 9, 10]] := rfl
  have hn1_3 : isNormCNF [[0, 1], [0, 4], [8, 10], [1, 7, 8], [2, 4, 6], [6, 9, 10]] = true := rfl
  have hr0_4 : restrictCNF [[0, 1], [0, 4], [2, 3], [8, 10], [1, 7, 8], [2, 4, 6], [3, 7, 9], [6, 9, 10]] 4 false = [[0], [2, 3], [2, 6], [8, 10], [1, 7, 8], [3, 7, 9], [6, 9, 10]] := rfl
  have hn0_4 : isNormCNF [[0], [2, 3], [2, 6], [8, 10], [1, 7, 8], [3, 7, 9], [6, 9, 10]] = true := rfl
  have hr1_4 : restrictCNF [[0, 1], [0, 4], [2, 3], [8, 10], [1, 7, 8], [2, 4, 6], [3, 7, 9], [6, 9, 10]] 4 true = [[0, 1], [2, 3], [8, 10], [1, 7, 8], [3, 7, 9], [6, 9, 10]] := rfl
  have hn1_4 : isNormCNF [[0, 1], [2, 3], [8, 10], [1, 7, 8], [3, 7, 9], [6, 9, 10]] = true := rfl
  have hr0_6 : restrictCNF [[0, 1], [0, 4], [2, 3], [8, 10], [1, 7, 8], [2, 4, 6], [3, 7, 9], [6, 9, 10]] 6 false = [[0, 1], [0, 4], [2, 3], [2, 4], [8, 10], [9, 10], [1, 7, 8], [3, 7, 9]] := rfl
  have hn0_6 : isNormCNF [[0, 1], [0, 4], [2, 3], [2, 4], [8, 10], [9, 10], [1, 7, 8], [3, 7, 9]] = true := rfl
  have hr1_6 : restrictCNF [[0, 1], [0, 4], [2, 3], [8, 10], [1, 7, 8], [2, 4, 6], [3, 7, 9], [6, 9, 10]] 6 true = [[0, 1], [0, 4], [2, 3], [8, 10], [1, 7, 8], [3, 7, 9]] := rfl
  have hn1_6 : isNormCNF [[0, 1], [0, 4], [2, 3], [8, 10], [1, 7, 8], [3, 7, 9]] = true := rfl
  have hr0_7 : restrictCNF [[0, 1], [0, 4], [2, 3], [8, 10], [1, 7, 8], [2, 4, 6], [3, 7, 9], [6, 9, 10]] 7 false = [[0, 1], [0, 4], [1, 8], [2, 3], [3, 9], [8, 10], [2, 4, 6], [6, 9, 10]] := rfl
  have hn0_7 : isNormCNF [[0, 1], [0, 4], [1, 8], [2, 3], [3, 9], [8, 10], [2, 4, 6], [6, 9, 10]] = true := rfl
  have hr1_7 : restrictCNF [[0, 1], [0, 4], [2, 3], [8, 10], [1, 7, 8], [2, 4, 6], [3, 7, 9], [6, 9, 10]] 7 true = [[0, 1], [0, 4], [2, 3], [8, 10], [2, 4, 6], [6, 9, 10]] := rfl
  have hn1_7 : isNormCNF [[0, 1], [0, 4], [2, 3], [8, 10], [2, 4, 6], [6, 9, 10]] = true := rfl
  have hr0_8 : restrictCNF [[0, 1], [0, 4], [2, 3], [8, 10], [1, 7, 8], [2, 4, 6], [3, 7, 9], [6, 9, 10]] 8 false = [[10], [0, 1], [0, 4], [1, 7], [2, 3], [2, 4, 6], [3, 7, 9]] := rfl
  have hn0_8 : isNormCNF [[10], [0, 1], [0, 4], [1, 7], [2, 3], [2, 4, 6], [3, 7, 9]] = true := rfl
  have hr1_8 : restrictCNF [[0, 1], [0, 4], [2, 3], [8, 10], [1, 7, 8], [2, 4, 6], [3, 7, 9], [6, 9, 10]] 8 true = [[0, 1], [0, 4], [2, 3], [2, 4, 6], [3, 7, 9], [6, 9, 10]] := rfl
  have hn1_8 : isNormCNF [[0, 1], [0, 4], [2, 3], [2, 4, 6], [3, 7, 9], [6, 9, 10]] = true := rfl
  have hr0_9 : restrictCNF [[0, 1], [0, 4], [2, 3], [8, 10], [1, 7, 8], [2, 4, 6], [3, 7, 9], [6, 9, 10]] 9 false = [[0, 1], [0, 4], [2, 3], [3, 7], [6, 10], [8, 10], [1, 7, 8], [2, 4, 6]] := rfl
  have hn0_9 : isNormCNF [[0, 1], [0, 4], [2, 3], [3, 7], [6, 10], [8, 10], [1, 7, 8], [2, 4, 6]] = true := rfl
  have hr1_9 : restrictCNF [[0, 1], [0, 4], [2, 3], [8, 10], [1, 7, 8], [2, 4, 6], [3, 7, 9], [6, 9, 10]] 9 true = [[0, 1], [0, 4], [2, 3], [8, 10], [1, 7, 8], [2, 4, 6]] := rfl
  have hn1_9 : isNormCNF [[0, 1], [0, 4], [2, 3], [8, 10], [1, 7, 8], [2, 4, 6]] = true := rfl
  have hr0_10 : restrictCNF [[0, 1], [0, 4], [2, 3], [8, 10], [1, 7, 8], [2, 4, 6], [3, 7, 9], [6, 9, 10]] 10 false = [[8], [0, 1], [0, 4], [2, 3], [6, 9], [2, 4, 6], [3, 7, 9]] := rfl
  have hn0_10 : isNormCNF [[8], [0, 1], [0, 4], [2, 3], [6, 9], [2, 4, 6], [3, 7, 9]] = true := rfl
  have hr1_10 : restrictCNF [[0, 1], [0, 4], [2, 3], [8, 10], [1, 7, 8], [2, 4, 6], [3, 7, 9], [6, 9, 10]] 10 true = [[0, 1], [0, 4], [2, 3], [1, 7, 8], [2, 4, 6], [3, 7, 9]] := rfl
  have hn1_10 : isNormCNF [[0, 1], [0, 4], [2, 3], [1, 7, 8], [2, 4, 6], [3, 7, 9]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 4, 6, 7, 8, 9, 10]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_225) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_245) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_246) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_246)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_248) (fg_km2_d2 hn hn0_0 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_250) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_246) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_246)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_251) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_252) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_246) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_246)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_254) (fg_km2_d2 hn hn0_0 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_256) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_246) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_246)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_302) (fg_km4 hn hn0_0 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_302) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_246) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_246)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_303) (fg_km4 hn hn0_0 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_303) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_246) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_246)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_328) (fg_km2_d2 hn hn0_0 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_329) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_246) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_246)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_346) (fg_km4 hn hn0_0 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_346) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_246) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_246)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_348) (fg_km2_d2 hn hn0_0 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_350) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_246) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_246)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_225) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_225) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_245) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_245)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_225) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_225) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_245) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_245)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_225) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_225) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_245) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_245)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_225) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_225) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_245) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_245)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_225) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_225) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_245) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_245)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_225) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_225) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_245) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_245)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_225) (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_225) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_245) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_245)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_225) (fg_km1_d2 hn hn1_10 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_225) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_245) (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_245)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_248) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_248) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_250) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_250)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_248) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_248) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_250) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_250)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_248) (fg_km1_d2 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_248) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_250) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_250)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_248) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_248) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_250) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_250)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_248) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_248) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_250) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_250)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_248) (fg_km1_d2 hn hn1_9 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_248) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_250) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_250)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_248) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_248) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_250) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_250)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_251) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_251) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_252) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_252)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_251) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_251) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_252) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_252)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_251) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_251) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_252) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_252)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_251) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_251) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_252) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_252)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_251) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_251) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_252) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_252)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_251) (fg_km1_d2 hn hn1_10 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_251) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_252) (fg_km1_d2 hn hn1_10 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_252)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_254) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_254) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_256) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_256)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_254) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_254) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_256) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_256)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_254) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_254) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_256) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_256)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_254) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_254) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_256) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_256)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_254) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_254) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_256) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_256)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_302) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_302) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_303) (fg_km3 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_302)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_302) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_302) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_328) (fg_km2_d2 hn hn1_6 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_329)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_302) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_302) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_346) (fg_km3 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_302)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_302) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_302) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_348) (fg_km2_d2 hn hn1_6 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_350)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_303) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_303) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_328) (fg_km2_d2 hn hn1_7 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_329)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_303) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_303) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_346) (fg_km3 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_303)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_303) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_303) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_348) (fg_km2_d2 hn hn1_7 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_350)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_328) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_328) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_329) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_329)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_328) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_328) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_329) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_329)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_346) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_346) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_348) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_350)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_Q3_e_352 : FcLB (evalCNF [[2, 3], [2, 4], [4, 5], [9, 10], [3, 7, 9], [5, 8, 10]]) 10 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_22

theorem s_COVER_Q3_e_353 : FcLB (evalCNF [[1], [2, 3], [2, 4], [4, 5], [9, 10], [3, 7, 9], [5, 8, 10]]) 11 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_352

theorem s_COVER_Q3_e_354 : FcLB (evalCNF [[2, 3], [2, 4], [7, 8], [9, 10], [3, 7, 9], [5, 8, 10]]) 10 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_84

theorem s_COVER_Q3_e_355 : FcLB (evalCNF [[2, 3], [2, 4], [9, 10], [1, 7, 8], [3, 7, 9], [5, 8, 10]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_354

theorem s_COVER_Q3_e_356 : FcLB (evalCNF [[0], [2, 3], [2, 4], [7, 8], [9, 10], [3, 7, 9], [5, 8, 10]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_354

theorem s_COVER_Q3_e_357 : FcLB (evalCNF [[2, 3], [2, 4], [9, 10], [0, 4, 5], [3, 7, 9], [5, 8, 10]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_352

theorem s_COVER_Q3_e_358 : FcLB (evalCNF [[0, 1], [7, 9], [9, 10], [0, 4, 5], [1, 7, 8], [5, 8, 10]]) 10 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_154

theorem s_COVER_Q3_e_359 : FcLB (evalCNF [[2], [0, 1], [7, 9], [9, 10], [0, 4, 5], [1, 7, 8], [5, 8, 10]]) 11 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_358

theorem s_COVER_Q3_e_360 : FcLB (evalCNF [[0, 1], [1, 8], [5, 8]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_e_361 : FcLB (evalCNF [[4], [0, 1], [1, 8], [5, 8]]) 5 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_360

theorem s_COVER_Q3_e_362 : FcLB (evalCNF [[0, 1], [1, 8], [5, 8], [0, 4, 5]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_e_363 : FcLB (evalCNF [[0, 1], [1, 8], [2, 4], [5, 8], [0, 4, 5]]) 7 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_e_361 s_COVER_Q3_e_362

theorem s_COVER_Q3_e_364 : FcLB (evalCNF [[2, 4], [5, 8], [0, 4, 5]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_e_365 : FcLB (evalCNF [[0, 1], [5, 8], [0, 4, 5]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_e_366 : FcLB (evalCNF [[5]]) 0 :=
  cnf_triv [[5]]

theorem s_COVER_Q3_e_367 : FcLB (evalCNF [[5, 8]]) 1 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_366

theorem s_COVER_Q3_e_368 : FcLB (evalCNF [[2], [5, 8]]) 2 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_367

theorem s_COVER_Q3_e_369 : FcLB (evalCNF [[2, 4], [5, 8]]) 3 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_368

theorem s_COVER_Q3_e_370 : FcLB (evalCNF [[0], [2, 4], [5, 8]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_369

theorem s_COVER_Q3_e_371 : FcLB (evalCNF [[0], [5, 8]]) 2 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_367

theorem s_COVER_Q3_e_372 : FcLB (evalCNF [[0, 1], [5, 8]]) 3 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_371

theorem s_COVER_Q3_e_373 : FcLB (evalCNF [[4], [0, 1], [5, 8]]) 4 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_372

theorem s_COVER_Q3_e_374 : FcLB (evalCNF [[4], [5, 8]]) 2 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_367

theorem s_COVER_Q3_e_375 : FcLB (evalCNF [[0], [4], [5, 8]]) 3 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_374

theorem s_COVER_Q3_e_376 : FcLB (evalCNF [[0, 1], [2, 4], [5, 8], [0, 4, 5]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 2) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_e_364 s_COVER_Q3_e_365 s_COVER_Q3_e_370 s_COVER_Q3_e_373 s_COVER_Q3_e_375

theorem s_COVER_Q3_e_377 : FcLB (evalCNF [[0, 1], [2, 4], [5, 8], [0, 4, 5], [1, 7, 8]]) 9 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_e_363 s_COVER_Q3_e_376

theorem s_COVER_Q3_e_378 : FcLB (evalCNF [[0, 1], [2, 4], [0, 4, 5], [1, 7, 8], [5, 8, 10]]) 10 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_377

theorem s_COVER_Q3_e_379 : FcLB (evalCNF [[0, 1], [2, 4], [9, 10], [0, 4, 5], [1, 7, 8], [5, 8, 10]]) 11 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_378

theorem s_COVER_Q3_e_380 : FcLB (evalCNF [[0, 1], [9, 10], [0, 4, 5], [1, 7, 8], [3, 7, 9], [5, 8, 10]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_358

theorem s_COVER_Q3_e_381 : FcLB (evalCNF [[0, 1], [0, 5], [9, 10], [1, 7, 8], [3, 7, 9], [5, 8, 10]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_154

theorem s_COVER_Q3_e_382 : FcLB (evalCNF [[2], [0, 1], [0, 5], [9, 10], [1, 7, 8], [3, 7, 9], [5, 8, 10]]) 11 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_381

theorem s_COVER_Q3_e_383 : FcLB (evalCNF [[2, 3], [9, 10], [1, 7, 8], [3, 7, 9], [5, 8, 10]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_84

theorem s_COVER_Q3_e_384 : FcLB (evalCNF [[0, 1], [2, 3], [9, 10], [1, 7, 8], [3, 7, 9], [5, 8, 10]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_383

theorem s_COVER_Q3_e_385 : FcLB (evalCNF [[0, 1], [1, 8], [2, 3], [2, 4], [3, 9], [9, 10], [0, 4, 5], [5, 8, 10]]) 12 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_301

theorem s_COVER_Q3_e_386 : FcLB (evalCNF [[2, 3], [2, 4], [4, 5], [5, 10], [9, 10], [3, 7, 9]]) 9 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_21

theorem s_COVER_Q3_e_387 : FcLB (evalCNF [[1], [2, 3], [2, 4], [4, 5], [5, 10], [9, 10], [3, 7, 9]]) 10 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_386

theorem s_COVER_Q3_e_388 : FcLB (evalCNF [[0, 1], [0, 5], [1, 7], [5, 10], [9, 10], [3, 7, 9]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_153

theorem s_COVER_Q3_e_389 : FcLB (evalCNF [[2], [0, 1], [0, 5], [1, 7], [5, 10], [9, 10], [3, 7, 9]]) 10 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_388

theorem s_COVER_Q3_e_390 : FcLB (evalCNF [[3, 9], [5, 10], [9, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_e_391 : FcLB (evalCNF [[2], [3, 9], [5, 10], [9, 10]]) 5 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_390

theorem s_COVER_Q3_e_392 : FcLB (evalCNF [[2, 3], [2, 4], [3, 9], [5, 10], [9, 10]]) 7 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_e_391 s_COVER_Q3_e_5

theorem s_COVER_Q3_e_393 : FcLB (evalCNF [[2, 3], [2, 4], [5, 10], [9, 10], [3, 7, 9]]) 8 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_392

theorem s_COVER_Q3_e_394 : FcLB (evalCNF [[1, 7], [2, 3], [2, 4], [5, 10], [9, 10], [3, 7, 9]]) 9 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_393

theorem s_COVER_Q3_e_395 : FcLB (evalCNF [[1, 7], [9, 10], [3, 7, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_e_396 : FcLB (evalCNF [[1], [9, 10]]) 2 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_75

theorem s_COVER_Q3_e_397 : FcLB (evalCNF [[1, 7], [9, 10]]) 3 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_396

theorem s_COVER_Q3_e_398 : FcLB (evalCNF [[3], [1, 7], [9, 10]]) 4 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_397

theorem s_COVER_Q3_e_399 : FcLB (evalCNF [[1, 7], [2, 3], [9, 10], [3, 7, 9]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 2) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_e_73 s_COVER_Q3_e_395 s_COVER_Q3_e_81 s_COVER_Q3_e_398 s_COVER_Q3_e_82

theorem s_COVER_Q3_e_400 : FcLB (evalCNF [[1, 7], [2, 3], [5, 10], [9, 10], [3, 7, 9]]) 8 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_399

theorem s_COVER_Q3_e_401 : FcLB (evalCNF [[0, 1], [1, 7], [2, 3], [5, 10], [9, 10], [3, 7, 9]]) 9 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_400

theorem s_COVER_Q3_e_402 : FcLB (evalCNF [[0, 1], [1, 7], [2, 3], [2, 4], [5, 10], [9, 10], [0, 4, 5], [3, 7, 9]]) 12 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 4) (a1 := true) (a2 := true)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_e_387 s_COVER_Q3_e_389 s_COVER_Q3_e_394 s_COVER_Q3_e_401 s_COVER_Q3_e_400

theorem s_COVER_Q3_e_403 : FcLB (evalCNF [[0, 1], [0, 4], [2, 3], [2, 4], [3, 7], [1, 7, 8]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_325

theorem s_COVER_Q3_e_404 : FcLB (evalCNF [[0, 1], [2, 3], [2, 4], [3, 7], [0, 4, 5], [1, 7, 8]]) 10 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_403

theorem s_COVER_Q3_e_405 : FcLB (evalCNF [[10], [0, 1], [2, 3], [2, 4], [3, 7], [0, 4, 5], [1, 7, 8]]) 11 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_404

theorem s_COVER_Q3_e_406 : FcLB (evalCNF [[0, 1], [2, 3], [2, 4], [0, 4, 5], [1, 7, 8], [5, 8, 10]]) 11 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_378

theorem s_COVER_Q3_e_407 : FcLB (evalCNF [[0, 1], [2, 3], [2, 4], [5, 8], [0, 4, 5], [1, 7, 8]]) 10 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_377

theorem s_COVER_Q3_e_408 : FcLB (evalCNF [[9], [0, 1], [2, 3], [2, 4], [5, 8], [0, 4, 5], [1, 7, 8]]) 11 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_407

theorem s_COVER_Q3_e_409 : FcLB (evalCNF [[0, 1], [2, 3], [2, 4], [0, 4, 5], [1, 7, 8], [3, 7, 9]]) 11 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_349

theorem s_COVER_Q3_e_410 : FcLB (evalCNF [[0, 1], [2, 3], [2, 4], [9, 10], [0, 4, 5], [1, 7, 8], [3, 7, 9], [5, 8, 10]]) 14 :=
  have hn : isNormCNF [[0, 1], [2, 3], [2, 4], [9, 10], [0, 4, 5], [1, 7, 8], [3, 7, 9], [5, 8, 10]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [2, 3], [2, 4], [9, 10], [0, 4, 5], [1, 7, 8], [3, 7, 9], [5, 8, 10]] 0 false = [[1], [2, 3], [2, 4], [4, 5], [9, 10], [3, 7, 9], [5, 8, 10]] := rfl
  have hr1_0 : restrictCNF [[0, 1], [2, 3], [2, 4], [9, 10], [0, 4, 5], [1, 7, 8], [3, 7, 9], [5, 8, 10]] 0 true = [[2, 3], [2, 4], [9, 10], [1, 7, 8], [3, 7, 9], [5, 8, 10]] := rfl
  have hr0_1 : restrictCNF [[0, 1], [2, 3], [2, 4], [9, 10], [0, 4, 5], [1, 7, 8], [3, 7, 9], [5, 8, 10]] 1 false = [[0], [2, 3], [2, 4], [7, 8], [9, 10], [3, 7, 9], [5, 8, 10]] := rfl
  have hn0_1 : isNormCNF [[0], [2, 3], [2, 4], [7, 8], [9, 10], [3, 7, 9], [5, 8, 10]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [2, 3], [2, 4], [9, 10], [0, 4, 5], [1, 7, 8], [3, 7, 9], [5, 8, 10]] 1 true = [[2, 3], [2, 4], [9, 10], [0, 4, 5], [3, 7, 9], [5, 8, 10]] := rfl
  have hn1_1 : isNormCNF [[2, 3], [2, 4], [9, 10], [0, 4, 5], [3, 7, 9], [5, 8, 10]] = true := rfl
  have hr0_2 : restrictCNF [[0, 1], [2, 3], [2, 4], [9, 10], [0, 4, 5], [1, 7, 8], [3, 7, 9], [5, 8, 10]] 2 false = [[3], [4], [0, 1], [9, 10], [1, 7, 8], [5, 8, 10]] := rfl
  have hn0_2 : isNormCNF [[3], [4], [0, 1], [9, 10], [1, 7, 8], [5, 8, 10]] = true := rfl
  have hr1_2 : restrictCNF [[0, 1], [2, 3], [2, 4], [9, 10], [0, 4, 5], [1, 7, 8], [3, 7, 9], [5, 8, 10]] 2 true = [[0, 1], [9, 10], [0, 4, 5], [1, 7, 8], [3, 7, 9], [5, 8, 10]] := rfl
  have hn1_2 : isNormCNF [[0, 1], [9, 10], [0, 4, 5], [1, 7, 8], [3, 7, 9], [5, 8, 10]] = true := rfl
  have hr0_3 : restrictCNF [[0, 1], [2, 3], [2, 4], [9, 10], [0, 4, 5], [1, 7, 8], [3, 7, 9], [5, 8, 10]] 3 false = [[2], [0, 1], [7, 9], [9, 10], [0, 4, 5], [1, 7, 8], [5, 8, 10]] := rfl
  have hn0_3 : isNormCNF [[2], [0, 1], [7, 9], [9, 10], [0, 4, 5], [1, 7, 8], [5, 8, 10]] = true := rfl
  have hr1_3 : restrictCNF [[0, 1], [2, 3], [2, 4], [9, 10], [0, 4, 5], [1, 7, 8], [3, 7, 9], [5, 8, 10]] 3 true = [[0, 1], [2, 4], [9, 10], [0, 4, 5], [1, 7, 8], [5, 8, 10]] := rfl
  have hn1_3 : isNormCNF [[0, 1], [2, 4], [9, 10], [0, 4, 5], [1, 7, 8], [5, 8, 10]] = true := rfl
  have hr0_4 : restrictCNF [[0, 1], [2, 3], [2, 4], [9, 10], [0, 4, 5], [1, 7, 8], [3, 7, 9], [5, 8, 10]] 4 false = [[2], [0, 1], [0, 5], [9, 10], [1, 7, 8], [3, 7, 9], [5, 8, 10]] := rfl
  have hn0_4 : isNormCNF [[2], [0, 1], [0, 5], [9, 10], [1, 7, 8], [3, 7, 9], [5, 8, 10]] = true := rfl
  have hr1_4 : restrictCNF [[0, 1], [2, 3], [2, 4], [9, 10], [0, 4, 5], [1, 7, 8], [3, 7, 9], [5, 8, 10]] 4 true = [[0, 1], [2, 3], [9, 10], [1, 7, 8], [3, 7, 9], [5, 8, 10]] := rfl
  have hn1_4 : isNormCNF [[0, 1], [2, 3], [9, 10], [1, 7, 8], [3, 7, 9], [5, 8, 10]] = true := rfl
  have hr0_5 : restrictCNF [[0, 1], [2, 3], [2, 4], [9, 10], [0, 4, 5], [1, 7, 8], [3, 7, 9], [5, 8, 10]] 5 false = [[0, 1], [0, 4], [2, 3], [2, 4], [8, 10], [9, 10], [1, 7, 8], [3, 7, 9]] := rfl
  have hn0_5 : isNormCNF [[0, 1], [0, 4], [2, 3], [2, 4], [8, 10], [9, 10], [1, 7, 8], [3, 7, 9]] = true := rfl
  have hr1_5 : restrictCNF [[0, 1], [2, 3], [2, 4], [9, 10], [0, 4, 5], [1, 7, 8], [3, 7, 9], [5, 8, 10]] 5 true = [[0, 1], [2, 3], [2, 4], [9, 10], [1, 7, 8], [3, 7, 9]] := rfl
  have hn1_5 : isNormCNF [[0, 1], [2, 3], [2, 4], [9, 10], [1, 7, 8], [3, 7, 9]] = true := rfl
  have hr0_7 : restrictCNF [[0, 1], [2, 3], [2, 4], [9, 10], [0, 4, 5], [1, 7, 8], [3, 7, 9], [5, 8, 10]] 7 false = [[0, 1], [1, 8], [2, 3], [2, 4], [3, 9], [9, 10], [0, 4, 5], [5, 8, 10]] := rfl
  have hn0_7 : isNormCNF [[0, 1], [1, 8], [2, 3], [2, 4], [3, 9], [9, 10], [0, 4, 5], [5, 8, 10]] = true := rfl
  have hr1_7 : restrictCNF [[0, 1], [2, 3], [2, 4], [9, 10], [0, 4, 5], [1, 7, 8], [3, 7, 9], [5, 8, 10]] 7 true = [[0, 1], [2, 3], [2, 4], [9, 10], [0, 4, 5], [5, 8, 10]] := rfl
  have hn1_7 : isNormCNF [[0, 1], [2, 3], [2, 4], [9, 10], [0, 4, 5], [5, 8, 10]] = true := rfl
  have hr0_8 : restrictCNF [[0, 1], [2, 3], [2, 4], [9, 10], [0, 4, 5], [1, 7, 8], [3, 7, 9], [5, 8, 10]] 8 false = [[0, 1], [1, 7], [2, 3], [2, 4], [5, 10], [9, 10], [0, 4, 5], [3, 7, 9]] := rfl
  have hn0_8 : isNormCNF [[0, 1], [1, 7], [2, 3], [2, 4], [5, 10], [9, 10], [0, 4, 5], [3, 7, 9]] = true := rfl
  have hr1_8 : restrictCNF [[0, 1], [2, 3], [2, 4], [9, 10], [0, 4, 5], [1, 7, 8], [3, 7, 9], [5, 8, 10]] 8 true = [[0, 1], [2, 3], [2, 4], [9, 10], [0, 4, 5], [3, 7, 9]] := rfl
  have hn1_8 : isNormCNF [[0, 1], [2, 3], [2, 4], [9, 10], [0, 4, 5], [3, 7, 9]] = true := rfl
  have hr0_9 : restrictCNF [[0, 1], [2, 3], [2, 4], [9, 10], [0, 4, 5], [1, 7, 8], [3, 7, 9], [5, 8, 10]] 9 false = [[10], [0, 1], [2, 3], [2, 4], [3, 7], [0, 4, 5], [1, 7, 8]] := rfl
  have hn0_9 : isNormCNF [[10], [0, 1], [2, 3], [2, 4], [3, 7], [0, 4, 5], [1, 7, 8]] = true := rfl
  have hr1_9 : restrictCNF [[0, 1], [2, 3], [2, 4], [9, 10], [0, 4, 5], [1, 7, 8], [3, 7, 9], [5, 8, 10]] 9 true = [[0, 1], [2, 3], [2, 4], [0, 4, 5], [1, 7, 8], [5, 8, 10]] := rfl
  have hn1_9 : isNormCNF [[0, 1], [2, 3], [2, 4], [0, 4, 5], [1, 7, 8], [5, 8, 10]] = true := rfl
  have hr0_10 : restrictCNF [[0, 1], [2, 3], [2, 4], [9, 10], [0, 4, 5], [1, 7, 8], [3, 7, 9], [5, 8, 10]] 10 false = [[9], [0, 1], [2, 3], [2, 4], [5, 8], [0, 4, 5], [1, 7, 8]] := rfl
  have hn0_10 : isNormCNF [[9], [0, 1], [2, 3], [2, 4], [5, 8], [0, 4, 5], [1, 7, 8]] = true := rfl
  have hr1_10 : restrictCNF [[0, 1], [2, 3], [2, 4], [9, 10], [0, 4, 5], [1, 7, 8], [3, 7, 9], [5, 8, 10]] 10 true = [[0, 1], [2, 3], [2, 4], [0, 4, 5], [1, 7, 8], [3, 7, 9]] := rfl
  have hn1_10 : isNormCNF [[0, 1], [2, 3], [2, 4], [0, 4, 5], [1, 7, 8], [3, 7, 9]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 4, 5, 7, 8, 9, 10]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_353) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_353) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_355) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_355)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_353) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_353) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_355) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_355)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_353) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_353) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_355) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_355)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_353) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_353) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_355) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_355)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_353) (fg_km1_d2 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_353) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_355) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_355)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_353) (fg_km1_d2 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_353) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_355) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_355)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_353) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_353) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_355) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_355)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_353) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_353) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_355) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_355)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_353) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_353) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_355) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_355)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_356) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_356) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_357) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_357)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_356) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_356) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_357) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_357)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_356) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_356) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_357) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_357)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_356) (fg_km1_d2 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_356) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_357) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_357)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_356) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_356) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_357) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_357)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_356) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_356) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_357) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_357)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_356) (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_356) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_357) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_357)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_356) (fg_km1_d2 hn hn1_10 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_356) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_357) (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_357)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_359) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_379) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_380) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_380)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_382) (fg_km2_d2 hn hn0_2 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_384) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_380) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_380)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_302) (fg_km4 hn hn0_2 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_302) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_380) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_380)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_385) (fg_km4 hn hn0_2 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_385) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_380) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_380)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_402) (fg_km4 hn hn0_2 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_402) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_380) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_380)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_405) (fg_km2_d2 hn hn0_2 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_406) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_380) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_380)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_408) (fg_km2_d2 hn hn0_2 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_409) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_380) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_380)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_359) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_359) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_379) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_379)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_359) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_359) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_379) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_379)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_359) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_359) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_379) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_379)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_359) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_359) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_379) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_379)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_359) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_359) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_379) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_379)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_359) (fg_km1_d2 hn hn1_10 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_359) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_379) (fg_km1_d2 hn hn1_10 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_379)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_382) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_382) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_384) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_384)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_382) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_382) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_384) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_384)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_382) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_382) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_384) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_384)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_382) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_382) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_384) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_384)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_382) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_382) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_384) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_384)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_302) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_302) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_385) (fg_km3 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_302)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_302) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_302) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_402) (fg_km3 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_302)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_302) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_302) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_405) (fg_km2_d2 hn hn1_5 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_406)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_302) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_302) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_408) (fg_km2_d2 hn hn1_5 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_409)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_385) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_385) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_402) (fg_km3 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_385)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_385) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_385) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_405) (fg_km2_d2 hn hn1_7 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_406)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_385) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_385) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_408) (fg_km2_d2 hn hn1_7 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_409)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_402) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_402) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_405) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_406)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_402) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_402) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_408) (fg_km2_d2 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_409)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_405) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_405) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_406) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_406)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_Q3_e_411 : FcLB (evalCNF [[0, 1], [1, 8], [2, 3], [3, 9], [0, 4, 5], [2, 4, 6], [5, 8, 10], [6, 9, 10]]) 13 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_303

theorem s_COVER_Q3_e_412 : FcLB (evalCNF [[2, 3], [1, 7, 8], [3, 7, 9], [5, 8, 10], [6, 9, 10]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_85

theorem s_COVER_Q3_e_413 : FcLB (evalCNF [[0, 1], [2, 3], [1, 7, 8], [3, 7, 9], [5, 8, 10], [6, 9, 10]]) 12 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_412

theorem s_COVER_Q3_e_414 : FcLB (evalCNF [[2, 3], [4, 5], [5, 10], [2, 4, 6], [3, 7, 9], [6, 9, 10]]) 10 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_386

theorem s_COVER_Q3_e_415 : FcLB (evalCNF [[1], [2, 3], [4, 5], [5, 10], [2, 4, 6], [3, 7, 9], [6, 9, 10]]) 11 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_414

theorem s_COVER_Q3_e_416 : FcLB (evalCNF [[2, 3], [2, 6], [6, 9]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_e_417 : FcLB (evalCNF [[7], [2, 3], [2, 6], [6, 9]]) 5 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_416

theorem s_COVER_Q3_e_418 : FcLB (evalCNF [[2, 3], [2, 6], [6, 9], [3, 7, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_e_419 : FcLB (evalCNF [[1, 7], [2, 3], [2, 6], [6, 9], [3, 7, 9]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_e_417 s_COVER_Q3_e_418

theorem s_COVER_Q3_e_420 : FcLB (evalCNF [[2, 3], [6, 9], [3, 7, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_e_421 : FcLB (evalCNF [[1, 7], [6, 9], [3, 7, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_e_422 : FcLB (evalCNF [[7], [2, 3], [6, 9]]) 4 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_235

theorem s_COVER_Q3_e_423 : FcLB (evalCNF [[1], [6, 9]]) 2 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_233

theorem s_COVER_Q3_e_424 : FcLB (evalCNF [[1, 7], [6, 9]]) 3 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_423

theorem s_COVER_Q3_e_425 : FcLB (evalCNF [[3], [1, 7], [6, 9]]) 4 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_424

theorem s_COVER_Q3_e_426 : FcLB (evalCNF [[7], [6, 9]]) 2 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_233

theorem s_COVER_Q3_e_427 : FcLB (evalCNF [[3], [7], [6, 9]]) 3 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_426

theorem s_COVER_Q3_e_428 : FcLB (evalCNF [[1, 7], [2, 3], [6, 9], [3, 7, 9]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 2) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_e_420 s_COVER_Q3_e_421 s_COVER_Q3_e_422 s_COVER_Q3_e_425 s_COVER_Q3_e_427

theorem s_COVER_Q3_e_429 : FcLB (evalCNF [[1, 7], [2, 3], [6, 9], [2, 4, 6], [3, 7, 9]]) 9 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_e_419 s_COVER_Q3_e_428

theorem s_COVER_Q3_e_430 : FcLB (evalCNF [[1, 7], [2, 3], [2, 4, 6], [3, 7, 9], [6, 9, 10]]) 10 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_429

theorem s_COVER_Q3_e_431 : FcLB (evalCNF [[1, 7], [2, 3], [5, 10], [2, 4, 6], [3, 7, 9], [6, 9, 10]]) 11 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_430

theorem s_COVER_Q3_e_432 : FcLB (evalCNF [[0, 1], [1, 7], [4, 6], [5, 10], [0, 4, 5], [6, 9, 10]]) 10 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_129

theorem s_COVER_Q3_e_433 : FcLB (evalCNF [[3], [0, 1], [1, 7], [4, 6], [5, 10], [0, 4, 5], [6, 9, 10]]) 11 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_432

theorem s_COVER_Q3_e_434 : FcLB (evalCNF [[0, 1], [0, 5], [1, 7], [5, 10], [7, 9], [6, 9, 10]]) 9 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_153

theorem s_COVER_Q3_e_435 : FcLB (evalCNF [[0, 1], [1, 7], [5, 10], [7, 9], [0, 4, 5], [6, 9, 10]]) 10 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_434

theorem s_COVER_Q3_e_436 : FcLB (evalCNF [[0, 1], [1, 7], [5, 10], [0, 4, 5], [3, 7, 9], [6, 9, 10]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_435

theorem s_COVER_Q3_e_437 : FcLB (evalCNF [[2, 3], [5, 10], [0, 4, 5], [2, 4, 6], [3, 7, 9], [6, 9, 10]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_414

theorem s_COVER_Q3_e_438 : FcLB (evalCNF [[2], [0, 1], [1, 7], [5, 10], [7, 9], [0, 4, 5], [6, 9, 10]]) 11 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_435

theorem s_COVER_Q3_e_439 : FcLB (evalCNF [[0, 1], [1, 7], [5, 10], [0, 4, 5], [2, 4, 6], [6, 9, 10]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_432

theorem s_COVER_Q3_e_440 : FcLB (evalCNF [[0, 1], [1, 7], [2, 3], [2, 4, 6], [3, 7, 9], [6, 9, 10]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_430

theorem s_COVER_Q3_e_441 : FcLB (evalCNF [[2, 3], [3, 9], [4, 5], [5, 10], [2, 4, 6], [6, 9, 10]]) 9 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_21

theorem s_COVER_Q3_e_442 : FcLB (evalCNF [[2, 3], [3, 9], [5, 10], [0, 4, 5], [2, 4, 6], [6, 9, 10]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_441

theorem s_COVER_Q3_e_443 : FcLB (evalCNF [[1], [2, 3], [3, 9], [5, 10], [0, 4, 5], [2, 4, 6], [6, 9, 10]]) 11 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_442

theorem s_COVER_Q3_e_444 : FcLB (evalCNF [[3], [0, 1], [4, 6], [5, 10], [0, 4, 5], [6, 9, 10]]) 10 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_129

theorem s_COVER_Q3_e_445 : FcLB (evalCNF [[0, 1], [2, 3], [5, 10], [0, 4, 5], [2, 4, 6], [6, 9, 10]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_444

theorem s_COVER_Q3_e_446 : FcLB (evalCNF [[0, 1], [1, 7], [2, 3], [3, 7], [5, 10], [6, 10], [0, 4, 5], [2, 4, 6]]) 12 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_221

theorem s_COVER_Q3_e_447 : FcLB (evalCNF [[0, 1], [1, 7], [2, 3], [6, 9], [2, 4, 6], [3, 7, 9]]) 10 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_429

theorem s_COVER_Q3_e_448 : FcLB (evalCNF [[5], [0, 1], [1, 7], [2, 3], [6, 9], [2, 4, 6], [3, 7, 9]]) 11 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_447

theorem s_COVER_Q3_e_449 : FcLB (evalCNF [[0, 1], [1, 7], [2, 3], [0, 4, 5], [2, 4, 6], [3, 7, 9]]) 11 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_327

theorem s_COVER_Q3_e_450 : FcLB (evalCNF [[0, 1], [1, 7], [2, 3], [5, 10], [0, 4, 5], [2, 4, 6], [3, 7, 9], [6, 9, 10]]) 14 :=
  have hn : isNormCNF [[0, 1], [1, 7], [2, 3], [5, 10], [0, 4, 5], [2, 4, 6], [3, 7, 9], [6, 9, 10]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [1, 7], [2, 3], [5, 10], [0, 4, 5], [2, 4, 6], [3, 7, 9], [6, 9, 10]] 0 false = [[1], [2, 3], [4, 5], [5, 10], [2, 4, 6], [3, 7, 9], [6, 9, 10]] := rfl
  have hr1_0 : restrictCNF [[0, 1], [1, 7], [2, 3], [5, 10], [0, 4, 5], [2, 4, 6], [3, 7, 9], [6, 9, 10]] 0 true = [[1, 7], [2, 3], [5, 10], [2, 4, 6], [3, 7, 9], [6, 9, 10]] := rfl
  have hr0_1 : restrictCNF [[0, 1], [1, 7], [2, 3], [5, 10], [0, 4, 5], [2, 4, 6], [3, 7, 9], [6, 9, 10]] 1 false = [[0], [7], [2, 3], [5, 10], [2, 4, 6], [6, 9, 10]] := rfl
  have hn0_1 : isNormCNF [[0], [7], [2, 3], [5, 10], [2, 4, 6], [6, 9, 10]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [1, 7], [2, 3], [5, 10], [0, 4, 5], [2, 4, 6], [3, 7, 9], [6, 9, 10]] 1 true = [[2, 3], [5, 10], [0, 4, 5], [2, 4, 6], [3, 7, 9], [6, 9, 10]] := rfl
  have hn1_1 : isNormCNF [[2, 3], [5, 10], [0, 4, 5], [2, 4, 6], [3, 7, 9], [6, 9, 10]] = true := rfl
  have hr0_2 : restrictCNF [[0, 1], [1, 7], [2, 3], [5, 10], [0, 4, 5], [2, 4, 6], [3, 7, 9], [6, 9, 10]] 2 false = [[3], [0, 1], [1, 7], [4, 6], [5, 10], [0, 4, 5], [6, 9, 10]] := rfl
  have hn0_2 : isNormCNF [[3], [0, 1], [1, 7], [4, 6], [5, 10], [0, 4, 5], [6, 9, 10]] = true := rfl
  have hr1_2 : restrictCNF [[0, 1], [1, 7], [2, 3], [5, 10], [0, 4, 5], [2, 4, 6], [3, 7, 9], [6, 9, 10]] 2 true = [[0, 1], [1, 7], [5, 10], [0, 4, 5], [3, 7, 9], [6, 9, 10]] := rfl
  have hn1_2 : isNormCNF [[0, 1], [1, 7], [5, 10], [0, 4, 5], [3, 7, 9], [6, 9, 10]] = true := rfl
  have hr0_3 : restrictCNF [[0, 1], [1, 7], [2, 3], [5, 10], [0, 4, 5], [2, 4, 6], [3, 7, 9], [6, 9, 10]] 3 false = [[2], [0, 1], [1, 7], [5, 10], [7, 9], [0, 4, 5], [6, 9, 10]] := rfl
  have hn0_3 : isNormCNF [[2], [0, 1], [1, 7], [5, 10], [7, 9], [0, 4, 5], [6, 9, 10]] = true := rfl
  have hr1_3 : restrictCNF [[0, 1], [1, 7], [2, 3], [5, 10], [0, 4, 5], [2, 4, 6], [3, 7, 9], [6, 9, 10]] 3 true = [[0, 1], [1, 7], [5, 10], [0, 4, 5], [2, 4, 6], [6, 9, 10]] := rfl
  have hn1_3 : isNormCNF [[0, 1], [1, 7], [5, 10], [0, 4, 5], [2, 4, 6], [6, 9, 10]] = true := rfl
  have hr0_4 : restrictCNF [[0, 1], [1, 7], [2, 3], [5, 10], [0, 4, 5], [2, 4, 6], [3, 7, 9], [6, 9, 10]] 4 false = [[0, 1], [0, 5], [1, 7], [2, 3], [2, 6], [5, 10], [3, 7, 9], [6, 9, 10]] := rfl
  have hn0_4 : isNormCNF [[0, 1], [0, 5], [1, 7], [2, 3], [2, 6], [5, 10], [3, 7, 9], [6, 9, 10]] = true := rfl
  have hr1_4 : restrictCNF [[0, 1], [1, 7], [2, 3], [5, 10], [0, 4, 5], [2, 4, 6], [3, 7, 9], [6, 9, 10]] 4 true = [[0, 1], [1, 7], [2, 3], [5, 10], [3, 7, 9], [6, 9, 10]] := rfl
  have hn1_4 : isNormCNF [[0, 1], [1, 7], [2, 3], [5, 10], [3, 7, 9], [6, 9, 10]] = true := rfl
  have hr0_5 : restrictCNF [[0, 1], [1, 7], [2, 3], [5, 10], [0, 4, 5], [2, 4, 6], [3, 7, 9], [6, 9, 10]] 5 false = [[10], [0, 1], [0, 4], [1, 7], [2, 3], [2, 4, 6], [3, 7, 9]] := rfl
  have hn0_5 : isNormCNF [[10], [0, 1], [0, 4], [1, 7], [2, 3], [2, 4, 6], [3, 7, 9]] = true := rfl
  have hr1_5 : restrictCNF [[0, 1], [1, 7], [2, 3], [5, 10], [0, 4, 5], [2, 4, 6], [3, 7, 9], [6, 9, 10]] 5 true = [[0, 1], [1, 7], [2, 3], [2, 4, 6], [3, 7, 9], [6, 9, 10]] := rfl
  have hn1_5 : isNormCNF [[0, 1], [1, 7], [2, 3], [2, 4, 6], [3, 7, 9], [6, 9, 10]] = true := rfl
  have hr0_6 : restrictCNF [[0, 1], [1, 7], [2, 3], [5, 10], [0, 4, 5], [2, 4, 6], [3, 7, 9], [6, 9, 10]] 6 false = [[0, 1], [1, 7], [2, 3], [2, 4], [5, 10], [9, 10], [0, 4, 5], [3, 7, 9]] := rfl
  have hn0_6 : isNormCNF [[0, 1], [1, 7], [2, 3], [2, 4], [5, 10], [9, 10], [0, 4, 5], [3, 7, 9]] = true := rfl
  have hr1_6 : restrictCNF [[0, 1], [1, 7], [2, 3], [5, 10], [0, 4, 5], [2, 4, 6], [3, 7, 9], [6, 9, 10]] 6 true = [[0, 1], [1, 7], [2, 3], [5, 10], [0, 4, 5], [3, 7, 9]] := rfl
  have hn1_6 : isNormCNF [[0, 1], [1, 7], [2, 3], [5, 10], [0, 4, 5], [3, 7, 9]] = true := rfl
  have hr0_7 : restrictCNF [[0, 1], [1, 7], [2, 3], [5, 10], [0, 4, 5], [2, 4, 6], [3, 7, 9], [6, 9, 10]] 7 false = [[1], [2, 3], [3, 9], [5, 10], [0, 4, 5], [2, 4, 6], [6, 9, 10]] := rfl
  have hn0_7 : isNormCNF [[1], [2, 3], [3, 9], [5, 10], [0, 4, 5], [2, 4, 6], [6, 9, 10]] = true := rfl
  have hr1_7 : restrictCNF [[0, 1], [1, 7], [2, 3], [5, 10], [0, 4, 5], [2, 4, 6], [3, 7, 9], [6, 9, 10]] 7 true = [[0, 1], [2, 3], [5, 10], [0, 4, 5], [2, 4, 6], [6, 9, 10]] := rfl
  have hn1_7 : isNormCNF [[0, 1], [2, 3], [5, 10], [0, 4, 5], [2, 4, 6], [6, 9, 10]] = true := rfl
  have hr0_9 : restrictCNF [[0, 1], [1, 7], [2, 3], [5, 10], [0, 4, 5], [2, 4, 6], [3, 7, 9], [6, 9, 10]] 9 false = [[0, 1], [1, 7], [2, 3], [3, 7], [5, 10], [6, 10], [0, 4, 5], [2, 4, 6]] := rfl
  have hn0_9 : isNormCNF [[0, 1], [1, 7], [2, 3], [3, 7], [5, 10], [6, 10], [0, 4, 5], [2, 4, 6]] = true := rfl
  have hr1_9 : restrictCNF [[0, 1], [1, 7], [2, 3], [5, 10], [0, 4, 5], [2, 4, 6], [3, 7, 9], [6, 9, 10]] 9 true = [[0, 1], [1, 7], [2, 3], [5, 10], [0, 4, 5], [2, 4, 6]] := rfl
  have hn1_9 : isNormCNF [[0, 1], [1, 7], [2, 3], [5, 10], [0, 4, 5], [2, 4, 6]] = true := rfl
  have hr0_10 : restrictCNF [[0, 1], [1, 7], [2, 3], [5, 10], [0, 4, 5], [2, 4, 6], [3, 7, 9], [6, 9, 10]] 10 false = [[5], [0, 1], [1, 7], [2, 3], [6, 9], [2, 4, 6], [3, 7, 9]] := rfl
  have hn0_10 : isNormCNF [[5], [0, 1], [1, 7], [2, 3], [6, 9], [2, 4, 6], [3, 7, 9]] = true := rfl
  have hr1_10 : restrictCNF [[0, 1], [1, 7], [2, 3], [5, 10], [0, 4, 5], [2, 4, 6], [3, 7, 9], [6, 9, 10]] 10 true = [[0, 1], [1, 7], [2, 3], [0, 4, 5], [2, 4, 6], [3, 7, 9]] := rfl
  have hn1_10 : isNormCNF [[0, 1], [1, 7], [2, 3], [0, 4, 5], [2, 4, 6], [3, 7, 9]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 4, 5, 6, 7, 9, 10]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_415) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_415) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_431) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_431)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_415) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_415) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_431) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_431)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_415) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_415) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_431) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_431)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_415) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_415) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_431) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_431)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_415) (fg_km1_d2 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_415) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_431) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_431)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_415) (fg_km1_d2 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_415) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_431) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_431)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_415) (fg_km1_d2 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_415) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_431) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_431)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_415) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_415) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_431) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_431)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_415) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_415) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_431) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_431)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_433) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_436) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_437) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_437)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_438) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_439) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_437) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_437)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_222) (fg_km4 hn hn0_1 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_222) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_437) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_437)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_328) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_440) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_437) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_437)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_402) (fg_km4 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_402) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_437) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_437)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_443) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_445) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_437) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_437)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_446) (fg_km4 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_446) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_437) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_437)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_448) (fg_km2_d2 hn hn0_1 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_449) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_437) (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_437)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_433) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_433) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_436) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_436)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_433) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_433) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_436) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_436)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_433) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_433) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_436) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_436)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_433) (fg_km1_d2 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_433) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_436) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_436)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_433) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_433) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_436) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_436)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_433) (fg_km1_d2 hn hn1_9 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_433) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_436) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_436)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_433) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_433) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_436) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_436)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_438) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_438) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_439) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_439)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_438) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_438) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_439) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_439)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_438) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_438) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_439) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_439)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_438) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_438) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_439) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_439)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_438) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_438) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_439) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_439)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_438) (fg_km1_d2 hn hn1_10 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_438) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_439) (fg_km1_d2 hn hn1_10 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_439)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_222) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_222) (fg_km2_d2 hn hn1_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_328) (fg_km2_d2 hn hn1_4 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_440)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_222) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_222) (fg_km2_d2 hn hn1_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_402) (fg_km3 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_222)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_222) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_222) (fg_km2_d2 hn hn1_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_443) (fg_km2_d2 hn hn1_4 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_445)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_222) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_222) (fg_km2_d2 hn hn1_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_446) (fg_km3 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_222)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_222) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_222) (fg_km2_d2 hn hn1_4 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_448) (fg_km2_d2 hn hn1_4 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_449)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_328) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_328) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_440) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_440)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_328) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_328) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_440) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_440)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_328) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_328) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_440) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_440)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_328) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_328) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_440) (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_440)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_402) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_402) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_443) (fg_km2_d2 hn hn1_6 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_445)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_402) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_402) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_446) (fg_km3 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_402)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_402) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_402) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_448) (fg_km2_d2 hn hn1_6 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_449)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_443) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_443) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_445) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_445)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_443) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_443) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_445) (fg_km1_d2 hn hn1_10 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_445)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_446) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_446) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_448) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_449)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_Q3_e_451 : FcLB (evalCNF [[2, 3], [3, 7], [4, 5], [6, 10], [2, 4, 6], [5, 8, 10]]) 10 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_40

theorem s_COVER_Q3_e_452 : FcLB (evalCNF [[1], [2, 3], [3, 7], [4, 5], [6, 10], [2, 4, 6], [5, 8, 10]]) 11 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_451

theorem s_COVER_Q3_e_453 : FcLB (evalCNF [[2, 3], [2, 6], [3, 7], [6, 10], [7, 8], [5, 8, 10]]) 9 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_65

theorem s_COVER_Q3_e_454 : FcLB (evalCNF [[2, 3], [3, 7], [6, 10], [7, 8], [2, 4, 6], [5, 8, 10]]) 10 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_453

theorem s_COVER_Q3_e_455 : FcLB (evalCNF [[2, 3], [3, 7], [6, 10], [1, 7, 8], [2, 4, 6], [5, 8, 10]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_454

theorem s_COVER_Q3_e_456 : FcLB (evalCNF [[0], [2, 3], [3, 7], [6, 10], [7, 8], [2, 4, 6], [5, 8, 10]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_454

theorem s_COVER_Q3_e_457 : FcLB (evalCNF [[2, 3], [3, 7], [6, 10], [0, 4, 5], [2, 4, 6], [5, 8, 10]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_451

theorem s_COVER_Q3_e_458 : FcLB (evalCNF [[0, 1], [0, 4], [4, 6], [6, 10], [8, 10], [1, 7, 8]]) 9 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_110

theorem s_COVER_Q3_e_459 : FcLB (evalCNF [[0, 1], [4, 6], [6, 10], [0, 4, 5], [1, 7, 8], [5, 8, 10]]) 10 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_458

theorem s_COVER_Q3_e_460 : FcLB (evalCNF [[3], [0, 1], [4, 6], [6, 10], [0, 4, 5], [1, 7, 8], [5, 8, 10]]) 11 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_459

theorem s_COVER_Q3_e_461 : FcLB (evalCNF [[0, 1], [0, 5], [5, 8]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_e_462 : FcLB (evalCNF [[7], [0, 1], [0, 5], [5, 8]]) 5 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_461

theorem s_COVER_Q3_e_463 : FcLB (evalCNF [[0, 1], [0, 5], [5, 8], [1, 7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_e_464 : FcLB (evalCNF [[0, 1], [0, 5], [3, 7], [5, 8], [1, 7, 8]]) 7 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_e_462 s_COVER_Q3_e_463

theorem s_COVER_Q3_e_465 : FcLB (evalCNF [[3, 7], [5, 8], [1, 7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_e_466 : FcLB (evalCNF [[0, 1], [5, 8], [1, 7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_e_467 : FcLB (evalCNF [[3], [5, 8]]) 2 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_367

theorem s_COVER_Q3_e_468 : FcLB (evalCNF [[3, 7], [5, 8]]) 3 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_467

theorem s_COVER_Q3_e_469 : FcLB (evalCNF [[1], [3, 7], [5, 8]]) 4 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_468

theorem s_COVER_Q3_e_470 : FcLB (evalCNF [[7], [0, 1], [5, 8]]) 4 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_372

theorem s_COVER_Q3_e_471 : FcLB (evalCNF [[7], [5, 8]]) 2 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_367

theorem s_COVER_Q3_e_472 : FcLB (evalCNF [[1], [7], [5, 8]]) 3 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_471

theorem s_COVER_Q3_e_473 : FcLB (evalCNF [[0, 1], [3, 7], [5, 8], [1, 7, 8]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 3) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_e_465 s_COVER_Q3_e_466 s_COVER_Q3_e_469 s_COVER_Q3_e_470 s_COVER_Q3_e_472

theorem s_COVER_Q3_e_474 : FcLB (evalCNF [[0, 1], [3, 7], [5, 8], [0, 4, 5], [1, 7, 8]]) 9 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_e_464 s_COVER_Q3_e_473

theorem s_COVER_Q3_e_475 : FcLB (evalCNF [[0, 1], [3, 7], [0, 4, 5], [1, 7, 8], [5, 8, 10]]) 10 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_474

theorem s_COVER_Q3_e_476 : FcLB (evalCNF [[0, 1], [3, 7], [6, 10], [0, 4, 5], [1, 7, 8], [5, 8, 10]]) 11 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_475

theorem s_COVER_Q3_e_477 : FcLB (evalCNF [[0, 1], [0, 5], [2, 3], [2, 6], [3, 7], [6, 10], [1, 7, 8], [5, 8, 10]]) 12 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_221

theorem s_COVER_Q3_e_478 : FcLB (evalCNF [[0, 1], [6, 10], [0, 4, 5], [1, 7, 8], [2, 4, 6], [5, 8, 10]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_459

theorem s_COVER_Q3_e_479 : FcLB (evalCNF [[0, 1], [2, 3], [3, 7], [0, 4, 5], [1, 7, 8], [5, 8, 10]]) 11 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_475

theorem s_COVER_Q3_e_480 : FcLB (evalCNF [[0, 1], [1, 8], [4, 6], [6, 10], [0, 4, 5], [5, 8, 10]]) 9 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_110

theorem s_COVER_Q3_e_481 : FcLB (evalCNF [[0, 1], [1, 8], [6, 10], [0, 4, 5], [2, 4, 6], [5, 8, 10]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_480

theorem s_COVER_Q3_e_482 : FcLB (evalCNF [[3], [0, 1], [1, 8], [6, 10], [0, 4, 5], [2, 4, 6], [5, 8, 10]]) 11 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_481

theorem s_COVER_Q3_e_483 : FcLB (evalCNF [[1], [2, 3], [4, 5], [6, 10], [2, 4, 6], [5, 8, 10]]) 10 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_40

theorem s_COVER_Q3_e_484 : FcLB (evalCNF [[0, 1], [2, 3], [6, 10], [0, 4, 5], [2, 4, 6], [5, 8, 10]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_483

theorem s_COVER_Q3_e_485 : FcLB (evalCNF [[0, 1], [2, 3], [3, 7], [5, 8], [0, 4, 5], [1, 7, 8]]) 10 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_474

theorem s_COVER_Q3_e_486 : FcLB (evalCNF [[6], [0, 1], [2, 3], [3, 7], [5, 8], [0, 4, 5], [1, 7, 8]]) 11 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_485

theorem s_COVER_Q3_e_487 : FcLB (evalCNF [[0, 1], [0, 4], [2, 3], [3, 7], [1, 7, 8], [2, 4, 6]]) 10 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_403

theorem s_COVER_Q3_e_488 : FcLB (evalCNF [[0, 1], [2, 3], [3, 7], [0, 4, 5], [1, 7, 8], [2, 4, 6]]) 11 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_487

theorem s_COVER_Q3_e_489 : FcLB (evalCNF [[0, 1], [2, 3], [3, 7], [6, 10], [0, 4, 5], [1, 7, 8], [2, 4, 6], [5, 8, 10]]) 14 :=
  have hn : isNormCNF [[0, 1], [2, 3], [3, 7], [6, 10], [0, 4, 5], [1, 7, 8], [2, 4, 6], [5, 8, 10]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [2, 3], [3, 7], [6, 10], [0, 4, 5], [1, 7, 8], [2, 4, 6], [5, 8, 10]] 0 false = [[1], [2, 3], [3, 7], [4, 5], [6, 10], [2, 4, 6], [5, 8, 10]] := rfl
  have hr1_0 : restrictCNF [[0, 1], [2, 3], [3, 7], [6, 10], [0, 4, 5], [1, 7, 8], [2, 4, 6], [5, 8, 10]] 0 true = [[2, 3], [3, 7], [6, 10], [1, 7, 8], [2, 4, 6], [5, 8, 10]] := rfl
  have hr0_1 : restrictCNF [[0, 1], [2, 3], [3, 7], [6, 10], [0, 4, 5], [1, 7, 8], [2, 4, 6], [5, 8, 10]] 1 false = [[0], [2, 3], [3, 7], [6, 10], [7, 8], [2, 4, 6], [5, 8, 10]] := rfl
  have hn0_1 : isNormCNF [[0], [2, 3], [3, 7], [6, 10], [7, 8], [2, 4, 6], [5, 8, 10]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [2, 3], [3, 7], [6, 10], [0, 4, 5], [1, 7, 8], [2, 4, 6], [5, 8, 10]] 1 true = [[2, 3], [3, 7], [6, 10], [0, 4, 5], [2, 4, 6], [5, 8, 10]] := rfl
  have hn1_1 : isNormCNF [[2, 3], [3, 7], [6, 10], [0, 4, 5], [2, 4, 6], [5, 8, 10]] = true := rfl
  have hr0_2 : restrictCNF [[0, 1], [2, 3], [3, 7], [6, 10], [0, 4, 5], [1, 7, 8], [2, 4, 6], [5, 8, 10]] 2 false = [[3], [0, 1], [4, 6], [6, 10], [0, 4, 5], [1, 7, 8], [5, 8, 10]] := rfl
  have hn0_2 : isNormCNF [[3], [0, 1], [4, 6], [6, 10], [0, 4, 5], [1, 7, 8], [5, 8, 10]] = true := rfl
  have hr1_2 : restrictCNF [[0, 1], [2, 3], [3, 7], [6, 10], [0, 4, 5], [1, 7, 8], [2, 4, 6], [5, 8, 10]] 2 true = [[0, 1], [3, 7], [6, 10], [0, 4, 5], [1, 7, 8], [5, 8, 10]] := rfl
  have hn1_2 : isNormCNF [[0, 1], [3, 7], [6, 10], [0, 4, 5], [1, 7, 8], [5, 8, 10]] = true := rfl
  have hr0_3 : restrictCNF [[0, 1], [2, 3], [3, 7], [6, 10], [0, 4, 5], [1, 7, 8], [2, 4, 6], [5, 8, 10]] 3 false = [[2], [7], [0, 1], [6, 10], [0, 4, 5], [5, 8, 10]] := rfl
  have hn0_3 : isNormCNF [[2], [7], [0, 1], [6, 10], [0, 4, 5], [5, 8, 10]] = true := rfl
  have hr1_3 : restrictCNF [[0, 1], [2, 3], [3, 7], [6, 10], [0, 4, 5], [1, 7, 8], [2, 4, 6], [5, 8, 10]] 3 true = [[0, 1], [6, 10], [0, 4, 5], [1, 7, 8], [2, 4, 6], [5, 8, 10]] := rfl
  have hn1_3 : isNormCNF [[0, 1], [6, 10], [0, 4, 5], [1, 7, 8], [2, 4, 6], [5, 8, 10]] = true := rfl
  have hr0_4 : restrictCNF [[0, 1], [2, 3], [3, 7], [6, 10], [0, 4, 5], [1, 7, 8], [2, 4, 6], [5, 8, 10]] 4 false = [[0, 1], [0, 5], [2, 3], [2, 6], [3, 7], [6, 10], [1, 7, 8], [5, 8, 10]] := rfl
  have hn0_4 : isNormCNF [[0, 1], [0, 5], [2, 3], [2, 6], [3, 7], [6, 10], [1, 7, 8], [5, 8, 10]] = true := rfl
  have hr1_4 : restrictCNF [[0, 1], [2, 3], [3, 7], [6, 10], [0, 4, 5], [1, 7, 8], [2, 4, 6], [5, 8, 10]] 4 true = [[0, 1], [2, 3], [3, 7], [6, 10], [1, 7, 8], [5, 8, 10]] := rfl
  have hn1_4 : isNormCNF [[0, 1], [2, 3], [3, 7], [6, 10], [1, 7, 8], [5, 8, 10]] = true := rfl
  have hr0_5 : restrictCNF [[0, 1], [2, 3], [3, 7], [6, 10], [0, 4, 5], [1, 7, 8], [2, 4, 6], [5, 8, 10]] 5 false = [[0, 1], [0, 4], [2, 3], [3, 7], [6, 10], [8, 10], [1, 7, 8], [2, 4, 6]] := rfl
  have hn0_5 : isNormCNF [[0, 1], [0, 4], [2, 3], [3, 7], [6, 10], [8, 10], [1, 7, 8], [2, 4, 6]] = true := rfl
  have hr1_5 : restrictCNF [[0, 1], [2, 3], [3, 7], [6, 10], [0, 4, 5], [1, 7, 8], [2, 4, 6], [5, 8, 10]] 5 true = [[0, 1], [2, 3], [3, 7], [6, 10], [1, 7, 8], [2, 4, 6]] := rfl
  have hn1_5 : isNormCNF [[0, 1], [2, 3], [3, 7], [6, 10], [1, 7, 8], [2, 4, 6]] = true := rfl
  have hr0_6 : restrictCNF [[0, 1], [2, 3], [3, 7], [6, 10], [0, 4, 5], [1, 7, 8], [2, 4, 6], [5, 8, 10]] 6 false = [[10], [0, 1], [2, 3], [2, 4], [3, 7], [0, 4, 5], [1, 7, 8]] := rfl
  have hn0_6 : isNormCNF [[10], [0, 1], [2, 3], [2, 4], [3, 7], [0, 4, 5], [1, 7, 8]] = true := rfl
  have hr1_6 : restrictCNF [[0, 1], [2, 3], [3, 7], [6, 10], [0, 4, 5], [1, 7, 8], [2, 4, 6], [5, 8, 10]] 6 true = [[0, 1], [2, 3], [3, 7], [0, 4, 5], [1, 7, 8], [5, 8, 10]] := rfl
  have hn1_6 : isNormCNF [[0, 1], [2, 3], [3, 7], [0, 4, 5], [1, 7, 8], [5, 8, 10]] = true := rfl
  have hr0_7 : restrictCNF [[0, 1], [2, 3], [3, 7], [6, 10], [0, 4, 5], [1, 7, 8], [2, 4, 6], [5, 8, 10]] 7 false = [[3], [0, 1], [1, 8], [6, 10], [0, 4, 5], [2, 4, 6], [5, 8, 10]] := rfl
  have hn0_7 : isNormCNF [[3], [0, 1], [1, 8], [6, 10], [0, 4, 5], [2, 4, 6], [5, 8, 10]] = true := rfl
  have hr1_7 : restrictCNF [[0, 1], [2, 3], [3, 7], [6, 10], [0, 4, 5], [1, 7, 8], [2, 4, 6], [5, 8, 10]] 7 true = [[0, 1], [2, 3], [6, 10], [0, 4, 5], [2, 4, 6], [5, 8, 10]] := rfl
  have hn1_7 : isNormCNF [[0, 1], [2, 3], [6, 10], [0, 4, 5], [2, 4, 6], [5, 8, 10]] = true := rfl
  have hr0_8 : restrictCNF [[0, 1], [2, 3], [3, 7], [6, 10], [0, 4, 5], [1, 7, 8], [2, 4, 6], [5, 8, 10]] 8 false = [[0, 1], [1, 7], [2, 3], [3, 7], [5, 10], [6, 10], [0, 4, 5], [2, 4, 6]] := rfl
  have hn0_8 : isNormCNF [[0, 1], [1, 7], [2, 3], [3, 7], [5, 10], [6, 10], [0, 4, 5], [2, 4, 6]] = true := rfl
  have hr1_8 : restrictCNF [[0, 1], [2, 3], [3, 7], [6, 10], [0, 4, 5], [1, 7, 8], [2, 4, 6], [5, 8, 10]] 8 true = [[0, 1], [2, 3], [3, 7], [6, 10], [0, 4, 5], [2, 4, 6]] := rfl
  have hn1_8 : isNormCNF [[0, 1], [2, 3], [3, 7], [6, 10], [0, 4, 5], [2, 4, 6]] = true := rfl
  have hr0_10 : restrictCNF [[0, 1], [2, 3], [3, 7], [6, 10], [0, 4, 5], [1, 7, 8], [2, 4, 6], [5, 8, 10]] 10 false = [[6], [0, 1], [2, 3], [3, 7], [5, 8], [0, 4, 5], [1, 7, 8]] := rfl
  have hn0_10 : isNormCNF [[6], [0, 1], [2, 3], [3, 7], [5, 8], [0, 4, 5], [1, 7, 8]] = true := rfl
  have hr1_10 : restrictCNF [[0, 1], [2, 3], [3, 7], [6, 10], [0, 4, 5], [1, 7, 8], [2, 4, 6], [5, 8, 10]] 10 true = [[0, 1], [2, 3], [3, 7], [0, 4, 5], [1, 7, 8], [2, 4, 6]] := rfl
  have hn1_10 : isNormCNF [[0, 1], [2, 3], [3, 7], [0, 4, 5], [1, 7, 8], [2, 4, 6]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 4, 5, 6, 7, 8, 10]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_452) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_452) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_455) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_455)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_452) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_452) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_455) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_455)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_452) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_452) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_455) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_455)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_452) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_452) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_455) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_455)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_452) (fg_km1_d2 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_452) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_455) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_455)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_452) (fg_km1_d2 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_452) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_455) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_455)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_452) (fg_km1_d2 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_452) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_455) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_455)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_452) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_452) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_455) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_455)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_452) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_452) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_455) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_455)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_456) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_456) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_457) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_457)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_456) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_456) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_457) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_457)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_456) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_456) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_457) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_457)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_456) (fg_km1_d2 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_456) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_457) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_457)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_456) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_456) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_457) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_457)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_456) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_456) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_457) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_457)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_456) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_456) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_457) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_457)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_456) (fg_km1_d2 hn hn1_10 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_456) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_457) (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_457)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_460) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_460) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_476) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_476)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_460) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_460) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_476) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_476)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_460) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_460) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_476) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_476)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_460) (fg_km1_d2 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_460) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_476) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_476)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_460) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_460) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_476) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_476)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_460) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_460) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_476) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_476)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_460) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_460) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_476) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_476)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_477) (fg_km4 hn hn0_3 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_477) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_478) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_478)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_346) (fg_km4 hn hn0_3 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_346) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_478) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_478)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_405) (fg_km2_d2 hn hn0_3 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_479) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_478) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_478)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_482) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_484) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_478) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_478)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_446) (fg_km4 hn hn0_3 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_446) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_478) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_478)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_486) (fg_km2_d2 hn hn0_3 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_488) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_478) (fg_km1_d2 hn hn1_10 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_478)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_477) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_477) (fg_km2_d2 hn hn1_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_346) (fg_km3 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_477)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_477) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_477) (fg_km2_d2 hn hn1_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_405) (fg_km2_d2 hn hn1_4 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_479)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_477) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_477) (fg_km2_d2 hn hn1_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_482) (fg_km2_d2 hn hn1_4 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_484)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_477) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_477) (fg_km2_d2 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_446) (fg_km3 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_477)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_477) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_477) (fg_km2_d2 hn hn1_4 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_486) (fg_km2_d2 hn hn1_4 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_488)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_346) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_346) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_405) (fg_km2_d2 hn hn1_5 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_479)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_346) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_346) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_482) (fg_km2_d2 hn hn1_5 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_484)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_346) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_346) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_446) (fg_km3 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_346)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_346) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_346) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_486) (fg_km2_d2 hn hn1_5 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_488)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_405) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_405) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_479) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_479)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_405) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_405) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_479) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_479)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_405) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_405) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_479) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_479)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_482) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_482) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_484) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_484)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_482) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_482) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_484) (fg_km1_d2 hn hn1_10 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_484)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_446) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_446) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_486) (fg_km2_d2 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_488)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_Q3_e_490 : FcLB (evalCNF [[2, 3], [3, 9], [4, 5], [6, 9], [2, 4, 6]]) 7 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_e_227 s_COVER_Q3_e_228

theorem s_COVER_Q3_e_491 : FcLB (evalCNF [[4, 5], [6, 9], [2, 4, 6]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_e_492 : FcLB (evalCNF [[4, 5], [6, 9]]) 3 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_240

theorem s_COVER_Q3_e_493 : FcLB (evalCNF [[2], [4, 5], [6, 9]]) 4 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_492

theorem s_COVER_Q3_e_494 : FcLB (evalCNF [[2, 3], [4, 5], [6, 9], [2, 4, 6]]) 7 :=
  cnf_f1_pair_cc (v1 := 3) (v2 := 5) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_e_491 s_COVER_Q3_e_230 s_COVER_Q3_e_493 s_COVER_Q3_e_236 s_COVER_Q3_e_241

theorem s_COVER_Q3_e_495 : FcLB (evalCNF [[2, 3], [4, 5], [6, 9], [2, 4, 6], [3, 7, 9]]) 9 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_e_490 s_COVER_Q3_e_494

theorem s_COVER_Q3_e_496 : FcLB (evalCNF [[2, 3], [4, 5], [5, 8], [6, 9], [2, 4, 6], [3, 7, 9]]) 10 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_495

theorem s_COVER_Q3_e_497 : FcLB (evalCNF [[1], [2, 3], [4, 5], [5, 8], [6, 9], [2, 4, 6], [3, 7, 9]]) 11 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_496

theorem s_COVER_Q3_e_498 : FcLB (evalCNF [[2, 3], [2, 6], [6, 9], [7, 8], [3, 7, 9]]) 7 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_e_417 s_COVER_Q3_e_418

theorem s_COVER_Q3_e_499 : FcLB (evalCNF [[6, 9], [7, 8], [3, 7, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

end FcKernel.Certs
