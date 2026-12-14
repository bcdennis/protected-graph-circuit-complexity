import FcKernel.CertHelpers
import FcKernel.Certs.W4_spoke_p_c0

namespace FcKernel.Certs

theorem s_W4_spoke_p_250 : FcLB (evalCNF [[0, 5], [10, 11], [5, 8, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_spoke_p_251 : FcLB (evalCNF [[5], [8, 9], [10, 11]]) 4 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_135

theorem s_W4_spoke_p_252 : FcLB (evalCNF [[0, 5], [10, 11]]) 3 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_137

theorem s_W4_spoke_p_253 : FcLB (evalCNF [[8], [0, 5], [10, 11]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_252

theorem s_W4_spoke_p_254 : FcLB (evalCNF [[5], [8], [10, 11]]) 3 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_2

theorem s_W4_spoke_p_255 : FcLB (evalCNF [[0, 5], [8, 9], [10, 11], [5, 8, 11]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 9) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_W4_spoke_p_28 s_W4_spoke_p_250 s_W4_spoke_p_251 s_W4_spoke_p_253 s_W4_spoke_p_254

theorem s_W4_spoke_p_256 : FcLB (evalCNF [[0, 5], [8, 9], [10, 11], [3, 9, 10], [5, 8, 11]]) 9 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W4_spoke_p_249 s_W4_spoke_p_255

theorem s_W4_spoke_p_257 : FcLB (evalCNF [[0, 5], [8, 9], [3, 9, 10], [4, 10, 11], [5, 8, 11]]) 10 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_256

theorem s_W4_spoke_p_258 : FcLB (evalCNF [[0, 5], [2, 8, 9], [3, 9, 10], [4, 10, 11], [5, 8, 11]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_257

theorem s_W4_spoke_p_259 : FcLB (evalCNF [[0, 5], [2, 8, 9], [3, 9, 10], [4, 10, 11], [1, 5, 8, 11]]) 12 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_258

theorem s_W4_spoke_p_260 : FcLB (evalCNF [[0, 5, 7], [2, 8, 9], [4, 10, 11], [5, 8, 11], [3, 7, 9, 10]]) 12 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_236

theorem s_W4_spoke_p_261 : FcLB (evalCNF [[2, 9], [4, 10], [7, 9, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_spoke_p_262 : FcLB (evalCNF [[2], [4, 10]]) 2 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_175

theorem s_W4_spoke_p_263 : FcLB (evalCNF [[2, 9], [4, 10]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_262

theorem s_W4_spoke_p_264 : FcLB (evalCNF [[7], [2, 9], [4, 10]]) 4 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_263

theorem s_W4_spoke_p_265 : FcLB (evalCNF [[0], [4, 10]]) 2 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_175

theorem s_W4_spoke_p_266 : FcLB (evalCNF [[0, 7], [4, 10]]) 3 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_265

theorem s_W4_spoke_p_267 : FcLB (evalCNF [[9], [0, 7], [4, 10]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_266

theorem s_W4_spoke_p_268 : FcLB (evalCNF [[9], [4, 10]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_175

theorem s_W4_spoke_p_269 : FcLB (evalCNF [[7], [9], [4, 10]]) 3 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_268

theorem s_W4_spoke_p_270 : FcLB (evalCNF [[0, 7], [2, 9], [4, 10], [7, 9, 10]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 2) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_W4_spoke_p_261 s_W4_spoke_p_200 s_W4_spoke_p_264 s_W4_spoke_p_267 s_W4_spoke_p_269

theorem s_W4_spoke_p_271 : FcLB (evalCNF [[0, 7], [2, 9], [4, 10], [3, 7, 9, 10]]) 8 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_270

theorem s_W4_spoke_p_272 : FcLB (evalCNF [[0, 7], [2, 9], [4, 10, 11], [3, 7, 9, 10]]) 9 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_271

theorem s_W4_spoke_p_273 : FcLB (evalCNF [[0, 7], [2, 8, 9], [4, 10, 11], [3, 7, 9, 10]]) 10 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_272

theorem s_W4_spoke_p_274 : FcLB (evalCNF [[0, 5, 7], [2, 8, 9], [4, 10, 11], [3, 7, 9, 10]]) 11 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_273

theorem s_W4_spoke_p_275 : FcLB (evalCNF [[5, 7], [5, 11], [10, 11], [7, 9, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_spoke_p_276 : FcLB (evalCNF [[2, 9], [5, 7], [5, 11], [10, 11], [7, 9, 10]]) 7 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W4_spoke_p_30 s_W4_spoke_p_275

theorem s_W4_spoke_p_277 : FcLB (evalCNF [[2, 9], [10, 11], [7, 9, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_spoke_p_278 : FcLB (evalCNF [[5], [10, 11]]) 2 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_1

theorem s_W4_spoke_p_279 : FcLB (evalCNF [[5, 7], [10, 11]]) 3 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_278

theorem s_W4_spoke_p_280 : FcLB (evalCNF [[9], [5, 7], [10, 11]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_279

theorem s_W4_spoke_p_281 : FcLB (evalCNF [[2], [10, 11]]) 2 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_1

theorem s_W4_spoke_p_282 : FcLB (evalCNF [[2, 9], [10, 11]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_281

theorem s_W4_spoke_p_283 : FcLB (evalCNF [[7], [2, 9], [10, 11]]) 4 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_282

theorem s_W4_spoke_p_284 : FcLB (evalCNF [[2, 9], [5, 7], [10, 11], [7, 9, 10]]) 7 :=
  cnf_f1_pair_cc (v1 := 2) (v2 := 5) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_W4_spoke_p_31 s_W4_spoke_p_277 s_W4_spoke_p_280 s_W4_spoke_p_283 s_W4_spoke_p_140

theorem s_W4_spoke_p_285 : FcLB (evalCNF [[2, 9], [5, 7], [10, 11], [1, 5, 11], [7, 9, 10]]) 9 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W4_spoke_p_276 s_W4_spoke_p_284

theorem s_W4_spoke_p_286 : FcLB (evalCNF [[2, 9], [5, 7], [1, 5, 11], [4, 10, 11], [7, 9, 10]]) 10 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_285

theorem s_W4_spoke_p_287 : FcLB (evalCNF [[2, 9], [5, 7], [1, 5, 11], [4, 10, 11], [3, 7, 9, 10]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_286

theorem s_W4_spoke_p_288 : FcLB (evalCNF [[2, 9], [0, 5, 7], [1, 5, 11], [4, 10, 11], [3, 7, 9, 10]]) 12 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_287

theorem s_W4_spoke_p_289 : FcLB (evalCNF [[5, 7], [5, 8], [8, 9]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_spoke_p_290 : FcLB (evalCNF [[10], [5, 7], [5, 8], [8, 9]]) 5 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_289

theorem s_W4_spoke_p_291 : FcLB (evalCNF [[5, 7], [5, 8], [8, 9], [7, 9, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_spoke_p_292 : FcLB (evalCNF [[4, 10], [5, 7], [5, 8], [8, 9], [7, 9, 10]]) 7 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W4_spoke_p_290 s_W4_spoke_p_291

theorem s_W4_spoke_p_293 : FcLB (evalCNF [[5, 7], [8, 9], [7, 9, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_spoke_p_294 : FcLB (evalCNF [[5], [8, 9]]) 2 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_180

theorem s_W4_spoke_p_295 : FcLB (evalCNF [[5, 7], [8, 9]]) 3 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_294

theorem s_W4_spoke_p_296 : FcLB (evalCNF [[10], [5, 7], [8, 9]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_295

theorem s_W4_spoke_p_297 : FcLB (evalCNF [[4, 10], [5, 7], [8, 9], [7, 9, 10]]) 7 :=
  cnf_f1_pair_cc (v1 := 4) (v2 := 5) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_W4_spoke_p_293 s_W4_spoke_p_172 s_W4_spoke_p_296 s_W4_spoke_p_178 s_W4_spoke_p_185

theorem s_W4_spoke_p_298 : FcLB (evalCNF [[4, 10], [5, 7], [8, 9], [1, 5, 8], [7, 9, 10]]) 9 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W4_spoke_p_292 s_W4_spoke_p_297

theorem s_W4_spoke_p_299 : FcLB (evalCNF [[4, 10], [5, 7], [8, 9], [1, 5, 8], [3, 7, 9, 10]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_298

theorem s_W4_spoke_p_300 : FcLB (evalCNF [[4, 10], [5, 7], [1, 5, 8], [2, 8, 9], [3, 7, 9, 10]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_299

theorem s_W4_spoke_p_301 : FcLB (evalCNF [[4, 10], [0, 5, 7], [1, 5, 8], [2, 8, 9], [3, 7, 9, 10]]) 12 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_300

theorem s_W4_spoke_p_302 : FcLB (evalCNF [[5, 7], [8, 9], [4, 10, 11], [1, 5, 8, 11], [3, 7, 9, 10]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_235

theorem s_W4_spoke_p_303 : FcLB (evalCNF [[8, 9], [0, 5, 7], [4, 10, 11], [1, 5, 8, 11], [3, 7, 9, 10]]) 12 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_302

theorem s_W4_spoke_p_304 : FcLB (evalCNF [[5, 7], [5, 11], [7, 10], [4, 10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_spoke_p_305 : FcLB (evalCNF [[4, 11], [5, 7], [5, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_spoke_p_306 : FcLB (evalCNF [[5, 7], [5, 11], [4, 10, 11]]) 5 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_305

theorem s_W4_spoke_p_307 : FcLB (evalCNF [[5, 7], [5, 11], [3, 7, 10], [4, 10, 11]]) 7 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W4_spoke_p_304 s_W4_spoke_p_306

theorem s_W4_spoke_p_308 : FcLB (evalCNF [[5, 7], [1, 5, 11], [3, 7, 10], [4, 10, 11]]) 8 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_307

theorem s_W4_spoke_p_309 : FcLB (evalCNF [[0, 5, 7], [1, 5, 11], [3, 7, 10], [4, 10, 11]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_308

theorem s_W4_spoke_p_310 : FcLB (evalCNF [[0, 5, 7], [1, 5, 11], [4, 10, 11], [3, 7, 9, 10]]) 10 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_309

theorem s_W4_spoke_p_311 : FcLB (evalCNF [[0, 5, 7], [4, 10, 11], [1, 5, 8, 11], [3, 7, 9, 10]]) 11 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_310

theorem s_W4_spoke_p_312 : FcLB (evalCNF [[5, 7], [7, 10], [10, 11], [5, 8, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_spoke_p_313 : FcLB (evalCNF [[2, 8], [5, 7], [7, 10], [10, 11], [5, 8, 11]]) 7 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W4_spoke_p_33 s_W4_spoke_p_312

theorem s_W4_spoke_p_314 : FcLB (evalCNF [[2, 8], [10, 11], [5, 8, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_spoke_p_315 : FcLB (evalCNF [[8], [5, 7], [10, 11]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_279

theorem s_W4_spoke_p_316 : FcLB (evalCNF [[2, 8], [10, 11]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_281

theorem s_W4_spoke_p_317 : FcLB (evalCNF [[5], [2, 8], [10, 11]]) 4 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_316

theorem s_W4_spoke_p_318 : FcLB (evalCNF [[2, 8], [5, 7], [10, 11], [5, 8, 11]]) 7 :=
  cnf_f1_pair_cc (v1 := 2) (v2 := 7) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_W4_spoke_p_34 s_W4_spoke_p_314 s_W4_spoke_p_315 s_W4_spoke_p_317 s_W4_spoke_p_254

theorem s_W4_spoke_p_319 : FcLB (evalCNF [[2, 8], [5, 7], [10, 11], [3, 7, 10], [5, 8, 11]]) 9 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W4_spoke_p_313 s_W4_spoke_p_318

theorem s_W4_spoke_p_320 : FcLB (evalCNF [[2, 8], [5, 7], [3, 7, 10], [4, 10, 11], [5, 8, 11]]) 10 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_319

theorem s_W4_spoke_p_321 : FcLB (evalCNF [[2, 8], [5, 7], [3, 7, 10], [4, 10, 11], [1, 5, 8, 11]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_320

theorem s_W4_spoke_p_322 : FcLB (evalCNF [[2, 8], [0, 5, 7], [3, 7, 10], [4, 10, 11], [1, 5, 8, 11]]) 12 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_321

theorem s_W4_spoke_p_323 : FcLB (evalCNF [[5, 7], [2, 8, 9], [4, 10, 11], [5, 8, 11], [7, 9, 10]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_234

theorem s_W4_spoke_p_324 : FcLB (evalCNF [[5, 7], [2, 8, 9], [4, 10, 11], [7, 9, 10], [1, 5, 8, 11]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_323

theorem s_W4_spoke_p_325 : FcLB (evalCNF [[0, 5, 7], [2, 8, 9], [4, 10, 11], [7, 9, 10], [1, 5, 8, 11]]) 12 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_324

theorem s_W4_spoke_p_326 : FcLB (evalCNF [[2, 8], [4, 11], [5, 8, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_spoke_p_327 : FcLB (evalCNF [[0, 5], [4, 11], [5, 8, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_spoke_p_328 : FcLB (evalCNF [[4]]) 0 :=
  cnf_triv [[4]]

theorem s_W4_spoke_p_329 : FcLB (evalCNF [[4, 11]]) 1 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_328

theorem s_W4_spoke_p_330 : FcLB (evalCNF [[2], [4, 11]]) 2 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_329

theorem s_W4_spoke_p_331 : FcLB (evalCNF [[2, 8], [4, 11]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_330

theorem s_W4_spoke_p_332 : FcLB (evalCNF [[5], [2, 8], [4, 11]]) 4 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_331

theorem s_W4_spoke_p_333 : FcLB (evalCNF [[0], [4, 11]]) 2 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_329

theorem s_W4_spoke_p_334 : FcLB (evalCNF [[0, 5], [4, 11]]) 3 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_333

theorem s_W4_spoke_p_335 : FcLB (evalCNF [[8], [0, 5], [4, 11]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_334

theorem s_W4_spoke_p_336 : FcLB (evalCNF [[8], [4, 11]]) 2 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_329

theorem s_W4_spoke_p_337 : FcLB (evalCNF [[5], [8], [4, 11]]) 3 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_336

theorem s_W4_spoke_p_338 : FcLB (evalCNF [[0, 5], [2, 8], [4, 11], [5, 8, 11]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 2) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_W4_spoke_p_326 s_W4_spoke_p_327 s_W4_spoke_p_332 s_W4_spoke_p_335 s_W4_spoke_p_337

theorem s_W4_spoke_p_339 : FcLB (evalCNF [[0, 5], [2, 8], [4, 11], [1, 5, 8, 11]]) 8 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_338

theorem s_W4_spoke_p_340 : FcLB (evalCNF [[0, 5], [2, 8], [4, 10, 11], [1, 5, 8, 11]]) 9 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_339

theorem s_W4_spoke_p_341 : FcLB (evalCNF [[0, 5], [2, 8, 9], [4, 10, 11], [1, 5, 8, 11]]) 10 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_340

theorem s_W4_spoke_p_342 : FcLB (evalCNF [[0, 5, 7], [2, 8, 9], [4, 10, 11], [1, 5, 8, 11]]) 11 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_341

theorem s_W4_spoke_p_343 : FcLB (evalCNF [[5, 7], [7, 9], [8, 9], [5, 8, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_spoke_p_344 : FcLB (evalCNF [[4, 11], [5, 7], [7, 9], [8, 9], [5, 8, 11]]) 7 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W4_spoke_p_36 s_W4_spoke_p_343

theorem s_W4_spoke_p_345 : FcLB (evalCNF [[4, 11], [8, 9], [5, 8, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_spoke_p_346 : FcLB (evalCNF [[11], [5, 7], [8, 9]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_295

theorem s_W4_spoke_p_347 : FcLB (evalCNF [[4, 11], [8, 9]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_336

theorem s_W4_spoke_p_348 : FcLB (evalCNF [[5], [4, 11], [8, 9]]) 4 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_347

theorem s_W4_spoke_p_349 : FcLB (evalCNF [[11], [8, 9]]) 2 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_180

theorem s_W4_spoke_p_350 : FcLB (evalCNF [[5], [11], [8, 9]]) 3 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_349

theorem s_W4_spoke_p_351 : FcLB (evalCNF [[4, 11], [5, 7], [8, 9], [5, 8, 11]]) 7 :=
  cnf_f1_pair_cc (v1 := 4) (v2 := 7) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_W4_spoke_p_37 s_W4_spoke_p_345 s_W4_spoke_p_346 s_W4_spoke_p_348 s_W4_spoke_p_350

theorem s_W4_spoke_p_352 : FcLB (evalCNF [[4, 11], [5, 7], [8, 9], [3, 7, 9], [5, 8, 11]]) 9 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W4_spoke_p_344 s_W4_spoke_p_351

theorem s_W4_spoke_p_353 : FcLB (evalCNF [[4, 11], [5, 7], [2, 8, 9], [3, 7, 9], [5, 8, 11]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_352

theorem s_W4_spoke_p_354 : FcLB (evalCNF [[4, 11], [5, 7], [2, 8, 9], [3, 7, 9], [1, 5, 8, 11]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_353

theorem s_W4_spoke_p_355 : FcLB (evalCNF [[4, 11], [0, 5, 7], [2, 8, 9], [3, 7, 9], [1, 5, 8, 11]]) 12 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_354

theorem s_W4_spoke_p_356 : FcLB (evalCNF [[5, 7], [8, 9], [10, 11], [5, 8, 11], [3, 7, 9, 10]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_38

theorem s_W4_spoke_p_357 : FcLB (evalCNF [[5, 7], [10, 11], [2, 8, 9], [5, 8, 11], [3, 7, 9, 10]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_356

theorem s_W4_spoke_p_358 : FcLB (evalCNF [[5, 7], [10, 11], [2, 8, 9], [1, 5, 8, 11], [3, 7, 9, 10]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_357

theorem s_W4_spoke_p_359 : FcLB (evalCNF [[10, 11], [0, 5, 7], [2, 8, 9], [1, 5, 8, 11], [3, 7, 9, 10]]) 12 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_358

theorem s_W4_spoke_p_360 : FcLB (evalCNF [[5, 7], [5, 8], [8, 9], [3, 7, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_spoke_p_361 : FcLB (evalCNF [[3, 7], [5, 7], [5, 8]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_spoke_p_362 : FcLB (evalCNF [[5, 7], [5, 8], [3, 7, 9]]) 5 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_361

theorem s_W4_spoke_p_363 : FcLB (evalCNF [[5, 7], [5, 8], [2, 8, 9], [3, 7, 9]]) 7 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W4_spoke_p_360 s_W4_spoke_p_362

theorem s_W4_spoke_p_364 : FcLB (evalCNF [[5, 7], [1, 5, 8], [2, 8, 9], [3, 7, 9]]) 8 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_363

theorem s_W4_spoke_p_365 : FcLB (evalCNF [[0, 5, 7], [1, 5, 8], [2, 8, 9], [3, 7, 9]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_364

theorem s_W4_spoke_p_366 : FcLB (evalCNF [[0, 5, 7], [2, 8, 9], [3, 7, 9], [1, 5, 8, 11]]) 10 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_365

theorem s_W4_spoke_p_367 : FcLB (evalCNF [[0, 5, 7], [2, 8, 9], [1, 5, 8, 11], [3, 7, 9, 10]]) 11 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_366

theorem s_W4_spoke_p_368 : FcLB (evalCNF [[0, 5, 7], [2, 8, 9], [4, 10, 11], [1, 5, 8, 11], [3, 7, 9, 10]]) 14 :=
  have hn : isNormCNF [[0, 5, 7], [2, 8, 9], [4, 10, 11], [1, 5, 8, 11], [3, 7, 9, 10]] = true := rfl
  have hr0_0 : restrictCNF [[0, 5, 7], [2, 8, 9], [4, 10, 11], [1, 5, 8, 11], [3, 7, 9, 10]] 0 false = [[5, 7], [2, 8, 9], [4, 10, 11], [1, 5, 8, 11], [3, 7, 9, 10]] := rfl
  have hr1_0 : restrictCNF [[0, 5, 7], [2, 8, 9], [4, 10, 11], [1, 5, 8, 11], [3, 7, 9, 10]] 0 true = [[2, 8, 9], [4, 10, 11], [1, 5, 8, 11], [3, 7, 9, 10]] := rfl
  have hn1_0 : isNormCNF [[2, 8, 9], [4, 10, 11], [1, 5, 8, 11], [3, 7, 9, 10]] = true := rfl
  have hr0_1 : restrictCNF [[0, 5, 7], [2, 8, 9], [4, 10, 11], [1, 5, 8, 11], [3, 7, 9, 10]] 1 false = [[0, 5, 7], [2, 8, 9], [4, 10, 11], [5, 8, 11], [3, 7, 9, 10]] := rfl
  have hn0_1 : isNormCNF [[0, 5, 7], [2, 8, 9], [4, 10, 11], [5, 8, 11], [3, 7, 9, 10]] = true := rfl
  have hr1_1 : restrictCNF [[0, 5, 7], [2, 8, 9], [4, 10, 11], [1, 5, 8, 11], [3, 7, 9, 10]] 1 true = [[0, 5, 7], [2, 8, 9], [4, 10, 11], [3, 7, 9, 10]] := rfl
  have hn1_1 : isNormCNF [[0, 5, 7], [2, 8, 9], [4, 10, 11], [3, 7, 9, 10]] = true := rfl
  have hr0_2 : restrictCNF [[0, 5, 7], [2, 8, 9], [4, 10, 11], [1, 5, 8, 11], [3, 7, 9, 10]] 2 false = [[8, 9], [0, 5, 7], [4, 10, 11], [1, 5, 8, 11], [3, 7, 9, 10]] := rfl
  have hn0_2 : isNormCNF [[8, 9], [0, 5, 7], [4, 10, 11], [1, 5, 8, 11], [3, 7, 9, 10]] = true := rfl
  have hr1_2 : restrictCNF [[0, 5, 7], [2, 8, 9], [4, 10, 11], [1, 5, 8, 11], [3, 7, 9, 10]] 2 true = [[0, 5, 7], [4, 10, 11], [1, 5, 8, 11], [3, 7, 9, 10]] := rfl
  have hn1_2 : isNormCNF [[0, 5, 7], [4, 10, 11], [1, 5, 8, 11], [3, 7, 9, 10]] = true := rfl
  have hr0_3 : restrictCNF [[0, 5, 7], [2, 8, 9], [4, 10, 11], [1, 5, 8, 11], [3, 7, 9, 10]] 3 false = [[0, 5, 7], [2, 8, 9], [4, 10, 11], [7, 9, 10], [1, 5, 8, 11]] := rfl
  have hn0_3 : isNormCNF [[0, 5, 7], [2, 8, 9], [4, 10, 11], [7, 9, 10], [1, 5, 8, 11]] = true := rfl
  have hr1_3 : restrictCNF [[0, 5, 7], [2, 8, 9], [4, 10, 11], [1, 5, 8, 11], [3, 7, 9, 10]] 3 true = [[0, 5, 7], [2, 8, 9], [4, 10, 11], [1, 5, 8, 11]] := rfl
  have hn1_3 : isNormCNF [[0, 5, 7], [2, 8, 9], [4, 10, 11], [1, 5, 8, 11]] = true := rfl
  have hr0_4 : restrictCNF [[0, 5, 7], [2, 8, 9], [4, 10, 11], [1, 5, 8, 11], [3, 7, 9, 10]] 4 false = [[10, 11], [0, 5, 7], [2, 8, 9], [1, 5, 8, 11], [3, 7, 9, 10]] := rfl
  have hn0_4 : isNormCNF [[10, 11], [0, 5, 7], [2, 8, 9], [1, 5, 8, 11], [3, 7, 9, 10]] = true := rfl
  have hr1_4 : restrictCNF [[0, 5, 7], [2, 8, 9], [4, 10, 11], [1, 5, 8, 11], [3, 7, 9, 10]] 4 true = [[0, 5, 7], [2, 8, 9], [1, 5, 8, 11], [3, 7, 9, 10]] := rfl
  have hn1_4 : isNormCNF [[0, 5, 7], [2, 8, 9], [1, 5, 8, 11], [3, 7, 9, 10]] = true := rfl
  have hr0_5 : restrictCNF [[0, 5, 7], [2, 8, 9], [4, 10, 11], [1, 5, 8, 11], [3, 7, 9, 10]] 5 false = [[0, 7], [1, 8, 11], [2, 8, 9], [4, 10, 11], [3, 7, 9, 10]] := rfl
  have hn0_5 : isNormCNF [[0, 7], [1, 8, 11], [2, 8, 9], [4, 10, 11], [3, 7, 9, 10]] = true := rfl
  have hr1_5 : restrictCNF [[0, 5, 7], [2, 8, 9], [4, 10, 11], [1, 5, 8, 11], [3, 7, 9, 10]] 5 true = [[2, 8, 9], [4, 10, 11], [3, 7, 9, 10]] := rfl
  have hn1_5 : isNormCNF [[2, 8, 9], [4, 10, 11], [3, 7, 9, 10]] = true := rfl
  have hr0_7 : restrictCNF [[0, 5, 7], [2, 8, 9], [4, 10, 11], [1, 5, 8, 11], [3, 7, 9, 10]] 7 false = [[0, 5], [2, 8, 9], [3, 9, 10], [4, 10, 11], [1, 5, 8, 11]] := rfl
  have hn0_7 : isNormCNF [[0, 5], [2, 8, 9], [3, 9, 10], [4, 10, 11], [1, 5, 8, 11]] = true := rfl
  have hr1_7 : restrictCNF [[0, 5, 7], [2, 8, 9], [4, 10, 11], [1, 5, 8, 11], [3, 7, 9, 10]] 7 true = [[2, 8, 9], [4, 10, 11], [1, 5, 8, 11]] := rfl
  have hn1_7 : isNormCNF [[2, 8, 9], [4, 10, 11], [1, 5, 8, 11]] = true := rfl
  have hr0_8 : restrictCNF [[0, 5, 7], [2, 8, 9], [4, 10, 11], [1, 5, 8, 11], [3, 7, 9, 10]] 8 false = [[2, 9], [0, 5, 7], [1, 5, 11], [4, 10, 11], [3, 7, 9, 10]] := rfl
  have hn0_8 : isNormCNF [[2, 9], [0, 5, 7], [1, 5, 11], [4, 10, 11], [3, 7, 9, 10]] = true := rfl
  have hr1_8 : restrictCNF [[0, 5, 7], [2, 8, 9], [4, 10, 11], [1, 5, 8, 11], [3, 7, 9, 10]] 8 true = [[0, 5, 7], [4, 10, 11], [3, 7, 9, 10]] := rfl
  have hn1_8 : isNormCNF [[0, 5, 7], [4, 10, 11], [3, 7, 9, 10]] = true := rfl
  have hr0_9 : restrictCNF [[0, 5, 7], [2, 8, 9], [4, 10, 11], [1, 5, 8, 11], [3, 7, 9, 10]] 9 false = [[2, 8], [0, 5, 7], [3, 7, 10], [4, 10, 11], [1, 5, 8, 11]] := rfl
  have hn0_9 : isNormCNF [[2, 8], [0, 5, 7], [3, 7, 10], [4, 10, 11], [1, 5, 8, 11]] = true := rfl
  have hr1_9 : restrictCNF [[0, 5, 7], [2, 8, 9], [4, 10, 11], [1, 5, 8, 11], [3, 7, 9, 10]] 9 true = [[0, 5, 7], [4, 10, 11], [1, 5, 8, 11]] := rfl
  have hn1_9 : isNormCNF [[0, 5, 7], [4, 10, 11], [1, 5, 8, 11]] = true := rfl
  have hr0_10 : restrictCNF [[0, 5, 7], [2, 8, 9], [4, 10, 11], [1, 5, 8, 11], [3, 7, 9, 10]] 10 false = [[4, 11], [0, 5, 7], [2, 8, 9], [3, 7, 9], [1, 5, 8, 11]] := rfl
  have hn0_10 : isNormCNF [[4, 11], [0, 5, 7], [2, 8, 9], [3, 7, 9], [1, 5, 8, 11]] = true := rfl
  have hr1_10 : restrictCNF [[0, 5, 7], [2, 8, 9], [4, 10, 11], [1, 5, 8, 11], [3, 7, 9, 10]] 10 true = [[0, 5, 7], [2, 8, 9], [1, 5, 8, 11]] := rfl
  have hn1_10 : isNormCNF [[0, 5, 7], [2, 8, 9], [1, 5, 8, 11]] = true := rfl
  have hr0_11 : restrictCNF [[0, 5, 7], [2, 8, 9], [4, 10, 11], [1, 5, 8, 11], [3, 7, 9, 10]] 11 false = [[4, 10], [0, 5, 7], [1, 5, 8], [2, 8, 9], [3, 7, 9, 10]] := rfl
  have hn0_11 : isNormCNF [[4, 10], [0, 5, 7], [1, 5, 8], [2, 8, 9], [3, 7, 9, 10]] = true := rfl
  have hr1_11 : restrictCNF [[0, 5, 7], [2, 8, 9], [4, 10, 11], [1, 5, 8, 11], [3, 7, 9, 10]] 11 true = [[0, 5, 7], [2, 8, 9], [3, 7, 9, 10]] := rfl
  have hn1_11 : isNormCNF [[0, 5, 7], [2, 8, 9], [3, 7, 9, 10]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_W4_spoke_p_237) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_W4_spoke_p_237) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_W4_spoke_p_245) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_W4_spoke_p_245)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_W4_spoke_p_237) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_W4_spoke_p_237) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_W4_spoke_p_245) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_W4_spoke_p_245)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_W4_spoke_p_237) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_W4_spoke_p_237) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_W4_spoke_p_245) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_W4_spoke_p_245)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_237) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_237) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_245) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_245)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_237) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_W4_spoke_p_237) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_245) (fg_km4 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_247)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_237) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_W4_spoke_p_237) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_245) (fg_km4 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_259)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_237) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_237) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_245) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_245)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_237) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_237) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_245) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_245)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_237) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_237) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_245) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_245)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_237) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_237) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_245) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_245)) forall_mem_nil)))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_W4_spoke_p_260) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_W4_spoke_p_260) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_W4_spoke_p_274) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_W4_spoke_p_274)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_W4_spoke_p_260) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_W4_spoke_p_260) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_W4_spoke_p_274) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_W4_spoke_p_274)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_260) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_260) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_274) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_274)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_260) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_W4_spoke_p_260) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_274) (fg_km4 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_247)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_260) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_260) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_274) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_274)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_260) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_W4_spoke_p_260) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_274) (fg_km4 hn hn1_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_288)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_260) (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_260) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_274) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_274)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_260) (fg_km1_d2 hn hn1_10 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_260) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_274) (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_274)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_260) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_W4_spoke_p_260) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_274) (fg_km4 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_301)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_W4_spoke_p_303) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_W4_spoke_p_303) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_W4_spoke_p_311) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_W4_spoke_p_311)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_303) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_303) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_311) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_311)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_303) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_303) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_311) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_311)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_303) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_303) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_311) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_311)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_303) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_W4_spoke_p_303) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_311) (fg_km4 hn hn1_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_288)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_303) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_W4_spoke_p_303) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_311) (fg_km4 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_322)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_303) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_303) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_311) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_311)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_303) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_303) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_311) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_311)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_325) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_325) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_342) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_342)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_325) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_325) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_342) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_342)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_325) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_W4_spoke_p_325) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_342) (fg_km4 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_259)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_325) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_325) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_342) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_342)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_325) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_W4_spoke_p_325) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_342) (fg_km4 hn hn1_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_322)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_325) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_W4_spoke_p_325) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_342) (fg_km4 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_355)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_325) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_325) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_342) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_342)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_359) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_359) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_367) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_367)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_359) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_359) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_367) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_367)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_359) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_359) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_367) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_367)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_359) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_359) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_367) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_367)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_359) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_W4_spoke_p_359) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_367) (fg_km4 hn hn1_4 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_355)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_359) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_W4_spoke_p_359) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_367) (fg_km4 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_301)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_247) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_247) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_259) (fg_km3 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_247)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_247) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_247) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_288) (fg_km3 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_247)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_247) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_247) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_322) (fg_km3 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_247)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_247) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_247) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_355) (fg_km3 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_247)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_247) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_247) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_301) (fg_km3 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_247)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_259) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_259) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_288) (fg_km3 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_259)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_259) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_259) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_322) (fg_km3 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_259)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_259) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_259) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_355) (fg_km3 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_259)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_259) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_259) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_301) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_259)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_288) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_288) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_322) (fg_km3 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_288)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_288) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_288) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_355) (fg_km3 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_288)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_288) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_288) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_301) (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_288)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_322) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_322) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_355) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_322)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_322) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_322) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_301) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_322)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_355) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_355) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_301) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_355)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_W4_spoke_p_369 : FcLB (evalCNF [[5, 6], [9, 10], [4, 10, 11], [5, 8, 11], [6, 8, 9]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_59

theorem s_W4_spoke_p_370 : FcLB (evalCNF [[5, 6], [3, 9, 10], [4, 10, 11], [5, 8, 11], [6, 8, 9]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_369

theorem s_W4_spoke_p_371 : FcLB (evalCNF [[9, 10], [10, 11], [6, 8, 9]]) 5 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_43

theorem s_W4_spoke_p_372 : FcLB (evalCNF [[9, 10], [10, 11], [5, 8, 11], [6, 8, 9]]) 7 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W4_spoke_p_146 s_W4_spoke_p_371

theorem s_W4_spoke_p_373 : FcLB (evalCNF [[9, 10], [4, 10, 11], [5, 8, 11], [6, 8, 9]]) 8 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_372

theorem s_W4_spoke_p_374 : FcLB (evalCNF [[3, 9, 10], [4, 10, 11], [5, 8, 11], [6, 8, 9]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_373

theorem s_W4_spoke_p_375 : FcLB (evalCNF [[0, 6], [8, 11], [3, 9, 10], [4, 10, 11], [6, 8, 9]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_158

theorem s_W4_spoke_p_376 : FcLB (evalCNF [[9, 10], [0, 5, 6], [4, 10, 11], [5, 8, 11], [6, 8, 9]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_369

theorem s_W4_spoke_p_377 : FcLB (evalCNF [[4, 11], [5, 6], [5, 8, 11], [6, 8, 9]]) 7 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_82

theorem s_W4_spoke_p_378 : FcLB (evalCNF [[4, 11], [0, 5, 6], [5, 8, 11], [6, 8, 9]]) 8 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_377

theorem s_W4_spoke_p_379 : FcLB (evalCNF [[0, 5, 6], [4, 10, 11], [5, 8, 11], [6, 8, 9]]) 9 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_378

theorem s_W4_spoke_p_380 : FcLB (evalCNF [[10], [5, 6], [6, 8], [5, 8, 11]]) 6 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_81

theorem s_W4_spoke_p_381 : FcLB (evalCNF [[5, 6], [6, 8], [10, 11], [5, 8, 11]]) 6 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_81

theorem s_W4_spoke_p_382 : FcLB (evalCNF [[3, 10], [5, 6], [6, 8], [10, 11], [5, 8, 11]]) 8 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W4_spoke_p_380 s_W4_spoke_p_381

theorem s_W4_spoke_p_383 : FcLB (evalCNF [[3, 10], [5, 6], [6, 8], [4, 10, 11], [5, 8, 11]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_382

theorem s_W4_spoke_p_384 : FcLB (evalCNF [[3, 10], [6, 8], [0, 5, 6], [4, 10, 11], [5, 8, 11]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_383

theorem s_W4_spoke_p_385 : FcLB (evalCNF [[3, 9], [4, 11], [5, 6], [5, 8, 11], [6, 8, 9]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_377

theorem s_W4_spoke_p_386 : FcLB (evalCNF [[3, 9], [4, 11], [5, 8, 11], [6, 8, 9]]) 7 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_spoke_p_387 : FcLB (evalCNF [[3, 9], [8, 11], [6, 8, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_spoke_p_388 : FcLB (evalCNF [[3], [8, 11]]) 2 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_10

theorem s_W4_spoke_p_389 : FcLB (evalCNF [[3, 9], [8, 11]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_388

theorem s_W4_spoke_p_390 : FcLB (evalCNF [[6], [3, 9], [8, 11]]) 4 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_389

theorem s_W4_spoke_p_391 : FcLB (evalCNF [[0, 6], [3, 9], [8, 11], [6, 8, 9]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 3) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_W4_spoke_p_387 s_W4_spoke_p_149 s_W4_spoke_p_390 s_W4_spoke_p_155 s_W4_spoke_p_156

theorem s_W4_spoke_p_392 : FcLB (evalCNF [[0, 6], [3, 9], [4, 11], [8, 11], [6, 8, 9]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_391

theorem s_W4_spoke_p_393 : FcLB (evalCNF [[0, 5], [8, 9], [5, 8, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_spoke_p_394 : FcLB (evalCNF [[0, 5], [8, 9]]) 3 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_181

theorem s_W4_spoke_p_395 : FcLB (evalCNF [[11], [0, 5], [8, 9]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_394

theorem s_W4_spoke_p_396 : FcLB (evalCNF [[0, 5], [4, 11], [8, 9], [5, 8, 11]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 4) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_W4_spoke_p_345 s_W4_spoke_p_393 s_W4_spoke_p_348 s_W4_spoke_p_395 s_W4_spoke_p_350

theorem s_W4_spoke_p_397 : FcLB (evalCNF [[0, 5], [3, 9], [4, 11], [8, 9], [5, 8, 11]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_396

theorem s_W4_spoke_p_398 : FcLB (evalCNF [[4, 11], [0, 5, 6], [5, 8, 11]]) 6 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_327

theorem s_W4_spoke_p_399 : FcLB (evalCNF [[9], [4, 11], [0, 5, 6], [5, 8, 11]]) 7 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_398

theorem s_W4_spoke_p_400 : FcLB (evalCNF [[4, 11], [5, 6], [6, 8], [5, 8, 11]]) 6 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_81

theorem s_W4_spoke_p_401 : FcLB (evalCNF [[4, 11], [6, 8], [0, 5, 6], [5, 8, 11]]) 7 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_400

theorem s_W4_spoke_p_402 : FcLB (evalCNF [[3], [4, 11], [6, 8], [0, 5, 6], [5, 8, 11]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_401

theorem s_W4_spoke_p_403 : FcLB (evalCNF [[0, 6], [3, 9], [6, 8, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_spoke_p_404 : FcLB (evalCNF [[3, 9], [0, 5, 6], [6, 8, 9]]) 6 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_403

theorem s_W4_spoke_p_405 : FcLB (evalCNF [[11], [3, 9], [0, 5, 6], [6, 8, 9]]) 7 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_404

theorem s_W4_spoke_p_406 : FcLB (evalCNF [[3, 9], [5, 6], [5, 8, 11], [6, 8, 9]]) 7 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_82

theorem s_W4_spoke_p_407 : FcLB (evalCNF [[3, 9], [0, 5, 6], [5, 8, 11], [6, 8, 9]]) 8 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_406

theorem s_W4_spoke_p_408 : FcLB (evalCNF [[3, 9], [5, 6], [5, 8], [6, 8, 9]]) 6 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_84

theorem s_W4_spoke_p_409 : FcLB (evalCNF [[3, 9], [5, 8], [0, 5, 6], [6, 8, 9]]) 7 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_408

theorem s_W4_spoke_p_410 : FcLB (evalCNF [[4], [3, 9], [5, 8], [0, 5, 6], [6, 8, 9]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_409

theorem s_W4_spoke_p_411 : FcLB (evalCNF [[4, 11], [5, 6], [5, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_spoke_p_412 : FcLB (evalCNF [[9], [4, 11], [5, 6], [5, 11]]) 5 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_411

theorem s_W4_spoke_p_413 : FcLB (evalCNF [[4, 11], [5, 6], [5, 11], [6, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_spoke_p_414 : FcLB (evalCNF [[3, 9], [4, 11], [5, 6], [5, 11], [6, 9]]) 7 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W4_spoke_p_412 s_W4_spoke_p_413

theorem s_W4_spoke_p_415 : FcLB (evalCNF [[3, 9], [4, 11], [5, 11], [6, 9], [0, 5, 6]]) 8 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_414

theorem s_W4_spoke_p_416 : FcLB (evalCNF [[3, 9], [4, 11], [0, 5, 6], [5, 8, 11], [6, 8, 9]]) 10 :=
  have hn : isNormCNF [[3, 9], [4, 11], [0, 5, 6], [5, 8, 11], [6, 8, 9]] = true := rfl
  have hr0_0 : restrictCNF [[3, 9], [4, 11], [0, 5, 6], [5, 8, 11], [6, 8, 9]] 0 false = [[3, 9], [4, 11], [5, 6], [5, 8, 11], [6, 8, 9]] := rfl
  have hr1_0 : restrictCNF [[3, 9], [4, 11], [0, 5, 6], [5, 8, 11], [6, 8, 9]] 0 true = [[3, 9], [4, 11], [5, 8, 11], [6, 8, 9]] := rfl
  have hn1_0 : isNormCNF [[3, 9], [4, 11], [5, 8, 11], [6, 8, 9]] = true := rfl
  have hr0_3 : restrictCNF [[3, 9], [4, 11], [0, 5, 6], [5, 8, 11], [6, 8, 9]] 3 false = [[9], [4, 11], [0, 5, 6], [5, 8, 11]] := rfl
  have hn0_3 : isNormCNF [[9], [4, 11], [0, 5, 6], [5, 8, 11]] = true := rfl
  have hr1_3 : restrictCNF [[3, 9], [4, 11], [0, 5, 6], [5, 8, 11], [6, 8, 9]] 3 true = [[4, 11], [0, 5, 6], [5, 8, 11], [6, 8, 9]] := rfl
  have hn1_3 : isNormCNF [[4, 11], [0, 5, 6], [5, 8, 11], [6, 8, 9]] = true := rfl
  have hr0_4 : restrictCNF [[3, 9], [4, 11], [0, 5, 6], [5, 8, 11], [6, 8, 9]] 4 false = [[11], [3, 9], [0, 5, 6], [6, 8, 9]] := rfl
  have hn0_4 : isNormCNF [[11], [3, 9], [0, 5, 6], [6, 8, 9]] = true := rfl
  have hr1_4 : restrictCNF [[3, 9], [4, 11], [0, 5, 6], [5, 8, 11], [6, 8, 9]] 4 true = [[3, 9], [0, 5, 6], [5, 8, 11], [6, 8, 9]] := rfl
  have hn1_4 : isNormCNF [[3, 9], [0, 5, 6], [5, 8, 11], [6, 8, 9]] = true := rfl
  have hr0_5 : restrictCNF [[3, 9], [4, 11], [0, 5, 6], [5, 8, 11], [6, 8, 9]] 5 false = [[0, 6], [3, 9], [4, 11], [8, 11], [6, 8, 9]] := rfl
  have hn0_5 : isNormCNF [[0, 6], [3, 9], [4, 11], [8, 11], [6, 8, 9]] = true := rfl
  have hr1_5 : restrictCNF [[3, 9], [4, 11], [0, 5, 6], [5, 8, 11], [6, 8, 9]] 5 true = [[3, 9], [4, 11], [6, 8, 9]] := rfl
  have hn1_5 : isNormCNF [[3, 9], [4, 11], [6, 8, 9]] = true := rfl
  have hr0_6 : restrictCNF [[3, 9], [4, 11], [0, 5, 6], [5, 8, 11], [6, 8, 9]] 6 false = [[0, 5], [3, 9], [4, 11], [8, 9], [5, 8, 11]] := rfl
  have hn0_6 : isNormCNF [[0, 5], [3, 9], [4, 11], [8, 9], [5, 8, 11]] = true := rfl
  have hr1_6 : restrictCNF [[3, 9], [4, 11], [0, 5, 6], [5, 8, 11], [6, 8, 9]] 6 true = [[3, 9], [4, 11], [5, 8, 11]] := rfl
  have hn1_6 : isNormCNF [[3, 9], [4, 11], [5, 8, 11]] = true := rfl
  have hr0_8 : restrictCNF [[3, 9], [4, 11], [0, 5, 6], [5, 8, 11], [6, 8, 9]] 8 false = [[3, 9], [4, 11], [5, 11], [6, 9], [0, 5, 6]] := rfl
  have hn0_8 : isNormCNF [[3, 9], [4, 11], [5, 11], [6, 9], [0, 5, 6]] = true := rfl
  have hr1_8 : restrictCNF [[3, 9], [4, 11], [0, 5, 6], [5, 8, 11], [6, 8, 9]] 8 true = [[3, 9], [4, 11], [0, 5, 6]] := rfl
  have hn1_8 : isNormCNF [[3, 9], [4, 11], [0, 5, 6]] = true := rfl
  have hr0_9 : restrictCNF [[3, 9], [4, 11], [0, 5, 6], [5, 8, 11], [6, 8, 9]] 9 false = [[3], [4, 11], [6, 8], [0, 5, 6], [5, 8, 11]] := rfl
  have hn0_9 : isNormCNF [[3], [4, 11], [6, 8], [0, 5, 6], [5, 8, 11]] = true := rfl
  have hr1_9 : restrictCNF [[3, 9], [4, 11], [0, 5, 6], [5, 8, 11], [6, 8, 9]] 9 true = [[4, 11], [0, 5, 6], [5, 8, 11]] := rfl
  have hn1_9 : isNormCNF [[4, 11], [0, 5, 6], [5, 8, 11]] = true := rfl
  have hr0_11 : restrictCNF [[3, 9], [4, 11], [0, 5, 6], [5, 8, 11], [6, 8, 9]] 11 false = [[4], [3, 9], [5, 8], [0, 5, 6], [6, 8, 9]] := rfl
  have hn0_11 : isNormCNF [[4], [3, 9], [5, 8], [0, 5, 6], [6, 8, 9]] = true := rfl
  have hr1_11 : restrictCNF [[3, 9], [4, 11], [0, 5, 6], [5, 8, 11], [6, 8, 9]] 11 true = [[3, 9], [0, 5, 6], [6, 8, 9]] := rfl
  have hn1_11 : isNormCNF [[3, 9], [0, 5, 6], [6, 8, 9]] = true := rfl
  cnf_first_gate (vs := [0, 3, 4, 5, 6, 8, 9, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_W4_spoke_p_385) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_W4_spoke_p_385) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_W4_spoke_p_386) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_W4_spoke_p_386)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_385) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_385) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_386) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_386)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_385) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_W4_spoke_p_385) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_386) (fg_km4 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_392)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_385) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_W4_spoke_p_385) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_386) (fg_km4 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_397)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_385) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_385) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_386) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_386)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_385) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_385) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_386) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_386)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_385) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_385) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_386) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_386)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_399) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_399) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_378) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_378)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_399) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_399) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_378) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_378)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_399) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_399) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_378) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_378)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_399) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_399) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_378) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_378)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_399) (fg_km4 hn hn0_3 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_402) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_378) (fg_km1_d1 hn hr1_3 rfl (le_of_ble rfl) s_W4_spoke_p_378)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_399) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_399) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_378) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_378)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_405) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_405) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_407) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_407)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_405) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_405) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_407) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_407)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_405) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_405) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_407) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_407)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_405) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_405) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_407) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_407)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_405) (fg_km4 hn hn0_4 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_410) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_407) (fg_km1_d1 hn hr1_4 rfl (le_of_ble rfl) s_W4_spoke_p_407)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_392) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_392) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_397) (fg_km3 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_392)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_392) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_392) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_415) (fg_km3 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_392)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_392) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_392) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_402) (fg_km3 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_392)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_392) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_392) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_410) (fg_km3 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_392)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_397) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_397) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_415) (fg_km3 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_397)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_397) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_397) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_402) (fg_km3 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_397)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_397) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_397) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_410) (fg_km3 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_397)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_415) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_415) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_402) (fg_km3 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_415)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_415) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_415) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_410) (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_415)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_402) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_402) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_410) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_402)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_W4_spoke_p_417 : FcLB (evalCNF [[5, 6], [10, 11], [3, 9, 10], [5, 8, 11], [6, 8, 9]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_59

theorem s_W4_spoke_p_418 : FcLB (evalCNF [[10, 11], [0, 5, 6], [3, 9, 10], [5, 8, 11], [6, 8, 9]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_417

theorem s_W4_spoke_p_419 : FcLB (evalCNF [[0, 5, 6], [3, 9, 10], [5, 8, 11], [6, 8, 9]]) 9 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_407

theorem s_W4_spoke_p_420 : FcLB (evalCNF [[10], [5, 6], [5, 8], [6, 8, 9]]) 6 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_84

theorem s_W4_spoke_p_421 : FcLB (evalCNF [[10], [5, 6], [5, 8], [6, 8]]) 5 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_80

theorem s_W4_spoke_p_422 : FcLB (evalCNF [[5, 6], [5, 8], [9, 10], [6, 8, 9]]) 6 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_421

theorem s_W4_spoke_p_423 : FcLB (evalCNF [[4, 10], [5, 6], [5, 8], [9, 10], [6, 8, 9]]) 8 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W4_spoke_p_420 s_W4_spoke_p_422

theorem s_W4_spoke_p_424 : FcLB (evalCNF [[4, 10], [5, 6], [5, 8], [3, 9, 10], [6, 8, 9]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_423

theorem s_W4_spoke_p_425 : FcLB (evalCNF [[4, 10], [5, 8], [0, 5, 6], [3, 9, 10], [6, 8, 9]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_424

theorem s_W4_spoke_p_426 : FcLB (evalCNF [[5, 6], [5, 11], [6, 9], [9, 10], [4, 10, 11]]) 8 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_58

theorem s_W4_spoke_p_427 : FcLB (evalCNF [[5, 6], [5, 11], [6, 9], [3, 9, 10], [4, 10, 11]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_426

theorem s_W4_spoke_p_428 : FcLB (evalCNF [[5, 11], [6, 9], [0, 5, 6], [3, 9, 10], [4, 10, 11]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_427

theorem s_W4_spoke_p_429 : FcLB (evalCNF [[0, 5, 6], [3, 9, 10], [4, 10, 11], [5, 8, 11], [6, 8, 9]]) 12 :=
  have hn : isNormCNF [[0, 5, 6], [3, 9, 10], [4, 10, 11], [5, 8, 11], [6, 8, 9]] = true := rfl
  have hr0_0 : restrictCNF [[0, 5, 6], [3, 9, 10], [4, 10, 11], [5, 8, 11], [6, 8, 9]] 0 false = [[5, 6], [3, 9, 10], [4, 10, 11], [5, 8, 11], [6, 8, 9]] := rfl
  have hr1_0 : restrictCNF [[0, 5, 6], [3, 9, 10], [4, 10, 11], [5, 8, 11], [6, 8, 9]] 0 true = [[3, 9, 10], [4, 10, 11], [5, 8, 11], [6, 8, 9]] := rfl
  have hn1_0 : isNormCNF [[3, 9, 10], [4, 10, 11], [5, 8, 11], [6, 8, 9]] = true := rfl
  have hr0_3 : restrictCNF [[0, 5, 6], [3, 9, 10], [4, 10, 11], [5, 8, 11], [6, 8, 9]] 3 false = [[9, 10], [0, 5, 6], [4, 10, 11], [5, 8, 11], [6, 8, 9]] := rfl
  have hn0_3 : isNormCNF [[9, 10], [0, 5, 6], [4, 10, 11], [5, 8, 11], [6, 8, 9]] = true := rfl
  have hr1_3 : restrictCNF [[0, 5, 6], [3, 9, 10], [4, 10, 11], [5, 8, 11], [6, 8, 9]] 3 true = [[0, 5, 6], [4, 10, 11], [5, 8, 11], [6, 8, 9]] := rfl
  have hn1_3 : isNormCNF [[0, 5, 6], [4, 10, 11], [5, 8, 11], [6, 8, 9]] = true := rfl
  have hr0_4 : restrictCNF [[0, 5, 6], [3, 9, 10], [4, 10, 11], [5, 8, 11], [6, 8, 9]] 4 false = [[10, 11], [0, 5, 6], [3, 9, 10], [5, 8, 11], [6, 8, 9]] := rfl
  have hn0_4 : isNormCNF [[10, 11], [0, 5, 6], [3, 9, 10], [5, 8, 11], [6, 8, 9]] = true := rfl
  have hr1_4 : restrictCNF [[0, 5, 6], [3, 9, 10], [4, 10, 11], [5, 8, 11], [6, 8, 9]] 4 true = [[0, 5, 6], [3, 9, 10], [5, 8, 11], [6, 8, 9]] := rfl
  have hn1_4 : isNormCNF [[0, 5, 6], [3, 9, 10], [5, 8, 11], [6, 8, 9]] = true := rfl
  have hr0_5 : restrictCNF [[0, 5, 6], [3, 9, 10], [4, 10, 11], [5, 8, 11], [6, 8, 9]] 5 false = [[0, 6], [8, 11], [3, 9, 10], [4, 10, 11], [6, 8, 9]] := rfl
  have hn0_5 : isNormCNF [[0, 6], [8, 11], [3, 9, 10], [4, 10, 11], [6, 8, 9]] = true := rfl
  have hr1_5 : restrictCNF [[0, 5, 6], [3, 9, 10], [4, 10, 11], [5, 8, 11], [6, 8, 9]] 5 true = [[3, 9, 10], [4, 10, 11], [6, 8, 9]] := rfl
  have hn1_5 : isNormCNF [[3, 9, 10], [4, 10, 11], [6, 8, 9]] = true := rfl
  have hr0_6 : restrictCNF [[0, 5, 6], [3, 9, 10], [4, 10, 11], [5, 8, 11], [6, 8, 9]] 6 false = [[0, 5], [8, 9], [3, 9, 10], [4, 10, 11], [5, 8, 11]] := rfl
  have hn0_6 : isNormCNF [[0, 5], [8, 9], [3, 9, 10], [4, 10, 11], [5, 8, 11]] = true := rfl
  have hr1_6 : restrictCNF [[0, 5, 6], [3, 9, 10], [4, 10, 11], [5, 8, 11], [6, 8, 9]] 6 true = [[3, 9, 10], [4, 10, 11], [5, 8, 11]] := rfl
  have hn1_6 : isNormCNF [[3, 9, 10], [4, 10, 11], [5, 8, 11]] = true := rfl
  have hr0_8 : restrictCNF [[0, 5, 6], [3, 9, 10], [4, 10, 11], [5, 8, 11], [6, 8, 9]] 8 false = [[5, 11], [6, 9], [0, 5, 6], [3, 9, 10], [4, 10, 11]] := rfl
  have hn0_8 : isNormCNF [[5, 11], [6, 9], [0, 5, 6], [3, 9, 10], [4, 10, 11]] = true := rfl
  have hr1_8 : restrictCNF [[0, 5, 6], [3, 9, 10], [4, 10, 11], [5, 8, 11], [6, 8, 9]] 8 true = [[0, 5, 6], [3, 9, 10], [4, 10, 11]] := rfl
  have hn1_8 : isNormCNF [[0, 5, 6], [3, 9, 10], [4, 10, 11]] = true := rfl
  have hr0_9 : restrictCNF [[0, 5, 6], [3, 9, 10], [4, 10, 11], [5, 8, 11], [6, 8, 9]] 9 false = [[3, 10], [6, 8], [0, 5, 6], [4, 10, 11], [5, 8, 11]] := rfl
  have hn0_9 : isNormCNF [[3, 10], [6, 8], [0, 5, 6], [4, 10, 11], [5, 8, 11]] = true := rfl
  have hr1_9 : restrictCNF [[0, 5, 6], [3, 9, 10], [4, 10, 11], [5, 8, 11], [6, 8, 9]] 9 true = [[0, 5, 6], [4, 10, 11], [5, 8, 11]] := rfl
  have hn1_9 : isNormCNF [[0, 5, 6], [4, 10, 11], [5, 8, 11]] = true := rfl
  have hr0_10 : restrictCNF [[0, 5, 6], [3, 9, 10], [4, 10, 11], [5, 8, 11], [6, 8, 9]] 10 false = [[3, 9], [4, 11], [0, 5, 6], [5, 8, 11], [6, 8, 9]] := rfl
  have hn0_10 : isNormCNF [[3, 9], [4, 11], [0, 5, 6], [5, 8, 11], [6, 8, 9]] = true := rfl
  have hr1_10 : restrictCNF [[0, 5, 6], [3, 9, 10], [4, 10, 11], [5, 8, 11], [6, 8, 9]] 10 true = [[0, 5, 6], [5, 8, 11], [6, 8, 9]] := rfl
  have hn1_10 : isNormCNF [[0, 5, 6], [5, 8, 11], [6, 8, 9]] = true := rfl
  have hr0_11 : restrictCNF [[0, 5, 6], [3, 9, 10], [4, 10, 11], [5, 8, 11], [6, 8, 9]] 11 false = [[4, 10], [5, 8], [0, 5, 6], [3, 9, 10], [6, 8, 9]] := rfl
  have hn0_11 : isNormCNF [[4, 10], [5, 8], [0, 5, 6], [3, 9, 10], [6, 8, 9]] = true := rfl
  have hr1_11 : restrictCNF [[0, 5, 6], [3, 9, 10], [4, 10, 11], [5, 8, 11], [6, 8, 9]] 11 true = [[0, 5, 6], [3, 9, 10], [6, 8, 9]] := rfl
  have hn1_11 : isNormCNF [[0, 5, 6], [3, 9, 10], [6, 8, 9]] = true := rfl
  cnf_first_gate (vs := [0, 3, 4, 5, 6, 8, 9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_W4_spoke_p_370) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_W4_spoke_p_370) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_W4_spoke_p_374) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_W4_spoke_p_374)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_370) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_370) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_374) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_374)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_370) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_W4_spoke_p_370) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_374) (fg_km4 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_375)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_370) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_W4_spoke_p_370) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_374) (fg_km4 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_257)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_370) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_370) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_374) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_374)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_370) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_370) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_374) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_374)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_370) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_370) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_374) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_374)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_370) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_370) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_374) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_374)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_376) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_376) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_379) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_379)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_376) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_376) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_379) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_379)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_376) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_376) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_379) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_379)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_376) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_376) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_379) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_379)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_376) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_W4_spoke_p_376) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_379) (fg_km4 hn hn1_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_384)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_376) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_W4_spoke_p_376) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_379) (fg_km4 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_416)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_376) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_376) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_379) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_379)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_418) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_418) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_419) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_419)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_418) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_418) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_419) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_419)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_418) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_418) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_419) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_419)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_418) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_418) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_419) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_419)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_418) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_W4_spoke_p_418) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_419) (fg_km4 hn hn1_4 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_416)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_418) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_W4_spoke_p_418) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_419) (fg_km4 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_425)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_375) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_375) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_257) (fg_km3 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_375)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_375) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_375) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_428) (fg_km3 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_375)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_375) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_375) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_384) (fg_km3 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_375)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_375) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_375) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_416) (fg_km3 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_375)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_375) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_375) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_425) (fg_km3 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_375)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_257) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_257) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_428) (fg_km3 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_W4_spoke_p_257)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_257) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_257) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_384) (fg_km3 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_257)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_257) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_257) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_416) (fg_km3 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_257)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_257) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_257) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_425) (fg_km3 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_257)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_428) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_428) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_384) (fg_km3 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_428)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_428) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_428) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_416) (fg_km3 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_428)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_428) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_428) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_425) (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_428)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_384) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_384) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_416) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_384)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_384) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_384) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_425) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_384)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_416) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_416) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_425) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_W4_spoke_p_416)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_W4_spoke_p_430 : FcLB (evalCNF [[0, 5, 6], [3, 9, 10], [4, 10, 11], [5, 8, 11], [2, 6, 8, 9]]) 13 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_429

theorem s_W4_spoke_p_431 : FcLB (evalCNF [[0, 5, 6], [3, 9, 10], [4, 10, 11], [1, 5, 8, 11], [2, 6, 8, 9]]) 14 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_430

theorem s_W4_spoke_p_432 : FcLB (evalCNF [[5, 11], [6, 9], [4, 10, 11], [5, 6, 7], [7, 9, 10]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_60

theorem s_W4_spoke_p_433 : FcLB (evalCNF [[5, 11], [2, 6, 9], [4, 10, 11], [5, 6, 7], [7, 9, 10]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_432

theorem s_W4_spoke_p_434 : FcLB (evalCNF [[6, 9], [5, 6, 7], [7, 9, 10]]) 6 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_87

theorem s_W4_spoke_p_435 : FcLB (evalCNF [[4, 10], [6, 9], [5, 6, 7], [7, 9, 10]]) 7 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_434

theorem s_W4_spoke_p_436 : FcLB (evalCNF [[4, 10], [2, 6, 9], [5, 6, 7], [7, 9, 10]]) 8 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_435

theorem s_W4_spoke_p_437 : FcLB (evalCNF [[2, 6, 9], [4, 10, 11], [5, 6, 7], [7, 9, 10]]) 9 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_436

theorem s_W4_spoke_p_438 : FcLB (evalCNF [[1, 11], [6, 7], [2, 6, 9], [4, 10, 11], [7, 9, 10]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_168

theorem s_W4_spoke_p_439 : FcLB (evalCNF [[4, 10], [2, 6, 9], [7, 9, 10]]) 6 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_261

theorem s_W4_spoke_p_440 : FcLB (evalCNF [[5], [4, 10], [2, 6, 9], [7, 9, 10]]) 7 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_439

theorem s_W4_spoke_p_441 : FcLB (evalCNF [[4, 10], [6, 7], [2, 6, 9], [7, 9, 10]]) 7 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_203

theorem s_W4_spoke_p_442 : FcLB (evalCNF [[1], [4, 10], [6, 7], [2, 6, 9], [7, 9, 10]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_441

theorem s_W4_spoke_p_443 : FcLB (evalCNF [[1, 5], [4, 10], [6, 9], [5, 6, 7], [7, 9, 10]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_435

theorem s_W4_spoke_p_444 : FcLB (evalCNF [[1, 5], [4, 10], [5, 6, 7], [7, 9, 10]]) 7 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_spoke_p_445 : FcLB (evalCNF [[4, 10], [5, 7], [7, 9, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_spoke_p_446 : FcLB (evalCNF [[2, 9], [5, 7], [7, 9, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_spoke_p_447 : FcLB (evalCNF [[5], [4, 10]]) 2 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_175

theorem s_W4_spoke_p_448 : FcLB (evalCNF [[4, 10], [5, 7]]) 3 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_447

theorem s_W4_spoke_p_449 : FcLB (evalCNF [[9], [4, 10], [5, 7]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_448

theorem s_W4_spoke_p_450 : FcLB (evalCNF [[2]]) 0 :=
  cnf_triv [[2]]

theorem s_W4_spoke_p_451 : FcLB (evalCNF [[2, 9]]) 1 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_450

theorem s_W4_spoke_p_452 : FcLB (evalCNF [[5], [2, 9]]) 2 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_451

theorem s_W4_spoke_p_453 : FcLB (evalCNF [[2, 9], [5, 7]]) 3 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_452

theorem s_W4_spoke_p_454 : FcLB (evalCNF [[10], [2, 9], [5, 7]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_453

theorem s_W4_spoke_p_455 : FcLB (evalCNF [[5]]) 0 :=
  cnf_triv [[5]]

theorem s_W4_spoke_p_456 : FcLB (evalCNF [[5, 7]]) 1 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_455

theorem s_W4_spoke_p_457 : FcLB (evalCNF [[10], [5, 7]]) 2 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_456

theorem s_W4_spoke_p_458 : FcLB (evalCNF [[9], [10], [5, 7]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_457

theorem s_W4_spoke_p_459 : FcLB (evalCNF [[2, 9], [4, 10], [5, 7], [7, 9, 10]]) 7 :=
  cnf_f1_pair_cc (v1 := 2) (v2 := 4) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_W4_spoke_p_445 s_W4_spoke_p_446 s_W4_spoke_p_449 s_W4_spoke_p_454 s_W4_spoke_p_458

theorem s_W4_spoke_p_460 : FcLB (evalCNF [[1, 5], [2, 9], [4, 10], [5, 7], [7, 9, 10]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_459

theorem s_W4_spoke_p_461 : FcLB (evalCNF [[2, 6], [7, 10], [5, 6, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_spoke_p_462 : FcLB (evalCNF [[1, 5], [7, 10], [5, 6, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_spoke_p_463 : FcLB (evalCNF [[2], [7, 10]]) 2 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_14

theorem s_W4_spoke_p_464 : FcLB (evalCNF [[2, 6], [7, 10]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_463

theorem s_W4_spoke_p_465 : FcLB (evalCNF [[5], [2, 6], [7, 10]]) 4 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_464

theorem s_W4_spoke_p_466 : FcLB (evalCNF [[1], [7, 10]]) 2 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_14

theorem s_W4_spoke_p_467 : FcLB (evalCNF [[1, 5], [7, 10]]) 3 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_466

theorem s_W4_spoke_p_468 : FcLB (evalCNF [[6], [1, 5], [7, 10]]) 4 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_467

theorem s_W4_spoke_p_469 : FcLB (evalCNF [[6], [7, 10]]) 2 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_14

theorem s_W4_spoke_p_470 : FcLB (evalCNF [[5], [6], [7, 10]]) 3 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_469

theorem s_W4_spoke_p_471 : FcLB (evalCNF [[1, 5], [2, 6], [7, 10], [5, 6, 7]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 2) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_W4_spoke_p_461 s_W4_spoke_p_462 s_W4_spoke_p_465 s_W4_spoke_p_468 s_W4_spoke_p_470

theorem s_W4_spoke_p_472 : FcLB (evalCNF [[1, 5], [2, 6], [4, 10], [7, 10], [5, 6, 7]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_471

theorem s_W4_spoke_p_473 : FcLB (evalCNF [[1, 5], [2, 6], [5, 6, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_spoke_p_474 : FcLB (evalCNF [[1, 5], [2, 6, 9], [5, 6, 7]]) 6 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_473

theorem s_W4_spoke_p_475 : FcLB (evalCNF [[10], [1, 5], [2, 6, 9], [5, 6, 7]]) 7 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_474

theorem s_W4_spoke_p_476 : FcLB (evalCNF [[2, 6, 9], [5, 6, 7], [7, 9, 10]]) 7 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_434

theorem s_W4_spoke_p_477 : FcLB (evalCNF [[1, 5], [2, 6, 9], [5, 6, 7], [7, 9, 10]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_476

theorem s_W4_spoke_p_478 : FcLB (evalCNF [[6, 9], [7, 9], [5, 6, 7]]) 5 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_70

theorem s_W4_spoke_p_479 : FcLB (evalCNF [[7, 9], [2, 6, 9], [5, 6, 7]]) 6 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_478

theorem s_W4_spoke_p_480 : FcLB (evalCNF [[1, 5], [7, 9], [2, 6, 9], [5, 6, 7]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_479

theorem s_W4_spoke_p_481 : FcLB (evalCNF [[4], [1, 5], [7, 9], [2, 6, 9], [5, 6, 7]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_480

theorem s_W4_spoke_p_482 : FcLB (evalCNF [[4, 10], [6, 9], [9, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_spoke_p_483 : FcLB (evalCNF [[5], [4, 10], [6, 9], [9, 10]]) 5 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_482

theorem s_W4_spoke_p_484 : FcLB (evalCNF [[4, 10], [5, 6], [6, 9], [9, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_spoke_p_485 : FcLB (evalCNF [[1, 5], [4, 10], [5, 6], [6, 9], [9, 10]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W4_spoke_p_483 s_W4_spoke_p_484

theorem s_W4_spoke_p_486 : FcLB (evalCNF [[1, 5], [4, 10], [5, 6], [9, 10], [2, 6, 9]]) 8 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_485

theorem s_W4_spoke_p_487 : FcLB (evalCNF [[1, 5], [4, 10], [2, 6, 9], [5, 6, 7], [7, 9, 10]]) 10 :=
  have hn : isNormCNF [[1, 5], [4, 10], [2, 6, 9], [5, 6, 7], [7, 9, 10]] = true := rfl
  have hr0_1 : restrictCNF [[1, 5], [4, 10], [2, 6, 9], [5, 6, 7], [7, 9, 10]] 1 false = [[5], [4, 10], [2, 6, 9], [7, 9, 10]] := rfl
  have hn0_1 : isNormCNF [[5], [4, 10], [2, 6, 9], [7, 9, 10]] = true := rfl
  have hr1_1 : restrictCNF [[1, 5], [4, 10], [2, 6, 9], [5, 6, 7], [7, 9, 10]] 1 true = [[4, 10], [2, 6, 9], [5, 6, 7], [7, 9, 10]] := rfl
  have hr0_2 : restrictCNF [[1, 5], [4, 10], [2, 6, 9], [5, 6, 7], [7, 9, 10]] 2 false = [[1, 5], [4, 10], [6, 9], [5, 6, 7], [7, 9, 10]] := rfl
  have hn0_2 : isNormCNF [[1, 5], [4, 10], [6, 9], [5, 6, 7], [7, 9, 10]] = true := rfl
  have hr1_2 : restrictCNF [[1, 5], [4, 10], [2, 6, 9], [5, 6, 7], [7, 9, 10]] 2 true = [[1, 5], [4, 10], [5, 6, 7], [7, 9, 10]] := rfl
  have hn1_2 : isNormCNF [[1, 5], [4, 10], [5, 6, 7], [7, 9, 10]] = true := rfl
  have hr0_4 : restrictCNF [[1, 5], [4, 10], [2, 6, 9], [5, 6, 7], [7, 9, 10]] 4 false = [[10], [1, 5], [2, 6, 9], [5, 6, 7]] := rfl
  have hn0_4 : isNormCNF [[10], [1, 5], [2, 6, 9], [5, 6, 7]] = true := rfl
  have hr1_4 : restrictCNF [[1, 5], [4, 10], [2, 6, 9], [5, 6, 7], [7, 9, 10]] 4 true = [[1, 5], [2, 6, 9], [5, 6, 7], [7, 9, 10]] := rfl
  have hn1_4 : isNormCNF [[1, 5], [2, 6, 9], [5, 6, 7], [7, 9, 10]] = true := rfl
  have hr0_5 : restrictCNF [[1, 5], [4, 10], [2, 6, 9], [5, 6, 7], [7, 9, 10]] 5 false = [[1], [4, 10], [6, 7], [2, 6, 9], [7, 9, 10]] := rfl
  have hn0_5 : isNormCNF [[1], [4, 10], [6, 7], [2, 6, 9], [7, 9, 10]] = true := rfl
  have hr1_5 : restrictCNF [[1, 5], [4, 10], [2, 6, 9], [5, 6, 7], [7, 9, 10]] 5 true = [[4, 10], [2, 6, 9], [7, 9, 10]] := rfl
  have hn1_5 : isNormCNF [[4, 10], [2, 6, 9], [7, 9, 10]] = true := rfl
  have hr0_6 : restrictCNF [[1, 5], [4, 10], [2, 6, 9], [5, 6, 7], [7, 9, 10]] 6 false = [[1, 5], [2, 9], [4, 10], [5, 7], [7, 9, 10]] := rfl
  have hn0_6 : isNormCNF [[1, 5], [2, 9], [4, 10], [5, 7], [7, 9, 10]] = true := rfl
  have hr1_6 : restrictCNF [[1, 5], [4, 10], [2, 6, 9], [5, 6, 7], [7, 9, 10]] 6 true = [[1, 5], [4, 10], [7, 9, 10]] := rfl
  have hn1_6 : isNormCNF [[1, 5], [4, 10], [7, 9, 10]] = true := rfl
  have hr0_7 : restrictCNF [[1, 5], [4, 10], [2, 6, 9], [5, 6, 7], [7, 9, 10]] 7 false = [[1, 5], [4, 10], [5, 6], [9, 10], [2, 6, 9]] := rfl
  have hn0_7 : isNormCNF [[1, 5], [4, 10], [5, 6], [9, 10], [2, 6, 9]] = true := rfl
  have hr1_7 : restrictCNF [[1, 5], [4, 10], [2, 6, 9], [5, 6, 7], [7, 9, 10]] 7 true = [[1, 5], [4, 10], [2, 6, 9]] := rfl
  have hn1_7 : isNormCNF [[1, 5], [4, 10], [2, 6, 9]] = true := rfl
  have hr0_9 : restrictCNF [[1, 5], [4, 10], [2, 6, 9], [5, 6, 7], [7, 9, 10]] 9 false = [[1, 5], [2, 6], [4, 10], [7, 10], [5, 6, 7]] := rfl
  have hn0_9 : isNormCNF [[1, 5], [2, 6], [4, 10], [7, 10], [5, 6, 7]] = true := rfl
  have hr1_9 : restrictCNF [[1, 5], [4, 10], [2, 6, 9], [5, 6, 7], [7, 9, 10]] 9 true = [[1, 5], [4, 10], [5, 6, 7]] := rfl
  have hn1_9 : isNormCNF [[1, 5], [4, 10], [5, 6, 7]] = true := rfl
  have hr0_10 : restrictCNF [[1, 5], [4, 10], [2, 6, 9], [5, 6, 7], [7, 9, 10]] 10 false = [[4], [1, 5], [7, 9], [2, 6, 9], [5, 6, 7]] := rfl
  have hn0_10 : isNormCNF [[4], [1, 5], [7, 9], [2, 6, 9], [5, 6, 7]] = true := rfl
  have hr1_10 : restrictCNF [[1, 5], [4, 10], [2, 6, 9], [5, 6, 7], [7, 9, 10]] 10 true = [[1, 5], [2, 6, 9], [5, 6, 7]] := rfl
  have hn1_10 : isNormCNF [[1, 5], [2, 6, 9], [5, 6, 7]] = true := rfl
  cnf_first_gate (vs := [1, 2, 4, 5, 6, 7, 9, 10]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_W4_spoke_p_440) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_W4_spoke_p_440) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_W4_spoke_p_436) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_W4_spoke_p_436)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_440) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_440) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_436) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_436)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_440) (fg_km4 hn hn0_1 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_442) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_436) (fg_km1_d1 hn hr1_1 rfl (le_of_ble rfl) s_W4_spoke_p_436)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_440) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_440) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_436) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_436)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_440) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_440) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_436) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_436)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_440) (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_440) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_436) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_436)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_440) (fg_km1_d2 hn hn1_10 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_440) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_436) (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_436)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_443) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_443) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_444) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_W4_spoke_p_444)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_443) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_443) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_444) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_444)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_443) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_W4_spoke_p_443) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_444) (fg_km4 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_460)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_443) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_443) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_444) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_444)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_443) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_W4_spoke_p_443) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_444) (fg_km4 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_472)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_443) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_443) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_444) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_444)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_475) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_475) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_477) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_W4_spoke_p_477)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_475) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_475) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_477) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_477)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_475) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_475) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_477) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_477)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_475) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_475) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_477) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_477)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_475) (fg_km4 hn hn0_4 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_481) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_477) (fg_km1_d1 hn hr1_4 rfl (le_of_ble rfl) s_W4_spoke_p_477)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_442) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_442) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_460) (fg_km3 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_W4_spoke_p_442)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_442) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_442) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_486) (fg_km3 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_442)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_442) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_442) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_472) (fg_km3 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_442)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_442) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_442) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_481) (fg_km3 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_442)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_460) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_460) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_486) (fg_km3 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_W4_spoke_p_460)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_460) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_460) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_472) (fg_km3 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_460)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_460) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_460) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_481) (fg_km3 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_460)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_486) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_486) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_472) (fg_km3 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W4_spoke_p_486)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_486) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_486) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_481) (fg_km3 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_486)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_472) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_472) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_481) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W4_spoke_p_472)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_W4_spoke_p_488 : FcLB (evalCNF [[6, 9], [1, 5, 11], [4, 10, 11], [5, 6, 7], [7, 9, 10]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_432

theorem s_W4_spoke_p_489 : FcLB (evalCNF [[5, 11], [7, 10], [10, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_spoke_p_490 : FcLB (evalCNF [[5, 11], [10, 11], [7, 9, 10]]) 5 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_489

theorem s_W4_spoke_p_491 : FcLB (evalCNF [[5, 11], [10, 11], [5, 6, 7], [7, 9, 10]]) 7 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W4_spoke_p_275 s_W4_spoke_p_490

theorem s_W4_spoke_p_492 : FcLB (evalCNF [[5, 11], [4, 10, 11], [5, 6, 7], [7, 9, 10]]) 8 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_491

theorem s_W4_spoke_p_493 : FcLB (evalCNF [[1, 5, 11], [4, 10, 11], [5, 6, 7], [7, 9, 10]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_492

theorem s_W4_spoke_p_494 : FcLB (evalCNF [[6], [5, 11], [7, 10], [10, 11]]) 5 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_489

theorem s_W4_spoke_p_495 : FcLB (evalCNF [[5, 11], [7, 10], [10, 11], [5, 6, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_spoke_p_496 : FcLB (evalCNF [[2, 6], [5, 11], [7, 10], [10, 11], [5, 6, 7]]) 7 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W4_spoke_p_494 s_W4_spoke_p_495

theorem s_W4_spoke_p_497 : FcLB (evalCNF [[5, 11], [7, 10], [5, 6, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_spoke_p_498 : FcLB (evalCNF [[2, 6], [5, 11], [5, 6, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_spoke_p_499 : FcLB (evalCNF [[7], [5, 11]]) 2 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_spoke_p_51

end FcKernel.Certs
