import FcKernel.CertHelpers
import FcKernel.Certs.M8_rng_p_c0

namespace FcKernel.Certs

theorem s_M8_rng_p_250 : FcLB (evalCNF [[4, 12], [8, 9], [10, 18], [12, 13], [9, 10, 17], [13, 14, 17]]) 11 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_249

theorem s_M8_rng_p_251 : FcLB (evalCNF [[9, 16], [10, 18], [9, 10, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_252 : FcLB (evalCNF [[10], [9, 16]]) 2 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_137

theorem s_M8_rng_p_253 : FcLB (evalCNF [[9, 16], [10, 18]]) 3 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_252

theorem s_M8_rng_p_254 : FcLB (evalCNF [[17], [9, 16], [10, 18]]) 4 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_253

theorem s_M8_rng_p_255 : FcLB (evalCNF [[9, 16], [10, 18], [14, 17], [9, 10, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 14) (v2 := 16) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_251 s_M8_rng_p_78 s_M8_rng_p_254 s_M8_rng_p_86 s_M8_rng_p_88

theorem s_M8_rng_p_256 : FcLB (evalCNF [[12], [9, 16], [10, 18], [14, 17], [9, 10, 17]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_255

theorem s_M8_rng_p_257 : FcLB (evalCNF [[9, 16], [10, 18], [12, 16], [14, 17], [9, 10, 17]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_255

theorem s_M8_rng_p_258 : FcLB (evalCNF [[4, 12], [9, 16], [10, 18], [12, 16], [14, 17], [9, 10, 17]]) 10 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_256 s_M8_rng_p_257

theorem s_M8_rng_p_259 : FcLB (evalCNF [[4, 12], [10, 18], [12, 16], [14, 17], [8, 9, 16], [9, 10, 17]]) 11 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_258

theorem s_M8_rng_p_260 : FcLB (evalCNF [[4, 12], [9, 16], [12, 13, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_261 : FcLB (evalCNF [[4, 12], [13, 14], [12, 13, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_262 : FcLB (evalCNF [[4, 12], [9, 16]]) 3 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_123

theorem s_M8_rng_p_263 : FcLB (evalCNF [[13], [4, 12], [9, 16]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_262

theorem s_M8_rng_p_264 : FcLB (evalCNF [[13, 14]]) 1 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_51

theorem s_M8_rng_p_265 : FcLB (evalCNF [[12], [13, 14]]) 2 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_264

theorem s_M8_rng_p_266 : FcLB (evalCNF [[4, 12], [13, 14]]) 3 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_265

theorem s_M8_rng_p_267 : FcLB (evalCNF [[16], [4, 12], [13, 14]]) 4 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_266

theorem s_M8_rng_p_268 : FcLB (evalCNF [[13], [16], [4, 12]]) 3 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_113

theorem s_M8_rng_p_269 : FcLB (evalCNF [[4, 12], [9, 16], [13, 14], [12, 13, 16]]) 7 :=
  cnf_f1_pair_cc (v1 := 14) (v2 := 9) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_260 s_M8_rng_p_261 s_M8_rng_p_263 s_M8_rng_p_267 s_M8_rng_p_268

theorem s_M8_rng_p_270 : FcLB (evalCNF [[10], [4, 12], [9, 16], [13, 14], [12, 13, 16]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_269

theorem s_M8_rng_p_271 : FcLB (evalCNF [[4, 12], [9, 10], [9, 16], [13, 14], [12, 13, 16]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_269

theorem s_M8_rng_p_272 : FcLB (evalCNF [[4, 12], [9, 10], [9, 16], [10, 18], [13, 14], [12, 13, 16]]) 10 :=
  cnf_split2 (v := 18) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_270 s_M8_rng_p_271

theorem s_M8_rng_p_273 : FcLB (evalCNF [[4, 12], [9, 10], [10, 18], [13, 14], [8, 9, 16], [12, 13, 16]]) 11 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_272

theorem s_M8_rng_p_274 : FcLB (evalCNF [[4, 12], [13, 17], [12, 13, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_275 : FcLB (evalCNF [[4, 12], [8, 16], [12, 13, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_276 : FcLB (evalCNF [[4, 12], [13, 17]]) 3 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_143

theorem s_M8_rng_p_277 : FcLB (evalCNF [[16], [4, 12], [13, 17]]) 4 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_276

theorem s_M8_rng_p_278 : FcLB (evalCNF [[8]]) 0 :=
  cnf_triv [[8]]

theorem s_M8_rng_p_279 : FcLB (evalCNF [[8, 16]]) 1 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_278

theorem s_M8_rng_p_280 : FcLB (evalCNF [[12], [8, 16]]) 2 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_279

theorem s_M8_rng_p_281 : FcLB (evalCNF [[4, 12], [8, 16]]) 3 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_280

theorem s_M8_rng_p_282 : FcLB (evalCNF [[13], [4, 12], [8, 16]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_281

theorem s_M8_rng_p_283 : FcLB (evalCNF [[13], [16], [4, 12]]) 3 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_134

theorem s_M8_rng_p_284 : FcLB (evalCNF [[4, 12], [8, 16], [13, 17], [12, 13, 16]]) 7 :=
  cnf_f1_pair_cc (v1 := 8) (v2 := 17) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_274 s_M8_rng_p_275 s_M8_rng_p_277 s_M8_rng_p_282 s_M8_rng_p_283

theorem s_M8_rng_p_285 : FcLB (evalCNF [[10], [4, 12], [8, 16], [13, 17], [12, 13, 16]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_284

theorem s_M8_rng_p_286 : FcLB (evalCNF [[4, 12], [8, 16], [10, 17], [13, 17], [12, 13, 16]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_284

theorem s_M8_rng_p_287 : FcLB (evalCNF [[4, 12], [8, 16], [10, 17], [10, 18], [13, 17], [12, 13, 16]]) 10 :=
  cnf_split2 (v := 18) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_285 s_M8_rng_p_286

theorem s_M8_rng_p_288 : FcLB (evalCNF [[4, 12], [8, 16], [10, 17], [10, 18], [12, 13, 16], [13, 14, 17]]) 11 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_287

theorem s_M8_rng_p_289 : FcLB (evalCNF [[13, 14]]) 1 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_141

theorem s_M8_rng_p_290 : FcLB (evalCNF [[12], [13, 14]]) 2 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_289

theorem s_M8_rng_p_291 : FcLB (evalCNF [[4, 12], [13, 14]]) 3 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_290

theorem s_M8_rng_p_292 : FcLB (evalCNF [[16], [4, 12], [13, 14]]) 4 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_291

theorem s_M8_rng_p_293 : FcLB (evalCNF [[4, 12], [8, 16], [13, 14], [12, 13, 16]]) 7 :=
  cnf_f1_pair_cc (v1 := 8) (v2 := 14) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_261 s_M8_rng_p_275 s_M8_rng_p_292 s_M8_rng_p_282 s_M8_rng_p_283

theorem s_M8_rng_p_294 : FcLB (evalCNF [[4, 12], [13, 14], [8, 9, 16], [12, 13, 16]]) 8 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_293

theorem s_M8_rng_p_295 : FcLB (evalCNF [[4, 12], [8, 9, 16], [12, 13, 16], [13, 14, 17]]) 9 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_294

theorem s_M8_rng_p_296 : FcLB (evalCNF [[9, 17], [13, 16], [13, 14, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_297 : FcLB (evalCNF [[9, 17], [13, 16], [8, 9, 16], [13, 14, 17]]) 7 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_198 s_M8_rng_p_296

theorem s_M8_rng_p_298 : FcLB (evalCNF [[9, 17], [8, 9, 16], [12, 13, 16], [13, 14, 17]]) 8 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_297

theorem s_M8_rng_p_299 : FcLB (evalCNF [[4, 12], [9, 17], [8, 9, 16], [12, 13, 16], [13, 14, 17]]) 9 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_298

theorem s_M8_rng_p_300 : FcLB (evalCNF [[18], [4, 12], [9, 17], [8, 9, 16], [12, 13, 16], [13, 14, 17]]) 10 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_299

theorem s_M8_rng_p_301 : FcLB (evalCNF [[9, 10], [9, 16], [10, 18]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_302 : FcLB (evalCNF [[12], [9, 10], [9, 16], [10, 18]]) 5 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_301

theorem s_M8_rng_p_303 : FcLB (evalCNF [[9, 10], [9, 16], [10, 18], [12, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_304 : FcLB (evalCNF [[4, 12], [9, 10], [9, 16], [10, 18], [12, 16]]) 7 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_302 s_M8_rng_p_303

theorem s_M8_rng_p_305 : FcLB (evalCNF [[4, 12], [9, 10], [9, 16], [10, 18], [12, 13, 16]]) 8 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_304

theorem s_M8_rng_p_306 : FcLB (evalCNF [[4, 12], [9, 16], [10, 18], [9, 10, 17], [12, 13, 16]]) 9 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_305

theorem s_M8_rng_p_307 : FcLB (evalCNF [[4, 12], [10, 18], [8, 9, 16], [9, 10, 17], [12, 13, 16]]) 10 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_306

theorem s_M8_rng_p_308 : FcLB (evalCNF [[12], [9, 16], [9, 17], [13, 17]]) 5 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_199

theorem s_M8_rng_p_309 : FcLB (evalCNF [[9, 16], [9, 17], [13, 17], [12, 13, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_310 : FcLB (evalCNF [[4, 12], [9, 16], [9, 17], [13, 17], [12, 13, 16]]) 7 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_308 s_M8_rng_p_309

theorem s_M8_rng_p_311 : FcLB (evalCNF [[4, 12], [9, 16], [13, 17], [9, 10, 17], [12, 13, 16]]) 9 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_310 s_M8_rng_p_125

theorem s_M8_rng_p_312 : FcLB (evalCNF [[4, 12], [13, 17], [8, 9, 16], [9, 10, 17], [12, 13, 16]]) 10 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_311

theorem s_M8_rng_p_313 : FcLB (evalCNF [[4, 12], [8, 9, 16], [9, 10, 17], [12, 13, 16], [13, 14, 17]]) 11 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_312

theorem s_M8_rng_p_314 : FcLB (evalCNF [[4, 12], [12, 13], [13, 17]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_315 : FcLB (evalCNF [[10], [4, 12], [12, 13], [13, 17]]) 5 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_314

theorem s_M8_rng_p_316 : FcLB (evalCNF [[4, 12], [10, 17], [12, 13], [13, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_317 : FcLB (evalCNF [[4, 12], [10, 17], [10, 18], [12, 13], [13, 17]]) 7 :=
  cnf_split2 (v := 18) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_315 s_M8_rng_p_316

theorem s_M8_rng_p_318 : FcLB (evalCNF [[4, 12], [10, 18], [12, 13], [13, 17], [9, 10, 17]]) 8 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_317

theorem s_M8_rng_p_319 : FcLB (evalCNF [[4, 12], [10, 18], [13, 17], [9, 10, 17], [12, 13, 16]]) 9 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_318

theorem s_M8_rng_p_320 : FcLB (evalCNF [[4, 12], [10, 18], [9, 10, 17], [12, 13, 16], [13, 14, 17]]) 10 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_319

theorem s_M8_rng_p_321 : FcLB (evalCNF [[9, 16], [13, 16], [13, 17]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_322 : FcLB (evalCNF [[10], [9, 16], [13, 16], [13, 17]]) 5 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_321

theorem s_M8_rng_p_323 : FcLB (evalCNF [[9, 16], [13, 16], [13, 17], [9, 10, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_324 : FcLB (evalCNF [[9, 16], [10, 18], [13, 16], [13, 17], [9, 10, 17]]) 7 :=
  cnf_split2 (v := 18) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_322 s_M8_rng_p_323

theorem s_M8_rng_p_325 : FcLB (evalCNF [[9, 16], [10, 18], [9, 10, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_326 : FcLB (evalCNF [[9, 16], [13, 17], [9, 10, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_327 : FcLB (evalCNF [[9, 16], [10, 18]]) 3 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_87

theorem s_M8_rng_p_328 : FcLB (evalCNF [[17], [9, 16], [10, 18]]) 4 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_327

theorem s_M8_rng_p_329 : FcLB (evalCNF [[9], [13, 17]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_142

theorem s_M8_rng_p_330 : FcLB (evalCNF [[9, 16], [13, 17]]) 3 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_329

theorem s_M8_rng_p_331 : FcLB (evalCNF [[10], [9, 16], [13, 17]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_330

theorem s_M8_rng_p_332 : FcLB (evalCNF [[10], [17], [9, 16]]) 3 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_252

theorem s_M8_rng_p_333 : FcLB (evalCNF [[9, 16], [10, 18], [13, 17], [9, 10, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 13) (v2 := 18) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_325 s_M8_rng_p_326 s_M8_rng_p_328 s_M8_rng_p_331 s_M8_rng_p_332

theorem s_M8_rng_p_334 : FcLB (evalCNF [[9, 16], [10, 18], [13, 17], [9, 10, 17], [12, 13, 16]]) 9 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_324 s_M8_rng_p_333

theorem s_M8_rng_p_335 : FcLB (evalCNF [[10, 18], [13, 17], [8, 9, 16], [9, 10, 17], [12, 13, 16]]) 10 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_334

theorem s_M8_rng_p_336 : FcLB (evalCNF [[10, 18], [8, 9, 16], [9, 10, 17], [12, 13, 16], [13, 14, 17]]) 11 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_335

theorem s_M8_rng_p_337 : FcLB (evalCNF [[9, 16], [9, 17], [13, 16], [13, 14, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_338 : FcLB (evalCNF [[9, 17], [13, 16], [13, 14, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_339 : FcLB (evalCNF [[9, 17], [13, 16], [8, 9, 16], [13, 14, 17]]) 7 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_337 s_M8_rng_p_338

theorem s_M8_rng_p_340 : FcLB (evalCNF [[13, 16], [8, 9, 16], [9, 10, 17], [13, 14, 17]]) 8 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_339

theorem s_M8_rng_p_341 : FcLB (evalCNF [[10, 18], [13, 16], [8, 9, 16], [9, 10, 17], [13, 14, 17]]) 9 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_340

theorem s_M8_rng_p_342 : FcLB (evalCNF [[4], [10, 18], [13, 16], [8, 9, 16], [9, 10, 17], [13, 14, 17]]) 10 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_341

theorem s_M8_rng_p_343 : FcLB (evalCNF [[10, 18], [13, 17], [9, 10, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_344 : FcLB (evalCNF [[10], [13, 17]]) 2 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_117

theorem s_M8_rng_p_345 : FcLB (evalCNF [[10, 18], [13, 17]]) 3 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_344

theorem s_M8_rng_p_346 : FcLB (evalCNF [[9], [10, 18], [13, 17]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_345

theorem s_M8_rng_p_347 : FcLB (evalCNF [[8, 9]]) 1 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_278

theorem s_M8_rng_p_348 : FcLB (evalCNF [[10], [8, 9]]) 2 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_347

theorem s_M8_rng_p_349 : FcLB (evalCNF [[8, 9], [10, 18]]) 3 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_348

theorem s_M8_rng_p_350 : FcLB (evalCNF [[17], [8, 9], [10, 18]]) 4 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_349

theorem s_M8_rng_p_351 : FcLB (evalCNF [[17], [10, 18]]) 2 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_57

theorem s_M8_rng_p_352 : FcLB (evalCNF [[9], [17], [10, 18]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_351

theorem s_M8_rng_p_353 : FcLB (evalCNF [[8, 9], [10, 18], [13, 17], [9, 10, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 8) (v2 := 13) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_343 s_M8_rng_p_77 s_M8_rng_p_346 s_M8_rng_p_350 s_M8_rng_p_352

theorem s_M8_rng_p_354 : FcLB (evalCNF [[10, 18], [13, 17], [8, 9, 16], [9, 10, 17]]) 8 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_353

theorem s_M8_rng_p_355 : FcLB (evalCNF [[10, 18], [8, 9, 16], [9, 10, 17], [13, 14, 17]]) 9 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_354

theorem s_M8_rng_p_356 : FcLB (evalCNF [[12], [10, 18], [8, 9, 16], [9, 10, 17], [13, 14, 17]]) 10 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_355

theorem s_M8_rng_p_357 : FcLB (evalCNF [[12], [13, 17]]) 2 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_117

theorem s_M8_rng_p_358 : FcLB (evalCNF [[4, 12], [13, 17]]) 3 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_357

theorem s_M8_rng_p_359 : FcLB (evalCNF [[16], [4, 12], [13, 17]]) 4 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_358

theorem s_M8_rng_p_360 : FcLB (evalCNF [[4, 12], [9, 16], [13, 17], [12, 13, 16]]) 7 :=
  cnf_f1_pair_cc (v1 := 17) (v2 := 9) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_260 s_M8_rng_p_274 s_M8_rng_p_263 s_M8_rng_p_359 s_M8_rng_p_268

theorem s_M8_rng_p_361 : FcLB (evalCNF [[4, 12], [9, 16], [12, 13, 16], [13, 14, 17]]) 8 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_360

theorem s_M8_rng_p_362 : FcLB (evalCNF [[4, 12], [8, 9, 16], [12, 13, 16], [13, 14, 17]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_361

theorem s_M8_rng_p_363 : FcLB (evalCNF [[10], [4, 12], [8, 9, 16], [12, 13, 16], [13, 14, 17]]) 10 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_362

theorem s_M8_rng_p_364 : FcLB (evalCNF [[4, 12], [10, 18], [13, 17], [8, 9, 16], [9, 10, 17], [12, 13, 16]]) 11 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_335

theorem s_M8_rng_p_365 : FcLB (evalCNF [[4, 12], [9, 16], [10, 18], [9, 10, 17], [12, 13, 16], [13, 14, 17]]) 11 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_147

theorem s_M8_rng_p_366 : FcLB (evalCNF [[9, 16], [10, 18], [9, 10, 17], [13, 14, 17]]) 8 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_255

theorem s_M8_rng_p_367 : FcLB (evalCNF [[10, 18], [8, 9, 16], [9, 10, 17], [13, 14, 17]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_366

set_option maxHeartbeats 4000000 in
theorem s_M8_rng_p_368 : FcLB (evalCNF [[4, 12], [10, 18], [8, 9, 16], [9, 10, 17], [12, 13, 16], [13, 14, 17]]) 13 :=
  have hn : isNormCNF [[4, 12], [10, 18], [8, 9, 16], [9, 10, 17], [12, 13, 16], [13, 14, 17]] = true := rfl
  have hr0_4 : restrictCNF [[4, 12], [10, 18], [8, 9, 16], [9, 10, 17], [12, 13, 16], [13, 14, 17]] 4 false = [[12], [10, 18], [8, 9, 16], [9, 10, 17], [13, 14, 17]] := rfl
  have hn0_4 : isNormCNF [[12], [10, 18], [8, 9, 16], [9, 10, 17], [13, 14, 17]] = true := rfl
  have hr1_4 : restrictCNF [[4, 12], [10, 18], [8, 9, 16], [9, 10, 17], [12, 13, 16], [13, 14, 17]] 4 true = [[10, 18], [8, 9, 16], [9, 10, 17], [12, 13, 16], [13, 14, 17]] := rfl
  have hn1_4 : isNormCNF [[10, 18], [8, 9, 16], [9, 10, 17], [12, 13, 16], [13, 14, 17]] = true := rfl
  have hr0_8 : restrictCNF [[4, 12], [10, 18], [8, 9, 16], [9, 10, 17], [12, 13, 16], [13, 14, 17]] 8 false = [[4, 12], [9, 16], [10, 18], [9, 10, 17], [12, 13, 16], [13, 14, 17]] := rfl
  have hn0_8 : isNormCNF [[4, 12], [9, 16], [10, 18], [9, 10, 17], [12, 13, 16], [13, 14, 17]] = true := rfl
  have hr1_8 : restrictCNF [[4, 12], [10, 18], [8, 9, 16], [9, 10, 17], [12, 13, 16], [13, 14, 17]] 8 true = [[4, 12], [10, 18], [9, 10, 17], [12, 13, 16], [13, 14, 17]] := rfl
  have hn1_8 : isNormCNF [[4, 12], [10, 18], [9, 10, 17], [12, 13, 16], [13, 14, 17]] = true := rfl
  have hr0_9 : restrictCNF [[4, 12], [10, 18], [8, 9, 16], [9, 10, 17], [12, 13, 16], [13, 14, 17]] 9 false = [[4, 12], [8, 16], [10, 17], [10, 18], [12, 13, 16], [13, 14, 17]] := rfl
  have hn0_9 : isNormCNF [[4, 12], [8, 16], [10, 17], [10, 18], [12, 13, 16], [13, 14, 17]] = true := rfl
  have hr1_9 : restrictCNF [[4, 12], [10, 18], [8, 9, 16], [9, 10, 17], [12, 13, 16], [13, 14, 17]] 9 true = [[4, 12], [10, 18], [12, 13, 16], [13, 14, 17]] := rfl
  have hn1_9 : isNormCNF [[4, 12], [10, 18], [12, 13, 16], [13, 14, 17]] = true := rfl
  have hr0_10 : restrictCNF [[4, 12], [10, 18], [8, 9, 16], [9, 10, 17], [12, 13, 16], [13, 14, 17]] 10 false = [[18], [4, 12], [9, 17], [8, 9, 16], [12, 13, 16], [13, 14, 17]] := rfl
  have hn0_10 : isNormCNF [[18], [4, 12], [9, 17], [8, 9, 16], [12, 13, 16], [13, 14, 17]] = true := rfl
  have hr1_10 : restrictCNF [[4, 12], [10, 18], [8, 9, 16], [9, 10, 17], [12, 13, 16], [13, 14, 17]] 10 true = [[4, 12], [8, 9, 16], [12, 13, 16], [13, 14, 17]] := rfl
  have hn1_10 : isNormCNF [[4, 12], [8, 9, 16], [12, 13, 16], [13, 14, 17]] = true := rfl
  have hr0_12 : restrictCNF [[4, 12], [10, 18], [8, 9, 16], [9, 10, 17], [12, 13, 16], [13, 14, 17]] 12 false = [[4], [10, 18], [13, 16], [8, 9, 16], [9, 10, 17], [13, 14, 17]] := rfl
  have hn0_12 : isNormCNF [[4], [10, 18], [13, 16], [8, 9, 16], [9, 10, 17], [13, 14, 17]] = true := rfl
  have hr1_12 : restrictCNF [[4, 12], [10, 18], [8, 9, 16], [9, 10, 17], [12, 13, 16], [13, 14, 17]] 12 true = [[10, 18], [8, 9, 16], [9, 10, 17], [13, 14, 17]] := rfl
  have hn1_12 : isNormCNF [[10, 18], [8, 9, 16], [9, 10, 17], [13, 14, 17]] = true := rfl
  have hr0_13 : restrictCNF [[4, 12], [10, 18], [8, 9, 16], [9, 10, 17], [12, 13, 16], [13, 14, 17]] 13 false = [[4, 12], [10, 18], [12, 16], [14, 17], [8, 9, 16], [9, 10, 17]] := rfl
  have hn0_13 : isNormCNF [[4, 12], [10, 18], [12, 16], [14, 17], [8, 9, 16], [9, 10, 17]] = true := rfl
  have hr1_13 : restrictCNF [[4, 12], [10, 18], [8, 9, 16], [9, 10, 17], [12, 13, 16], [13, 14, 17]] 13 true = [[4, 12], [10, 18], [8, 9, 16], [9, 10, 17]] := rfl
  have hn1_13 : isNormCNF [[4, 12], [10, 18], [8, 9, 16], [9, 10, 17]] = true := rfl
  have hr0_14 : restrictCNF [[4, 12], [10, 18], [8, 9, 16], [9, 10, 17], [12, 13, 16], [13, 14, 17]] 14 false = [[4, 12], [10, 18], [13, 17], [8, 9, 16], [9, 10, 17], [12, 13, 16]] := rfl
  have hn0_14 : isNormCNF [[4, 12], [10, 18], [13, 17], [8, 9, 16], [9, 10, 17], [12, 13, 16]] = true := rfl
  have hr1_14 : restrictCNF [[4, 12], [10, 18], [8, 9, 16], [9, 10, 17], [12, 13, 16], [13, 14, 17]] 14 true = [[4, 12], [10, 18], [8, 9, 16], [9, 10, 17], [12, 13, 16]] := rfl
  have hn1_14 : isNormCNF [[4, 12], [10, 18], [8, 9, 16], [9, 10, 17], [12, 13, 16]] = true := rfl
  have hr0_16 : restrictCNF [[4, 12], [10, 18], [8, 9, 16], [9, 10, 17], [12, 13, 16], [13, 14, 17]] 16 false = [[4, 12], [8, 9], [10, 18], [12, 13], [9, 10, 17], [13, 14, 17]] := rfl
  have hn0_16 : isNormCNF [[4, 12], [8, 9], [10, 18], [12, 13], [9, 10, 17], [13, 14, 17]] = true := rfl
  have hr1_16 : restrictCNF [[4, 12], [10, 18], [8, 9, 16], [9, 10, 17], [12, 13, 16], [13, 14, 17]] 16 true = [[4, 12], [10, 18], [9, 10, 17], [13, 14, 17]] := rfl
  have hn1_16 : isNormCNF [[4, 12], [10, 18], [9, 10, 17], [13, 14, 17]] = true := rfl
  have hr0_17 : restrictCNF [[4, 12], [10, 18], [8, 9, 16], [9, 10, 17], [12, 13, 16], [13, 14, 17]] 17 false = [[4, 12], [9, 10], [10, 18], [13, 14], [8, 9, 16], [12, 13, 16]] := rfl
  have hn0_17 : isNormCNF [[4, 12], [9, 10], [10, 18], [13, 14], [8, 9, 16], [12, 13, 16]] = true := rfl
  have hr1_17 : restrictCNF [[4, 12], [10, 18], [8, 9, 16], [9, 10, 17], [12, 13, 16], [13, 14, 17]] 17 true = [[4, 12], [10, 18], [8, 9, 16], [12, 13, 16]] := rfl
  have hn1_17 : isNormCNF [[4, 12], [10, 18], [8, 9, 16], [12, 13, 16]] = true := rfl
  have hr0_18 : restrictCNF [[4, 12], [10, 18], [8, 9, 16], [9, 10, 17], [12, 13, 16], [13, 14, 17]] 18 false = [[10], [4, 12], [8, 9, 16], [12, 13, 16], [13, 14, 17]] := rfl
  have hn0_18 : isNormCNF [[10], [4, 12], [8, 9, 16], [12, 13, 16], [13, 14, 17]] = true := rfl
  have hr1_18 : restrictCNF [[4, 12], [10, 18], [8, 9, 16], [9, 10, 17], [12, 13, 16], [13, 14, 17]] 18 true = [[4, 12], [8, 9, 16], [9, 10, 17], [12, 13, 16], [13, 14, 17]] := rfl
  cnf_first_gate (vs := [4, 8, 9, 10, 12, 13, 14, 16, 17, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rng_p_356) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_M8_rng_p_356) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rng_p_336) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_M8_rng_p_336)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_356) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_356) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_336) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_336)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_356) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_356) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_336) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_336)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_356) (fg_km6 hn hn0_4 hr0_4 hr1_12 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_367 rfl (le_of_ble rfl) s_M8_rng_p_342) (fg_km1_d2 hn hn0_12 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_336) (fg_km1_d1 hn hr1_4 rfl (le_of_ble rfl) s_M8_rng_p_336)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_259) (fg_km1_d2 hn hn1_13 hr0_4 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_356) (fg_km2_d2 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_259) (fg_km1_d2 hn hn1_13 hr1_4 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_336)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_364) (fg_km2_d2 hn hn0_4 hr0_4 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_307) (fg_km2_d2 hn hn1_4 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_364) (fg_km2_d2 hn hn1_4 hr1_4 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_307)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_250) (fg_km1_d2 hn hn1_16 hr0_4 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_356) (fg_km2_d2 hn hn1_4 hr1_4 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_250) (fg_km1_d2 hn hn1_16 hr1_4 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_336)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_273) (fg_km1_d2 hn hn1_17 hr0_4 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_356) (fg_km2_d2 hn hn1_4 hr1_4 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_273) (fg_km1_d2 hn hn1_17 hr1_4 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_336)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_363) (fg_km2_d2 hn hn0_4 hr0_4 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_313) (fg_km2_d2 hn hn1_4 hr1_4 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_363) (fg_km2_d2 hn hn1_4 hr1_4 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_313)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_365) (fg_km1_d1 hn hr0_8 rfl (le_of_ble rfl) s_M8_rng_p_365) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_320) (fg_km4 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_288)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_365) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_365) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_320) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_320)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_365) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_365) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_320) (fg_km1_d2 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_320)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_259) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_365) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_259) (fg_km1_d2 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_320)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_364) (fg_km2_d2 hn hn0_8 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_307) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_364) (fg_km2_d2 hn hn1_8 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_307)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_250) (fg_km1_d1 hn hr0_8 rfl (le_of_ble rfl) s_M8_rng_p_365) (fg_km2_d2 hn hn1_8 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_250) (fg_km4 hn hn1_8 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_250)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_273) (fg_km1_d2 hn hn1_17 hr0_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_365) (fg_km2_d2 hn hn1_8 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_273) (fg_km1_d2 hn hn1_17 hr1_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_320)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_363) (fg_km2_d2 hn hn0_8 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_313) (fg_km2_d2 hn hn1_8 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_363) (fg_km2_d2 hn hn1_8 hr1_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_313)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_300) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_288) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_300) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_288)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_342) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_288) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_342) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_288)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_259) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_288) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_259) (fg_km4 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_259)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_364) (fg_km2_d2 hn hn0_9 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_307) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_364) (fg_km2_d2 hn hn1_9 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_307)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_250) (fg_km1_d2 hn hn1_16 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_288) (fg_km2_d2 hn hn1_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_250) (fg_km4 hn hn1_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_250)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_273) (fg_km1_d2 hn hn1_17 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_288) (fg_km2_d2 hn hn1_9 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_273) (fg_km4 hn hn1_9 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_273)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_363) (fg_km2_d2 hn hn0_9 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_313) (fg_km2_d2 hn hn1_9 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_363) (fg_km2_d2 hn hn1_9 hr1_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_313)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_300) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_300) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_342) (fg_km5 hn hn1_12 hr1_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_295 rfl (le_of_ble rfl) s_M8_rng_p_300)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_259) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_300) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_259) (fg_km4 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_259)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_364) (fg_km2_d2 hn hn0_10 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_307) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_364) (fg_km2_d2 hn hn1_10 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_307)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_250) (fg_km1_d2 hn hn1_16 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_300) (fg_km2_d2 hn hn1_10 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_250) (fg_km4 hn hn1_10 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_250)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_273) (fg_km1_d2 hn hn1_17 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_300) (fg_km2_d2 hn hn1_10 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_273) (fg_km4 hn hn1_10 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_273)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_363) (fg_km2_d2 hn hn0_10 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_313) (fg_km5 hn hn0_18 hr1_10 hr0_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_295 rfl (le_of_ble rfl) s_M8_rng_p_300) (fg_km2_d1 hn hr1_18 rfl (le_of_ble rfl) s_M8_rng_p_313)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_259) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_342) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_259) (fg_km4 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_259)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_364) (fg_km2_d2 hn hn0_12 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_307) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_364) (fg_km2_d2 hn hn1_12 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_307)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_250) (fg_km1_d2 hn hn1_16 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_342) (fg_km2_d2 hn hn1_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_250) (fg_km4 hn hn1_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_250)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_273) (fg_km1_d2 hn hn1_17 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_342) (fg_km2_d2 hn hn1_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_273) (fg_km4 hn hn1_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_273)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_363) (fg_km2_d2 hn hn0_12 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_313) (fg_km2_d2 hn hn1_12 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_363) (fg_km2_d2 hn hn1_12 hr1_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_313)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_364) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_307) (fg_km2_d1 hn hr0_14 rfl (le_of_ble rfl) s_M8_rng_p_364) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_259)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_250) (fg_km1_d2 hn hn1_16 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_259) (fg_km2_d2 hn hn1_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_250) (fg_km4 hn hn1_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_250)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_273) (fg_km1_d2 hn hn1_17 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_259) (fg_km2_d2 hn hn1_13 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_273) (fg_km4 hn hn1_13 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_273)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_363) (fg_km2_d2 hn hn0_13 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_313) (fg_km2_d2 hn hn1_13 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_363) (fg_km2_d2 hn hn1_13 hr1_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_313)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_364) (fg_km1_d2 hn hn1_16 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_364) (fg_km1_d2 hn hn0_16 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_307) (fg_km1_d2 hn hn1_16 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_307)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_364) (fg_km1_d1 hn hr0_14 rfl (le_of_ble rfl) s_M8_rng_p_364) (fg_km1_d2 hn hn0_17 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_307) (fg_km4 hn hn1_14 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_273)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_363) (fg_km2_d2 hn hn0_14 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_313) (fg_km2_d2 hn hn1_14 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_363) (fg_km2_d2 hn hn1_14 hr1_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_313)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_16 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_273) (fg_km1_d2 hn hn1_17 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_250) (fg_km2_d2 hn hn1_16 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_273) (fg_km4 hn hn1_16 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_273)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_16 hr0_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_363) (fg_km2_d2 hn hn0_16 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_313) (fg_km2_d2 hn hn1_16 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_363) (fg_km2_d2 hn hn1_16 hr1_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_313)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_17 hr0_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_363) (fg_km2_d2 hn hn0_17 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_313) (fg_km2_d2 hn hn1_17 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_363) (fg_km2_d2 hn hn1_17 hr1_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_313)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rng_p_369 : FcLB (evalCNF [[4, 12], [10, 18], [8, 9, 16], [9, 10, 17], [12, 13, 16], [13, 14, 17], [14, 15, 18]]) 15 :=
  cnf_split2 (v := 15) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_233 s_M8_rng_p_368

theorem s_M8_rng_p_370 : FcLB (evalCNF [[4, 12], [10, 18], [0, 8, 15], [8, 9, 16], [9, 10, 17], [12, 13, 16], [13, 14, 17], [14, 15, 18]]) 17 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_108 s_M8_rng_p_369

theorem s_M8_rng_p_371 : FcLB (evalCNF [[4, 12], [10, 18], [0, 8, 15], [8, 9, 16], [9, 10, 17], [12, 13, 16], [14, 15, 18], [6, 13, 14, 17]]) 18 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_370

theorem s_M8_rng_p_372 : FcLB (evalCNF [[4, 12], [10, 18], [0, 8, 15], [8, 9, 16], [12, 13, 16], [14, 15, 18], [2, 9, 10, 17], [6, 13, 14, 17]]) 19 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_371

theorem s_M8_rng_p_373 : FcLB (evalCNF [[9, 10], [10, 18], [15, 18]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_374 : FcLB (evalCNF [[8, 9], [8, 15], [15, 18]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_375 : FcLB (evalCNF [[8, 9], [9, 10], [10, 18]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_376 : FcLB (evalCNF [[8, 9], [8, 15], [9, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_377 : FcLB (evalCNF [[15, 18]]) 1 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_61

theorem s_M8_rng_p_378 : FcLB (evalCNF [[8], [15, 18]]) 2 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_377

theorem s_M8_rng_p_379 : FcLB (evalCNF [[8], [10], [15, 18]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_378

theorem s_M8_rng_p_380 : FcLB (evalCNF [[18], [8, 15]]) 2 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_62

theorem s_M8_rng_p_381 : FcLB (evalCNF [[9], [18], [8, 15]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_380

theorem s_M8_rng_p_382 : FcLB (evalCNF [[9, 10]]) 1 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_56

theorem s_M8_rng_p_383 : FcLB (evalCNF [[18], [9, 10]]) 2 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_382

theorem s_M8_rng_p_384 : FcLB (evalCNF [[8], [18], [9, 10]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_383

theorem s_M8_rng_p_385 : FcLB (evalCNF [[9], [15], [10, 18]]) 3 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_87

theorem s_M8_rng_p_386 : FcLB (evalCNF [[8, 9], [8, 15], [9, 10], [10, 18], [15, 18]]) 7 :=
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
  have hr0_15 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 18], [15, 18]] 15 false = [[8], [18], [9, 10]] := rfl
  have hn0_15 : isNormCNF [[8], [18], [9, 10]] = true := rfl
  have hr1_15 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 18], [15, 18]] 15 true = [[8, 9], [9, 10], [10, 18]] := rfl
  have hn1_15 : isNormCNF [[8, 9], [9, 10], [10, 18]] = true := rfl
  have hr0_18 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 18], [15, 18]] 18 false = [[10], [15], [8, 9]] := rfl
  have hn0_18 : isNormCNF [[10], [15], [8, 9]] = true := rfl
  have hr1_18 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 18], [15, 18]] 18 true = [[8, 9], [8, 15], [9, 10]] := rfl
  have hn1_18 : isNormCNF [[8, 9], [8, 15], [9, 10]] = true := rfl
  cnf_first_gate (vs := [8, 9, 10, 15, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_379 rfl (le_of_ble rfl) s_M8_rng_p_0) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_0) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_373) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_0)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_381 rfl (le_of_ble rfl) s_M8_rng_p_374) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_374) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_373) (fg_km2_d2 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_374)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_384 rfl (le_of_ble rfl) s_M8_rng_p_375) (fg_km2_d2 hn hn0_8 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_375) (fg_km1_d2 hn hn0_15 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_373) (fg_km2_d2 hn hn1_8 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_375)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_8 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_385 rfl (le_of_ble rfl) s_M8_rng_p_373) (fg_km2_d2 hn hn0_8 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_376) (fg_km1_d2 hn hn0_18 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_373) (fg_km1_d2 hn hn1_18 hr1_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_373)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_381 rfl (le_of_ble rfl) s_M8_rng_p_374) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_374) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_0) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_374)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_384 rfl (le_of_ble rfl) s_M8_rng_p_375) (fg_km2_d2 hn hn0_9 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_375) (fg_km1_d2 hn hn0_15 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_0) (fg_km2_d2 hn hn1_9 hr1_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_375)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_9 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_379 rfl (le_of_ble rfl) s_M8_rng_p_0) (fg_km2_d2 hn hn0_9 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_376) (fg_km1_d2 hn hn0_18 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_0) (fg_km1_d2 hn hn1_18 hr1_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_0)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_10 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_381 rfl (le_of_ble rfl) s_M8_rng_p_374) (fg_km2_d2 hn hn0_10 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_375) (fg_km1_d2 hn hn0_15 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_374) (fg_km1_d2 hn hn1_15 hr1_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_374)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_10 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_381 rfl (le_of_ble rfl) s_M8_rng_p_374) (fg_km2_d2 hn hn0_10 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_376) (fg_km1_d2 hn hn0_18 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_374) (fg_km1_d2 hn hn1_18 hr1_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_374)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_15 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_384 rfl (le_of_ble rfl) s_M8_rng_p_375) (fg_km2_d2 hn hn0_15 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_376) (fg_km1_d2 hn hn0_18 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_375) (fg_km1_d2 hn hn1_18 hr1_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_375)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_M8_rng_p_387 : FcLB (evalCNF [[8, 9], [8, 15], [9, 10], [10, 18], [14, 15, 18]]) 8 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_386

theorem s_M8_rng_p_388 : FcLB (evalCNF [[8, 9], [8, 15], [9, 10], [10, 11, 18], [14, 15, 18]]) 9 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_387

theorem s_M8_rng_p_389 : FcLB (evalCNF [[8, 15], [9, 10], [8, 9, 16], [10, 11, 18], [14, 15, 18]]) 10 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_388

theorem s_M8_rng_p_390 : FcLB (evalCNF [[8, 15], [9, 10], [13, 14], [8, 9, 16], [10, 11, 18], [14, 15, 18]]) 11 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_389

theorem s_M8_rng_p_391 : FcLB (evalCNF [[8, 16], [13, 14], [13, 16]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_392 : FcLB (evalCNF [[8, 15], [8, 16], [14, 15]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_393 : FcLB (evalCNF [[13, 14], [13, 16], [14, 15]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_394 : FcLB (evalCNF [[8, 15], [13, 14], [14, 15]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_395 : FcLB (evalCNF [[15], [8, 16]]) 2 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_279

theorem s_M8_rng_p_396 : FcLB (evalCNF [[13], [15], [8, 16]]) 3 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_395

theorem s_M8_rng_p_397 : FcLB (evalCNF [[8, 15]]) 1 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_278

theorem s_M8_rng_p_398 : FcLB (evalCNF [[16], [8, 15]]) 2 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_397

theorem s_M8_rng_p_399 : FcLB (evalCNF [[14], [16], [8, 15]]) 3 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_398

theorem s_M8_rng_p_400 : FcLB (evalCNF [[16], [13, 14]]) 2 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_289

theorem s_M8_rng_p_401 : FcLB (evalCNF [[15], [16], [13, 14]]) 3 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_400

theorem s_M8_rng_p_402 : FcLB (evalCNF [[13, 16]]) 1 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_141

theorem s_M8_rng_p_403 : FcLB (evalCNF [[14], [13, 16]]) 2 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_402

theorem s_M8_rng_p_404 : FcLB (evalCNF [[8], [14], [13, 16]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_403

theorem s_M8_rng_p_405 : FcLB (evalCNF [[8, 15], [8, 16], [13, 14], [13, 16], [14, 15]]) 7 :=
  have hn : isNormCNF [[8, 15], [8, 16], [13, 14], [13, 16], [14, 15]] = true := rfl
  have hr0_8 : restrictCNF [[8, 15], [8, 16], [13, 14], [13, 16], [14, 15]] 8 false = [[15], [16], [13, 14]] := rfl
  have hn0_8 : isNormCNF [[15], [16], [13, 14]] = true := rfl
  have hr1_8 : restrictCNF [[8, 15], [8, 16], [13, 14], [13, 16], [14, 15]] 8 true = [[13, 14], [13, 16], [14, 15]] := rfl
  have hn1_8 : isNormCNF [[13, 14], [13, 16], [14, 15]] = true := rfl
  have hr0_13 : restrictCNF [[8, 15], [8, 16], [13, 14], [13, 16], [14, 15]] 13 false = [[14], [16], [8, 15]] := rfl
  have hn0_13 : isNormCNF [[14], [16], [8, 15]] = true := rfl
  have hr1_13 : restrictCNF [[8, 15], [8, 16], [13, 14], [13, 16], [14, 15]] 13 true = [[8, 15], [8, 16], [14, 15]] := rfl
  have hr0_14 : restrictCNF [[8, 15], [8, 16], [13, 14], [13, 16], [14, 15]] 14 false = [[13], [15], [8, 16]] := rfl
  have hn0_14 : isNormCNF [[13], [15], [8, 16]] = true := rfl
  have hr1_14 : restrictCNF [[8, 15], [8, 16], [13, 14], [13, 16], [14, 15]] 14 true = [[8, 15], [8, 16], [13, 16]] := rfl
  have hn1_14 : isNormCNF [[8, 15], [8, 16], [13, 16]] = true := rfl
  have hr0_15 : restrictCNF [[8, 15], [8, 16], [13, 14], [13, 16], [14, 15]] 15 false = [[8], [14], [13, 16]] := rfl
  have hn0_15 : isNormCNF [[8], [14], [13, 16]] = true := rfl
  have hr1_15 : restrictCNF [[8, 15], [8, 16], [13, 14], [13, 16], [14, 15]] 15 true = [[8, 16], [13, 14], [13, 16]] := rfl
  have hn1_15 : isNormCNF [[8, 16], [13, 14], [13, 16]] = true := rfl
  have hr0_16 : restrictCNF [[8, 15], [8, 16], [13, 14], [13, 16], [14, 15]] 16 false = [[8], [13], [14, 15]] := rfl
  have hn0_16 : isNormCNF [[8], [13], [14, 15]] = true := rfl
  have hr1_16 : restrictCNF [[8, 15], [8, 16], [13, 14], [13, 16], [14, 15]] 16 true = [[8, 15], [13, 14], [14, 15]] := rfl
  have hn1_16 : isNormCNF [[8, 15], [13, 14], [14, 15]] = true := rfl
  cnf_first_gate (vs := [8, 13, 14, 15, 16]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_399 rfl (le_of_ble rfl) s_M8_rng_p_392) (fg_km2_d2 hn hn0_8 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_392) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_393) (fg_km2_d2 hn hn1_8 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_392)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_401 rfl (le_of_ble rfl) s_M8_rng_p_393) (fg_km2_d2 hn hn0_8 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_4) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_393) (fg_km1_d2 hn hn1_14 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_393)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_8 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_401 rfl (le_of_ble rfl) s_M8_rng_p_393) (fg_km2_d2 hn hn0_8 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_391) (fg_km1_d2 hn hn0_15 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_393) (fg_km1_d2 hn hn1_15 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_393)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_8 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_401 rfl (le_of_ble rfl) s_M8_rng_p_393) (fg_km2_d2 hn hn0_8 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_394) (fg_km1_d2 hn hn0_16 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_393) (fg_km1_d2 hn hn1_16 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_393)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_399 rfl (le_of_ble rfl) s_M8_rng_p_392) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_4) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_392) (fg_km1_d2 hn hn1_14 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_392)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_13 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_399 rfl (le_of_ble rfl) s_M8_rng_p_392) (fg_km2_d2 hn hn0_13 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_391) (fg_km1_d2 hn hn0_15 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_392) (fg_km1_d2 hn hn1_15 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_392)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_399 rfl (le_of_ble rfl) s_M8_rng_p_392) (fg_km2_d2 hn hn0_13 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_394) (fg_km1_d2 hn hn0_16 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_392) (fg_km1_d2 hn hn1_16 hr1_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_392)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_14 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_396 rfl (le_of_ble rfl) s_M8_rng_p_4) (fg_km2_d2 hn hn0_14 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_391) (fg_km1_d2 hn hn0_15 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_4) (fg_km1_d2 hn hn1_15 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_4)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_14 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_396 rfl (le_of_ble rfl) s_M8_rng_p_4) (fg_km2_d2 hn hn0_14 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_394) (fg_km1_d2 hn hn0_16 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_4) (fg_km1_d2 hn hn1_16 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_4)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_15 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_404 rfl (le_of_ble rfl) s_M8_rng_p_391) (fg_km2_d2 hn hn0_15 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_394) (fg_km1_d2 hn hn0_16 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_391) (fg_km1_d2 hn hn1_16 hr1_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_391)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_M8_rng_p_406 : FcLB (evalCNF [[8, 15], [13, 14], [13, 16], [14, 15], [8, 9, 16]]) 8 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_405

theorem s_M8_rng_p_407 : FcLB (evalCNF [[8, 15], [13, 14], [14, 15], [8, 9, 16], [12, 13, 16]]) 9 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_406

theorem s_M8_rng_p_408 : FcLB (evalCNF [[8, 15], [13, 14], [8, 9, 16], [12, 13, 16], [14, 15, 18]]) 10 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_407

theorem s_M8_rng_p_409 : FcLB (evalCNF [[8, 15], [9, 10], [13, 14], [8, 9, 16], [12, 13, 16], [14, 15, 18]]) 11 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_408

theorem s_M8_rng_p_410 : FcLB (evalCNF [[9, 10], [9, 16], [12, 16]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_411 : FcLB (evalCNF [[10, 11], [11, 12], [12, 16]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_412 : FcLB (evalCNF [[9, 10], [9, 16], [10, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_413 : FcLB (evalCNF [[9, 16], [11, 12], [12, 16]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_414 : FcLB (evalCNF [[9, 10], [10, 11], [11, 12]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_415 : FcLB (evalCNF [[12, 16]]) 1 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_111

theorem s_M8_rng_p_416 : FcLB (evalCNF [[11], [12, 16]]) 2 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_415

theorem s_M8_rng_p_417 : FcLB (evalCNF [[9], [11], [12, 16]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_416

theorem s_M8_rng_p_418 : FcLB (evalCNF [[11, 12]]) 1 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_111

theorem s_M8_rng_p_419 : FcLB (evalCNF [[16], [11, 12]]) 2 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_418

theorem s_M8_rng_p_420 : FcLB (evalCNF [[10], [16], [11, 12]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_419

theorem s_M8_rng_p_421 : FcLB (evalCNF [[9, 10]]) 1 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_79

theorem s_M8_rng_p_422 : FcLB (evalCNF [[16], [9, 10]]) 2 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_421

theorem s_M8_rng_p_423 : FcLB (evalCNF [[11], [16], [9, 10]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_422

theorem s_M8_rng_p_424 : FcLB (evalCNF [[10], [12], [9, 16]]) 3 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_252

theorem s_M8_rng_p_425 : FcLB (evalCNF [[9, 10], [9, 16], [10, 11], [11, 12], [12, 16]]) 7 :=
  have hn : isNormCNF [[9, 10], [9, 16], [10, 11], [11, 12], [12, 16]] = true := rfl
  have hr0_9 : restrictCNF [[9, 10], [9, 16], [10, 11], [11, 12], [12, 16]] 9 false = [[10], [16], [11, 12]] := rfl
  have hn0_9 : isNormCNF [[10], [16], [11, 12]] = true := rfl
  have hr1_9 : restrictCNF [[9, 10], [9, 16], [10, 11], [11, 12], [12, 16]] 9 true = [[10, 11], [11, 12], [12, 16]] := rfl
  have hr0_10 : restrictCNF [[9, 10], [9, 16], [10, 11], [11, 12], [12, 16]] 10 false = [[9], [11], [12, 16]] := rfl
  have hn0_10 : isNormCNF [[9], [11], [12, 16]] = true := rfl
  have hr1_10 : restrictCNF [[9, 10], [9, 16], [10, 11], [11, 12], [12, 16]] 10 true = [[9, 16], [11, 12], [12, 16]] := rfl
  have hn1_10 : isNormCNF [[9, 16], [11, 12], [12, 16]] = true := rfl
  have hr0_11 : restrictCNF [[9, 10], [9, 16], [10, 11], [11, 12], [12, 16]] 11 false = [[10], [12], [9, 16]] := rfl
  have hn0_11 : isNormCNF [[10], [12], [9, 16]] = true := rfl
  have hr1_11 : restrictCNF [[9, 10], [9, 16], [10, 11], [11, 12], [12, 16]] 11 true = [[9, 10], [9, 16], [12, 16]] := rfl
  have hn1_11 : isNormCNF [[9, 10], [9, 16], [12, 16]] = true := rfl
  have hr0_12 : restrictCNF [[9, 10], [9, 16], [10, 11], [11, 12], [12, 16]] 12 false = [[11], [16], [9, 10]] := rfl
  have hn0_12 : isNormCNF [[11], [16], [9, 10]] = true := rfl
  have hr1_12 : restrictCNF [[9, 10], [9, 16], [10, 11], [11, 12], [12, 16]] 12 true = [[9, 10], [9, 16], [10, 11]] := rfl
  have hn1_12 : isNormCNF [[9, 10], [9, 16], [10, 11]] = true := rfl
  have hr0_16 : restrictCNF [[9, 10], [9, 16], [10, 11], [11, 12], [12, 16]] 16 false = [[9], [12], [10, 11]] := rfl
  have hn0_16 : isNormCNF [[9], [12], [10, 11]] = true := rfl
  have hr1_16 : restrictCNF [[9, 10], [9, 16], [10, 11], [11, 12], [12, 16]] 16 true = [[9, 10], [10, 11], [11, 12]] := rfl
  have hn1_16 : isNormCNF [[9, 10], [10, 11], [11, 12]] = true := rfl
  cnf_first_gate (vs := [9, 10, 11, 12, 16]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_420 rfl (le_of_ble rfl) s_M8_rng_p_411) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_413) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_411) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_411)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_420 rfl (le_of_ble rfl) s_M8_rng_p_411) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_410) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_411) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_411)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_420 rfl (le_of_ble rfl) s_M8_rng_p_411) (fg_km2_d2 hn hn0_9 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_412) (fg_km1_d2 hn hn0_12 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_411) (fg_km1_d2 hn hn1_12 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_411)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_420 rfl (le_of_ble rfl) s_M8_rng_p_411) (fg_km2_d2 hn hn0_9 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_414) (fg_km1_d2 hn hn0_16 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_411) (fg_km1_d2 hn hn1_16 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_411)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_417 rfl (le_of_ble rfl) s_M8_rng_p_413) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_410) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_413) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_413)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_423 rfl (le_of_ble rfl) s_M8_rng_p_412) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_412) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_413) (fg_km2_d2 hn hn1_10 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_412)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_10 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_417 rfl (le_of_ble rfl) s_M8_rng_p_413) (fg_km2_d2 hn hn0_10 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_414) (fg_km1_d2 hn hn0_16 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_413) (fg_km1_d2 hn hn1_16 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_413)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_423 rfl (le_of_ble rfl) s_M8_rng_p_412) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_412) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_410) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_412)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_11 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_424 rfl (le_of_ble rfl) s_M8_rng_p_410) (fg_km2_d2 hn hn0_11 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_414) (fg_km1_d2 hn hn0_16 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_410) (fg_km1_d2 hn hn1_16 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_410)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_423 rfl (le_of_ble rfl) s_M8_rng_p_412) (fg_km2_d2 hn hn0_12 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_414) (fg_km1_d2 hn hn0_16 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_412) (fg_km1_d2 hn hn1_16 hr1_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_412)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_M8_rng_p_426 : FcLB (evalCNF [[9, 10], [9, 16], [10, 11], [11, 12], [12, 13, 16]]) 8 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_425

theorem s_M8_rng_p_427 : FcLB (evalCNF [[9, 10], [10, 11], [11, 12], [8, 9, 16], [12, 13, 16]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_426

theorem s_M8_rng_p_428 : FcLB (evalCNF [[9, 10], [11, 12], [8, 9, 16], [10, 11, 18], [12, 13, 16]]) 10 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_427

theorem s_M8_rng_p_429 : FcLB (evalCNF [[9, 10], [11, 12], [13, 14], [8, 9, 16], [10, 11, 18], [12, 13, 16]]) 11 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_428

theorem s_M8_rng_p_430 : FcLB (evalCNF [[9, 10], [11, 12], [10, 11, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_431 : FcLB (evalCNF [[9, 10], [14, 18], [10, 11, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_432 : FcLB (evalCNF [[11]]) 0 :=
  cnf_triv [[11]]

theorem s_M8_rng_p_433 : FcLB (evalCNF [[11, 12]]) 1 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_432

theorem s_M8_rng_p_434 : FcLB (evalCNF [[10], [11, 12]]) 2 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_433

theorem s_M8_rng_p_435 : FcLB (evalCNF [[9, 10], [11, 12]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_434

theorem s_M8_rng_p_436 : FcLB (evalCNF [[18], [9, 10], [11, 12]]) 4 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_435

theorem s_M8_rng_p_437 : FcLB (evalCNF [[14, 18]]) 1 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_51

theorem s_M8_rng_p_438 : FcLB (evalCNF [[10], [14, 18]]) 2 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_437

theorem s_M8_rng_p_439 : FcLB (evalCNF [[9, 10], [14, 18]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_438

theorem s_M8_rng_p_440 : FcLB (evalCNF [[11], [9, 10], [14, 18]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_439

theorem s_M8_rng_p_441 : FcLB (evalCNF [[11], [9, 10]]) 2 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_382

theorem s_M8_rng_p_442 : FcLB (evalCNF [[11], [18], [9, 10]]) 3 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_441

theorem s_M8_rng_p_443 : FcLB (evalCNF [[9, 10], [11, 12], [14, 18], [10, 11, 18]]) 7 :=
  cnf_f1_pair_cc (v1 := 14) (v2 := 12) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_430 s_M8_rng_p_431 s_M8_rng_p_436 s_M8_rng_p_440 s_M8_rng_p_442

theorem s_M8_rng_p_444 : FcLB (evalCNF [[9, 10], [11, 12], [10, 11, 18], [14, 15, 18]]) 8 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_443

theorem s_M8_rng_p_445 : FcLB (evalCNF [[8, 15], [9, 10], [11, 12], [10, 11, 18], [14, 15, 18]]) 9 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_444

theorem s_M8_rng_p_446 : FcLB (evalCNF [[9, 10], [15, 18], [10, 11, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_447 : FcLB (evalCNF [[10], [15, 18]]) 2 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_377

theorem s_M8_rng_p_448 : FcLB (evalCNF [[9, 10], [15, 18]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_447

theorem s_M8_rng_p_449 : FcLB (evalCNF [[11], [9, 10], [15, 18]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_448

theorem s_M8_rng_p_450 : FcLB (evalCNF [[9, 10], [11, 12], [15, 18], [10, 11, 18]]) 7 :=
  cnf_f1_pair_cc (v1 := 15) (v2 := 12) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_430 s_M8_rng_p_446 s_M8_rng_p_436 s_M8_rng_p_449 s_M8_rng_p_442

theorem s_M8_rng_p_451 : FcLB (evalCNF [[9, 10], [11, 12], [10, 11, 18], [14, 15, 18]]) 8 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_450

theorem s_M8_rng_p_452 : FcLB (evalCNF [[9, 10], [11, 12], [13, 14], [10, 11, 18], [14, 15, 18]]) 9 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_451

theorem s_M8_rng_p_453 : FcLB (evalCNF [[15], [9, 10], [11, 12], [10, 11, 18]]) 6 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_430

theorem s_M8_rng_p_454 : FcLB (evalCNF [[8, 15], [9, 10], [11, 12], [10, 11, 18]]) 7 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_453

theorem s_M8_rng_p_455 : FcLB (evalCNF [[14], [8, 15], [9, 10], [11, 12], [10, 11, 18]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_454

theorem s_M8_rng_p_456 : FcLB (evalCNF [[13], [9, 10], [11, 12], [10, 11, 18]]) 6 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_430

theorem s_M8_rng_p_457 : FcLB (evalCNF [[9, 10], [11, 12], [13, 14], [10, 11, 18]]) 7 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_456

theorem s_M8_rng_p_458 : FcLB (evalCNF [[15], [9, 10], [11, 12], [13, 14], [10, 11, 18]]) 8 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_457

theorem s_M8_rng_p_459 : FcLB (evalCNF [[9, 10], [11, 12], [10, 11, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_460 : FcLB (evalCNF [[14], [9, 10], [11, 12], [10, 11, 18]]) 6 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_459

theorem s_M8_rng_p_461 : FcLB (evalCNF [[14], [15], [9, 10], [11, 12], [10, 11, 18]]) 7 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_460

theorem s_M8_rng_p_462 : FcLB (evalCNF [[8, 15], [9, 10], [11, 12], [13, 14], [10, 11, 18], [14, 15, 18]]) 11 :=
  cnf_f1_pair_cc (v1 := 13) (v2 := 8) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_445 s_M8_rng_p_452 s_M8_rng_p_455 s_M8_rng_p_458 s_M8_rng_p_461

theorem s_M8_rng_p_463 : FcLB (evalCNF [[8, 9], [8, 15], [9, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_464 : FcLB (evalCNF [[8, 9], [8, 15], [9, 10], [10, 18], [15, 18]]) 7 :=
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
  cnf_first_gate (vs := [8, 9, 10, 15, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_385 rfl (le_of_ble rfl) s_M8_rng_p_373) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_0) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_373) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_373)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_381 rfl (le_of_ble rfl) s_M8_rng_p_374) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_374) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_373) (fg_km2_d2 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_374)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_384 rfl (le_of_ble rfl) s_M8_rng_p_375) (fg_km2_d2 hn hn0_8 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_375) (fg_km1_d2 hn hn0_15 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_373) (fg_km2_d2 hn hn1_8 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_375)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_8 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_385 rfl (le_of_ble rfl) s_M8_rng_p_373) (fg_km2_d2 hn hn0_8 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_463) (fg_km1_d2 hn hn0_18 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_373) (fg_km1_d2 hn hn1_18 hr1_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_373)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_381 rfl (le_of_ble rfl) s_M8_rng_p_374) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_374) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_0) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_374)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_384 rfl (le_of_ble rfl) s_M8_rng_p_375) (fg_km2_d2 hn hn0_9 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_375) (fg_km1_d2 hn hn0_15 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_0) (fg_km2_d2 hn hn1_9 hr1_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_375)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_9 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_379 rfl (le_of_ble rfl) s_M8_rng_p_0) (fg_km2_d2 hn hn0_9 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_463) (fg_km1_d2 hn hn0_18 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_0) (fg_km1_d2 hn hn1_18 hr1_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_0)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_384 rfl (le_of_ble rfl) s_M8_rng_p_375) (fg_km2_d2 hn hn0_10 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_375) (fg_km1_d2 hn hn0_15 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_374) (fg_km2_d2 hn hn1_10 hr1_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_375)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_10 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_381 rfl (le_of_ble rfl) s_M8_rng_p_374) (fg_km2_d2 hn hn0_10 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_463) (fg_km1_d2 hn hn0_18 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_374) (fg_km1_d2 hn hn1_18 hr1_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_374)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_15 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_384 rfl (le_of_ble rfl) s_M8_rng_p_375) (fg_km2_d2 hn hn0_15 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_463) (fg_km1_d2 hn hn0_18 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_375) (fg_km1_d2 hn hn1_18 hr1_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_375)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_M8_rng_p_465 : FcLB (evalCNF [[8, 9], [8, 15], [9, 10], [15, 18], [10, 11, 18]]) 8 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_464

theorem s_M8_rng_p_466 : FcLB (evalCNF [[8, 9], [8, 15], [9, 10], [10, 11, 18], [14, 15, 18]]) 9 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_465

theorem s_M8_rng_p_467 : FcLB (evalCNF [[8, 15], [9, 10], [8, 9, 16], [10, 11, 18], [14, 15, 18]]) 10 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_466

theorem s_M8_rng_p_468 : FcLB (evalCNF [[8, 15], [9, 10], [11, 12], [8, 9, 16], [10, 11, 18], [14, 15, 18]]) 11 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_467

theorem s_M8_rng_p_469 : FcLB (evalCNF [[8, 15], [13, 14], [14, 15]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_470 : FcLB (evalCNF [[8, 15], [8, 16], [13, 14], [13, 16], [14, 15]]) 7 :=
  have hn : isNormCNF [[8, 15], [8, 16], [13, 14], [13, 16], [14, 15]] = true := rfl
  have hr0_8 : restrictCNF [[8, 15], [8, 16], [13, 14], [13, 16], [14, 15]] 8 false = [[15], [16], [13, 14]] := rfl
  have hn0_8 : isNormCNF [[15], [16], [13, 14]] = true := rfl
  have hr1_8 : restrictCNF [[8, 15], [8, 16], [13, 14], [13, 16], [14, 15]] 8 true = [[13, 14], [13, 16], [14, 15]] := rfl
  have hr0_13 : restrictCNF [[8, 15], [8, 16], [13, 14], [13, 16], [14, 15]] 13 false = [[14], [16], [8, 15]] := rfl
  have hn0_13 : isNormCNF [[14], [16], [8, 15]] = true := rfl
  have hr1_13 : restrictCNF [[8, 15], [8, 16], [13, 14], [13, 16], [14, 15]] 13 true = [[8, 15], [8, 16], [14, 15]] := rfl
  have hn1_13 : isNormCNF [[8, 15], [8, 16], [14, 15]] = true := rfl
  have hr0_14 : restrictCNF [[8, 15], [8, 16], [13, 14], [13, 16], [14, 15]] 14 false = [[13], [15], [8, 16]] := rfl
  have hn0_14 : isNormCNF [[13], [15], [8, 16]] = true := rfl
  have hr1_14 : restrictCNF [[8, 15], [8, 16], [13, 14], [13, 16], [14, 15]] 14 true = [[8, 15], [8, 16], [13, 16]] := rfl
  have hn1_14 : isNormCNF [[8, 15], [8, 16], [13, 16]] = true := rfl
  have hr0_15 : restrictCNF [[8, 15], [8, 16], [13, 14], [13, 16], [14, 15]] 15 false = [[8], [14], [13, 16]] := rfl
  have hn0_15 : isNormCNF [[8], [14], [13, 16]] = true := rfl
  have hr1_15 : restrictCNF [[8, 15], [8, 16], [13, 14], [13, 16], [14, 15]] 15 true = [[8, 16], [13, 14], [13, 16]] := rfl
  have hn1_15 : isNormCNF [[8, 16], [13, 14], [13, 16]] = true := rfl
  have hr0_16 : restrictCNF [[8, 15], [8, 16], [13, 14], [13, 16], [14, 15]] 16 false = [[8], [13], [14, 15]] := rfl
  have hn0_16 : isNormCNF [[8], [13], [14, 15]] = true := rfl
  have hr1_16 : restrictCNF [[8, 15], [8, 16], [13, 14], [13, 16], [14, 15]] 16 true = [[8, 15], [13, 14], [14, 15]] := rfl
  have hn1_16 : isNormCNF [[8, 15], [13, 14], [14, 15]] = true := rfl
  cnf_first_gate (vs := [8, 13, 14, 15, 16]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_401 rfl (le_of_ble rfl) s_M8_rng_p_393) (fg_km2_d2 hn hn0_8 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_392) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_393) (fg_km1_d2 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_393)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_401 rfl (le_of_ble rfl) s_M8_rng_p_393) (fg_km2_d2 hn hn0_8 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_4) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_393) (fg_km1_d2 hn hn1_14 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_393)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_8 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_401 rfl (le_of_ble rfl) s_M8_rng_p_393) (fg_km2_d2 hn hn0_8 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_391) (fg_km1_d2 hn hn0_15 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_393) (fg_km1_d2 hn hn1_15 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_393)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_8 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_401 rfl (le_of_ble rfl) s_M8_rng_p_393) (fg_km2_d2 hn hn0_8 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_469) (fg_km1_d2 hn hn0_16 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_393) (fg_km1_d2 hn hn1_16 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_393)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_399 rfl (le_of_ble rfl) s_M8_rng_p_392) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_4) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_392) (fg_km1_d2 hn hn1_14 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_392)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_13 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_399 rfl (le_of_ble rfl) s_M8_rng_p_392) (fg_km2_d2 hn hn0_13 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_391) (fg_km1_d2 hn hn0_15 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_392) (fg_km1_d2 hn hn1_15 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_392)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_399 rfl (le_of_ble rfl) s_M8_rng_p_392) (fg_km2_d2 hn hn0_13 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_469) (fg_km1_d2 hn hn0_16 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_392) (fg_km1_d2 hn hn1_16 hr1_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_392)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_14 hr0_14 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_404 rfl (le_of_ble rfl) s_M8_rng_p_391) (fg_km2_d2 hn hn0_14 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_391) (fg_km1_d2 hn hn0_15 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_4) (fg_km2_d2 hn hn1_14 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_391)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_14 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_396 rfl (le_of_ble rfl) s_M8_rng_p_4) (fg_km2_d2 hn hn0_14 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_469) (fg_km1_d2 hn hn0_16 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_4) (fg_km1_d2 hn hn1_16 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_4)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_15 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_404 rfl (le_of_ble rfl) s_M8_rng_p_391) (fg_km2_d2 hn hn0_15 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_469) (fg_km1_d2 hn hn0_16 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_391) (fg_km1_d2 hn hn1_16 hr1_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_391)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_M8_rng_p_471 : FcLB (evalCNF [[8, 15], [8, 16], [13, 14], [14, 15], [12, 13, 16]]) 8 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_470

theorem s_M8_rng_p_472 : FcLB (evalCNF [[8, 15], [13, 14], [14, 15], [8, 9, 16], [12, 13, 16]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_471

theorem s_M8_rng_p_473 : FcLB (evalCNF [[8, 15], [13, 14], [8, 9, 16], [12, 13, 16], [14, 15, 18]]) 10 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_472

theorem s_M8_rng_p_474 : FcLB (evalCNF [[8, 15], [11, 12], [13, 14], [8, 9, 16], [12, 13, 16], [14, 15, 18]]) 11 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_473

theorem s_M8_rng_p_475 : FcLB (evalCNF [[11, 12], [11, 18], [14, 18]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_476 : FcLB (evalCNF [[12, 13], [13, 14], [14, 18]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_477 : FcLB (evalCNF [[11, 12], [11, 18], [12, 13]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_478 : FcLB (evalCNF [[11, 18], [13, 14], [14, 18]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_479 : FcLB (evalCNF [[11, 12], [12, 13], [13, 14]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_480 : FcLB (evalCNF [[13], [14, 18]]) 2 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_437

theorem s_M8_rng_p_481 : FcLB (evalCNF [[11], [13], [14, 18]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_480

theorem s_M8_rng_p_482 : FcLB (evalCNF [[18], [13, 14]]) 2 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_264

theorem s_M8_rng_p_483 : FcLB (evalCNF [[12], [18], [13, 14]]) 3 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_482

theorem s_M8_rng_p_484 : FcLB (evalCNF [[18], [11, 12]]) 2 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_433

theorem s_M8_rng_p_485 : FcLB (evalCNF [[13], [18], [11, 12]]) 3 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_484

theorem s_M8_rng_p_486 : FcLB (evalCNF [[11, 18]]) 1 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_432

theorem s_M8_rng_p_487 : FcLB (evalCNF [[12], [11, 18]]) 2 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_486

theorem s_M8_rng_p_488 : FcLB (evalCNF [[12], [14], [11, 18]]) 3 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_487

theorem s_M8_rng_p_489 : FcLB (evalCNF [[11, 12], [11, 18], [12, 13], [13, 14], [14, 18]]) 7 :=
  have hn : isNormCNF [[11, 12], [11, 18], [12, 13], [13, 14], [14, 18]] = true := rfl
  have hr0_11 : restrictCNF [[11, 12], [11, 18], [12, 13], [13, 14], [14, 18]] 11 false = [[12], [18], [13, 14]] := rfl
  have hn0_11 : isNormCNF [[12], [18], [13, 14]] = true := rfl
  have hr1_11 : restrictCNF [[11, 12], [11, 18], [12, 13], [13, 14], [14, 18]] 11 true = [[12, 13], [13, 14], [14, 18]] := rfl
  have hr0_12 : restrictCNF [[11, 12], [11, 18], [12, 13], [13, 14], [14, 18]] 12 false = [[11], [13], [14, 18]] := rfl
  have hn0_12 : isNormCNF [[11], [13], [14, 18]] = true := rfl
  have hr1_12 : restrictCNF [[11, 12], [11, 18], [12, 13], [13, 14], [14, 18]] 12 true = [[11, 18], [13, 14], [14, 18]] := rfl
  have hn1_12 : isNormCNF [[11, 18], [13, 14], [14, 18]] = true := rfl
  have hr0_13 : restrictCNF [[11, 12], [11, 18], [12, 13], [13, 14], [14, 18]] 13 false = [[12], [14], [11, 18]] := rfl
  have hn0_13 : isNormCNF [[12], [14], [11, 18]] = true := rfl
  have hr1_13 : restrictCNF [[11, 12], [11, 18], [12, 13], [13, 14], [14, 18]] 13 true = [[11, 12], [11, 18], [14, 18]] := rfl
  have hn1_13 : isNormCNF [[11, 12], [11, 18], [14, 18]] = true := rfl
  have hr0_14 : restrictCNF [[11, 12], [11, 18], [12, 13], [13, 14], [14, 18]] 14 false = [[13], [18], [11, 12]] := rfl
  have hn0_14 : isNormCNF [[13], [18], [11, 12]] = true := rfl
  have hr1_14 : restrictCNF [[11, 12], [11, 18], [12, 13], [13, 14], [14, 18]] 14 true = [[11, 12], [11, 18], [12, 13]] := rfl
  have hn1_14 : isNormCNF [[11, 12], [11, 18], [12, 13]] = true := rfl
  have hr0_18 : restrictCNF [[11, 12], [11, 18], [12, 13], [13, 14], [14, 18]] 18 false = [[11], [14], [12, 13]] := rfl
  have hn0_18 : isNormCNF [[11], [14], [12, 13]] = true := rfl
  have hr1_18 : restrictCNF [[11, 12], [11, 18], [12, 13], [13, 14], [14, 18]] 18 true = [[11, 12], [12, 13], [13, 14]] := rfl
  have hn1_18 : isNormCNF [[11, 12], [12, 13], [13, 14]] = true := rfl
  cnf_first_gate (vs := [11, 12, 13, 14, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_483 rfl (le_of_ble rfl) s_M8_rng_p_476) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_478) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_476) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_476)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_483 rfl (le_of_ble rfl) s_M8_rng_p_476) (fg_km2_d2 hn hn0_11 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_475) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_476) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_476)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_483 rfl (le_of_ble rfl) s_M8_rng_p_476) (fg_km2_d2 hn hn0_11 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_477) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_476) (fg_km1_d2 hn hn1_14 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_476)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_11 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_483 rfl (le_of_ble rfl) s_M8_rng_p_476) (fg_km2_d2 hn hn0_11 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_479) (fg_km1_d2 hn hn0_18 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_476) (fg_km1_d2 hn hn1_18 hr1_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_476)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_481 rfl (le_of_ble rfl) s_M8_rng_p_478) (fg_km2_d2 hn hn0_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_475) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_478) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_478)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_485 rfl (le_of_ble rfl) s_M8_rng_p_477) (fg_km2_d2 hn hn0_12 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_477) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_478) (fg_km2_d2 hn hn1_12 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_477)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_12 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_481 rfl (le_of_ble rfl) s_M8_rng_p_478) (fg_km2_d2 hn hn0_12 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_479) (fg_km1_d2 hn hn0_18 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_478) (fg_km1_d2 hn hn1_18 hr1_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_478)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_485 rfl (le_of_ble rfl) s_M8_rng_p_477) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_477) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_475) (fg_km2_d2 hn hn1_13 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_477)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_13 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_488 rfl (le_of_ble rfl) s_M8_rng_p_475) (fg_km2_d2 hn hn0_13 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_479) (fg_km1_d2 hn hn0_18 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_475) (fg_km1_d2 hn hn1_18 hr1_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_475)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_14 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_485 rfl (le_of_ble rfl) s_M8_rng_p_477) (fg_km2_d2 hn hn0_14 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_479) (fg_km1_d2 hn hn0_18 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_477) (fg_km1_d2 hn hn1_18 hr1_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_477)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_M8_rng_p_490 : FcLB (evalCNF [[11, 12], [11, 18], [12, 13], [13, 14], [14, 15, 18]]) 8 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_489

theorem s_M8_rng_p_491 : FcLB (evalCNF [[11, 12], [12, 13], [13, 14], [10, 11, 18], [14, 15, 18]]) 9 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_490

theorem s_M8_rng_p_492 : FcLB (evalCNF [[11, 12], [13, 14], [10, 11, 18], [12, 13, 16], [14, 15, 18]]) 10 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_491

theorem s_M8_rng_p_493 : FcLB (evalCNF [[8, 15], [11, 12], [13, 14], [10, 11, 18], [12, 13, 16], [14, 15, 18]]) 11 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_492

theorem s_M8_rng_p_494 : FcLB (evalCNF [[11, 12], [13, 14], [12, 13, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_495 : FcLB (evalCNF [[9, 16], [13, 14], [12, 13, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_496 : FcLB (evalCNF [[13], [11, 12]]) 2 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_418

theorem s_M8_rng_p_497 : FcLB (evalCNF [[11, 12], [13, 14]]) 3 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_496

theorem s_M8_rng_p_498 : FcLB (evalCNF [[16], [11, 12], [13, 14]]) 4 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_497

theorem s_M8_rng_p_499 : FcLB (evalCNF [[9, 16], [13, 14]]) 3 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_138

end FcKernel.Certs
