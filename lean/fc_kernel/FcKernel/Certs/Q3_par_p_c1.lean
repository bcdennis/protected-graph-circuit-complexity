import FcKernel.CertHelpers
import FcKernel.Certs.Q3_par_p_c0

namespace FcKernel.Certs

theorem s_Q3_par_p_250 : FcLB (evalCNF [[9], [11, 14], [12, 15]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_249

theorem s_Q3_par_p_251 : FcLB (evalCNF [[8], [12, 15]]) 2 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_247

theorem s_Q3_par_p_252 : FcLB (evalCNF [[8, 9], [12, 15]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_251

theorem s_Q3_par_p_253 : FcLB (evalCNF [[14], [8, 9], [12, 15]]) 4 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_252

theorem s_Q3_par_p_254 : FcLB (evalCNF [[14], [12, 15]]) 2 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_247

theorem s_Q3_par_p_255 : FcLB (evalCNF [[9], [14], [12, 15]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_254

theorem s_Q3_par_p_256 : FcLB (evalCNF [[8, 9], [11, 14], [12, 15], [9, 14, 15]]) 7 :=
  cnf_f1_pair_cc (v1 := 8) (v2 := 11) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Q3_par_p_244 s_Q3_par_p_245 s_Q3_par_p_250 s_Q3_par_p_253 s_Q3_par_p_255

theorem s_Q3_par_p_257 : FcLB (evalCNF [[8, 9], [11, 14], [9, 14, 15], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_256

theorem s_Q3_par_p_258 : FcLB (evalCNF [[8, 9], [9, 14, 15], [11, 14, 16], [12, 15, 17]]) 9 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_257

theorem s_Q3_par_p_259 : FcLB (evalCNF [[13], [8, 9], [9, 14, 15], [11, 14, 16], [12, 15, 17]]) 10 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_258

theorem s_Q3_par_p_260 : FcLB (evalCNF [[8, 9], [14, 16], [9, 14, 15], [12, 15, 17], [13, 16, 17]]) 10 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_94

theorem s_Q3_par_p_261 : FcLB (evalCNF [[8, 9], [9, 14, 15], [11, 14, 16], [12, 15, 17], [13, 16, 17]]) 11 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_260

theorem s_Q3_par_p_262 : FcLB (evalCNF [[8, 9], [10, 13], [14, 16], [9, 14, 15], [12, 15, 17], [13, 16, 17]]) 11 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_168

theorem s_Q3_par_p_263 : FcLB (evalCNF [[8, 9], [10, 13], [9, 14, 15], [12, 15, 17], [13, 16, 17]]) 10 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_102

theorem s_Q3_par_p_264 : FcLB (evalCNF [[10, 13], [15, 17], [9, 14, 15], [11, 14, 16], [13, 16, 17]]) 10 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_167

theorem s_Q3_par_p_265 : FcLB (evalCNF [[8, 9], [10, 13], [15, 17], [9, 14, 15], [11, 14, 16], [13, 16, 17]]) 11 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_264

theorem s_Q3_par_p_266 : FcLB (evalCNF [[8, 9], [10, 13], [9, 14, 15], [11, 14, 16], [13, 16, 17]]) 10 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_201

theorem s_Q3_par_p_267 : FcLB (evalCNF [[14, 15], [14, 16], [16, 17], [12, 15, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_par_p_268 : FcLB (evalCNF [[14, 15], [16, 17], [12, 15, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_par_p_269 : FcLB (evalCNF [[14, 15], [16, 17], [11, 14, 16], [12, 15, 17]]) 7 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_par_p_267 s_Q3_par_p_268

theorem s_Q3_par_p_270 : FcLB (evalCNF [[16, 17], [9, 14, 15], [11, 14, 16], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_269

theorem s_Q3_par_p_271 : FcLB (evalCNF [[8, 9], [16, 17], [9, 14, 15], [11, 14, 16], [12, 15, 17]]) 9 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_270

theorem s_Q3_par_p_272 : FcLB (evalCNF [[10], [8, 9], [16, 17], [9, 14, 15], [11, 14, 16], [12, 15, 17]]) 10 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_271

theorem s_Q3_par_p_273 : FcLB (evalCNF [[11, 16], [15, 17], [13, 16, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_par_p_274 : FcLB (evalCNF [[11, 16], [15, 17]]) 3 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_110

theorem s_Q3_par_p_275 : FcLB (evalCNF [[13], [11, 16], [15, 17]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_274

theorem s_Q3_par_p_276 : FcLB (evalCNF [[10, 13], [11, 16], [15, 17], [13, 16, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 10) (v2 := 11) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Q3_par_p_273 s_Q3_par_p_159 s_Q3_par_p_275 s_Q3_par_p_163 s_Q3_par_p_165

theorem s_Q3_par_p_277 : FcLB (evalCNF [[9], [10, 13], [11, 16], [15, 17], [13, 16, 17]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_276

theorem s_Q3_par_p_278 : FcLB (evalCNF [[9, 15], [10, 13], [11, 16], [15, 17], [13, 16, 17]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_276

theorem s_Q3_par_p_279 : FcLB (evalCNF [[8, 9], [9, 15], [10, 13], [11, 16], [15, 17], [13, 16, 17]]) 10 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_par_p_277 s_Q3_par_p_278

theorem s_Q3_par_p_280 : FcLB (evalCNF [[8, 9], [9, 15], [10, 13], [11, 16], [12, 15, 17], [13, 16, 17]]) 11 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_279

theorem s_Q3_par_p_281 : FcLB (evalCNF [[9], [10, 13], [12, 17], [14, 16], [13, 16, 17]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_152

theorem s_Q3_par_p_282 : FcLB (evalCNF [[9, 14], [10, 13], [12, 17], [14, 16], [13, 16, 17]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_152

theorem s_Q3_par_p_283 : FcLB (evalCNF [[8, 9], [9, 14], [10, 13], [12, 17], [14, 16], [13, 16, 17]]) 10 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_par_p_281 s_Q3_par_p_282

theorem s_Q3_par_p_284 : FcLB (evalCNF [[8, 9], [9, 14], [10, 13], [12, 17], [11, 14, 16], [13, 16, 17]]) 11 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_283

theorem s_Q3_par_p_285 : FcLB (evalCNF [[13], [8, 9], [11, 14], [15, 17], [9, 14, 15]]) 8 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_113

theorem s_Q3_par_p_286 : FcLB (evalCNF [[8, 9], [11, 14], [13, 17], [15, 17], [9, 14, 15]]) 8 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_113

theorem s_Q3_par_p_287 : FcLB (evalCNF [[8, 9], [10, 13], [11, 14], [13, 17], [15, 17], [9, 14, 15]]) 10 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_par_p_285 s_Q3_par_p_286

theorem s_Q3_par_p_288 : FcLB (evalCNF [[8, 9], [10, 13], [11, 14], [13, 17], [9, 14, 15], [12, 15, 17]]) 11 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_287

theorem s_Q3_par_p_289 : FcLB (evalCNF [[12, 15], [14, 16], [9, 14, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_par_p_290 : FcLB (evalCNF [[8, 9], [14, 16], [9, 14, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_par_p_291 : FcLB (evalCNF [[12], [14, 16]]) 2 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_146

theorem s_Q3_par_p_292 : FcLB (evalCNF [[12, 15], [14, 16]]) 3 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_291

theorem s_Q3_par_p_293 : FcLB (evalCNF [[9], [12, 15], [14, 16]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_292

theorem s_Q3_par_p_294 : FcLB (evalCNF [[8], [14, 16]]) 2 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_146

theorem s_Q3_par_p_295 : FcLB (evalCNF [[8, 9], [14, 16]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_294

theorem s_Q3_par_p_296 : FcLB (evalCNF [[15], [8, 9], [14, 16]]) 4 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_295

theorem s_Q3_par_p_297 : FcLB (evalCNF [[15], [14, 16]]) 2 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_146

theorem s_Q3_par_p_298 : FcLB (evalCNF [[9], [15], [14, 16]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_297

theorem s_Q3_par_p_299 : FcLB (evalCNF [[8, 9], [12, 15], [14, 16], [9, 14, 15]]) 7 :=
  cnf_f1_pair_cc (v1 := 8) (v2 := 12) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Q3_par_p_289 s_Q3_par_p_290 s_Q3_par_p_293 s_Q3_par_p_296 s_Q3_par_p_298

theorem s_Q3_par_p_300 : FcLB (evalCNF [[13], [8, 9], [12, 15], [14, 16], [9, 14, 15]]) 8 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_299

theorem s_Q3_par_p_301 : FcLB (evalCNF [[8, 9], [12, 15], [13, 16], [14, 16], [9, 14, 15]]) 8 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_299

theorem s_Q3_par_p_302 : FcLB (evalCNF [[8, 9], [10, 13], [12, 15], [13, 16], [14, 16], [9, 14, 15]]) 10 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_par_p_300 s_Q3_par_p_301

theorem s_Q3_par_p_303 : FcLB (evalCNF [[8, 9], [10, 13], [12, 15], [13, 16], [9, 14, 15], [11, 14, 16]]) 11 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_302

theorem s_Q3_par_p_304 : FcLB (evalCNF [[8, 9], [10, 13], [9, 14, 15], [11, 14, 16], [12, 15, 17], [13, 16, 17]]) 13 :=
  have hn : isNormCNF [[8, 9], [10, 13], [9, 14, 15], [11, 14, 16], [12, 15, 17], [13, 16, 17]] = true := rfl
  have hr0_8 : restrictCNF [[8, 9], [10, 13], [9, 14, 15], [11, 14, 16], [12, 15, 17], [13, 16, 17]] 8 false = [[9], [10, 13], [11, 14, 16], [12, 15, 17], [13, 16, 17]] := rfl
  have hn0_8 : isNormCNF [[9], [10, 13], [11, 14, 16], [12, 15, 17], [13, 16, 17]] = true := rfl
  have hr1_8 : restrictCNF [[8, 9], [10, 13], [9, 14, 15], [11, 14, 16], [12, 15, 17], [13, 16, 17]] 8 true = [[10, 13], [9, 14, 15], [11, 14, 16], [12, 15, 17], [13, 16, 17]] := rfl
  have hr0_9 : restrictCNF [[8, 9], [10, 13], [9, 14, 15], [11, 14, 16], [12, 15, 17], [13, 16, 17]] 9 false = [[8], [10, 13], [14, 15], [11, 14, 16], [12, 15, 17], [13, 16, 17]] := rfl
  have hn0_9 : isNormCNF [[8], [10, 13], [14, 15], [11, 14, 16], [12, 15, 17], [13, 16, 17]] = true := rfl
  have hr1_9 : restrictCNF [[8, 9], [10, 13], [9, 14, 15], [11, 14, 16], [12, 15, 17], [13, 16, 17]] 9 true = [[10, 13], [11, 14, 16], [12, 15, 17], [13, 16, 17]] := rfl
  have hn1_9 : isNormCNF [[10, 13], [11, 14, 16], [12, 15, 17], [13, 16, 17]] = true := rfl
  have hr0_10 : restrictCNF [[8, 9], [10, 13], [9, 14, 15], [11, 14, 16], [12, 15, 17], [13, 16, 17]] 10 false = [[13], [8, 9], [9, 14, 15], [11, 14, 16], [12, 15, 17]] := rfl
  have hn0_10 : isNormCNF [[13], [8, 9], [9, 14, 15], [11, 14, 16], [12, 15, 17]] = true := rfl
  have hr1_10 : restrictCNF [[8, 9], [10, 13], [9, 14, 15], [11, 14, 16], [12, 15, 17], [13, 16, 17]] 10 true = [[8, 9], [9, 14, 15], [11, 14, 16], [12, 15, 17], [13, 16, 17]] := rfl
  have hn1_10 : isNormCNF [[8, 9], [9, 14, 15], [11, 14, 16], [12, 15, 17], [13, 16, 17]] = true := rfl
  have hr0_11 : restrictCNF [[8, 9], [10, 13], [9, 14, 15], [11, 14, 16], [12, 15, 17], [13, 16, 17]] 11 false = [[8, 9], [10, 13], [14, 16], [9, 14, 15], [12, 15, 17], [13, 16, 17]] := rfl
  have hn0_11 : isNormCNF [[8, 9], [10, 13], [14, 16], [9, 14, 15], [12, 15, 17], [13, 16, 17]] = true := rfl
  have hr1_11 : restrictCNF [[8, 9], [10, 13], [9, 14, 15], [11, 14, 16], [12, 15, 17], [13, 16, 17]] 11 true = [[8, 9], [10, 13], [9, 14, 15], [12, 15, 17], [13, 16, 17]] := rfl
  have hn1_11 : isNormCNF [[8, 9], [10, 13], [9, 14, 15], [12, 15, 17], [13, 16, 17]] = true := rfl
  have hr0_12 : restrictCNF [[8, 9], [10, 13], [9, 14, 15], [11, 14, 16], [12, 15, 17], [13, 16, 17]] 12 false = [[8, 9], [10, 13], [15, 17], [9, 14, 15], [11, 14, 16], [13, 16, 17]] := rfl
  have hn0_12 : isNormCNF [[8, 9], [10, 13], [15, 17], [9, 14, 15], [11, 14, 16], [13, 16, 17]] = true := rfl
  have hr1_12 : restrictCNF [[8, 9], [10, 13], [9, 14, 15], [11, 14, 16], [12, 15, 17], [13, 16, 17]] 12 true = [[8, 9], [10, 13], [9, 14, 15], [11, 14, 16], [13, 16, 17]] := rfl
  have hn1_12 : isNormCNF [[8, 9], [10, 13], [9, 14, 15], [11, 14, 16], [13, 16, 17]] = true := rfl
  have hr0_13 : restrictCNF [[8, 9], [10, 13], [9, 14, 15], [11, 14, 16], [12, 15, 17], [13, 16, 17]] 13 false = [[10], [8, 9], [16, 17], [9, 14, 15], [11, 14, 16], [12, 15, 17]] := rfl
  have hn0_13 : isNormCNF [[10], [8, 9], [16, 17], [9, 14, 15], [11, 14, 16], [12, 15, 17]] = true := rfl
  have hr1_13 : restrictCNF [[8, 9], [10, 13], [9, 14, 15], [11, 14, 16], [12, 15, 17], [13, 16, 17]] 13 true = [[8, 9], [9, 14, 15], [11, 14, 16], [12, 15, 17]] := rfl
  have hn1_13 : isNormCNF [[8, 9], [9, 14, 15], [11, 14, 16], [12, 15, 17]] = true := rfl
  have hr0_14 : restrictCNF [[8, 9], [10, 13], [9, 14, 15], [11, 14, 16], [12, 15, 17], [13, 16, 17]] 14 false = [[8, 9], [9, 15], [10, 13], [11, 16], [12, 15, 17], [13, 16, 17]] := rfl
  have hn0_14 : isNormCNF [[8, 9], [9, 15], [10, 13], [11, 16], [12, 15, 17], [13, 16, 17]] = true := rfl
  have hr1_14 : restrictCNF [[8, 9], [10, 13], [9, 14, 15], [11, 14, 16], [12, 15, 17], [13, 16, 17]] 14 true = [[8, 9], [10, 13], [12, 15, 17], [13, 16, 17]] := rfl
  have hn1_14 : isNormCNF [[8, 9], [10, 13], [12, 15, 17], [13, 16, 17]] = true := rfl
  have hr0_15 : restrictCNF [[8, 9], [10, 13], [9, 14, 15], [11, 14, 16], [12, 15, 17], [13, 16, 17]] 15 false = [[8, 9], [9, 14], [10, 13], [12, 17], [11, 14, 16], [13, 16, 17]] := rfl
  have hn0_15 : isNormCNF [[8, 9], [9, 14], [10, 13], [12, 17], [11, 14, 16], [13, 16, 17]] = true := rfl
  have hr1_15 : restrictCNF [[8, 9], [10, 13], [9, 14, 15], [11, 14, 16], [12, 15, 17], [13, 16, 17]] 15 true = [[8, 9], [10, 13], [11, 14, 16], [13, 16, 17]] := rfl
  have hn1_15 : isNormCNF [[8, 9], [10, 13], [11, 14, 16], [13, 16, 17]] = true := rfl
  have hr0_16 : restrictCNF [[8, 9], [10, 13], [9, 14, 15], [11, 14, 16], [12, 15, 17], [13, 16, 17]] 16 false = [[8, 9], [10, 13], [11, 14], [13, 17], [9, 14, 15], [12, 15, 17]] := rfl
  have hn0_16 : isNormCNF [[8, 9], [10, 13], [11, 14], [13, 17], [9, 14, 15], [12, 15, 17]] = true := rfl
  have hr1_16 : restrictCNF [[8, 9], [10, 13], [9, 14, 15], [11, 14, 16], [12, 15, 17], [13, 16, 17]] 16 true = [[8, 9], [10, 13], [9, 14, 15], [12, 15, 17]] := rfl
  have hn1_16 : isNormCNF [[8, 9], [10, 13], [9, 14, 15], [12, 15, 17]] = true := rfl
  have hr0_17 : restrictCNF [[8, 9], [10, 13], [9, 14, 15], [11, 14, 16], [12, 15, 17], [13, 16, 17]] 17 false = [[8, 9], [10, 13], [12, 15], [13, 16], [9, 14, 15], [11, 14, 16]] := rfl
  have hn0_17 : isNormCNF [[8, 9], [10, 13], [12, 15], [13, 16], [9, 14, 15], [11, 14, 16]] = true := rfl
  have hr1_17 : restrictCNF [[8, 9], [10, 13], [9, 14, 15], [11, 14, 16], [12, 15, 17], [13, 16, 17]] 17 true = [[8, 9], [10, 13], [9, 14, 15], [11, 14, 16]] := rfl
  have hn1_17 : isNormCNF [[8, 9], [10, 13], [9, 14, 15], [11, 14, 16]] = true := rfl
  cnf_first_gate (vs := [8, 9, 10, 11, 12, 13, 14, 15, 16, 17]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_par_p_239) (fg_km6 hn hn0_8 hr0_8 hr1_9 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_par_p_238 rfl (le_of_ble rfl) s_Q3_par_p_242) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_par_p_243) (fg_km1_d1 hn hr1_8 rfl (le_of_ble rfl) s_Q3_par_p_243)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_par_p_239) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_par_p_239) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_par_p_243) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_par_p_243)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_par_p_239) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_par_p_239) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_par_p_243) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_par_p_243)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_par_p_239) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_par_p_239) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_par_p_243) (fg_km1_d2 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_par_p_243)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_par_p_239) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_par_p_239) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_par_p_243) (fg_km1_d2 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_par_p_243)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_par_p_239) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_par_p_239) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_par_p_243) (fg_km1_d2 hn hn1_14 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_par_p_243)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_8 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_par_p_239) (fg_km1_d2 hn hn1_15 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_par_p_239) (fg_km1_d2 hn hn0_15 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_par_p_243) (fg_km1_d2 hn hn1_15 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_par_p_243)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_8 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_par_p_239) (fg_km1_d2 hn hn1_16 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_par_p_239) (fg_km1_d2 hn hn0_16 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_par_p_243) (fg_km1_d2 hn hn1_16 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_par_p_243)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_8 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_239) (fg_km1_d2 hn hn1_17 hr0_8 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_239) (fg_km1_d2 hn hn0_17 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_243) (fg_km1_d2 hn hn1_17 hr1_8 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_243)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_par_p_242) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_par_p_242) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_par_p_259) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_par_p_261)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_par_p_242) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_par_p_242) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_par_p_262) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_par_p_263)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_par_p_242) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_par_p_242) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_par_p_265) (fg_km2_d2 hn hn1_9 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_par_p_266)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_par_p_242) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_par_p_242) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_par_p_272) (fg_km5 hn hn1_13 hr1_9 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_par_p_238 rfl (le_of_ble rfl) s_Q3_par_p_242)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_par_p_242) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_par_p_242) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_par_p_280) (fg_km4 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_par_p_280)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_9 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_par_p_242) (fg_km1_d2 hn hn1_15 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_par_p_242) (fg_km2_d2 hn hn1_9 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_par_p_284) (fg_km4 hn hn1_9 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_par_p_284)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_par_p_242) (fg_km1_d2 hn hn1_16 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_par_p_242) (fg_km2_d2 hn hn1_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_par_p_288) (fg_km4 hn hn1_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_par_p_288)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_242) (fg_km1_d2 hn hn1_17 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_242) (fg_km2_d2 hn hn1_9 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_303) (fg_km4 hn hn1_9 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_303)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_par_p_259) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_par_p_259) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_par_p_261) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_par_p_261)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_par_p_259) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_par_p_259) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_par_p_261) (fg_km1_d2 hn hn1_12 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_par_p_261)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_par_p_259) (fg_km6 hn hn0_10 hr0_10 hr1_13 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_par_p_258 rfl (le_of_ble rfl) s_Q3_par_p_272) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_par_p_261) (fg_km1_d1 hn hr1_10 rfl (le_of_ble rfl) s_Q3_par_p_261)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_par_p_259) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_par_p_259) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_par_p_261) (fg_km1_d2 hn hn1_14 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_par_p_261)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_10 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_par_p_259) (fg_km1_d2 hn hn1_15 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_par_p_259) (fg_km1_d2 hn hn0_15 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_par_p_261) (fg_km1_d2 hn hn1_15 hr1_10 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_par_p_261)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_par_p_259) (fg_km1_d2 hn hn1_16 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_par_p_259) (fg_km1_d2 hn hn0_16 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_par_p_261) (fg_km1_d2 hn hn1_16 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_par_p_261)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_10 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_259) (fg_km1_d2 hn hn1_17 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_259) (fg_km1_d2 hn hn0_17 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_261) (fg_km1_d2 hn hn1_17 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_261)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_par_p_262) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_par_p_262) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_par_p_263) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_par_p_263)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_par_p_262) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_par_p_262) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_par_p_263) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_par_p_263)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_par_p_262) (fg_km1_d1 hn hr0_11 rfl (le_of_ble rfl) s_Q3_par_p_262) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_par_p_263) (fg_km4 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_par_p_280)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_11 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_par_p_262) (fg_km1_d2 hn hn1_15 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_par_p_262) (fg_km1_d2 hn hn0_15 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_par_p_263) (fg_km1_d2 hn hn1_15 hr1_11 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_par_p_263)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_11 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_par_p_262) (fg_km1_d1 hn hr0_11 rfl (le_of_ble rfl) s_Q3_par_p_262) (fg_km1_d2 hn hn0_16 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_par_p_263) (fg_km4 hn hn1_11 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_par_p_288)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_11 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_262) (fg_km1_d2 hn hn1_17 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_262) (fg_km1_d2 hn hn0_17 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_263) (fg_km1_d2 hn hn1_17 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_263)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_par_p_265) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_par_p_265) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_par_p_266) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_par_p_266)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_par_p_265) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_par_p_265) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_par_p_266) (fg_km1_d2 hn hn1_14 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_par_p_266)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_12 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_par_p_265) (fg_km1_d1 hn hr0_12 rfl (le_of_ble rfl) s_Q3_par_p_265) (fg_km1_d2 hn hn0_15 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_par_p_266) (fg_km4 hn hn1_12 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_par_p_284)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_12 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_par_p_265) (fg_km1_d2 hn hn1_16 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_par_p_265) (fg_km1_d2 hn hn0_16 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_par_p_266) (fg_km1_d2 hn hn1_16 hr1_12 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_par_p_266)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_12 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_265) (fg_km1_d1 hn hr0_12 rfl (le_of_ble rfl) s_Q3_par_p_265) (fg_km1_d2 hn hn0_17 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_266) (fg_km4 hn hn1_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_303)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_par_p_272) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_par_p_272) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_par_p_280) (fg_km4 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_par_p_280)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_13 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_par_p_272) (fg_km1_d2 hn hn1_15 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_par_p_272) (fg_km2_d2 hn hn1_13 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_par_p_284) (fg_km4 hn hn1_13 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_par_p_284)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_13 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_par_p_272) (fg_km1_d2 hn hn1_16 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_par_p_272) (fg_km2_d2 hn hn1_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_par_p_288) (fg_km4 hn hn1_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_par_p_288)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_272) (fg_km1_d2 hn hn1_17 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_272) (fg_km2_d2 hn hn1_13 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_303) (fg_km4 hn hn1_13 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_303)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_14 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_par_p_280) (fg_km1_d2 hn hn1_15 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_par_p_280) (fg_km2_d2 hn hn1_14 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_par_p_284) (fg_km3 hn hn1_15 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_par_p_280)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_par_p_280) (fg_km1_d2 hn hn1_16 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_par_p_280) (fg_km2_d2 hn hn1_14 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_par_p_288) (fg_km3 hn hn1_16 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_par_p_280)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_280) (fg_km1_d2 hn hn1_17 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_280) (fg_km2_d2 hn hn1_14 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_303) (fg_km3 hn hn1_17 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_280)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_par_p_284) (fg_km1_d2 hn hn1_16 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_par_p_284) (fg_km2_d2 hn hn1_15 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_par_p_288) (fg_km3 hn hn1_16 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_par_p_284)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_15 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_284) (fg_km1_d2 hn hn1_17 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_284) (fg_km2_d2 hn hn1_15 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_303) (fg_km3 hn hn1_17 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_284)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_288) (fg_km1_d2 hn hn1_17 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_288) (fg_km2_d2 hn hn1_16 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_303) (fg_km3 hn hn1_17 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_par_p_288)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_Q3_par_p_305 : FcLB (evalCNF [[8, 9], [10, 13], [2, 8, 12], [9, 14, 15], [11, 14, 16], [12, 15, 17], [13, 16, 17]]) 15 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_par_p_225 s_Q3_par_p_304

theorem s_Q3_par_p_306 : FcLB (evalCNF [[8, 9], [10, 13], [1, 10, 11], [2, 8, 12], [9, 14, 15], [11, 14, 16], [12, 15, 17], [13, 16, 17]]) 17 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_par_p_131 s_Q3_par_p_305

theorem s_Q3_par_p_307 : FcLB (evalCNF [[8, 9], [10, 13], [1, 10, 11], [2, 8, 12], [9, 14, 15], [11, 14, 16], [12, 15, 17], [7, 13, 16, 17]]) 18 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_306

theorem s_Q3_par_p_308 : FcLB (evalCNF [[8, 9], [10, 13], [1, 10, 11], [2, 8, 12], [9, 14, 15], [11, 14, 16], [6, 12, 15, 17], [7, 13, 16, 17]]) 19 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_307

theorem s_Q3_par_p_309 : FcLB (evalCNF [[8, 9], [10, 13], [1, 10, 11], [2, 8, 12], [9, 14, 15], [5, 11, 14, 16], [6, 12, 15, 17], [7, 13, 16, 17]]) 20 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_308

theorem s_Q3_par_p_310 : FcLB (evalCNF [[8, 9], [10, 13], [1, 10, 11], [2, 8, 12], [4, 9, 14, 15], [5, 11, 14, 16], [6, 12, 15, 17], [7, 13, 16, 17]]) 21 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_309

theorem s_Q3_par_p_311 : FcLB (evalCNF [[8, 9], [1, 10, 11], [2, 8, 12], [3, 10, 13], [4, 9, 14, 15], [5, 11, 14, 16], [6, 12, 15, 17], [7, 13, 16, 17]]) 22 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_310

theorem s_Q3_par_p_312 : FcLB (evalCNF [[0, 8, 9], [1, 10, 11], [2, 8, 12], [3, 10, 13], [4, 9, 14, 15], [5, 11, 14, 16], [6, 12, 15, 17], [7, 13, 16, 17]]) 23 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_par_p_311

end FcKernel.Certs
