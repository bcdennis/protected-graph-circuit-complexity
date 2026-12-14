import FcKernel.CertHelpers
import FcKernel.Certs.W5_rim_p_c0

namespace FcKernel.Certs

theorem s_W5_rim_p_250 : FcLB (evalCNF [[1, 14], [10, 12]]) 3 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_249

theorem s_W5_rim_p_251 : FcLB (evalCNF [[13], [1, 14], [10, 12]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_250

theorem s_W5_rim_p_252 : FcLB (evalCNF [[1, 14]]) 1 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_19

theorem s_W5_rim_p_253 : FcLB (evalCNF [[13], [1, 14]]) 2 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_252

theorem s_W5_rim_p_254 : FcLB (evalCNF [[12], [13], [1, 14]]) 3 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_253

theorem s_W5_rim_p_255 : FcLB (evalCNF [[1, 14], [7, 13], [10, 12], [12, 13, 14]]) 7 :=
  cnf_f1_pair_cc (v1 := 10) (v2 := 7) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_W5_rim_p_243 s_W5_rim_p_244 s_W5_rim_p_247 s_W5_rim_p_251 s_W5_rim_p_254

theorem s_W5_rim_p_256 : FcLB (evalCNF [[1, 14], [7, 8], [7, 13], [10, 12], [12, 13, 14]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_255

theorem s_W5_rim_p_257 : FcLB (evalCNF [[13, 14], [1, 6, 14], [6, 7, 13]]) 6 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_89

theorem s_W5_rim_p_258 : FcLB (evalCNF [[7, 8], [13, 14], [1, 6, 14], [6, 7, 13]]) 7 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_257

theorem s_W5_rim_p_259 : FcLB (evalCNF [[10], [7, 8], [13, 14], [1, 6, 14], [6, 7, 13]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_258

theorem s_W5_rim_p_260 : FcLB (evalCNF [[1, 6], [12, 13], [6, 7, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_261 : FcLB (evalCNF [[1, 6], [7, 8], [6, 7, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_262 : FcLB (evalCNF [[6], [12, 13]]) 2 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_192

theorem s_W5_rim_p_263 : FcLB (evalCNF [[1, 6], [12, 13]]) 3 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_262

theorem s_W5_rim_p_264 : FcLB (evalCNF [[7], [1, 6], [12, 13]]) 4 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_263

theorem s_W5_rim_p_265 : FcLB (evalCNF [[6], [7, 8]]) 2 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_170

theorem s_W5_rim_p_266 : FcLB (evalCNF [[1, 6], [7, 8]]) 3 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_265

theorem s_W5_rim_p_267 : FcLB (evalCNF [[13], [1, 6], [7, 8]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_266

theorem s_W5_rim_p_268 : FcLB (evalCNF [[1, 6]]) 1 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_59

theorem s_W5_rim_p_269 : FcLB (evalCNF [[13], [1, 6]]) 2 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_268

theorem s_W5_rim_p_270 : FcLB (evalCNF [[7], [13], [1, 6]]) 3 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_269

theorem s_W5_rim_p_271 : FcLB (evalCNF [[1, 6], [7, 8], [12, 13], [6, 7, 13]]) 7 :=
  cnf_f1_pair_cc (v1 := 8) (v2 := 12) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_W5_rim_p_260 s_W5_rim_p_261 s_W5_rim_p_264 s_W5_rim_p_267 s_W5_rim_p_270

theorem s_W5_rim_p_272 : FcLB (evalCNF [[1, 6], [7, 8], [10, 12], [12, 13], [6, 7, 13]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_271

theorem s_W5_rim_p_273 : FcLB (evalCNF [[6, 14], [10, 12], [12, 14]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_274 : FcLB (evalCNF [[7], [6, 14], [10, 12], [12, 14]]) 5 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_273

theorem s_W5_rim_p_275 : FcLB (evalCNF [[6, 7], [6, 14], [7, 8], [10, 12], [12, 14]]) 7 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W5_rim_p_274 s_W5_rim_p_100

theorem s_W5_rim_p_276 : FcLB (evalCNF [[6, 7], [7, 8], [10, 12], [12, 14], [1, 6, 14]]) 8 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_275

theorem s_W5_rim_p_277 : FcLB (evalCNF [[6, 13], [6, 14], [13, 14]]) 4 :=
  have hn : isNormCNF [[6, 13], [6, 14], [13, 14]] = true := rfl
  have hr0_6 : restrictCNF [[6, 13], [6, 14], [13, 14]] 6 false = [[13], [14]] := rfl
  have hn0_6 : isNormCNF [[13], [14]] = true := rfl
  have hr1_6 : restrictCNF [[6, 13], [6, 14], [13, 14]] 6 true = [[13, 14]] := rfl
  have hn1_6 : isNormCNF [[13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[6, 13], [6, 14], [13, 14]] 13 false = [[6], [14]] := rfl
  have hr1_13 : restrictCNF [[6, 13], [6, 14], [13, 14]] 13 true = [[6, 14]] := rfl
  have hr0_14 : restrictCNF [[6, 13], [6, 14], [13, 14]] 14 false = [[6], [13]] := rfl
  have hn0_14 : isNormCNF [[6], [13]] = true := rfl
  have hr1_14 : restrictCNF [[6, 13], [6, 14], [13, 14]] 14 true = [[6, 13]] := rfl
  have hn1_14 : isNormCNF [[6, 13]] = true := rfl
  cnf_first_gate (vs := [6, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_24) (fg_km2_d2 hn hn0_6 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_20) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_24) (fg_km2_d2 hn hn1_6 hr1_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_20)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_22) (fg_km2_d2 hn hn0_6 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_18) (fg_km2_d2 hn hn1_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_22) (fg_km2_d2 hn hn1_6 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_18)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_24) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_24) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_20) (fg_km1_d2 hn hn1_14 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_20)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩

theorem s_W5_rim_p_278 : FcLB (evalCNF [[6, 13], [13, 14], [1, 6, 14]]) 5 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_277

theorem s_W5_rim_p_279 : FcLB (evalCNF [[6, 13], [1, 6, 14], [12, 13, 14]]) 6 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_278

theorem s_W5_rim_p_280 : FcLB (evalCNF [[1, 6, 14], [6, 7, 13], [12, 13, 14]]) 7 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_279

theorem s_W5_rim_p_281 : FcLB (evalCNF [[7, 8], [1, 6, 14], [6, 7, 13], [12, 13, 14]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_280

theorem s_W5_rim_p_282 : FcLB (evalCNF [[6, 13], [6, 14], [13, 14]]) 4 :=
  have hn : isNormCNF [[6, 13], [6, 14], [13, 14]] = true := rfl
  have hr0_6 : restrictCNF [[6, 13], [6, 14], [13, 14]] 6 false = [[13], [14]] := rfl
  have hn0_6 : isNormCNF [[13], [14]] = true := rfl
  have hr1_6 : restrictCNF [[6, 13], [6, 14], [13, 14]] 6 true = [[13, 14]] := rfl
  have hn1_6 : isNormCNF [[13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[6, 13], [6, 14], [13, 14]] 13 false = [[6], [14]] := rfl
  have hr1_13 : restrictCNF [[6, 13], [6, 14], [13, 14]] 13 true = [[6, 14]] := rfl
  have hr0_14 : restrictCNF [[6, 13], [6, 14], [13, 14]] 14 false = [[6], [13]] := rfl
  have hn0_14 : isNormCNF [[6], [13]] = true := rfl
  have hr1_14 : restrictCNF [[6, 13], [6, 14], [13, 14]] 14 true = [[6, 13]] := rfl
  have hn1_14 : isNormCNF [[6, 13]] = true := rfl
  cnf_first_gate (vs := [6, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_63) (fg_km2_d2 hn hn0_6 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_60) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_63) (fg_km2_d2 hn hn1_6 hr1_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_60)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_61) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_61) (fg_km1_d2 hn hn0_14 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_58) (fg_km1_d2 hn hn1_14 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_58)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_63) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_63) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_60) (fg_km1_d2 hn hn1_14 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_60)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩

theorem s_W5_rim_p_283 : FcLB (evalCNF [[6, 13], [13, 14], [1, 6, 14]]) 5 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_282

theorem s_W5_rim_p_284 : FcLB (evalCNF [[13, 14], [1, 6, 14], [6, 7, 13]]) 6 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_283

theorem s_W5_rim_p_285 : FcLB (evalCNF [[1, 6, 14], [6, 7, 13], [12, 13, 14]]) 7 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_284

theorem s_W5_rim_p_286 : FcLB (evalCNF [[10, 12], [1, 6, 14], [6, 7, 13], [12, 13, 14]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_285

theorem s_W5_rim_p_287 : FcLB (evalCNF [[7, 8], [10, 12], [6, 7, 13], [12, 13, 14]]) 7 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_288 : FcLB (evalCNF [[6, 13], [6, 14], [13, 14]]) 4 :=
  have hn : isNormCNF [[6, 13], [6, 14], [13, 14]] = true := rfl
  have hr0_6 : restrictCNF [[6, 13], [6, 14], [13, 14]] 6 false = [[13], [14]] := rfl
  have hr1_6 : restrictCNF [[6, 13], [6, 14], [13, 14]] 6 true = [[13, 14]] := rfl
  have hr0_13 : restrictCNF [[6, 13], [6, 14], [13, 14]] 13 false = [[6], [14]] := rfl
  have hn0_13 : isNormCNF [[6], [14]] = true := rfl
  have hr1_13 : restrictCNF [[6, 13], [6, 14], [13, 14]] 13 true = [[6, 14]] := rfl
  have hn1_13 : isNormCNF [[6, 14]] = true := rfl
  have hr0_14 : restrictCNF [[6, 13], [6, 14], [13, 14]] 14 false = [[6], [13]] := rfl
  have hn0_14 : isNormCNF [[6], [13]] = true := rfl
  have hr1_14 : restrictCNF [[6, 13], [6, 14], [13, 14]] 14 true = [[6, 13]] := rfl
  have hn1_14 : isNormCNF [[6, 13]] = true := rfl
  cnf_first_gate (vs := [6, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_84) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_84) (fg_km1_d2 hn hn0_13 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_82) (fg_km1_d2 hn hn1_13 hr1_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_82)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_84) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_84) (fg_km1_d2 hn hn0_14 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_82) (fg_km1_d2 hn hn1_14 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_82)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_83) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_81) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_83) (fg_km2_d2 hn hn1_13 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_81)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩

theorem s_W5_rim_p_289 : FcLB (evalCNF [[6, 13], [6, 14], [12, 13, 14]]) 5 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_288

theorem s_W5_rim_p_290 : FcLB (evalCNF [[6, 13], [1, 6, 14], [12, 13, 14]]) 6 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_289

theorem s_W5_rim_p_291 : FcLB (evalCNF [[6, 13], [10, 12], [1, 6, 14], [12, 13, 14]]) 7 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_290

theorem s_W5_rim_p_292 : FcLB (evalCNF [[8], [6, 13], [10, 12], [1, 6, 14], [12, 13, 14]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_291

theorem s_W5_rim_p_293 : FcLB (evalCNF [[6, 14], [6, 7, 13], [12, 13, 14]]) 6 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_76

theorem s_W5_rim_p_294 : FcLB (evalCNF [[6, 14], [7, 8], [6, 7, 13], [12, 13, 14]]) 7 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_293

theorem s_W5_rim_p_295 : FcLB (evalCNF [[6, 14], [7, 8], [10, 12], [6, 7, 13], [12, 13, 14]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_294

theorem s_W5_rim_p_296 : FcLB (evalCNF [[6, 14], [10, 12], [12, 13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_297 : FcLB (evalCNF [[10, 12], [1, 6, 14], [12, 13, 14]]) 6 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_296

theorem s_W5_rim_p_298 : FcLB (evalCNF [[7], [10, 12], [1, 6, 14], [12, 13, 14]]) 7 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_297

theorem s_W5_rim_p_299 : FcLB (evalCNF [[6, 14], [7, 8], [6, 7, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_300 : FcLB (evalCNF [[7, 8], [1, 6, 14], [6, 7, 13]]) 6 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_299

theorem s_W5_rim_p_301 : FcLB (evalCNF [[12], [7, 8], [1, 6, 14], [6, 7, 13]]) 7 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_300

theorem s_W5_rim_p_302 : FcLB (evalCNF [[7, 8], [10, 12], [1, 6, 14], [6, 7, 13], [12, 13, 14]]) 10 :=
  have hn : isNormCNF [[7, 8], [10, 12], [1, 6, 14], [6, 7, 13], [12, 13, 14]] = true := rfl
  have hr0_1 : restrictCNF [[7, 8], [10, 12], [1, 6, 14], [6, 7, 13], [12, 13, 14]] 1 false = [[6, 14], [7, 8], [10, 12], [6, 7, 13], [12, 13, 14]] := rfl
  have hn0_1 : isNormCNF [[6, 14], [7, 8], [10, 12], [6, 7, 13], [12, 13, 14]] = true := rfl
  have hr1_1 : restrictCNF [[7, 8], [10, 12], [1, 6, 14], [6, 7, 13], [12, 13, 14]] 1 true = [[7, 8], [10, 12], [6, 7, 13], [12, 13, 14]] := rfl
  have hn1_1 : isNormCNF [[7, 8], [10, 12], [6, 7, 13], [12, 13, 14]] = true := rfl
  have hr0_6 : restrictCNF [[7, 8], [10, 12], [1, 6, 14], [6, 7, 13], [12, 13, 14]] 6 false = [[1, 14], [7, 8], [7, 13], [10, 12], [12, 13, 14]] := rfl
  have hr1_6 : restrictCNF [[7, 8], [10, 12], [1, 6, 14], [6, 7, 13], [12, 13, 14]] 6 true = [[7, 8], [10, 12], [12, 13, 14]] := rfl
  have hn1_6 : isNormCNF [[7, 8], [10, 12], [12, 13, 14]] = true := rfl
  have hr0_7 : restrictCNF [[7, 8], [10, 12], [1, 6, 14], [6, 7, 13], [12, 13, 14]] 7 false = [[8], [6, 13], [10, 12], [1, 6, 14], [12, 13, 14]] := rfl
  have hn0_7 : isNormCNF [[8], [6, 13], [10, 12], [1, 6, 14], [12, 13, 14]] = true := rfl
  have hr1_7 : restrictCNF [[7, 8], [10, 12], [1, 6, 14], [6, 7, 13], [12, 13, 14]] 7 true = [[10, 12], [1, 6, 14], [12, 13, 14]] := rfl
  have hn1_7 : isNormCNF [[10, 12], [1, 6, 14], [12, 13, 14]] = true := rfl
  have hr0_8 : restrictCNF [[7, 8], [10, 12], [1, 6, 14], [6, 7, 13], [12, 13, 14]] 8 false = [[7], [10, 12], [1, 6, 14], [12, 13, 14]] := rfl
  have hn0_8 : isNormCNF [[7], [10, 12], [1, 6, 14], [12, 13, 14]] = true := rfl
  have hr1_8 : restrictCNF [[7, 8], [10, 12], [1, 6, 14], [6, 7, 13], [12, 13, 14]] 8 true = [[10, 12], [1, 6, 14], [6, 7, 13], [12, 13, 14]] := rfl
  have hn1_8 : isNormCNF [[10, 12], [1, 6, 14], [6, 7, 13], [12, 13, 14]] = true := rfl
  have hr0_10 : restrictCNF [[7, 8], [10, 12], [1, 6, 14], [6, 7, 13], [12, 13, 14]] 10 false = [[12], [7, 8], [1, 6, 14], [6, 7, 13]] := rfl
  have hn0_10 : isNormCNF [[12], [7, 8], [1, 6, 14], [6, 7, 13]] = true := rfl
  have hr1_10 : restrictCNF [[7, 8], [10, 12], [1, 6, 14], [6, 7, 13], [12, 13, 14]] 10 true = [[7, 8], [1, 6, 14], [6, 7, 13], [12, 13, 14]] := rfl
  have hn1_10 : isNormCNF [[7, 8], [1, 6, 14], [6, 7, 13], [12, 13, 14]] = true := rfl
  have hr0_12 : restrictCNF [[7, 8], [10, 12], [1, 6, 14], [6, 7, 13], [12, 13, 14]] 12 false = [[10], [7, 8], [13, 14], [1, 6, 14], [6, 7, 13]] := rfl
  have hn0_12 : isNormCNF [[10], [7, 8], [13, 14], [1, 6, 14], [6, 7, 13]] = true := rfl
  have hr1_12 : restrictCNF [[7, 8], [10, 12], [1, 6, 14], [6, 7, 13], [12, 13, 14]] 12 true = [[7, 8], [1, 6, 14], [6, 7, 13]] := rfl
  have hn1_12 : isNormCNF [[7, 8], [1, 6, 14], [6, 7, 13]] = true := rfl
  have hr0_13 : restrictCNF [[7, 8], [10, 12], [1, 6, 14], [6, 7, 13], [12, 13, 14]] 13 false = [[6, 7], [7, 8], [10, 12], [12, 14], [1, 6, 14]] := rfl
  have hn0_13 : isNormCNF [[6, 7], [7, 8], [10, 12], [12, 14], [1, 6, 14]] = true := rfl
  have hr1_13 : restrictCNF [[7, 8], [10, 12], [1, 6, 14], [6, 7, 13], [12, 13, 14]] 13 true = [[7, 8], [10, 12], [1, 6, 14]] := rfl
  have hn1_13 : isNormCNF [[7, 8], [10, 12], [1, 6, 14]] = true := rfl
  have hr0_14 : restrictCNF [[7, 8], [10, 12], [1, 6, 14], [6, 7, 13], [12, 13, 14]] 14 false = [[1, 6], [7, 8], [10, 12], [12, 13], [6, 7, 13]] := rfl
  have hn0_14 : isNormCNF [[1, 6], [7, 8], [10, 12], [12, 13], [6, 7, 13]] = true := rfl
  have hr1_14 : restrictCNF [[7, 8], [10, 12], [1, 6, 14], [6, 7, 13], [12, 13, 14]] 14 true = [[7, 8], [10, 12], [6, 7, 13]] := rfl
  have hn1_14 : isNormCNF [[7, 8], [10, 12], [6, 7, 13]] = true := rfl
  cnf_first_gate (vs := [1, 6, 7, 8, 10, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_256) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_W5_rim_p_295) (fg_km2_d2 hn hn1_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_256) (fg_km4 hn hn1_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_256)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_292) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_295) (fg_km2_d2 hn hn1_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_292) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_287)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_298) (fg_km2_d2 hn hn0_1 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_286) (fg_km2_d2 hn hn1_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_298) (fg_km2_d2 hn hn1_1 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_286)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_301) (fg_km2_d2 hn hn0_1 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_281) (fg_km2_d2 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_301) (fg_km2_d2 hn hn1_1 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_281)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_259) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_295) (fg_km2_d2 hn hn1_1 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_259) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_287)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_276) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_295) (fg_km2_d2 hn hn1_1 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_276) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_287)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_272) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_W5_rim_p_295) (fg_km2_d2 hn hn1_1 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_272) (fg_km4 hn hn1_1 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_272)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_256) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_256) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_292) (fg_km3 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_256)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_256) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_256) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_298) (fg_km2_d2 hn hn1_6 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_286)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_256) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_256) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_301) (fg_km2_d2 hn hn1_6 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_281)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_256) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_256) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_259) (fg_km3 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_256)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_256) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_256) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_276) (fg_km3 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_256)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_256) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_256) (fg_km2_d2 hn hn1_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_272) (fg_km3 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_256)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_298) (fg_km2_d2 hn hn0_7 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_286) (fg_km3 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_292) (fg_km2_d1 hn hr1_8 rfl (le_of_ble rfl) s_W5_rim_p_286)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_301) (fg_km2_d2 hn hn0_7 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_281) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_301) (fg_km2_d2 hn hn1_7 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_281)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_259) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_292) (fg_km2_d2 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_259) (fg_km4 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_259)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_276) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_292) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_276) (fg_km4 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_276)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_272) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_292) (fg_km2_d2 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_272) (fg_km4 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_272)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_301) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_281) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_301) (fg_km2_d2 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_281)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_298) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_298) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_286) (fg_km1_d2 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_286)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_276) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_298) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_276) (fg_km1_d2 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_286)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_272) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_298) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_272) (fg_km1_d2 hn hn1_14 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_286)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_301) (fg_km4 hn hn0_10 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_259) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_281) (fg_km1_d1 hn hr1_10 rfl (le_of_ble rfl) s_W5_rim_p_281)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_301) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_301) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_281) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_281)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_301) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_301) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_281) (fg_km1_d2 hn hn1_14 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_281)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_276) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_259) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_276) (fg_km4 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_276)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_272) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_259) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_272) (fg_km4 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_272)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_276) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_276) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_272) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_276)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_W5_rim_p_303 : FcLB (evalCNF [[11, 12], [12, 13], [6, 11, 13]]) 5 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_206

theorem s_W5_rim_p_304 : FcLB (evalCNF [[1, 6], [11, 12], [12, 13], [6, 11, 13]]) 6 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_303

theorem s_W5_rim_p_305 : FcLB (evalCNF [[8], [1, 6], [11, 12], [12, 13], [6, 11, 13]]) 7 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_304

theorem s_W5_rim_p_306 : FcLB (evalCNF [[1, 6], [7, 8], [6, 7, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_307 : FcLB (evalCNF [[1, 6], [7, 8], [6, 7, 11, 13]]) 6 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_306

theorem s_W5_rim_p_308 : FcLB (evalCNF [[7, 8], [11, 12], [12, 13], [7, 11, 13]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_207

theorem s_W5_rim_p_309 : FcLB (evalCNF [[1], [7, 8], [11, 12], [12, 13], [7, 11, 13]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_308

theorem s_W5_rim_p_310 : FcLB (evalCNF [[1, 6]]) 1 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_143

theorem s_W5_rim_p_311 : FcLB (evalCNF [[8], [1, 6]]) 2 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_310

theorem s_W5_rim_p_312 : FcLB (evalCNF [[1, 6], [7, 8]]) 3 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_311

theorem s_W5_rim_p_313 : FcLB (evalCNF [[12], [1, 6], [7, 8]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_312

theorem s_W5_rim_p_314 : FcLB (evalCNF [[1, 6], [7, 8], [11, 12]]) 5 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_313

theorem s_W5_rim_p_315 : FcLB (evalCNF [[1, 6], [7, 8], [6, 7, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_316 : FcLB (evalCNF [[12], [1, 6], [7, 8], [6, 7, 11]]) 6 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_315

theorem s_W5_rim_p_317 : FcLB (evalCNF [[11, 12], [12, 13], [6, 11, 13]]) 5 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_159

theorem s_W5_rim_p_318 : FcLB (evalCNF [[11, 12], [12, 13], [6, 7, 11, 13]]) 6 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_317

theorem s_W5_rim_p_319 : FcLB (evalCNF [[7, 8], [11, 12], [12, 13], [6, 7, 11, 13]]) 7 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_318

theorem s_W5_rim_p_320 : FcLB (evalCNF [[11, 12], [12, 13], [6, 7, 11, 13]]) 6 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_160

theorem s_W5_rim_p_321 : FcLB (evalCNF [[1, 6], [11, 12], [12, 13], [6, 7, 11, 13]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_320

theorem s_W5_rim_p_322 : FcLB (evalCNF [[7], [1, 6]]) 2 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_268

theorem s_W5_rim_p_323 : FcLB (evalCNF [[1, 6], [7, 8]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_322

theorem s_W5_rim_p_324 : FcLB (evalCNF [[11], [1, 6], [7, 8]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_323

theorem s_W5_rim_p_325 : FcLB (evalCNF [[11], [13], [1, 6], [7, 8]]) 5 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_324

theorem s_W5_rim_p_326 : FcLB (evalCNF [[12], [1, 6], [7, 8], [6, 7, 13]]) 6 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_306

theorem s_W5_rim_p_327 : FcLB (evalCNF [[1, 6], [7, 8], [11, 12], [12, 13], [6, 7, 11, 13]]) 9 :=
  have hn : isNormCNF [[1, 6], [7, 8], [11, 12], [12, 13], [6, 7, 11, 13]] = true := rfl
  have hr0_1 : restrictCNF [[1, 6], [7, 8], [11, 12], [12, 13], [6, 7, 11, 13]] 1 false = [[6], [7, 8], [11, 12], [12, 13]] := rfl
  have hn0_1 : isNormCNF [[6], [7, 8], [11, 12], [12, 13]] = true := rfl
  have hr1_1 : restrictCNF [[1, 6], [7, 8], [11, 12], [12, 13], [6, 7, 11, 13]] 1 true = [[7, 8], [11, 12], [12, 13], [6, 7, 11, 13]] := rfl
  have hn1_1 : isNormCNF [[7, 8], [11, 12], [12, 13], [6, 7, 11, 13]] = true := rfl
  have hr0_6 : restrictCNF [[1, 6], [7, 8], [11, 12], [12, 13], [6, 7, 11, 13]] 6 false = [[1], [7, 8], [11, 12], [12, 13], [7, 11, 13]] := rfl
  have hn0_6 : isNormCNF [[1], [7, 8], [11, 12], [12, 13], [7, 11, 13]] = true := rfl
  have hr1_6 : restrictCNF [[1, 6], [7, 8], [11, 12], [12, 13], [6, 7, 11, 13]] 6 true = [[7, 8], [11, 12], [12, 13]] := rfl
  have hn1_6 : isNormCNF [[7, 8], [11, 12], [12, 13]] = true := rfl
  have hr0_7 : restrictCNF [[1, 6], [7, 8], [11, 12], [12, 13], [6, 7, 11, 13]] 7 false = [[8], [1, 6], [11, 12], [12, 13], [6, 11, 13]] := rfl
  have hn0_7 : isNormCNF [[8], [1, 6], [11, 12], [12, 13], [6, 11, 13]] = true := rfl
  have hr1_7 : restrictCNF [[1, 6], [7, 8], [11, 12], [12, 13], [6, 7, 11, 13]] 7 true = [[1, 6], [11, 12], [12, 13]] := rfl
  have hn1_7 : isNormCNF [[1, 6], [11, 12], [12, 13]] = true := rfl
  have hr0_8 : restrictCNF [[1, 6], [7, 8], [11, 12], [12, 13], [6, 7, 11, 13]] 8 false = [[7], [1, 6], [11, 12], [12, 13]] := rfl
  have hn0_8 : isNormCNF [[7], [1, 6], [11, 12], [12, 13]] = true := rfl
  have hr1_8 : restrictCNF [[1, 6], [7, 8], [11, 12], [12, 13], [6, 7, 11, 13]] 8 true = [[1, 6], [11, 12], [12, 13], [6, 7, 11, 13]] := rfl
  have hn1_8 : isNormCNF [[1, 6], [11, 12], [12, 13], [6, 7, 11, 13]] = true := rfl
  have hr0_11 : restrictCNF [[1, 6], [7, 8], [11, 12], [12, 13], [6, 7, 11, 13]] 11 false = [[12], [1, 6], [7, 8], [6, 7, 13]] := rfl
  have hn0_11 : isNormCNF [[12], [1, 6], [7, 8], [6, 7, 13]] = true := rfl
  have hr1_11 : restrictCNF [[1, 6], [7, 8], [11, 12], [12, 13], [6, 7, 11, 13]] 11 true = [[1, 6], [7, 8], [12, 13]] := rfl
  have hn1_11 : isNormCNF [[1, 6], [7, 8], [12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[1, 6], [7, 8], [11, 12], [12, 13], [6, 7, 11, 13]] 12 false = [[11], [13], [1, 6], [7, 8]] := rfl
  have hn0_12 : isNormCNF [[11], [13], [1, 6], [7, 8]] = true := rfl
  have hr1_12 : restrictCNF [[1, 6], [7, 8], [11, 12], [12, 13], [6, 7, 11, 13]] 12 true = [[1, 6], [7, 8], [6, 7, 11, 13]] := rfl
  have hn1_12 : isNormCNF [[1, 6], [7, 8], [6, 7, 11, 13]] = true := rfl
  have hr0_13 : restrictCNF [[1, 6], [7, 8], [11, 12], [12, 13], [6, 7, 11, 13]] 13 false = [[12], [1, 6], [7, 8], [6, 7, 11]] := rfl
  have hr1_13 : restrictCNF [[1, 6], [7, 8], [11, 12], [12, 13], [6, 7, 11, 13]] 13 true = [[1, 6], [7, 8], [11, 12]] := rfl
  have hn1_13 : isNormCNF [[1, 6], [7, 8], [11, 12]] = true := rfl
  cnf_first_gate (vs := [1, 6, 7, 8, 11, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_309) (fg_km4 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_309) (fg_km2_d2 hn hn1_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_309) (fg_km1_d1 hn hr1_1 rfl (le_of_ble rfl) s_W5_rim_p_319)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_305) (fg_km4 hn hn0_1 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_305) (fg_km2_d2 hn hn1_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_305) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_319)) (forall_mem_cons (forall_bool2 (fg_km4 hn hn0_1 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_321) (fg_km2_d2 hn hn0_1 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_321) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_319) (fg_km2_d2 hn hn1_1 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_321)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_326) (fg_km3 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_319) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_319) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_319)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_319) (fg_km2_d2 hn hn0_1 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_307) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_319) (fg_km2_d2 hn hn1_1 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_307)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_316) (fg_km3 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_319) (fg_km2_d2 hn hn1_1 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_316) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_319)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_305) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_309) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_305) (fg_km4 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_305)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_309) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_309) (fg_km3 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_309) (fg_km2_d2 hn hn1_6 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_321)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_309) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_309) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_326) (fg_km3 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_309)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_309) (fg_km2_d2 hn hn0_6 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_307) (fg_km3 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_309) (fg_km2_d2 hn hn1_6 hr1_6 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_307)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_316) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_309) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_316) (fg_km3 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_309)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_305) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_305) (fg_km3 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_305) (fg_km2_d1 hn hr1_8 rfl (le_of_ble rfl) s_W5_rim_p_321)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_305) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_305) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_326) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_305)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_305) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_305) (fg_km3 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_305) (fg_km2_d2 hn hn1_7 hr1_7 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_307)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_316) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_305) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_316) (fg_km3 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_305)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_326) (fg_km3 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_321) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_321) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_321)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_321) (fg_km2_d2 hn hn0_8 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_307) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_321) (fg_km2_d2 hn hn1_8 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_307)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_316) (fg_km3 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_321) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_316) (fg_km1_d2 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_321)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_326) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_307) (fg_km6 hn hn1_11 hr1_11 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_325 rfl (le_of_ble rfl) s_W5_rim_p_307) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_307)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_316) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_326) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_316) (fg_km6 hn hn1_11 hr1_11 hr1_13 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_314 rfl (le_of_ble rfl) s_W5_rim_p_316)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_316) (fg_km6 hn hn0_12 hr0_12 hr1_13 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_314 rfl (le_of_ble rfl) s_W5_rim_p_316) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_316) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_307)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_W5_rim_p_328 : FcLB (evalCNF [[1, 6], [7, 8], [12, 13], [10, 11, 12], [6, 7, 11, 13]]) 10 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_327

theorem s_W5_rim_p_329 : FcLB (evalCNF [[12], [6, 14]]) 2 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_20

theorem s_W5_rim_p_330 : FcLB (evalCNF [[6, 14], [11, 12]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_329

theorem s_W5_rim_p_331 : FcLB (evalCNF [[6, 14], [13, 14]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_W5_rim_p_332 : FcLB (evalCNF [[6, 14], [12, 13, 14]]) 3 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_331

theorem s_W5_rim_p_333 : FcLB (evalCNF [[6, 13], [6, 14]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_W5_rim_p_334 : FcLB (evalCNF [[6, 14], [6, 11, 13]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_333

theorem s_W5_rim_p_335 : FcLB (evalCNF [[11, 12], [12, 14]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_W5_rim_p_336 : FcLB (evalCNF [[11, 12], [12, 13, 14]]) 3 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_335

theorem s_W5_rim_p_337 : FcLB (evalCNF [[12], [6, 13], [6, 14]]) 3 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_333

theorem s_W5_rim_p_338 : FcLB (evalCNF [[6, 11], [6, 14], [11, 12], [12, 14]]) 3 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_W5_rim_p_339 : FcLB (evalCNF [[6, 14], [11, 12], [6, 11, 13], [12, 13, 14]]) 6 :=
  have hn : isNormCNF [[6, 14], [11, 12], [6, 11, 13], [12, 13, 14]] = true := rfl
  have hr0_6 : restrictCNF [[6, 14], [11, 12], [6, 11, 13], [12, 13, 14]] 6 false = [[14], [11, 12], [11, 13]] := rfl
  have hn0_6 : isNormCNF [[14], [11, 12], [11, 13]] = true := rfl
  have hr1_6 : restrictCNF [[6, 14], [11, 12], [6, 11, 13], [12, 13, 14]] 6 true = [[11, 12], [12, 13, 14]] := rfl
  have hn1_6 : isNormCNF [[11, 12], [12, 13, 14]] = true := rfl
  have hr0_11 : restrictCNF [[6, 14], [11, 12], [6, 11, 13], [12, 13, 14]] 11 false = [[12], [6, 13], [6, 14]] := rfl
  have hr1_11 : restrictCNF [[6, 14], [11, 12], [6, 11, 13], [12, 13, 14]] 11 true = [[6, 14], [12, 13, 14]] := rfl
  have hr0_12 : restrictCNF [[6, 14], [11, 12], [6, 11, 13], [12, 13, 14]] 12 false = [[11], [6, 14], [13, 14]] := rfl
  have hn0_12 : isNormCNF [[11], [6, 14], [13, 14]] = true := rfl
  have hr1_12 : restrictCNF [[6, 14], [11, 12], [6, 11, 13], [12, 13, 14]] 12 true = [[6, 14], [6, 11, 13]] := rfl
  have hn1_12 : isNormCNF [[6, 14], [6, 11, 13]] = true := rfl
  have hr0_13 : restrictCNF [[6, 14], [11, 12], [6, 11, 13], [12, 13, 14]] 13 false = [[6, 11], [6, 14], [11, 12], [12, 14]] := rfl
  have hn0_13 : isNormCNF [[6, 11], [6, 14], [11, 12], [12, 14]] = true := rfl
  have hr1_13 : restrictCNF [[6, 14], [11, 12], [6, 11, 13], [12, 13, 14]] 13 true = [[6, 14], [11, 12]] := rfl
  have hn1_13 : isNormCNF [[6, 14], [11, 12]] = true := rfl
  have hr0_14 : restrictCNF [[6, 14], [11, 12], [6, 11, 13], [12, 13, 14]] 14 false = [[6], [11, 12], [12, 13]] := rfl
  have hn0_14 : isNormCNF [[6], [11, 12], [12, 13]] = true := rfl
  have hr1_14 : restrictCNF [[6, 14], [11, 12], [6, 11, 13], [12, 13, 14]] 14 true = [[11, 12], [6, 11, 13]] := rfl
  have hn1_14 : isNormCNF [[11, 12], [6, 11, 13]] = true := rfl
  cnf_first_gate (vs := [6, 11, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_337) (fg_km2_d2 hn hn0_6 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_332) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_337) (fg_km2_d2 hn hn1_6 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_332)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_14) (fg_km2_d2 hn hn0_6 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_334) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_14) (fg_km2_d2 hn hn1_6 hr1_6 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_334)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_11) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_11) (fg_km1_d2 hn hn0_13 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_336) (fg_km1_d2 hn hn1_13 hr1_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_336)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_11) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_11) (fg_km1_d2 hn hn0_14 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_336) (fg_km1_d2 hn hn1_14 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_336)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_337) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_337) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_332) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_332)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_337) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_337) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_332) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_332)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_337) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_337) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_332) (fg_km1_d2 hn hn1_14 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_332)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_14) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_14) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_334) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_334)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_14) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_14) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_334) (fg_km1_d2 hn hn1_14 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_334)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_338) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_338) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_330) (fg_km1_d2 hn hn1_14 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_330)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_W5_rim_p_340 : FcLB (evalCNF [[11, 12], [11, 13], [12, 13]]) 4 :=
  have hn : isNormCNF [[11, 12], [11, 13], [12, 13]] = true := rfl
  have hr0_11 : restrictCNF [[11, 12], [11, 13], [12, 13]] 11 false = [[12], [13]] := rfl
  have hr1_11 : restrictCNF [[11, 12], [11, 13], [12, 13]] 11 true = [[12, 13]] := rfl
  have hr0_12 : restrictCNF [[11, 12], [11, 13], [12, 13]] 12 false = [[11], [13]] := rfl
  have hn0_12 : isNormCNF [[11], [13]] = true := rfl
  have hr1_12 : restrictCNF [[11, 12], [11, 13], [12, 13]] 12 true = [[11, 13]] := rfl
  have hn1_12 : isNormCNF [[11, 13]] = true := rfl
  have hr0_13 : restrictCNF [[11, 12], [11, 13], [12, 13]] 13 false = [[11], [12]] := rfl
  have hn0_13 : isNormCNF [[11], [12]] = true := rfl
  have hr1_13 : restrictCNF [[11, 12], [11, 13], [12, 13]] 13 true = [[11, 12]] := rfl
  have hn1_13 : isNormCNF [[11, 12]] = true := rfl
  cnf_first_gate (vs := [11, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_194) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_194) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_192) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_192)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_194) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_194) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_192) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_192)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_193) (fg_km2_d2 hn hn0_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_193) (fg_km2_d2 hn hn1_12 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩

theorem s_W5_rim_p_341 : FcLB (evalCNF [[11, 12], [11, 13], [12, 13, 14]]) 5 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_340

theorem s_W5_rim_p_342 : FcLB (evalCNF [[11, 12], [6, 11, 13], [12, 13, 14]]) 6 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_341

theorem s_W5_rim_p_343 : FcLB (evalCNF [[11, 12], [1, 6, 14], [6, 11, 13], [12, 13, 14]]) 8 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W5_rim_p_339 s_W5_rim_p_342

theorem s_W5_rim_p_344 : FcLB (evalCNF [[1, 6, 14], [6, 11, 13], [10, 11, 12], [12, 13, 14]]) 9 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_343

theorem s_W5_rim_p_345 : FcLB (evalCNF [[8], [1, 6, 14], [6, 11, 13], [10, 11, 12], [12, 13, 14]]) 10 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_344

theorem s_W5_rim_p_346 : FcLB (evalCNF [[11], [6, 14]]) 2 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_60

theorem s_W5_rim_p_347 : FcLB (evalCNF [[6, 14], [11, 12]]) 3 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_346

theorem s_W5_rim_p_348 : FcLB (evalCNF [[6, 11], [11, 12]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_W5_rim_p_349 : FcLB (evalCNF [[11, 12], [6, 11, 13]]) 3 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_348

theorem s_W5_rim_p_350 : FcLB (evalCNF [[11], [6, 14], [13, 14]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_331

theorem s_W5_rim_p_351 : FcLB (evalCNF [[6, 11], [6, 14], [11, 12], [12, 14]]) 3 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_W5_rim_p_352 : FcLB (evalCNF [[6, 14], [11, 12], [6, 11, 13], [12, 13, 14]]) 6 :=
  have hn : isNormCNF [[6, 14], [11, 12], [6, 11, 13], [12, 13, 14]] = true := rfl
  have hr0_6 : restrictCNF [[6, 14], [11, 12], [6, 11, 13], [12, 13, 14]] 6 false = [[14], [11, 12], [11, 13]] := rfl
  have hn0_6 : isNormCNF [[14], [11, 12], [11, 13]] = true := rfl
  have hr1_6 : restrictCNF [[6, 14], [11, 12], [6, 11, 13], [12, 13, 14]] 6 true = [[11, 12], [12, 13, 14]] := rfl
  have hn1_6 : isNormCNF [[11, 12], [12, 13, 14]] = true := rfl
  have hr0_11 : restrictCNF [[6, 14], [11, 12], [6, 11, 13], [12, 13, 14]] 11 false = [[12], [6, 13], [6, 14]] := rfl
  have hn0_11 : isNormCNF [[12], [6, 13], [6, 14]] = true := rfl
  have hr1_11 : restrictCNF [[6, 14], [11, 12], [6, 11, 13], [12, 13, 14]] 11 true = [[6, 14], [12, 13, 14]] := rfl
  have hn1_11 : isNormCNF [[6, 14], [12, 13, 14]] = true := rfl
  have hr0_12 : restrictCNF [[6, 14], [11, 12], [6, 11, 13], [12, 13, 14]] 12 false = [[11], [6, 14], [13, 14]] := rfl
  have hr1_12 : restrictCNF [[6, 14], [11, 12], [6, 11, 13], [12, 13, 14]] 12 true = [[6, 14], [6, 11, 13]] := rfl
  have hr0_13 : restrictCNF [[6, 14], [11, 12], [6, 11, 13], [12, 13, 14]] 13 false = [[6, 11], [6, 14], [11, 12], [12, 14]] := rfl
  have hn0_13 : isNormCNF [[6, 11], [6, 14], [11, 12], [12, 14]] = true := rfl
  have hr1_13 : restrictCNF [[6, 14], [11, 12], [6, 11, 13], [12, 13, 14]] 13 true = [[6, 14], [11, 12]] := rfl
  have hn1_13 : isNormCNF [[6, 14], [11, 12]] = true := rfl
  have hr0_14 : restrictCNF [[6, 14], [11, 12], [6, 11, 13], [12, 13, 14]] 14 false = [[6], [11, 12], [12, 13]] := rfl
  have hn0_14 : isNormCNF [[6], [11, 12], [12, 13]] = true := rfl
  have hr1_14 : restrictCNF [[6, 14], [11, 12], [6, 11, 13], [12, 13, 14]] 14 true = [[11, 12], [6, 11, 13]] := rfl
  have hn1_14 : isNormCNF [[11, 12], [6, 11, 13]] = true := rfl
  cnf_first_gate (vs := [6, 11, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_125) (fg_km2_d2 hn hn0_6 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_332) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_125) (fg_km2_d2 hn hn1_6 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_332)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_350) (fg_km2_d2 hn hn0_6 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_334) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_350) (fg_km2_d2 hn hn1_6 hr1_6 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_334)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_351) (fg_km2_d2 hn hn0_6 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_347) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_351) (fg_km2_d2 hn hn1_6 hr1_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_347)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_122) (fg_km2_d2 hn hn0_6 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_349) (fg_km2_d2 hn hn1_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_122) (fg_km2_d2 hn hn1_6 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_349)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_350) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_334) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_350) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_334)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_125) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_125) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_332) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_332)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_125) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_125) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_332) (fg_km1_d2 hn hn1_14 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_332)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_350) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_350) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_334) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_334)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_350) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_350) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_334) (fg_km1_d2 hn hn1_14 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_334)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_122) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_349) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_122) (fg_km2_d2 hn hn1_13 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_349)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_W5_rim_p_353 : FcLB (evalCNF [[11, 12], [6, 11, 13], [12, 13, 14]]) 6 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_303

theorem s_W5_rim_p_354 : FcLB (evalCNF [[11, 12], [1, 6, 14], [6, 11, 13], [12, 13, 14]]) 8 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W5_rim_p_352 s_W5_rim_p_353

theorem s_W5_rim_p_355 : FcLB (evalCNF [[11, 12], [1, 6, 14], [12, 13, 14], [6, 7, 11, 13]]) 9 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_354

theorem s_W5_rim_p_356 : FcLB (evalCNF [[1, 6, 14], [10, 11, 12], [12, 13, 14], [6, 7, 11, 13]]) 10 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_355

theorem s_W5_rim_p_357 : FcLB (evalCNF [[6, 11, 13], [10, 11, 12], [12, 13, 14]]) 7 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_342

theorem s_W5_rim_p_358 : FcLB (evalCNF [[10, 11, 12], [12, 13, 14], [6, 7, 11, 13]]) 8 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_357

theorem s_W5_rim_p_359 : FcLB (evalCNF [[7, 8], [10, 11, 12], [12, 13, 14], [6, 7, 11, 13]]) 9 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_358

theorem s_W5_rim_p_360 : FcLB (evalCNF [[1, 6, 14], [6, 11, 13], [12, 13, 14]]) 7 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_66

theorem s_W5_rim_p_361 : FcLB (evalCNF [[1, 6, 14], [12, 13, 14], [6, 7, 11, 13]]) 8 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_360

theorem s_W5_rim_p_362 : FcLB (evalCNF [[7, 8], [1, 6, 14], [12, 13, 14], [6, 7, 11, 13]]) 9 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_361

theorem s_W5_rim_p_363 : FcLB (evalCNF [[6, 11], [11, 12], [12, 14], [1, 6, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_364 : FcLB (evalCNF [[6, 11], [12, 14], [1, 6, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_365 : FcLB (evalCNF [[6, 11], [12, 14], [1, 6, 14], [10, 11, 12]]) 7 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W5_rim_p_363 s_W5_rim_p_364

theorem s_W5_rim_p_366 : FcLB (evalCNF [[12, 14], [1, 6, 14], [6, 7, 11], [10, 11, 12]]) 8 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_365

theorem s_W5_rim_p_367 : FcLB (evalCNF [[7, 8], [12, 14], [1, 6, 14], [6, 7, 11], [10, 11, 12]]) 9 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_366

theorem s_W5_rim_p_368 : FcLB (evalCNF [[6, 14], [7, 8], [10, 11, 12], [12, 13, 14], [6, 7, 11, 13]]) 10 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_29

theorem s_W5_rim_p_369 : FcLB (evalCNF [[7, 8], [11, 12], [1, 6, 14], [12, 13, 14], [6, 7, 11, 13]]) 10 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_355

set_option maxHeartbeats 4000000 in
theorem s_W5_rim_p_370 : FcLB (evalCNF [[7, 8], [1, 6, 14], [10, 11, 12], [12, 13, 14], [6, 7, 11, 13]]) 12 :=
  have hn : isNormCNF [[7, 8], [1, 6, 14], [10, 11, 12], [12, 13, 14], [6, 7, 11, 13]] = true := rfl
  have hr0_1 : restrictCNF [[7, 8], [1, 6, 14], [10, 11, 12], [12, 13, 14], [6, 7, 11, 13]] 1 false = [[6, 14], [7, 8], [10, 11, 12], [12, 13, 14], [6, 7, 11, 13]] := rfl
  have hr1_1 : restrictCNF [[7, 8], [1, 6, 14], [10, 11, 12], [12, 13, 14], [6, 7, 11, 13]] 1 true = [[7, 8], [10, 11, 12], [12, 13, 14], [6, 7, 11, 13]] := rfl
  have hn1_1 : isNormCNF [[7, 8], [10, 11, 12], [12, 13, 14], [6, 7, 11, 13]] = true := rfl
  have hr0_6 : restrictCNF [[7, 8], [1, 6, 14], [10, 11, 12], [12, 13, 14], [6, 7, 11, 13]] 6 false = [[1, 14], [7, 8], [7, 11, 13], [10, 11, 12], [12, 13, 14]] := rfl
  have hn0_6 : isNormCNF [[1, 14], [7, 8], [7, 11, 13], [10, 11, 12], [12, 13, 14]] = true := rfl
  have hr1_6 : restrictCNF [[7, 8], [1, 6, 14], [10, 11, 12], [12, 13, 14], [6, 7, 11, 13]] 6 true = [[7, 8], [10, 11, 12], [12, 13, 14]] := rfl
  have hn1_6 : isNormCNF [[7, 8], [10, 11, 12], [12, 13, 14]] = true := rfl
  have hr0_7 : restrictCNF [[7, 8], [1, 6, 14], [10, 11, 12], [12, 13, 14], [6, 7, 11, 13]] 7 false = [[8], [1, 6, 14], [6, 11, 13], [10, 11, 12], [12, 13, 14]] := rfl
  have hn0_7 : isNormCNF [[8], [1, 6, 14], [6, 11, 13], [10, 11, 12], [12, 13, 14]] = true := rfl
  have hr1_7 : restrictCNF [[7, 8], [1, 6, 14], [10, 11, 12], [12, 13, 14], [6, 7, 11, 13]] 7 true = [[1, 6, 14], [10, 11, 12], [12, 13, 14]] := rfl
  have hn1_7 : isNormCNF [[1, 6, 14], [10, 11, 12], [12, 13, 14]] = true := rfl
  have hr0_8 : restrictCNF [[7, 8], [1, 6, 14], [10, 11, 12], [12, 13, 14], [6, 7, 11, 13]] 8 false = [[7], [1, 6, 14], [10, 11, 12], [12, 13, 14]] := rfl
  have hn0_8 : isNormCNF [[7], [1, 6, 14], [10, 11, 12], [12, 13, 14]] = true := rfl
  have hr1_8 : restrictCNF [[7, 8], [1, 6, 14], [10, 11, 12], [12, 13, 14], [6, 7, 11, 13]] 8 true = [[1, 6, 14], [10, 11, 12], [12, 13, 14], [6, 7, 11, 13]] := rfl
  have hn1_8 : isNormCNF [[1, 6, 14], [10, 11, 12], [12, 13, 14], [6, 7, 11, 13]] = true := rfl
  have hr0_10 : restrictCNF [[7, 8], [1, 6, 14], [10, 11, 12], [12, 13, 14], [6, 7, 11, 13]] 10 false = [[7, 8], [11, 12], [1, 6, 14], [12, 13, 14], [6, 7, 11, 13]] := rfl
  have hn0_10 : isNormCNF [[7, 8], [11, 12], [1, 6, 14], [12, 13, 14], [6, 7, 11, 13]] = true := rfl
  have hr1_10 : restrictCNF [[7, 8], [1, 6, 14], [10, 11, 12], [12, 13, 14], [6, 7, 11, 13]] 10 true = [[7, 8], [1, 6, 14], [12, 13, 14], [6, 7, 11, 13]] := rfl
  have hn1_10 : isNormCNF [[7, 8], [1, 6, 14], [12, 13, 14], [6, 7, 11, 13]] = true := rfl
  have hr0_11 : restrictCNF [[7, 8], [1, 6, 14], [10, 11, 12], [12, 13, 14], [6, 7, 11, 13]] 11 false = [[7, 8], [10, 12], [1, 6, 14], [6, 7, 13], [12, 13, 14]] := rfl
  have hn0_11 : isNormCNF [[7, 8], [10, 12], [1, 6, 14], [6, 7, 13], [12, 13, 14]] = true := rfl
  have hr1_11 : restrictCNF [[7, 8], [1, 6, 14], [10, 11, 12], [12, 13, 14], [6, 7, 11, 13]] 11 true = [[7, 8], [1, 6, 14], [12, 13, 14]] := rfl
  have hn1_11 : isNormCNF [[7, 8], [1, 6, 14], [12, 13, 14]] = true := rfl
  have hr0_12 : restrictCNF [[7, 8], [1, 6, 14], [10, 11, 12], [12, 13, 14], [6, 7, 11, 13]] 12 false = [[7, 8], [10, 11], [13, 14], [1, 6, 14], [6, 7, 11, 13]] := rfl
  have hn0_12 : isNormCNF [[7, 8], [10, 11], [13, 14], [1, 6, 14], [6, 7, 11, 13]] = true := rfl
  have hr1_12 : restrictCNF [[7, 8], [1, 6, 14], [10, 11, 12], [12, 13, 14], [6, 7, 11, 13]] 12 true = [[7, 8], [1, 6, 14], [6, 7, 11, 13]] := rfl
  have hn1_12 : isNormCNF [[7, 8], [1, 6, 14], [6, 7, 11, 13]] = true := rfl
  have hr0_13 : restrictCNF [[7, 8], [1, 6, 14], [10, 11, 12], [12, 13, 14], [6, 7, 11, 13]] 13 false = [[7, 8], [12, 14], [1, 6, 14], [6, 7, 11], [10, 11, 12]] := rfl
  have hn0_13 : isNormCNF [[7, 8], [12, 14], [1, 6, 14], [6, 7, 11], [10, 11, 12]] = true := rfl
  have hr1_13 : restrictCNF [[7, 8], [1, 6, 14], [10, 11, 12], [12, 13, 14], [6, 7, 11, 13]] 13 true = [[7, 8], [1, 6, 14], [10, 11, 12]] := rfl
  have hn1_13 : isNormCNF [[7, 8], [1, 6, 14], [10, 11, 12]] = true := rfl
  have hr0_14 : restrictCNF [[7, 8], [1, 6, 14], [10, 11, 12], [12, 13, 14], [6, 7, 11, 13]] 14 false = [[1, 6], [7, 8], [12, 13], [10, 11, 12], [6, 7, 11, 13]] := rfl
  have hn0_14 : isNormCNF [[1, 6], [7, 8], [12, 13], [10, 11, 12], [6, 7, 11, 13]] = true := rfl
  have hr1_14 : restrictCNF [[7, 8], [1, 6, 14], [10, 11, 12], [12, 13, 14], [6, 7, 11, 13]] 14 true = [[7, 8], [10, 11, 12], [6, 7, 11, 13]] := rfl
  have hn1_14 : isNormCNF [[7, 8], [10, 11, 12], [6, 7, 11, 13]] = true := rfl
  cnf_first_gate (vs := [1, 6, 7, 8, 10, 11, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_368) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_W5_rim_p_368) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_359) (fg_km4 hn hn1_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_217)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_368) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_368) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_359) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_359)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_368) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_368) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_359) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_359)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_368) (fg_km1_d2 hn hn1_10 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_368) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_359) (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_359)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_368) (fg_km1_d2 hn hn1_11 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_368) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_359) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_359)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_368) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_368) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_359) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_359)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_368) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_368) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_359) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_359)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_368) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_W5_rim_p_368) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_359) (fg_km4 hn hn1_1 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_328)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_217) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_217) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_345) (fg_km3 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_217)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_217) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_217) (fg_km3 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_217) (fg_km2_d2 hn hn1_6 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_356)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_217) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_217) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_369) (fg_km2_d2 hn hn1_6 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_362)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_217) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_217) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_302) (fg_km3 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_217)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_217) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_217) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_242) (fg_km3 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_217)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_217) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_217) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_367) (fg_km3 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_217)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_217) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_217) (fg_km2_d2 hn hn1_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_328) (fg_km3 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_217)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_345) (fg_km2_d2 hn hn0_7 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_356) (fg_km3 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_345) (fg_km2_d1 hn hr1_8 rfl (le_of_ble rfl) s_W5_rim_p_356)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_369) (fg_km2_d2 hn hn0_7 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_362) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_369) (fg_km2_d2 hn hn1_7 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_362)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_302) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_345) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_302) (fg_km4 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_302)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_242) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_345) (fg_km2_d2 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_242) (fg_km4 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_242)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_367) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_345) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_367) (fg_km3 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_345)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_328) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_345) (fg_km2_d2 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_328) (fg_km4 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_328)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_369) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_362) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_369) (fg_km2_d2 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_362)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_302) (fg_km4 hn hn0_8 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_302) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_302) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_356)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_242) (fg_km4 hn hn0_8 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_242) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_242) (fg_km1_d2 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_356)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_367) (fg_km3 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_356) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_367) (fg_km1_d2 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_356)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_328) (fg_km4 hn hn0_8 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_328) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_328) (fg_km1_d2 hn hn1_14 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_356)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_302) (fg_km1_d1 hn hr0_10 rfl (le_of_ble rfl) s_W5_rim_p_369) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_302) (fg_km4 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_302)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_242) (fg_km1_d1 hn hr0_10 rfl (le_of_ble rfl) s_W5_rim_p_369) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_242) (fg_km4 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_242)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_369) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_369) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_362) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_362)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_328) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_369) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_328) (fg_km1_d2 hn hn1_14 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_362)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_302) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_302) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_242) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_302)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_302) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_302) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_367) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_302)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_302) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_302) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_328) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_302)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_242) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_242) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_367) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_242)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_328) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_242) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_328) (fg_km4 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_328)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_328) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_367) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_328) (fg_km4 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_328)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_W5_rim_p_371 : FcLB (evalCNF [[7, 8], [1, 6, 14], [3, 8, 10], [10, 11, 12], [12, 13, 14], [6, 7, 11, 13]]) 14 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W5_rim_p_136 s_W5_rim_p_370

theorem s_W5_rim_p_372 : FcLB (evalCNF [[7, 8], [1, 6, 14], [3, 8, 10], [10, 11, 12], [5, 12, 13, 14], [6, 7, 11, 13]]) 15 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_371

theorem s_W5_rim_p_373 : FcLB (evalCNF [[1, 6, 14], [2, 7, 8], [3, 8, 10], [10, 11, 12], [5, 12, 13, 14], [6, 7, 11, 13]]) 16 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_372

theorem s_W5_rim_p_374 : FcLB (evalCNF [[10], [12, 13]]) 2 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_154

theorem s_W5_rim_p_375 : FcLB (evalCNF [[9, 10], [12, 13]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_374

theorem s_W5_rim_p_376 : FcLB (evalCNF [[12, 13], [10, 11, 12]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_121

theorem s_W5_rim_p_377 : FcLB (evalCNF [[11, 13], [12, 13]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_W5_rim_p_378 : FcLB (evalCNF [[12, 13], [9, 11, 13]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_377

theorem s_W5_rim_p_379 : FcLB (evalCNF [[9, 10], [10, 12]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_W5_rim_p_380 : FcLB (evalCNF [[9, 10], [10, 11, 12]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_379

theorem s_W5_rim_p_381 : FcLB (evalCNF [[9], [11, 12], [12, 13]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_6

theorem s_W5_rim_p_382 : FcLB (evalCNF [[10], [11, 13], [12, 13]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_377

theorem s_W5_rim_p_383 : FcLB (evalCNF [[9, 10], [9, 11]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_W5_rim_p_384 : FcLB (evalCNF [[12], [9, 10], [9, 11]]) 3 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_383

theorem s_W5_rim_p_385 : FcLB (evalCNF [[9, 10], [9, 13], [10, 12], [12, 13]]) 3 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_W5_rim_p_386 : FcLB (evalCNF [[9, 10], [12, 13], [9, 11, 13], [10, 11, 12]]) 6 :=
  have hn : isNormCNF [[9, 10], [12, 13], [9, 11, 13], [10, 11, 12]] = true := rfl
  have hr0_9 : restrictCNF [[9, 10], [12, 13], [9, 11, 13], [10, 11, 12]] 9 false = [[10], [11, 13], [12, 13]] := rfl
  have hr1_9 : restrictCNF [[9, 10], [12, 13], [9, 11, 13], [10, 11, 12]] 9 true = [[12, 13], [10, 11, 12]] := rfl
  have hr0_10 : restrictCNF [[9, 10], [12, 13], [9, 11, 13], [10, 11, 12]] 10 false = [[9], [11, 12], [12, 13]] := rfl
  have hn0_10 : isNormCNF [[9], [11, 12], [12, 13]] = true := rfl
  have hr1_10 : restrictCNF [[9, 10], [12, 13], [9, 11, 13], [10, 11, 12]] 10 true = [[12, 13], [9, 11, 13]] := rfl
  have hn1_10 : isNormCNF [[12, 13], [9, 11, 13]] = true := rfl
  have hr0_11 : restrictCNF [[9, 10], [12, 13], [9, 11, 13], [10, 11, 12]] 11 false = [[9, 10], [9, 13], [10, 12], [12, 13]] := rfl
  have hn0_11 : isNormCNF [[9, 10], [9, 13], [10, 12], [12, 13]] = true := rfl
  have hr1_11 : restrictCNF [[9, 10], [12, 13], [9, 11, 13], [10, 11, 12]] 11 true = [[9, 10], [12, 13]] := rfl
  have hn1_11 : isNormCNF [[9, 10], [12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[9, 10], [12, 13], [9, 11, 13], [10, 11, 12]] 12 false = [[13], [9, 10], [10, 11]] := rfl
  have hn0_12 : isNormCNF [[13], [9, 10], [10, 11]] = true := rfl
  have hr1_12 : restrictCNF [[9, 10], [12, 13], [9, 11, 13], [10, 11, 12]] 12 true = [[9, 10], [9, 11, 13]] := rfl
  have hn1_12 : isNormCNF [[9, 10], [9, 11, 13]] = true := rfl
  have hr0_13 : restrictCNF [[9, 10], [12, 13], [9, 11, 13], [10, 11, 12]] 13 false = [[12], [9, 10], [9, 11]] := rfl
  have hn0_13 : isNormCNF [[12], [9, 10], [9, 11]] = true := rfl
  have hr1_13 : restrictCNF [[9, 10], [12, 13], [9, 11, 13], [10, 11, 12]] 13 true = [[9, 10], [10, 11, 12]] := rfl
  have hn1_13 : isNormCNF [[9, 10], [10, 11, 12]] = true := rfl
  cnf_first_gate (vs := [9, 10, 11, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_382) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_382) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_376) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_376)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_382) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_382) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_376) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_376)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_382) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_382) (fg_km1_d2 hn hn0_12 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_376) (fg_km1_d2 hn hn1_12 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_376)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_382) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_382) (fg_km1_d2 hn hn0_13 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_376) (fg_km1_d2 hn hn1_13 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_376)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_381) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_381) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_378) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_378)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_381) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_381) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_378) (fg_km1_d2 hn hn1_12 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_378)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_381) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_381) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_378) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_378)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_385) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_385) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_375) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_375)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_384) (fg_km2_d2 hn hn0_11 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_380) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_384) (fg_km2_d2 hn hn1_11 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_380)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_384) (fg_km2_d2 hn hn0_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_380) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_384) (fg_km2_d2 hn hn1_12 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_380)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_W5_rim_p_387 : FcLB (evalCNF [[9]]) 0 :=
  cnf_triv [[9]]

theorem s_W5_rim_p_388 : FcLB (evalCNF [[9, 10]]) 1 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_387

theorem s_W5_rim_p_389 : FcLB (evalCNF [[10], [11]]) 1 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_155

theorem s_W5_rim_p_390 : FcLB (evalCNF [[9]]) 0 :=
  cnf_triv [[9]]

theorem s_W5_rim_p_391 : FcLB (evalCNF [[9], [10]]) 1 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_390

theorem s_W5_rim_p_392 : FcLB (evalCNF [[9, 10], [9, 11], [10, 11]]) 4 :=
  have hn : isNormCNF [[9, 10], [9, 11], [10, 11]] = true := rfl
  have hr0_9 : restrictCNF [[9, 10], [9, 11], [10, 11]] 9 false = [[10], [11]] := rfl
  have hr1_9 : restrictCNF [[9, 10], [9, 11], [10, 11]] 9 true = [[10, 11]] := rfl
  have hr0_10 : restrictCNF [[9, 10], [9, 11], [10, 11]] 10 false = [[9], [11]] := rfl
  have hn0_10 : isNormCNF [[9], [11]] = true := rfl
  have hr1_10 : restrictCNF [[9, 10], [9, 11], [10, 11]] 10 true = [[9, 11]] := rfl
  have hn1_10 : isNormCNF [[9, 11]] = true := rfl
  have hr0_11 : restrictCNF [[9, 10], [9, 11], [10, 11]] 11 false = [[9], [10]] := rfl
  have hn0_11 : isNormCNF [[9], [10]] = true := rfl
  have hr1_11 : restrictCNF [[9, 10], [9, 11], [10, 11]] 11 true = [[9, 10]] := rfl
  have hn1_11 : isNormCNF [[9, 10]] = true := rfl
  cnf_first_gate (vs := [9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_389) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_389) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_174) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_174)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_389) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_389) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_174) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_174)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_391) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_388) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_391) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_388)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩

theorem s_W5_rim_p_393 : FcLB (evalCNF [[9, 10], [9, 11], [10, 11, 12]]) 5 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_392

theorem s_W5_rim_p_394 : FcLB (evalCNF [[9, 10], [9, 11, 13], [10, 11, 12]]) 6 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_393

theorem s_W5_rim_p_395 : FcLB (evalCNF [[9, 10], [9, 11, 13], [10, 11, 12], [12, 13, 14]]) 8 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W5_rim_p_386 s_W5_rim_p_394

theorem s_W5_rim_p_396 : FcLB (evalCNF [[1, 14], [9, 10], [9, 11, 13], [10, 11, 12], [12, 13, 14]]) 9 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_395

theorem s_W5_rim_p_397 : FcLB (evalCNF [[2], [1, 14], [9, 10], [9, 11, 13], [10, 11, 12], [12, 13, 14]]) 10 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_396

theorem s_W5_rim_p_398 : FcLB (evalCNF [[11, 12], [12, 13], [9, 11, 13]]) 5 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_206

theorem s_W5_rim_p_399 : FcLB (evalCNF [[8], [11, 12], [12, 13], [9, 11, 13]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_398

theorem s_W5_rim_p_400 : FcLB (evalCNF [[8, 9], [11, 12], [12, 13], [9, 11, 13]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_398

theorem s_W5_rim_p_401 : FcLB (evalCNF [[2, 8], [8, 9], [11, 12], [12, 13], [9, 11, 13]]) 8 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W5_rim_p_399 s_W5_rim_p_400

theorem s_W5_rim_p_402 : FcLB (evalCNF [[2, 8], [8, 9], [11, 12], [9, 11, 13], [12, 13, 14]]) 9 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_401

theorem s_W5_rim_p_403 : FcLB (evalCNF [[1, 14], [2, 8], [8, 9], [11, 12], [9, 11, 13], [12, 13, 14]]) 10 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_402

theorem s_W5_rim_p_404 : FcLB (evalCNF [[8], [11, 13], [12, 13], [10, 11, 12]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_188

theorem s_W5_rim_p_405 : FcLB (evalCNF [[8, 10], [11, 13], [12, 13], [10, 11, 12]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_188

theorem s_W5_rim_p_406 : FcLB (evalCNF [[2, 8], [8, 10], [11, 13], [12, 13], [10, 11, 12]]) 8 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W5_rim_p_404 s_W5_rim_p_405

theorem s_W5_rim_p_407 : FcLB (evalCNF [[2, 8], [8, 10], [11, 13], [10, 11, 12], [12, 13, 14]]) 9 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_406

theorem s_W5_rim_p_408 : FcLB (evalCNF [[1, 14], [2, 8], [8, 10], [11, 13], [10, 11, 12], [12, 13, 14]]) 10 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_407

theorem s_W5_rim_p_409 : FcLB (evalCNF [[9, 10]]) 1 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_224

theorem s_W5_rim_p_410 : FcLB (evalCNF [[12], [9, 10]]) 2 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_409

theorem s_W5_rim_p_411 : FcLB (evalCNF [[9, 10], [12, 13]]) 3 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_410

theorem s_W5_rim_p_412 : FcLB (evalCNF [[9, 10], [10, 11]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_W5_rim_p_413 : FcLB (evalCNF [[9, 10], [10, 11, 12]]) 3 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_412

theorem s_W5_rim_p_414 : FcLB (evalCNF [[9, 10], [9, 11]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_W5_rim_p_415 : FcLB (evalCNF [[9, 10], [9, 11, 13]]) 3 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_414

theorem s_W5_rim_p_416 : FcLB (evalCNF [[10, 12], [12, 13]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_W5_rim_p_417 : FcLB (evalCNF [[12, 13], [10, 11, 12]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_416

theorem s_W5_rim_p_418 : FcLB (evalCNF [[9, 10], [10, 11]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_W5_rim_p_419 : FcLB (evalCNF [[13], [9, 10], [10, 11]]) 3 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_418

theorem s_W5_rim_p_420 : FcLB (evalCNF [[12], [9, 10], [9, 11]]) 3 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_414

theorem s_W5_rim_p_421 : FcLB (evalCNF [[11, 13], [12, 13]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_W5_rim_p_422 : FcLB (evalCNF [[10], [11, 13], [12, 13]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_421

theorem s_W5_rim_p_423 : FcLB (evalCNF [[9, 10], [9, 13], [10, 12], [12, 13]]) 3 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_W5_rim_p_424 : FcLB (evalCNF [[9, 10], [12, 13], [9, 11, 13], [10, 11, 12]]) 6 :=
  have hn : isNormCNF [[9, 10], [12, 13], [9, 11, 13], [10, 11, 12]] = true := rfl
  have hr0_9 : restrictCNF [[9, 10], [12, 13], [9, 11, 13], [10, 11, 12]] 9 false = [[10], [11, 13], [12, 13]] := rfl
  have hn0_9 : isNormCNF [[10], [11, 13], [12, 13]] = true := rfl
  have hr1_9 : restrictCNF [[9, 10], [12, 13], [9, 11, 13], [10, 11, 12]] 9 true = [[12, 13], [10, 11, 12]] := rfl
  have hn1_9 : isNormCNF [[12, 13], [10, 11, 12]] = true := rfl
  have hr0_10 : restrictCNF [[9, 10], [12, 13], [9, 11, 13], [10, 11, 12]] 10 false = [[9], [11, 12], [12, 13]] := rfl
  have hn0_10 : isNormCNF [[9], [11, 12], [12, 13]] = true := rfl
  have hr1_10 : restrictCNF [[9, 10], [12, 13], [9, 11, 13], [10, 11, 12]] 10 true = [[12, 13], [9, 11, 13]] := rfl
  have hn1_10 : isNormCNF [[12, 13], [9, 11, 13]] = true := rfl
  have hr0_11 : restrictCNF [[9, 10], [12, 13], [9, 11, 13], [10, 11, 12]] 11 false = [[9, 10], [9, 13], [10, 12], [12, 13]] := rfl
  have hn0_11 : isNormCNF [[9, 10], [9, 13], [10, 12], [12, 13]] = true := rfl
  have hr1_11 : restrictCNF [[9, 10], [12, 13], [9, 11, 13], [10, 11, 12]] 11 true = [[9, 10], [12, 13]] := rfl
  have hn1_11 : isNormCNF [[9, 10], [12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[9, 10], [12, 13], [9, 11, 13], [10, 11, 12]] 12 false = [[13], [9, 10], [10, 11]] := rfl
  have hn0_12 : isNormCNF [[13], [9, 10], [10, 11]] = true := rfl
  have hr1_12 : restrictCNF [[9, 10], [12, 13], [9, 11, 13], [10, 11, 12]] 12 true = [[9, 10], [9, 11, 13]] := rfl
  have hn1_12 : isNormCNF [[9, 10], [9, 11, 13]] = true := rfl
  have hr0_13 : restrictCNF [[9, 10], [12, 13], [9, 11, 13], [10, 11, 12]] 13 false = [[12], [9, 10], [9, 11]] := rfl
  have hr1_13 : restrictCNF [[9, 10], [12, 13], [9, 11, 13], [10, 11, 12]] 13 true = [[9, 10], [10, 11, 12]] := rfl
  cnf_first_gate (vs := [9, 10, 11, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_422) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_422) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_417) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_417)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_422) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_422) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_417) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_417)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_419) (fg_km2_d2 hn hn0_9 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_415) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_419) (fg_km2_d2 hn hn1_9 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_415)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_420) (fg_km2_d2 hn hn0_9 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_413) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_420) (fg_km2_d2 hn hn1_9 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_413)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_423) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_411) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_423) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_411)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_419) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_415) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_419) (fg_km2_d2 hn hn1_10 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_415)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_420) (fg_km2_d2 hn hn0_10 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_413) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_420) (fg_km2_d2 hn hn1_10 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_413)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_419) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_415) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_419) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_415)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_420) (fg_km2_d2 hn hn0_11 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_413) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_420) (fg_km2_d2 hn hn1_11 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_413)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_420) (fg_km2_d2 hn hn0_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_413) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_420) (fg_km2_d2 hn hn1_12 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_413)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_W5_rim_p_425 : FcLB (evalCNF [[12, 13], [9, 11, 13], [10, 11, 12]]) 6 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_196

theorem s_W5_rim_p_426 : FcLB (evalCNF [[12, 13], [8, 9, 10], [9, 11, 13], [10, 11, 12]]) 8 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W5_rim_p_424 s_W5_rim_p_425

theorem s_W5_rim_p_427 : FcLB (evalCNF [[2, 8], [12, 13], [8, 9, 10], [9, 11, 13], [10, 11, 12]]) 9 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_426

theorem s_W5_rim_p_428 : FcLB (evalCNF [[1], [2, 8], [12, 13], [8, 9, 10], [9, 11, 13], [10, 11, 12]]) 10 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_427

theorem s_W5_rim_p_429 : FcLB (evalCNF [[9, 11]]) 1 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_387

theorem s_W5_rim_p_430 : FcLB (evalCNF [[9], [11]]) 1 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_390

theorem s_W5_rim_p_431 : FcLB (evalCNF [[10]]) 0 :=
  cnf_triv [[10]]

theorem s_W5_rim_p_432 : FcLB (evalCNF [[10], [11]]) 1 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_431

theorem s_W5_rim_p_433 : FcLB (evalCNF [[9, 10], [9, 11], [10, 11]]) 4 :=
  have hn : isNormCNF [[9, 10], [9, 11], [10, 11]] = true := rfl
  have hr0_9 : restrictCNF [[9, 10], [9, 11], [10, 11]] 9 false = [[10], [11]] := rfl
  have hn0_9 : isNormCNF [[10], [11]] = true := rfl
  have hr1_9 : restrictCNF [[9, 10], [9, 11], [10, 11]] 9 true = [[10, 11]] := rfl
  have hn1_9 : isNormCNF [[10, 11]] = true := rfl
  have hr0_10 : restrictCNF [[9, 10], [9, 11], [10, 11]] 10 false = [[9], [11]] := rfl
  have hr1_10 : restrictCNF [[9, 10], [9, 11], [10, 11]] 10 true = [[9, 11]] := rfl
  have hr0_11 : restrictCNF [[9, 10], [9, 11], [10, 11]] 11 false = [[9], [10]] := rfl
  have hn0_11 : isNormCNF [[9], [10]] = true := rfl
  have hr1_11 : restrictCNF [[9, 10], [9, 11], [10, 11]] 11 true = [[9, 10]] := rfl
  have hn1_11 : isNormCNF [[9, 10]] = true := rfl
  cnf_first_gate (vs := [9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_430) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_429) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_430) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_429)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_432) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_432) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_225) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_225)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_430) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_430) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_429) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_429)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩

theorem s_W5_rim_p_434 : FcLB (evalCNF [[9, 10], [10, 11], [9, 11, 13]]) 5 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_433

theorem s_W5_rim_p_435 : FcLB (evalCNF [[14], [9, 10], [10, 11], [9, 11, 13]]) 6 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_434

theorem s_W5_rim_p_436 : FcLB (evalCNF [[9, 10], [10, 11], [13, 14], [9, 11, 13]]) 6 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_434

theorem s_W5_rim_p_437 : FcLB (evalCNF [[1, 14], [9, 10], [10, 11], [13, 14], [9, 11, 13]]) 8 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W5_rim_p_435 s_W5_rim_p_436

theorem s_W5_rim_p_438 : FcLB (evalCNF [[1, 14], [10, 11], [13, 14], [8, 9, 10], [9, 11, 13]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_437

theorem s_W5_rim_p_439 : FcLB (evalCNF [[1, 14], [2, 8], [10, 11], [13, 14], [8, 9, 10], [9, 11, 13]]) 10 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_438

theorem s_W5_rim_p_440 : FcLB (evalCNF [[9, 10], [9, 11], [10, 11]]) 4 :=
  have hn : isNormCNF [[9, 10], [9, 11], [10, 11]] = true := rfl
  have hr0_9 : restrictCNF [[9, 10], [9, 11], [10, 11]] 9 false = [[10], [11]] := rfl
  have hr1_9 : restrictCNF [[9, 10], [9, 11], [10, 11]] 9 true = [[10, 11]] := rfl
  have hr0_10 : restrictCNF [[9, 10], [9, 11], [10, 11]] 10 false = [[9], [11]] := rfl
  have hn0_10 : isNormCNF [[9], [11]] = true := rfl
  have hr1_10 : restrictCNF [[9, 10], [9, 11], [10, 11]] 10 true = [[9, 11]] := rfl
  have hn1_10 : isNormCNF [[9, 11]] = true := rfl
  have hr0_11 : restrictCNF [[9, 10], [9, 11], [10, 11]] 11 false = [[9], [10]] := rfl
  have hn0_11 : isNormCNF [[9], [10]] = true := rfl
  have hr1_11 : restrictCNF [[9, 10], [9, 11], [10, 11]] 11 true = [[9, 10]] := rfl
  have hn1_11 : isNormCNF [[9, 10]] = true := rfl
  cnf_first_gate (vs := [9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_432) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_432) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_225) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_225)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_432) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_432) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_225) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_225)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_430) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_430) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_429) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_429)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩

theorem s_W5_rim_p_441 : FcLB (evalCNF [[9, 10], [9, 11], [10, 11, 12]]) 5 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_440

theorem s_W5_rim_p_442 : FcLB (evalCNF [[14], [9, 10], [9, 11], [10, 11, 12]]) 6 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_441

theorem s_W5_rim_p_443 : FcLB (evalCNF [[9, 10], [9, 11], [12, 14], [10, 11, 12]]) 6 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_441

theorem s_W5_rim_p_444 : FcLB (evalCNF [[1, 14], [9, 10], [9, 11], [12, 14], [10, 11, 12]]) 8 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W5_rim_p_442 s_W5_rim_p_443

theorem s_W5_rim_p_445 : FcLB (evalCNF [[1, 14], [9, 11], [12, 14], [8, 9, 10], [10, 11, 12]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_444

theorem s_W5_rim_p_446 : FcLB (evalCNF [[1, 14], [2, 8], [9, 11], [12, 14], [8, 9, 10], [10, 11, 12]]) 10 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_445

theorem s_W5_rim_p_447 : FcLB (evalCNF [[8, 9, 10], [9, 11, 13], [10, 11, 12], [12, 13, 14]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_395

theorem s_W5_rim_p_448 : FcLB (evalCNF [[2, 8], [8, 9, 10], [9, 11, 13], [10, 11, 12], [12, 13, 14]]) 10 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_447

theorem s_W5_rim_p_449 : FcLB (evalCNF [[8, 9, 10], [9, 11, 13], [10, 11, 12], [12, 13, 14]]) 9 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_426

theorem s_W5_rim_p_450 : FcLB (evalCNF [[1, 14], [8, 9, 10], [9, 11, 13], [10, 11, 12], [12, 13, 14]]) 10 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_449

theorem s_W5_rim_p_451 : FcLB (evalCNF [[9, 13], [10, 12], [12, 13]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_452 : FcLB (evalCNF [[8], [9, 13], [10, 12], [12, 13]]) 5 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_451

theorem s_W5_rim_p_453 : FcLB (evalCNF [[9, 13], [10, 12], [12, 13], [8, 9, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_454 : FcLB (evalCNF [[2, 8], [9, 13], [10, 12], [12, 13], [8, 9, 10]]) 7 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W5_rim_p_452 s_W5_rim_p_453

theorem s_W5_rim_p_455 : FcLB (evalCNF [[2, 8], [9, 13], [8, 9, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_456 : FcLB (evalCNF [[9, 13], [10, 12], [8, 9, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_457 : FcLB (evalCNF [[2, 8]]) 1 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_169

theorem s_W5_rim_p_458 : FcLB (evalCNF [[9], [2, 8]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_457

theorem s_W5_rim_p_459 : FcLB (evalCNF [[2, 8], [9, 13]]) 3 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_458

theorem s_W5_rim_p_460 : FcLB (evalCNF [[10], [2, 8], [9, 13]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_459

theorem s_W5_rim_p_461 : FcLB (evalCNF [[9], [10, 12]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_148

theorem s_W5_rim_p_462 : FcLB (evalCNF [[9, 13], [10, 12]]) 3 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_461

theorem s_W5_rim_p_463 : FcLB (evalCNF [[8], [9, 13], [10, 12]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_462

theorem s_W5_rim_p_464 : FcLB (evalCNF [[9, 13]]) 1 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_387

theorem s_W5_rim_p_465 : FcLB (evalCNF [[8], [9, 13]]) 2 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_464

theorem s_W5_rim_p_466 : FcLB (evalCNF [[8], [10], [9, 13]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_465

theorem s_W5_rim_p_467 : FcLB (evalCNF [[2, 8], [9, 13], [10, 12], [8, 9, 10]]) 7 :=
  cnf_f1_pair_cc (v1 := 12) (v2 := 2) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_W5_rim_p_455 s_W5_rim_p_456 s_W5_rim_p_460 s_W5_rim_p_463 s_W5_rim_p_466

theorem s_W5_rim_p_468 : FcLB (evalCNF [[2, 8], [9, 13], [10, 12], [8, 9, 10], [12, 13, 14]]) 9 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W5_rim_p_454 s_W5_rim_p_467

theorem s_W5_rim_p_469 : FcLB (evalCNF [[1, 14], [2, 8], [9, 13], [10, 12], [8, 9, 10], [12, 13, 14]]) 10 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_468

theorem s_W5_rim_p_470 : FcLB (evalCNF [[9, 11, 13], [10, 11, 12], [12, 13, 14]]) 7 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_425

theorem s_W5_rim_p_471 : FcLB (evalCNF [[1, 14], [9, 11, 13], [10, 11, 12], [12, 13, 14]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_470

theorem s_W5_rim_p_472 : FcLB (evalCNF [[8], [1, 14], [9, 11, 13], [10, 11, 12], [12, 13, 14]]) 9 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_471

theorem s_W5_rim_p_473 : FcLB (evalCNF [[8, 9, 10], [9, 11, 13], [10, 11, 12]]) 7 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_394

theorem s_W5_rim_p_474 : FcLB (evalCNF [[2, 8], [8, 9, 10], [9, 11, 13], [10, 11, 12]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_473

theorem s_W5_rim_p_475 : FcLB (evalCNF [[14], [2, 8], [8, 9, 10], [9, 11, 13], [10, 11, 12]]) 9 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_474

set_option maxHeartbeats 4000000 in
theorem s_W5_rim_p_476 : FcLB (evalCNF [[1, 14], [2, 8], [8, 9, 10], [9, 11, 13], [10, 11, 12], [12, 13, 14]]) 12 :=
  have hn : isNormCNF [[1, 14], [2, 8], [8, 9, 10], [9, 11, 13], [10, 11, 12], [12, 13, 14]] = true := rfl
  have hr0_1 : restrictCNF [[1, 14], [2, 8], [8, 9, 10], [9, 11, 13], [10, 11, 12], [12, 13, 14]] 1 false = [[14], [2, 8], [8, 9, 10], [9, 11, 13], [10, 11, 12]] := rfl
  have hn0_1 : isNormCNF [[14], [2, 8], [8, 9, 10], [9, 11, 13], [10, 11, 12]] = true := rfl
  have hr1_1 : restrictCNF [[1, 14], [2, 8], [8, 9, 10], [9, 11, 13], [10, 11, 12], [12, 13, 14]] 1 true = [[2, 8], [8, 9, 10], [9, 11, 13], [10, 11, 12], [12, 13, 14]] := rfl
  have hn1_1 : isNormCNF [[2, 8], [8, 9, 10], [9, 11, 13], [10, 11, 12], [12, 13, 14]] = true := rfl
  have hr0_2 : restrictCNF [[1, 14], [2, 8], [8, 9, 10], [9, 11, 13], [10, 11, 12], [12, 13, 14]] 2 false = [[8], [1, 14], [9, 11, 13], [10, 11, 12], [12, 13, 14]] := rfl
  have hn0_2 : isNormCNF [[8], [1, 14], [9, 11, 13], [10, 11, 12], [12, 13, 14]] = true := rfl
  have hr1_2 : restrictCNF [[1, 14], [2, 8], [8, 9, 10], [9, 11, 13], [10, 11, 12], [12, 13, 14]] 2 true = [[1, 14], [8, 9, 10], [9, 11, 13], [10, 11, 12], [12, 13, 14]] := rfl
  have hn1_2 : isNormCNF [[1, 14], [8, 9, 10], [9, 11, 13], [10, 11, 12], [12, 13, 14]] = true := rfl
  have hr0_8 : restrictCNF [[1, 14], [2, 8], [8, 9, 10], [9, 11, 13], [10, 11, 12], [12, 13, 14]] 8 false = [[2], [1, 14], [9, 10], [9, 11, 13], [10, 11, 12], [12, 13, 14]] := rfl
  have hn0_8 : isNormCNF [[2], [1, 14], [9, 10], [9, 11, 13], [10, 11, 12], [12, 13, 14]] = true := rfl
  have hr1_8 : restrictCNF [[1, 14], [2, 8], [8, 9, 10], [9, 11, 13], [10, 11, 12], [12, 13, 14]] 8 true = [[1, 14], [9, 11, 13], [10, 11, 12], [12, 13, 14]] := rfl
  have hn1_8 : isNormCNF [[1, 14], [9, 11, 13], [10, 11, 12], [12, 13, 14]] = true := rfl
  have hr0_9 : restrictCNF [[1, 14], [2, 8], [8, 9, 10], [9, 11, 13], [10, 11, 12], [12, 13, 14]] 9 false = [[1, 14], [2, 8], [8, 10], [11, 13], [10, 11, 12], [12, 13, 14]] := rfl
  have hn0_9 : isNormCNF [[1, 14], [2, 8], [8, 10], [11, 13], [10, 11, 12], [12, 13, 14]] = true := rfl
  have hr1_9 : restrictCNF [[1, 14], [2, 8], [8, 9, 10], [9, 11, 13], [10, 11, 12], [12, 13, 14]] 9 true = [[1, 14], [2, 8], [10, 11, 12], [12, 13, 14]] := rfl
  have hn1_9 : isNormCNF [[1, 14], [2, 8], [10, 11, 12], [12, 13, 14]] = true := rfl
  have hr0_10 : restrictCNF [[1, 14], [2, 8], [8, 9, 10], [9, 11, 13], [10, 11, 12], [12, 13, 14]] 10 false = [[1, 14], [2, 8], [8, 9], [11, 12], [9, 11, 13], [12, 13, 14]] := rfl
  have hr1_10 : restrictCNF [[1, 14], [2, 8], [8, 9, 10], [9, 11, 13], [10, 11, 12], [12, 13, 14]] 10 true = [[1, 14], [2, 8], [9, 11, 13], [12, 13, 14]] := rfl
  have hn1_10 : isNormCNF [[1, 14], [2, 8], [9, 11, 13], [12, 13, 14]] = true := rfl
  have hr0_11 : restrictCNF [[1, 14], [2, 8], [8, 9, 10], [9, 11, 13], [10, 11, 12], [12, 13, 14]] 11 false = [[1, 14], [2, 8], [9, 13], [10, 12], [8, 9, 10], [12, 13, 14]] := rfl
  have hn0_11 : isNormCNF [[1, 14], [2, 8], [9, 13], [10, 12], [8, 9, 10], [12, 13, 14]] = true := rfl
  have hr1_11 : restrictCNF [[1, 14], [2, 8], [8, 9, 10], [9, 11, 13], [10, 11, 12], [12, 13, 14]] 11 true = [[1, 14], [2, 8], [8, 9, 10], [12, 13, 14]] := rfl
  have hn1_11 : isNormCNF [[1, 14], [2, 8], [8, 9, 10], [12, 13, 14]] = true := rfl
  have hr0_12 : restrictCNF [[1, 14], [2, 8], [8, 9, 10], [9, 11, 13], [10, 11, 12], [12, 13, 14]] 12 false = [[1, 14], [2, 8], [10, 11], [13, 14], [8, 9, 10], [9, 11, 13]] := rfl
  have hn0_12 : isNormCNF [[1, 14], [2, 8], [10, 11], [13, 14], [8, 9, 10], [9, 11, 13]] = true := rfl
  have hr1_12 : restrictCNF [[1, 14], [2, 8], [8, 9, 10], [9, 11, 13], [10, 11, 12], [12, 13, 14]] 12 true = [[1, 14], [2, 8], [8, 9, 10], [9, 11, 13]] := rfl
  have hn1_12 : isNormCNF [[1, 14], [2, 8], [8, 9, 10], [9, 11, 13]] = true := rfl
  have hr0_13 : restrictCNF [[1, 14], [2, 8], [8, 9, 10], [9, 11, 13], [10, 11, 12], [12, 13, 14]] 13 false = [[1, 14], [2, 8], [9, 11], [12, 14], [8, 9, 10], [10, 11, 12]] := rfl
  have hn0_13 : isNormCNF [[1, 14], [2, 8], [9, 11], [12, 14], [8, 9, 10], [10, 11, 12]] = true := rfl
  have hr1_13 : restrictCNF [[1, 14], [2, 8], [8, 9, 10], [9, 11, 13], [10, 11, 12], [12, 13, 14]] 13 true = [[1, 14], [2, 8], [8, 9, 10], [10, 11, 12]] := rfl
  have hn1_13 : isNormCNF [[1, 14], [2, 8], [8, 9, 10], [10, 11, 12]] = true := rfl
  have hr0_14 : restrictCNF [[1, 14], [2, 8], [8, 9, 10], [9, 11, 13], [10, 11, 12], [12, 13, 14]] 14 false = [[1], [2, 8], [12, 13], [8, 9, 10], [9, 11, 13], [10, 11, 12]] := rfl
  have hn0_14 : isNormCNF [[1], [2, 8], [12, 13], [8, 9, 10], [9, 11, 13], [10, 11, 12]] = true := rfl
  have hr1_14 : restrictCNF [[1, 14], [2, 8], [8, 9, 10], [9, 11, 13], [10, 11, 12], [12, 13, 14]] 14 true = [[2, 8], [8, 9, 10], [9, 11, 13], [10, 11, 12]] := rfl
  have hn1_14 : isNormCNF [[2, 8], [8, 9, 10], [9, 11, 13], [10, 11, 12]] = true := rfl
  cnf_first_gate (vs := [1, 2, 8, 9, 10, 11, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_W5_rim_p_472) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_W5_rim_p_450) (fg_km2_d2 hn hn1_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_W5_rim_p_472) (fg_km2_d2 hn hn1_1 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_W5_rim_p_450)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_397) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_475) (fg_km2_d2 hn hn1_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_397) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_448)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_408) (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_475) (fg_km2_d2 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_408) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_448)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_403) (fg_km1_d2 hn hn1_10 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_475) (fg_km2_d2 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_403) (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_448)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_469) (fg_km1_d2 hn hn1_11 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_475) (fg_km2_d2 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_469) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_448)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_439) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_475) (fg_km2_d2 hn hn1_1 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_439) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_448)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_446) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_475) (fg_km2_d2 hn hn1_1 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_446) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_448)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_428) (fg_km4 hn hn0_1 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_428) (fg_km2_d2 hn hn1_1 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_428) (fg_km1_d1 hn hr1_1 rfl (le_of_ble rfl) s_W5_rim_p_448)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_472) (fg_km4 hn hn0_2 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_397) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_450) (fg_km1_d1 hn hr1_2 rfl (le_of_ble rfl) s_W5_rim_p_450)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_472) (fg_km1_d2 hn hn1_9 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_472) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_450) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_450)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_403) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_472) (fg_km2_d2 hn hn1_2 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_403) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_450)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_472) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_472) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_450) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_450)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_472) (fg_km1_d2 hn hn1_12 hr0_2 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_472) (fg_km1_d2 hn hn0_12 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_450) (fg_km1_d2 hn hn1_12 hr1_2 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_450)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_472) (fg_km1_d2 hn hn1_13 hr0_2 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_472) (fg_km1_d2 hn hn0_13 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_450) (fg_km1_d2 hn hn1_13 hr1_2 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_450)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_428) (fg_km1_d2 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_472) (fg_km2_d2 hn hn1_2 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_428) (fg_km1_d2 hn hn1_14 hr1_2 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_450)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_397) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_397) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_408) (fg_km3 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_397)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_403) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_397) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_403) (fg_km4 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_403)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_397) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_397) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_469) (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_397)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_397) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_397) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_439) (fg_km3 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_397)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_397) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_397) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_446) (fg_km3 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_397)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_428) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_397) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_428) (fg_km4 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_428)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_403) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_408) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_403) (fg_km4 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_403)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_408) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_408) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_469) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_408)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_408) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_408) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_439) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_408)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_408) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_408) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_446) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_408)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_428) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_408) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_428) (fg_km4 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_428)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_403) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_403) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_469) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_403)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_403) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_403) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_439) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_403)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_403) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_403) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_446) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_403)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_403) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_403) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_428) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_403)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_439) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_469) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_439) (fg_km4 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_439)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_446) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_469) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_446) (fg_km4 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_446)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_428) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_469) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_428) (fg_km4 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_428)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_439) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_439) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_446) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_439)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_428) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_439) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_428) (fg_km4 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_428)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_428) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_446) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_428) (fg_km4 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_428)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_W5_rim_p_477 : FcLB (evalCNF [[1, 14], [2, 8], [8, 9, 10], [9, 11, 13], [10, 11, 12], [5, 12, 13, 14]]) 13 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_476

theorem s_W5_rim_p_478 : FcLB (evalCNF [[11, 12], [1, 6, 14], [12, 13, 14], [6, 9, 11, 13]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_354

theorem s_W5_rim_p_479 : FcLB (evalCNF [[8], [11, 12], [1, 6, 14], [12, 13, 14], [6, 9, 11, 13]]) 10 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_478

theorem s_W5_rim_p_480 : FcLB (evalCNF [[8, 9], [11, 12], [1, 6, 14], [12, 13, 14], [6, 9, 11, 13]]) 10 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_478

theorem s_W5_rim_p_481 : FcLB (evalCNF [[2, 8], [8, 9], [11, 12], [1, 6, 14], [12, 13, 14], [6, 9, 11, 13]]) 12 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W5_rim_p_479 s_W5_rim_p_480

theorem s_W5_rim_p_482 : FcLB (evalCNF [[2, 8], [8, 9], [11, 12], [1, 6, 14], [5, 12, 13, 14], [6, 9, 11, 13]]) 13 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_481

theorem s_W5_rim_p_483 : FcLB (evalCNF [[6, 14], [6, 11, 13], [10, 11, 12], [12, 13, 14]]) 8 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W5_rim_p_127 s_W5_rim_p_66

theorem s_W5_rim_p_484 : FcLB (evalCNF [[6, 14], [8, 10], [6, 11, 13], [10, 11, 12], [12, 13, 14]]) 9 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_483

theorem s_W5_rim_p_485 : FcLB (evalCNF [[2, 8], [6, 14], [8, 10], [6, 11, 13], [10, 11, 12], [12, 13, 14]]) 11 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W5_rim_p_97 s_W5_rim_p_484

theorem s_W5_rim_p_486 : FcLB (evalCNF [[2, 8], [6, 14], [8, 10], [6, 11, 13], [10, 11, 12], [5, 12, 13, 14]]) 12 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_485

theorem s_W5_rim_p_487 : FcLB (evalCNF [[2, 8], [8, 10], [1, 6, 14], [6, 11, 13], [10, 11, 12], [5, 12, 13, 14]]) 13 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_486

theorem s_W5_rim_p_488 : FcLB (evalCNF [[6, 14], [6, 9, 13], [12, 13, 14]]) 6 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_65

theorem s_W5_rim_p_489 : FcLB (evalCNF [[2], [6, 14], [6, 9, 13], [12, 13, 14]]) 7 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_488

theorem s_W5_rim_p_490 : FcLB (evalCNF [[2, 8], [6, 14], [6, 9, 13], [12, 13, 14]]) 8 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_489

theorem s_W5_rim_p_491 : FcLB (evalCNF [[9, 10], [10, 12], [12, 14]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_492 : FcLB (evalCNF [[6, 9], [6, 14], [9, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_493 : FcLB (evalCNF [[6, 9], [9, 10], [10, 12]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_494 : FcLB (evalCNF [[6, 9], [6, 14], [12, 14]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_495 : FcLB (evalCNF [[6], [9, 10]]) 2 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_388

theorem s_W5_rim_p_496 : FcLB (evalCNF [[6], [12], [9, 10]]) 3 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_495

theorem s_W5_rim_p_497 : FcLB (evalCNF [[6, 9]]) 1 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_387

theorem s_W5_rim_p_498 : FcLB (evalCNF [[10], [6, 9]]) 2 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_497

theorem s_W5_rim_p_499 : FcLB (evalCNF [[10], [14], [6, 9]]) 3 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_498

end FcKernel.Certs
