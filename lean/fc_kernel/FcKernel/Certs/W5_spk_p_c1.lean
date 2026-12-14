import FcKernel.CertHelpers
import FcKernel.Certs.W5_spk_p_c0

namespace FcKernel.Certs

theorem s_W5_spk_p_250 : FcLB (evalCNF [[8, 10]]) 1 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_92

theorem s_W5_spk_p_251 : FcLB (evalCNF [[12], [8, 10]]) 2 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_250

theorem s_W5_spk_p_252 : FcLB (evalCNF [[6], [12], [8, 10]]) 3 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_251

theorem s_W5_spk_p_253 : FcLB (evalCNF [[8], [12], [6, 14]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_20

theorem s_W5_spk_p_254 : FcLB (evalCNF [[12, 14]]) 1 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_18

theorem s_W5_spk_p_255 : FcLB (evalCNF [[6], [12, 14]]) 2 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_254

theorem s_W5_spk_p_256 : FcLB (evalCNF [[6], [10], [12, 14]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_255

theorem s_W5_spk_p_257 : FcLB (evalCNF [[6, 8], [6, 14], [8, 10], [10, 12], [12, 14]]) 7 :=
  have hn : isNormCNF [[6, 8], [6, 14], [8, 10], [10, 12], [12, 14]] = true := rfl
  have hr0_6 : restrictCNF [[6, 8], [6, 14], [8, 10], [10, 12], [12, 14]] 6 false = [[8], [14], [10, 12]] := rfl
  have hn0_6 : isNormCNF [[8], [14], [10, 12]] = true := rfl
  have hr1_6 : restrictCNF [[6, 8], [6, 14], [8, 10], [10, 12], [12, 14]] 6 true = [[8, 10], [10, 12], [12, 14]] := rfl
  have hn1_6 : isNormCNF [[8, 10], [10, 12], [12, 14]] = true := rfl
  have hr0_8 : restrictCNF [[6, 8], [6, 14], [8, 10], [10, 12], [12, 14]] 8 false = [[6], [10], [12, 14]] := rfl
  have hn0_8 : isNormCNF [[6], [10], [12, 14]] = true := rfl
  have hr1_8 : restrictCNF [[6, 8], [6, 14], [8, 10], [10, 12], [12, 14]] 8 true = [[6, 14], [10, 12], [12, 14]] := rfl
  have hn1_8 : isNormCNF [[6, 14], [10, 12], [12, 14]] = true := rfl
  have hr0_10 : restrictCNF [[6, 8], [6, 14], [8, 10], [10, 12], [12, 14]] 10 false = [[8], [12], [6, 14]] := rfl
  have hn0_10 : isNormCNF [[8], [12], [6, 14]] = true := rfl
  have hr1_10 : restrictCNF [[6, 8], [6, 14], [8, 10], [10, 12], [12, 14]] 10 true = [[6, 8], [6, 14], [12, 14]] := rfl
  have hn1_10 : isNormCNF [[6, 8], [6, 14], [12, 14]] = true := rfl
  have hr0_12 : restrictCNF [[6, 8], [6, 14], [8, 10], [10, 12], [12, 14]] 12 false = [[10], [14], [6, 8]] := rfl
  have hn0_12 : isNormCNF [[10], [14], [6, 8]] = true := rfl
  have hr1_12 : restrictCNF [[6, 8], [6, 14], [8, 10], [10, 12], [12, 14]] 12 true = [[6, 8], [6, 14], [8, 10]] := rfl
  have hn1_12 : isNormCNF [[6, 8], [6, 14], [8, 10]] = true := rfl
  have hr0_14 : restrictCNF [[6, 8], [6, 14], [8, 10], [10, 12], [12, 14]] 14 false = [[6], [12], [8, 10]] := rfl
  have hn0_14 : isNormCNF [[6], [12], [8, 10]] = true := rfl
  have hr1_14 : restrictCNF [[6, 8], [6, 14], [8, 10], [10, 12], [12, 14]] 14 true = [[6, 8], [8, 10], [10, 12]] := rfl
  cnf_first_gate (vs := [6, 8, 10, 12, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_249 rfl (le_of_ble rfl) s_W5_spk_p_245) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_242) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_245) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_245)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_253 rfl (le_of_ble rfl) s_W5_spk_p_244) (fg_km2_d2 hn hn0_6 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_244) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_245) (fg_km2_d2 hn hn1_6 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_244)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_249 rfl (le_of_ble rfl) s_W5_spk_p_245) (fg_km2_d2 hn hn0_6 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_246) (fg_km1_d2 hn hn0_12 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_245) (fg_km1_d2 hn hn1_12 hr1_6 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_245)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_252 rfl (le_of_ble rfl) s_W5_spk_p_243) (fg_km2_d2 hn hn0_6 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_243) (fg_km1_d2 hn hn0_14 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_245) (fg_km2_d2 hn hn1_6 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_243)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_253 rfl (le_of_ble rfl) s_W5_spk_p_244) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_244) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_242) (fg_km2_d2 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_244)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_256 rfl (le_of_ble rfl) s_W5_spk_p_242) (fg_km2_d2 hn hn0_8 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_246) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_242) (fg_km1_d2 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_242)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_252 rfl (le_of_ble rfl) s_W5_spk_p_243) (fg_km2_d2 hn hn0_8 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_243) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_242) (fg_km2_d2 hn hn1_8 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_243)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_253 rfl (le_of_ble rfl) s_W5_spk_p_244) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_246) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_244) (fg_km1_d2 hn hn1_12 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_244)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_252 rfl (le_of_ble rfl) s_W5_spk_p_243) (fg_km2_d2 hn hn0_10 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_243) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_244) (fg_km2_d2 hn hn1_10 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_243)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_252 rfl (le_of_ble rfl) s_W5_spk_p_243) (fg_km2_d2 hn hn0_12 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_243) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_246) (fg_km2_d2 hn hn1_12 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_243)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_W5_spk_p_258 : FcLB (evalCNF [[6, 8], [6, 14], [8, 10], [12, 14], [10, 11, 12]]) 8 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_257

theorem s_W5_spk_p_259 : FcLB (evalCNF [[6, 8], [6, 14], [8, 10], [10, 11, 12], [12, 13, 14]]) 9 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_258

theorem s_W5_spk_p_260 : FcLB (evalCNF [[6, 8], [6, 14], [8, 10], [0, 11, 13], [10, 11, 12], [12, 13, 14]]) 11 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W5_spk_p_241 s_W5_spk_p_259

theorem s_W5_spk_p_261 : FcLB (evalCNF [[6, 8], [6, 14], [8, 10], [0, 11, 13], [12, 13, 14], [4, 10, 11, 12]]) 12 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_260

theorem s_W5_spk_p_262 : FcLB (evalCNF [[11, 12]]) 1 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_90

theorem s_W5_spk_p_263 : FcLB (evalCNF [[11], [12]]) 1 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_94

theorem s_W5_spk_p_264 : FcLB (evalCNF [[13]]) 0 :=
  cnf_triv [[13]]

theorem s_W5_spk_p_265 : FcLB (evalCNF [[12], [13]]) 1 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_264

theorem s_W5_spk_p_266 : FcLB (evalCNF [[11, 12], [11, 13], [12, 13]]) 4 :=
  have hn : isNormCNF [[11, 12], [11, 13], [12, 13]] = true := rfl
  have hr0_11 : restrictCNF [[11, 12], [11, 13], [12, 13]] 11 false = [[12], [13]] := rfl
  have hn0_11 : isNormCNF [[12], [13]] = true := rfl
  have hr1_11 : restrictCNF [[11, 12], [11, 13], [12, 13]] 11 true = [[12, 13]] := rfl
  have hn1_11 : isNormCNF [[12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[11, 12], [11, 13], [12, 13]] 12 false = [[11], [13]] := rfl
  have hn0_12 : isNormCNF [[11], [13]] = true := rfl
  have hr1_12 : restrictCNF [[11, 12], [11, 13], [12, 13]] 12 true = [[11, 13]] := rfl
  have hn1_12 : isNormCNF [[11, 13]] = true := rfl
  have hr0_13 : restrictCNF [[11, 12], [11, 13], [12, 13]] 13 false = [[11], [12]] := rfl
  have hr1_13 : restrictCNF [[11, 12], [11, 13], [12, 13]] 13 true = [[11, 12]] := rfl
  cnf_first_gate (vs := [11, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_265) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_265) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_74) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_74)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_263) (fg_km2_d2 hn hn0_11 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_262) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_263) (fg_km2_d2 hn hn1_11 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_262)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_263) (fg_km2_d2 hn hn0_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_262) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_263) (fg_km2_d2 hn hn1_12 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_262)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩

theorem s_W5_spk_p_267 : FcLB (evalCNF [[11, 13], [12, 13], [10, 11, 12]]) 5 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_266

theorem s_W5_spk_p_268 : FcLB (evalCNF [[12, 13], [9, 11, 13], [10, 11, 12]]) 6 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_267

theorem s_W5_spk_p_269 : FcLB (evalCNF [[9, 11, 13], [10, 11, 12], [12, 13, 14]]) 7 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_268

theorem s_W5_spk_p_270 : FcLB (evalCNF [[6, 14], [9, 11, 13], [10, 11, 12], [12, 13, 14]]) 8 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_269

theorem s_W5_spk_p_271 : FcLB (evalCNF [[6, 14], [10, 11, 12], [12, 13, 14], [0, 9, 11, 13]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_270

theorem s_W5_spk_p_272 : FcLB (evalCNF [[6, 14], [12, 13, 14], [0, 9, 11, 13], [4, 10, 11, 12]]) 10 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_271

theorem s_W5_spk_p_273 : FcLB (evalCNF [[12, 13]]) 1 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_8

theorem s_W5_spk_p_274 : FcLB (evalCNF [[10], [12, 13]]) 2 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_273

theorem s_W5_spk_p_275 : FcLB (evalCNF [[9, 10], [12, 13]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_274

theorem s_W5_spk_p_276 : FcLB (evalCNF [[9, 10], [10, 12]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_W5_spk_p_277 : FcLB (evalCNF [[9, 10], [10, 11, 12]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_276

theorem s_W5_spk_p_278 : FcLB (evalCNF [[11, 12], [12, 13]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_W5_spk_p_279 : FcLB (evalCNF [[9], [11, 12], [12, 13]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_278

theorem s_W5_spk_p_280 : FcLB (evalCNF [[10], [11, 13], [12, 13]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_77

theorem s_W5_spk_p_281 : FcLB (evalCNF [[9, 10], [9, 11]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_W5_spk_p_282 : FcLB (evalCNF [[12], [9, 10], [9, 11]]) 3 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_281

theorem s_W5_spk_p_283 : FcLB (evalCNF [[9, 10], [9, 13], [10, 12], [12, 13]]) 3 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_W5_spk_p_284 : FcLB (evalCNF [[9, 10], [12, 13], [9, 11, 13], [10, 11, 12]]) 6 :=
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
  cnf_first_gate (vs := [9, 10, 11, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_280) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_280) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_80) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_80)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_280) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_280) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_80) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_80)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_280) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_280) (fg_km1_d2 hn hn0_12 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_80) (fg_km1_d2 hn hn1_12 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_80)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_280) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_280) (fg_km1_d2 hn hn0_13 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_80) (fg_km1_d2 hn hn1_13 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_80)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_279) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_279) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_78) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_78)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_279) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_279) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_78) (fg_km1_d2 hn hn1_12 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_78)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_279) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_279) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_78) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_78)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_283) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_283) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_275) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_275)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_282) (fg_km2_d2 hn hn0_11 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_277) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_282) (fg_km2_d2 hn hn1_11 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_277)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_282) (fg_km2_d2 hn hn0_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_277) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_282) (fg_km2_d2 hn hn1_12 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_277)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_W5_spk_p_285 : FcLB (evalCNF [[10, 11]]) 1 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_90

theorem s_W5_spk_p_286 : FcLB (evalCNF [[9, 10]]) 1 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_13

theorem s_W5_spk_p_287 : FcLB (evalCNF [[10], [11]]) 1 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_94

theorem s_W5_spk_p_288 : FcLB (evalCNF [[9]]) 0 :=
  cnf_triv [[9]]

theorem s_W5_spk_p_289 : FcLB (evalCNF [[9], [10]]) 1 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_288

theorem s_W5_spk_p_290 : FcLB (evalCNF [[9, 10], [9, 11], [10, 11]]) 4 :=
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
  cnf_first_gate (vs := [9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_287) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_287) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_285) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_285)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_287) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_287) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_285) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_285)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_289) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_286) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_289) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_286)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩

theorem s_W5_spk_p_291 : FcLB (evalCNF [[9, 10], [9, 11], [10, 11, 12]]) 5 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_290

theorem s_W5_spk_p_292 : FcLB (evalCNF [[9, 10], [9, 11, 13], [10, 11, 12]]) 6 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_291

theorem s_W5_spk_p_293 : FcLB (evalCNF [[9, 10], [9, 11, 13], [10, 11, 12], [12, 13, 14]]) 8 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W5_spk_p_284 s_W5_spk_p_292

theorem s_W5_spk_p_294 : FcLB (evalCNF [[9, 10], [9, 11, 13], [12, 13, 14], [4, 10, 11, 12]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_293

theorem s_W5_spk_p_295 : FcLB (evalCNF [[9, 10], [12, 13, 14], [0, 9, 11, 13], [4, 10, 11, 12]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_294

theorem s_W5_spk_p_296 : FcLB (evalCNF [[6], [9, 10], [12, 13, 14], [0, 9, 11, 13], [4, 10, 11, 12]]) 11 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_295

theorem s_W5_spk_p_297 : FcLB (evalCNF [[6, 8], [6, 14], [0, 9, 13], [8, 9, 10], [12, 13, 14]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_71

theorem s_W5_spk_p_298 : FcLB (evalCNF [[6, 8], [6, 14], [8, 9, 10], [12, 13, 14], [0, 9, 11, 13]]) 11 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_297

theorem s_W5_spk_p_299 : FcLB (evalCNF [[10], [14], [6, 8]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_64

theorem s_W5_spk_p_300 : FcLB (evalCNF [[8], [12], [6, 14]]) 3 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_67

theorem s_W5_spk_p_301 : FcLB (evalCNF [[6, 8], [6, 14], [8, 10], [10, 12], [12, 14]]) 7 :=
  have hn : isNormCNF [[6, 8], [6, 14], [8, 10], [10, 12], [12, 14]] = true := rfl
  have hr0_6 : restrictCNF [[6, 8], [6, 14], [8, 10], [10, 12], [12, 14]] 6 false = [[8], [14], [10, 12]] := rfl
  have hn0_6 : isNormCNF [[8], [14], [10, 12]] = true := rfl
  have hr1_6 : restrictCNF [[6, 8], [6, 14], [8, 10], [10, 12], [12, 14]] 6 true = [[8, 10], [10, 12], [12, 14]] := rfl
  have hr0_8 : restrictCNF [[6, 8], [6, 14], [8, 10], [10, 12], [12, 14]] 8 false = [[6], [10], [12, 14]] := rfl
  have hn0_8 : isNormCNF [[6], [10], [12, 14]] = true := rfl
  have hr1_8 : restrictCNF [[6, 8], [6, 14], [8, 10], [10, 12], [12, 14]] 8 true = [[6, 14], [10, 12], [12, 14]] := rfl
  have hn1_8 : isNormCNF [[6, 14], [10, 12], [12, 14]] = true := rfl
  have hr0_10 : restrictCNF [[6, 8], [6, 14], [8, 10], [10, 12], [12, 14]] 10 false = [[8], [12], [6, 14]] := rfl
  have hn0_10 : isNormCNF [[8], [12], [6, 14]] = true := rfl
  have hr1_10 : restrictCNF [[6, 8], [6, 14], [8, 10], [10, 12], [12, 14]] 10 true = [[6, 8], [6, 14], [12, 14]] := rfl
  have hn1_10 : isNormCNF [[6, 8], [6, 14], [12, 14]] = true := rfl
  have hr0_12 : restrictCNF [[6, 8], [6, 14], [8, 10], [10, 12], [12, 14]] 12 false = [[10], [14], [6, 8]] := rfl
  have hn0_12 : isNormCNF [[10], [14], [6, 8]] = true := rfl
  have hr1_12 : restrictCNF [[6, 8], [6, 14], [8, 10], [10, 12], [12, 14]] 12 true = [[6, 8], [6, 14], [8, 10]] := rfl
  have hn1_12 : isNormCNF [[6, 8], [6, 14], [8, 10]] = true := rfl
  have hr0_14 : restrictCNF [[6, 8], [6, 14], [8, 10], [10, 12], [12, 14]] 14 false = [[6], [12], [8, 10]] := rfl
  have hn0_14 : isNormCNF [[6], [12], [8, 10]] = true := rfl
  have hr1_14 : restrictCNF [[6, 8], [6, 14], [8, 10], [10, 12], [12, 14]] 14 true = [[6, 8], [8, 10], [10, 12]] := rfl
  have hn1_14 : isNormCNF [[6, 8], [8, 10], [10, 12]] = true := rfl
  cnf_first_gate (vs := [6, 8, 10, 12, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_206 rfl (le_of_ble rfl) s_W5_spk_p_204) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_202) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_204) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_204)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_206 rfl (le_of_ble rfl) s_W5_spk_p_204) (fg_km2_d2 hn hn0_6 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_205) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_204) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_204)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_206 rfl (le_of_ble rfl) s_W5_spk_p_204) (fg_km2_d2 hn hn0_6 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_246) (fg_km1_d2 hn hn0_12 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_204) (fg_km1_d2 hn hn1_12 hr1_6 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_204)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_206 rfl (le_of_ble rfl) s_W5_spk_p_204) (fg_km2_d2 hn hn0_6 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_201) (fg_km1_d2 hn hn0_14 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_204) (fg_km1_d2 hn hn1_14 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_204)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_209 rfl (le_of_ble rfl) s_W5_spk_p_202) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_205) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_202) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_202)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_299 rfl (le_of_ble rfl) s_W5_spk_p_246) (fg_km2_d2 hn hn0_8 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_246) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_202) (fg_km2_d2 hn hn1_8 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_246)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_209 rfl (le_of_ble rfl) s_W5_spk_p_202) (fg_km2_d2 hn hn0_8 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_201) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_202) (fg_km1_d2 hn hn1_14 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_202)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_299 rfl (le_of_ble rfl) s_W5_spk_p_246) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_246) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_205) (fg_km2_d2 hn hn1_10 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_246)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_300 rfl (le_of_ble rfl) s_W5_spk_p_205) (fg_km2_d2 hn hn0_10 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_201) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_205) (fg_km1_d2 hn hn1_14 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_205)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_299 rfl (le_of_ble rfl) s_W5_spk_p_246) (fg_km2_d2 hn hn0_12 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_201) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_246) (fg_km1_d2 hn hn1_14 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_246)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_W5_spk_p_302 : FcLB (evalCNF [[6, 8], [6, 14], [8, 10], [10, 12], [12, 13, 14]]) 8 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_301

theorem s_W5_spk_p_303 : FcLB (evalCNF [[6, 8], [6, 14], [10, 12], [8, 9, 10], [12, 13, 14]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_302

theorem s_W5_spk_p_304 : FcLB (evalCNF [[6, 8], [6, 14], [4, 10, 12], [8, 9, 10], [12, 13, 14]]) 10 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_303

theorem s_W5_spk_p_305 : FcLB (evalCNF [[6, 8], [6, 14], [8, 9, 10], [12, 13, 14], [4, 10, 11, 12]]) 11 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_304

theorem s_W5_spk_p_306 : FcLB (evalCNF [[12], [9, 10]]) 2 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_93

theorem s_W5_spk_p_307 : FcLB (evalCNF [[9, 10], [12, 13]]) 3 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_306

theorem s_W5_spk_p_308 : FcLB (evalCNF [[9, 10], [10, 11]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_W5_spk_p_309 : FcLB (evalCNF [[9, 10], [10, 11, 12]]) 3 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_308

theorem s_W5_spk_p_310 : FcLB (evalCNF [[9, 10], [9, 11]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_W5_spk_p_311 : FcLB (evalCNF [[9, 10], [9, 11, 13]]) 3 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_310

theorem s_W5_spk_p_312 : FcLB (evalCNF [[10, 12], [12, 13]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_W5_spk_p_313 : FcLB (evalCNF [[12, 13], [10, 11, 12]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_312

theorem s_W5_spk_p_314 : FcLB (evalCNF [[12], [9, 10], [9, 11]]) 3 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_310

theorem s_W5_spk_p_315 : FcLB (evalCNF [[9, 10], [9, 13], [10, 12], [12, 13]]) 3 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_W5_spk_p_316 : FcLB (evalCNF [[9, 10], [12, 13], [9, 11, 13], [10, 11, 12]]) 6 :=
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
  cnf_first_gate (vs := [9, 10, 11, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_84) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_84) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_313) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_313)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_84) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_84) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_313) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_313)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_87) (fg_km2_d2 hn hn0_9 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_311) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_87) (fg_km2_d2 hn hn1_9 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_311)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_314) (fg_km2_d2 hn hn0_9 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_309) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_314) (fg_km2_d2 hn hn1_9 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_309)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_315) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_307) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_315) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_307)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_87) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_311) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_87) (fg_km2_d2 hn hn1_10 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_311)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_314) (fg_km2_d2 hn hn0_10 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_309) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_314) (fg_km2_d2 hn hn1_10 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_309)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_87) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_311) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_87) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_311)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_314) (fg_km2_d2 hn hn0_11 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_309) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_314) (fg_km2_d2 hn hn1_11 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_309)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_314) (fg_km2_d2 hn hn0_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_309) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_314) (fg_km2_d2 hn hn1_12 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_309)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_W5_spk_p_317 : FcLB (evalCNF [[12, 13], [8, 9, 10], [9, 11, 13], [10, 11, 12]]) 8 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W5_spk_p_316 s_W5_spk_p_268

theorem s_W5_spk_p_318 : FcLB (evalCNF [[12, 13], [8, 9, 10], [9, 11, 13], [4, 10, 11, 12]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_317

theorem s_W5_spk_p_319 : FcLB (evalCNF [[12, 13], [8, 9, 10], [0, 9, 11, 13], [4, 10, 11, 12]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_318

theorem s_W5_spk_p_320 : FcLB (evalCNF [[6], [12, 13], [8, 9, 10], [0, 9, 11, 13], [4, 10, 11, 12]]) 11 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_319

theorem s_W5_spk_p_321 : FcLB (evalCNF [[9, 10], [9, 11], [4, 10, 11]]) 5 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_290

theorem s_W5_spk_p_322 : FcLB (evalCNF [[9, 10], [0, 9, 11], [4, 10, 11]]) 6 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_321

theorem s_W5_spk_p_323 : FcLB (evalCNF [[0, 9, 11], [4, 10, 11], [8, 9, 10]]) 7 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_322

theorem s_W5_spk_p_324 : FcLB (evalCNF [[6, 8], [0, 9, 11], [4, 10, 11], [8, 9, 10]]) 8 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_323

theorem s_W5_spk_p_325 : FcLB (evalCNF [[6, 8], [4, 10, 11], [8, 9, 10], [0, 9, 11, 13]]) 9 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_324

theorem s_W5_spk_p_326 : FcLB (evalCNF [[6, 8], [8, 9, 10], [0, 9, 11, 13], [4, 10, 11, 12]]) 10 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_325

theorem s_W5_spk_p_327 : FcLB (evalCNF [[9, 13], [10, 12], [12, 13], [8, 9, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_328 : FcLB (evalCNF [[9, 13], [10, 12], [8, 9, 10], [12, 13, 14]]) 7 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W5_spk_p_327 s_W5_spk_p_35

theorem s_W5_spk_p_329 : FcLB (evalCNF [[6, 8], [9, 13], [8, 9, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_330 : FcLB (evalCNF [[6, 8], [10, 12], [8, 9, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_331 : FcLB (evalCNF [[6, 8], [9, 13]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_44

theorem s_W5_spk_p_332 : FcLB (evalCNF [[10], [6, 8], [9, 13]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_331

theorem s_W5_spk_p_333 : FcLB (evalCNF [[8], [10, 12]]) 2 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_9

theorem s_W5_spk_p_334 : FcLB (evalCNF [[6, 8], [10, 12]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_333

theorem s_W5_spk_p_335 : FcLB (evalCNF [[9], [6, 8], [10, 12]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_334

theorem s_W5_spk_p_336 : FcLB (evalCNF [[9], [10], [6, 8]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_38

theorem s_W5_spk_p_337 : FcLB (evalCNF [[6, 8], [9, 13], [10, 12], [8, 9, 10]]) 7 :=
  cnf_f1_pair_cc (v1 := 12) (v2 := 13) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_W5_spk_p_329 s_W5_spk_p_330 s_W5_spk_p_332 s_W5_spk_p_335 s_W5_spk_p_336

theorem s_W5_spk_p_338 : FcLB (evalCNF [[6, 8], [6, 14], [9, 13], [13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_339 : FcLB (evalCNF [[10], [6, 8], [6, 14], [9, 13], [13, 14]]) 6 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_338

theorem s_W5_spk_p_340 : FcLB (evalCNF [[6, 8], [6, 14], [8, 10], [10, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_341 : FcLB (evalCNF [[13], [6, 8], [6, 14], [8, 10], [10, 12]]) 6 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_340

theorem s_W5_spk_p_342 : FcLB (evalCNF [[6, 14], [10, 12], [12, 13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_343 : FcLB (evalCNF [[6, 14], [10, 12]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_20

theorem s_W5_spk_p_344 : FcLB (evalCNF [[13], [6, 14], [10, 12]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_343

theorem s_W5_spk_p_345 : FcLB (evalCNF [[12], [9, 13]]) 2 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_14

theorem s_W5_spk_p_346 : FcLB (evalCNF [[9, 13], [10, 12]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_345

theorem s_W5_spk_p_347 : FcLB (evalCNF [[14], [9, 13], [10, 12]]) 4 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_346

theorem s_W5_spk_p_348 : FcLB (evalCNF [[13], [14], [10, 12]]) 3 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_10

theorem s_W5_spk_p_349 : FcLB (evalCNF [[6, 14], [9, 13], [10, 12], [12, 13, 14]]) 7 :=
  cnf_f1_pair_cc (v1 := 9) (v2 := 6) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_W5_spk_p_342 s_W5_spk_p_2 s_W5_spk_p_344 s_W5_spk_p_347 s_W5_spk_p_348

theorem s_W5_spk_p_350 : FcLB (evalCNF [[6, 8], [6, 14], [9, 13], [10, 12], [8, 9, 10], [12, 13, 14]]) 9 :=
  have hn : isNormCNF [[6, 8], [6, 14], [9, 13], [10, 12], [8, 9, 10], [12, 13, 14]] = true := rfl
  have hr0_6 : restrictCNF [[6, 8], [6, 14], [9, 13], [10, 12], [8, 9, 10], [12, 13, 14]] 6 false = [[8], [14], [9, 13], [10, 12]] := rfl
  have hn0_6 : isNormCNF [[8], [14], [9, 13], [10, 12]] = true := rfl
  have hr1_6 : restrictCNF [[6, 8], [6, 14], [9, 13], [10, 12], [8, 9, 10], [12, 13, 14]] 6 true = [[9, 13], [10, 12], [8, 9, 10], [12, 13, 14]] := rfl
  have hn1_6 : isNormCNF [[9, 13], [10, 12], [8, 9, 10], [12, 13, 14]] = true := rfl
  have hr0_8 : restrictCNF [[6, 8], [6, 14], [9, 13], [10, 12], [8, 9, 10], [12, 13, 14]] 8 false = [[6], [9, 10], [9, 13], [10, 12], [12, 13, 14]] := rfl
  have hn0_8 : isNormCNF [[6], [9, 10], [9, 13], [10, 12], [12, 13, 14]] = true := rfl
  have hr1_8 : restrictCNF [[6, 8], [6, 14], [9, 13], [10, 12], [8, 9, 10], [12, 13, 14]] 8 true = [[6, 14], [9, 13], [10, 12], [12, 13, 14]] := rfl
  have hn1_8 : isNormCNF [[6, 14], [9, 13], [10, 12], [12, 13, 14]] = true := rfl
  have hr0_9 : restrictCNF [[6, 8], [6, 14], [9, 13], [10, 12], [8, 9, 10], [12, 13, 14]] 9 false = [[13], [6, 8], [6, 14], [8, 10], [10, 12]] := rfl
  have hn0_9 : isNormCNF [[13], [6, 8], [6, 14], [8, 10], [10, 12]] = true := rfl
  have hr1_9 : restrictCNF [[6, 8], [6, 14], [9, 13], [10, 12], [8, 9, 10], [12, 13, 14]] 9 true = [[6, 8], [6, 14], [10, 12], [12, 13, 14]] := rfl
  have hn1_9 : isNormCNF [[6, 8], [6, 14], [10, 12], [12, 13, 14]] = true := rfl
  have hr0_10 : restrictCNF [[6, 8], [6, 14], [9, 13], [10, 12], [8, 9, 10], [12, 13, 14]] 10 false = [[12], [6, 8], [6, 14], [8, 9], [9, 13]] := rfl
  have hr1_10 : restrictCNF [[6, 8], [6, 14], [9, 13], [10, 12], [8, 9, 10], [12, 13, 14]] 10 true = [[6, 8], [6, 14], [9, 13], [12, 13, 14]] := rfl
  have hr0_12 : restrictCNF [[6, 8], [6, 14], [9, 13], [10, 12], [8, 9, 10], [12, 13, 14]] 12 false = [[10], [6, 8], [6, 14], [9, 13], [13, 14]] := rfl
  have hn0_12 : isNormCNF [[10], [6, 8], [6, 14], [9, 13], [13, 14]] = true := rfl
  have hr1_12 : restrictCNF [[6, 8], [6, 14], [9, 13], [10, 12], [8, 9, 10], [12, 13, 14]] 12 true = [[6, 8], [6, 14], [9, 13], [8, 9, 10]] := rfl
  have hn1_12 : isNormCNF [[6, 8], [6, 14], [9, 13], [8, 9, 10]] = true := rfl
  have hr0_13 : restrictCNF [[6, 8], [6, 14], [9, 13], [10, 12], [8, 9, 10], [12, 13, 14]] 13 false = [[9], [6, 8], [6, 14], [10, 12], [12, 14]] := rfl
  have hn0_13 : isNormCNF [[9], [6, 8], [6, 14], [10, 12], [12, 14]] = true := rfl
  have hr1_13 : restrictCNF [[6, 8], [6, 14], [9, 13], [10, 12], [8, 9, 10], [12, 13, 14]] 13 true = [[6, 8], [6, 14], [10, 12], [8, 9, 10]] := rfl
  have hn1_13 : isNormCNF [[6, 8], [6, 14], [10, 12], [8, 9, 10]] = true := rfl
  have hr0_14 : restrictCNF [[6, 8], [6, 14], [9, 13], [10, 12], [8, 9, 10], [12, 13, 14]] 14 false = [[6], [9, 13], [10, 12], [12, 13], [8, 9, 10]] := rfl
  have hn0_14 : isNormCNF [[6], [9, 13], [10, 12], [12, 13], [8, 9, 10]] = true := rfl
  have hr1_14 : restrictCNF [[6, 8], [6, 14], [9, 13], [10, 12], [8, 9, 10], [12, 13, 14]] 14 true = [[6, 8], [9, 13], [10, 12], [8, 9, 10]] := rfl
  have hn1_14 : isNormCNF [[6, 8], [9, 13], [10, 12], [8, 9, 10]] = true := rfl
  cnf_first_gate (vs := [6, 8, 9, 10, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_29) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_349) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_328) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_328)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_341) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_0) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_328) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_328)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_25) (fg_km2_d2 hn hn0_6 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_4) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_25) (fg_km2_d2 hn hn1_6 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_4)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_339) (fg_km2_d2 hn hn0_6 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_23) (fg_km1_d2 hn hn0_12 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_328) (fg_km1_d2 hn hn1_12 hr1_6 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_328)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_33) (fg_km2_d2 hn hn0_6 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_5) (fg_km1_d2 hn hn0_13 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_328) (fg_km1_d2 hn hn1_13 hr1_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_328)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_48) (fg_km2_d2 hn hn0_6 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_337) (fg_km1_d2 hn hn0_14 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_328) (fg_km1_d2 hn hn1_14 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_328)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_341) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_0) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_341) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_0)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_25) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_4) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_25) (fg_km2_d2 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_4)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_339) (fg_km2_d2 hn hn0_8 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_23) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_339) (fg_km2_d2 hn hn1_8 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_23)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_33) (fg_km2_d2 hn hn0_8 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_5) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_33) (fg_km2_d2 hn hn1_8 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_5)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_48) (fg_km2_d2 hn hn0_8 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_337) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_48) (fg_km2_d2 hn hn1_8 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_337)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_25) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_4) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_25) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_4)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_339) (fg_km2_d2 hn hn0_9 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_23) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_339) (fg_km2_d2 hn hn1_9 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_23)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_33) (fg_km2_d2 hn hn0_9 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_5) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_33) (fg_km2_d2 hn hn1_9 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_5)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_341) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_341) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_0) (fg_km1_d2 hn hn1_14 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_0)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_25) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_25) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_4) (fg_km1_d2 hn hn1_12 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_4)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_25) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_25) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_4) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_4)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_25) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_25) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_4) (fg_km1_d2 hn hn1_14 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_4)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_33) (fg_km2_d2 hn hn0_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_5) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_33) (fg_km2_d2 hn hn1_12 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_5)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_339) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_339) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_23) (fg_km1_d2 hn hn1_14 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_23)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_33) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_33) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_5) (fg_km1_d2 hn hn1_14 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_5)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_W5_spk_p_351 : FcLB (evalCNF [[6, 8], [6, 14], [8, 10], [10, 12], [12, 14]]) 7 :=
  have hn : isNormCNF [[6, 8], [6, 14], [8, 10], [10, 12], [12, 14]] = true := rfl
  have hr0_6 : restrictCNF [[6, 8], [6, 14], [8, 10], [10, 12], [12, 14]] 6 false = [[8], [14], [10, 12]] := rfl
  have hn0_6 : isNormCNF [[8], [14], [10, 12]] = true := rfl
  have hr1_6 : restrictCNF [[6, 8], [6, 14], [8, 10], [10, 12], [12, 14]] 6 true = [[8, 10], [10, 12], [12, 14]] := rfl
  have hr0_8 : restrictCNF [[6, 8], [6, 14], [8, 10], [10, 12], [12, 14]] 8 false = [[6], [10], [12, 14]] := rfl
  have hn0_8 : isNormCNF [[6], [10], [12, 14]] = true := rfl
  have hr1_8 : restrictCNF [[6, 8], [6, 14], [8, 10], [10, 12], [12, 14]] 8 true = [[6, 14], [10, 12], [12, 14]] := rfl
  have hn1_8 : isNormCNF [[6, 14], [10, 12], [12, 14]] = true := rfl
  have hr0_10 : restrictCNF [[6, 8], [6, 14], [8, 10], [10, 12], [12, 14]] 10 false = [[8], [12], [6, 14]] := rfl
  have hn0_10 : isNormCNF [[8], [12], [6, 14]] = true := rfl
  have hr1_10 : restrictCNF [[6, 8], [6, 14], [8, 10], [10, 12], [12, 14]] 10 true = [[6, 8], [6, 14], [12, 14]] := rfl
  have hn1_10 : isNormCNF [[6, 8], [6, 14], [12, 14]] = true := rfl
  have hr0_12 : restrictCNF [[6, 8], [6, 14], [8, 10], [10, 12], [12, 14]] 12 false = [[10], [14], [6, 8]] := rfl
  have hn0_12 : isNormCNF [[10], [14], [6, 8]] = true := rfl
  have hr1_12 : restrictCNF [[6, 8], [6, 14], [8, 10], [10, 12], [12, 14]] 12 true = [[6, 8], [6, 14], [8, 10]] := rfl
  have hn1_12 : isNormCNF [[6, 8], [6, 14], [8, 10]] = true := rfl
  have hr0_14 : restrictCNF [[6, 8], [6, 14], [8, 10], [10, 12], [12, 14]] 14 false = [[6], [12], [8, 10]] := rfl
  have hn0_14 : isNormCNF [[6], [12], [8, 10]] = true := rfl
  have hr1_14 : restrictCNF [[6, 8], [6, 14], [8, 10], [10, 12], [12, 14]] 14 true = [[6, 8], [8, 10], [10, 12]] := rfl
  have hn1_14 : isNormCNF [[6, 8], [8, 10], [10, 12]] = true := rfl
  cnf_first_gate (vs := [6, 8, 10, 12, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_249 rfl (le_of_ble rfl) s_W5_spk_p_245) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_242) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_245) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_245)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_249 rfl (le_of_ble rfl) s_W5_spk_p_245) (fg_km2_d2 hn hn0_6 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_205) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_245) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_245)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_249 rfl (le_of_ble rfl) s_W5_spk_p_245) (fg_km2_d2 hn hn0_6 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_246) (fg_km1_d2 hn hn0_12 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_245) (fg_km1_d2 hn hn1_12 hr1_6 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_245)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_249 rfl (le_of_ble rfl) s_W5_spk_p_245) (fg_km2_d2 hn hn0_6 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_243) (fg_km1_d2 hn hn0_14 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_245) (fg_km1_d2 hn hn1_14 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_245)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_300 rfl (le_of_ble rfl) s_W5_spk_p_205) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_205) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_242) (fg_km2_d2 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_205)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_299 rfl (le_of_ble rfl) s_W5_spk_p_246) (fg_km2_d2 hn hn0_8 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_246) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_242) (fg_km2_d2 hn hn1_8 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_246)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_252 rfl (le_of_ble rfl) s_W5_spk_p_243) (fg_km2_d2 hn hn0_8 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_243) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_242) (fg_km2_d2 hn hn1_8 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_243)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_300 rfl (le_of_ble rfl) s_W5_spk_p_205) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_246) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_205) (fg_km1_d2 hn hn1_12 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_205)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_300 rfl (le_of_ble rfl) s_W5_spk_p_205) (fg_km2_d2 hn hn0_10 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_243) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_205) (fg_km1_d2 hn hn1_14 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_205)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_252 rfl (le_of_ble rfl) s_W5_spk_p_243) (fg_km2_d2 hn hn0_12 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_243) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_246) (fg_km2_d2 hn hn1_12 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_243)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_W5_spk_p_352 : FcLB (evalCNF [[6, 8], [6, 14], [10, 12], [12, 14], [8, 9, 10]]) 8 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_351

theorem s_W5_spk_p_353 : FcLB (evalCNF [[6, 8], [6, 14], [10, 12], [8, 9, 10], [12, 13, 14]]) 9 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_352

theorem s_W5_spk_p_354 : FcLB (evalCNF [[6, 8], [6, 14], [10, 12], [0, 9, 13], [8, 9, 10], [12, 13, 14]]) 11 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W5_spk_p_350 s_W5_spk_p_353

theorem s_W5_spk_p_355 : FcLB (evalCNF [[6, 8], [6, 14], [8, 9, 10], [10, 11, 12], [12, 13, 14], [0, 9, 11, 13]]) 12 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_354

theorem s_W5_spk_p_356 : FcLB (evalCNF [[9, 13], [10, 12], [8, 9, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_357 : FcLB (evalCNF [[9, 13], [10, 12], [8, 9, 10], [12, 13, 14]]) 7 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W5_spk_p_47 s_W5_spk_p_356

theorem s_W5_spk_p_358 : FcLB (evalCNF [[6, 8], [10, 12]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_248

theorem s_W5_spk_p_359 : FcLB (evalCNF [[9], [6, 8], [10, 12]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_358

theorem s_W5_spk_p_360 : FcLB (evalCNF [[8], [9, 13]]) 2 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_59

theorem s_W5_spk_p_361 : FcLB (evalCNF [[6, 8], [9, 13]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_360

theorem s_W5_spk_p_362 : FcLB (evalCNF [[10], [6, 8], [9, 13]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_361

theorem s_W5_spk_p_363 : FcLB (evalCNF [[9], [10], [6, 8]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_210

theorem s_W5_spk_p_364 : FcLB (evalCNF [[6, 8], [9, 13], [10, 12], [8, 9, 10]]) 7 :=
  cnf_f1_pair_cc (v1 := 13) (v2 := 12) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_W5_spk_p_330 s_W5_spk_p_329 s_W5_spk_p_359 s_W5_spk_p_362 s_W5_spk_p_363

theorem s_W5_spk_p_365 : FcLB (evalCNF [[6], [9, 13], [10, 12], [12, 13], [8, 9, 10]]) 6 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_327

theorem s_W5_spk_p_366 : FcLB (evalCNF [[6, 8], [6, 14], [8, 9], [9, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_367 : FcLB (evalCNF [[12], [6, 8], [6, 14], [8, 9], [9, 13]]) 6 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_366

theorem s_W5_spk_p_368 : FcLB (evalCNF [[6, 14], [9, 13], [12, 13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_369 : FcLB (evalCNF [[9, 13], [10, 12], [12, 13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_370 : FcLB (evalCNF [[6, 14], [9, 13]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_136

theorem s_W5_spk_p_371 : FcLB (evalCNF [[12], [6, 14], [9, 13]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_370

theorem s_W5_spk_p_372 : FcLB (evalCNF [[13], [10, 12]]) 2 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_247

theorem s_W5_spk_p_373 : FcLB (evalCNF [[9, 13], [10, 12]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_372

theorem s_W5_spk_p_374 : FcLB (evalCNF [[14], [9, 13], [10, 12]]) 4 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_373

theorem s_W5_spk_p_375 : FcLB (evalCNF [[12], [14], [9, 13]]) 3 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_60

theorem s_W5_spk_p_376 : FcLB (evalCNF [[6, 14], [9, 13], [10, 12], [12, 13, 14]]) 7 :=
  cnf_f1_pair_cc (v1 := 10) (v2 := 6) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_W5_spk_p_368 s_W5_spk_p_369 s_W5_spk_p_371 s_W5_spk_p_374 s_W5_spk_p_375

theorem s_W5_spk_p_377 : FcLB (evalCNF [[6], [9, 10], [9, 13], [10, 12], [12, 13, 14]]) 6 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1

theorem s_W5_spk_p_378 : FcLB (evalCNF [[6, 8], [6, 14], [9, 13], [10, 12], [8, 9, 10], [12, 13, 14]]) 9 :=
  have hn : isNormCNF [[6, 8], [6, 14], [9, 13], [10, 12], [8, 9, 10], [12, 13, 14]] = true := rfl
  have hr0_6 : restrictCNF [[6, 8], [6, 14], [9, 13], [10, 12], [8, 9, 10], [12, 13, 14]] 6 false = [[8], [14], [9, 13], [10, 12]] := rfl
  have hn0_6 : isNormCNF [[8], [14], [9, 13], [10, 12]] = true := rfl
  have hr1_6 : restrictCNF [[6, 8], [6, 14], [9, 13], [10, 12], [8, 9, 10], [12, 13, 14]] 6 true = [[9, 13], [10, 12], [8, 9, 10], [12, 13, 14]] := rfl
  have hn1_6 : isNormCNF [[9, 13], [10, 12], [8, 9, 10], [12, 13, 14]] = true := rfl
  have hr0_8 : restrictCNF [[6, 8], [6, 14], [9, 13], [10, 12], [8, 9, 10], [12, 13, 14]] 8 false = [[6], [9, 10], [9, 13], [10, 12], [12, 13, 14]] := rfl
  have hn0_8 : isNormCNF [[6], [9, 10], [9, 13], [10, 12], [12, 13, 14]] = true := rfl
  have hr1_8 : restrictCNF [[6, 8], [6, 14], [9, 13], [10, 12], [8, 9, 10], [12, 13, 14]] 8 true = [[6, 14], [9, 13], [10, 12], [12, 13, 14]] := rfl
  have hn1_8 : isNormCNF [[6, 14], [9, 13], [10, 12], [12, 13, 14]] = true := rfl
  have hr0_9 : restrictCNF [[6, 8], [6, 14], [9, 13], [10, 12], [8, 9, 10], [12, 13, 14]] 9 false = [[13], [6, 8], [6, 14], [8, 10], [10, 12]] := rfl
  have hr1_9 : restrictCNF [[6, 8], [6, 14], [9, 13], [10, 12], [8, 9, 10], [12, 13, 14]] 9 true = [[6, 8], [6, 14], [10, 12], [12, 13, 14]] := rfl
  have hr0_10 : restrictCNF [[6, 8], [6, 14], [9, 13], [10, 12], [8, 9, 10], [12, 13, 14]] 10 false = [[12], [6, 8], [6, 14], [8, 9], [9, 13]] := rfl
  have hn0_10 : isNormCNF [[12], [6, 8], [6, 14], [8, 9], [9, 13]] = true := rfl
  have hr1_10 : restrictCNF [[6, 8], [6, 14], [9, 13], [10, 12], [8, 9, 10], [12, 13, 14]] 10 true = [[6, 8], [6, 14], [9, 13], [12, 13, 14]] := rfl
  have hn1_10 : isNormCNF [[6, 8], [6, 14], [9, 13], [12, 13, 14]] = true := rfl
  have hr0_12 : restrictCNF [[6, 8], [6, 14], [9, 13], [10, 12], [8, 9, 10], [12, 13, 14]] 12 false = [[10], [6, 8], [6, 14], [9, 13], [13, 14]] := rfl
  have hn0_12 : isNormCNF [[10], [6, 8], [6, 14], [9, 13], [13, 14]] = true := rfl
  have hr1_12 : restrictCNF [[6, 8], [6, 14], [9, 13], [10, 12], [8, 9, 10], [12, 13, 14]] 12 true = [[6, 8], [6, 14], [9, 13], [8, 9, 10]] := rfl
  have hn1_12 : isNormCNF [[6, 8], [6, 14], [9, 13], [8, 9, 10]] = true := rfl
  have hr0_13 : restrictCNF [[6, 8], [6, 14], [9, 13], [10, 12], [8, 9, 10], [12, 13, 14]] 13 false = [[9], [6, 8], [6, 14], [10, 12], [12, 14]] := rfl
  have hn0_13 : isNormCNF [[9], [6, 8], [6, 14], [10, 12], [12, 14]] = true := rfl
  have hr1_13 : restrictCNF [[6, 8], [6, 14], [9, 13], [10, 12], [8, 9, 10], [12, 13, 14]] 13 true = [[6, 8], [6, 14], [10, 12], [8, 9, 10]] := rfl
  have hn1_13 : isNormCNF [[6, 8], [6, 14], [10, 12], [8, 9, 10]] = true := rfl
  have hr0_14 : restrictCNF [[6, 8], [6, 14], [9, 13], [10, 12], [8, 9, 10], [12, 13, 14]] 14 false = [[6], [9, 13], [10, 12], [12, 13], [8, 9, 10]] := rfl
  have hn0_14 : isNormCNF [[6], [9, 13], [10, 12], [12, 13], [8, 9, 10]] = true := rfl
  have hr1_14 : restrictCNF [[6, 8], [6, 14], [9, 13], [10, 12], [8, 9, 10], [12, 13, 14]] 14 true = [[6, 8], [9, 13], [10, 12], [8, 9, 10]] := rfl
  have hn1_14 : isNormCNF [[6, 8], [9, 13], [10, 12], [8, 9, 10]] = true := rfl
  cnf_first_gate (vs := [6, 8, 9, 10, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_377) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_376) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_357) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_357)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_27) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_0) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_27) (fg_km2_d2 hn hn1_6 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_0)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_367) (fg_km2_d2 hn hn0_6 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_4) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_357) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_357)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_339) (fg_km2_d2 hn hn0_6 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_23) (fg_km1_d2 hn hn0_12 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_357) (fg_km1_d2 hn hn1_12 hr1_6 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_357)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_33) (fg_km2_d2 hn hn0_6 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_5) (fg_km1_d2 hn hn0_13 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_357) (fg_km1_d2 hn hn1_13 hr1_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_357)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_365) (fg_km2_d2 hn hn0_6 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_364) (fg_km1_d2 hn hn0_14 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_357) (fg_km1_d2 hn hn1_14 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_357)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_27) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_0) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_27) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_0)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_367) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_4) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_367) (fg_km2_d2 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_4)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_339) (fg_km2_d2 hn hn0_8 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_23) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_339) (fg_km2_d2 hn hn1_8 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_23)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_33) (fg_km2_d2 hn hn0_8 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_5) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_33) (fg_km2_d2 hn hn1_8 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_5)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_365) (fg_km2_d2 hn hn0_8 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_364) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_365) (fg_km2_d2 hn hn1_8 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_364)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_27) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_27) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_0) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_0)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_27) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_27) (fg_km1_d2 hn hn0_12 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_0) (fg_km1_d2 hn hn1_12 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_0)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_27) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_27) (fg_km1_d2 hn hn0_13 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_0) (fg_km1_d2 hn hn1_13 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_0)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_27) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_27) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_0) (fg_km1_d2 hn hn1_14 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_0)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_339) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_23) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_339) (fg_km2_d2 hn hn1_10 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_23)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_33) (fg_km2_d2 hn hn0_10 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_5) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_33) (fg_km2_d2 hn hn1_10 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_5)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_367) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_367) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_4) (fg_km1_d2 hn hn1_14 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_4)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_339) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_339) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_23) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_23)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_339) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_339) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_23) (fg_km1_d2 hn hn1_14 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_23)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_33) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_33) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_5) (fg_km1_d2 hn hn1_14 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_5)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_W5_spk_p_379 : FcLB (evalCNF [[6, 8], [6, 14], [8, 9], [9, 13], [13, 14]]) 7 :=
  have hn : isNormCNF [[6, 8], [6, 14], [8, 9], [9, 13], [13, 14]] = true := rfl
  have hr0_6 : restrictCNF [[6, 8], [6, 14], [8, 9], [9, 13], [13, 14]] 6 false = [[8], [14], [9, 13]] := rfl
  have hn0_6 : isNormCNF [[8], [14], [9, 13]] = true := rfl
  have hr1_6 : restrictCNF [[6, 8], [6, 14], [8, 9], [9, 13], [13, 14]] 6 true = [[8, 9], [9, 13], [13, 14]] := rfl
  have hr0_8 : restrictCNF [[6, 8], [6, 14], [8, 9], [9, 13], [13, 14]] 8 false = [[6], [9], [13, 14]] := rfl
  have hn0_8 : isNormCNF [[6], [9], [13, 14]] = true := rfl
  have hr1_8 : restrictCNF [[6, 8], [6, 14], [8, 9], [9, 13], [13, 14]] 8 true = [[6, 14], [9, 13], [13, 14]] := rfl
  have hn1_8 : isNormCNF [[6, 14], [9, 13], [13, 14]] = true := rfl
  have hr0_9 : restrictCNF [[6, 8], [6, 14], [8, 9], [9, 13], [13, 14]] 9 false = [[8], [13], [6, 14]] := rfl
  have hn0_9 : isNormCNF [[8], [13], [6, 14]] = true := rfl
  have hr1_9 : restrictCNF [[6, 8], [6, 14], [8, 9], [9, 13], [13, 14]] 9 true = [[6, 8], [6, 14], [13, 14]] := rfl
  have hn1_9 : isNormCNF [[6, 8], [6, 14], [13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[6, 8], [6, 14], [8, 9], [9, 13], [13, 14]] 13 false = [[9], [14], [6, 8]] := rfl
  have hn0_13 : isNormCNF [[9], [14], [6, 8]] = true := rfl
  have hr1_13 : restrictCNF [[6, 8], [6, 14], [8, 9], [9, 13], [13, 14]] 13 true = [[6, 8], [6, 14], [8, 9]] := rfl
  have hn1_13 : isNormCNF [[6, 8], [6, 14], [8, 9]] = true := rfl
  have hr0_14 : restrictCNF [[6, 8], [6, 14], [8, 9], [9, 13], [13, 14]] 14 false = [[6], [13], [8, 9]] := rfl
  have hn0_14 : isNormCNF [[6], [13], [8, 9]] = true := rfl
  have hr1_14 : restrictCNF [[6, 8], [6, 14], [8, 9], [9, 13], [13, 14]] 14 true = [[6, 8], [8, 9], [9, 13]] := rfl
  have hn1_14 : isNormCNF [[6, 8], [8, 9], [9, 13]] = true := rfl
  cnf_first_gate (vs := [6, 8, 9, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_132 rfl (le_of_ble rfl) s_W5_spk_p_131) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_128) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_131) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_131)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_132 rfl (le_of_ble rfl) s_W5_spk_p_131) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_50) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_131) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_131)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_132 rfl (le_of_ble rfl) s_W5_spk_p_131) (fg_km2_d2 hn hn0_6 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_52) (fg_km1_d2 hn hn0_13 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_131) (fg_km1_d2 hn hn1_13 hr1_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_131)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_132 rfl (le_of_ble rfl) s_W5_spk_p_131) (fg_km2_d2 hn hn0_6 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_129) (fg_km1_d2 hn hn0_14 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_131) (fg_km1_d2 hn hn1_14 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_131)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_68 rfl (le_of_ble rfl) s_W5_spk_p_50) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_50) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_128) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_50)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_65 rfl (le_of_ble rfl) s_W5_spk_p_52) (fg_km2_d2 hn hn0_8 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_52) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_128) (fg_km2_d2 hn hn1_8 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_52)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_135 rfl (le_of_ble rfl) s_W5_spk_p_129) (fg_km2_d2 hn hn0_8 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_129) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_128) (fg_km2_d2 hn hn1_8 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_129)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_68 rfl (le_of_ble rfl) s_W5_spk_p_50) (fg_km2_d2 hn hn0_9 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_52) (fg_km1_d2 hn hn0_13 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_50) (fg_km1_d2 hn hn1_13 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_50)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_68 rfl (le_of_ble rfl) s_W5_spk_p_50) (fg_km2_d2 hn hn0_9 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_129) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_50) (fg_km1_d2 hn hn1_14 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_50)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_135 rfl (le_of_ble rfl) s_W5_spk_p_129) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_129) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_52) (fg_km2_d2 hn hn1_13 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_129)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_W5_spk_p_380 : FcLB (evalCNF [[6, 8], [6, 14], [9, 13], [13, 14], [8, 9, 10]]) 8 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_379

theorem s_W5_spk_p_381 : FcLB (evalCNF [[6, 8], [6, 14], [9, 13], [8, 9, 10], [12, 13, 14]]) 9 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_380

theorem s_W5_spk_p_382 : FcLB (evalCNF [[6, 8], [6, 14], [9, 13], [4, 10, 12], [8, 9, 10], [12, 13, 14]]) 11 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W5_spk_p_378 s_W5_spk_p_381

theorem s_W5_spk_p_383 : FcLB (evalCNF [[6, 8], [6, 14], [8, 9, 10], [9, 11, 13], [12, 13, 14], [4, 10, 11, 12]]) 12 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_382

set_option maxHeartbeats 4000000 in
theorem s_W5_spk_p_384 : FcLB (evalCNF [[6, 8], [6, 14], [8, 9, 10], [12, 13, 14], [0, 9, 11, 13], [4, 10, 11, 12]]) 14 :=
  have hn : isNormCNF [[6, 8], [6, 14], [8, 9, 10], [12, 13, 14], [0, 9, 11, 13], [4, 10, 11, 12]] = true := rfl
  have hr0_0 : restrictCNF [[6, 8], [6, 14], [8, 9, 10], [12, 13, 14], [0, 9, 11, 13], [4, 10, 11, 12]] 0 false = [[6, 8], [6, 14], [8, 9, 10], [9, 11, 13], [12, 13, 14], [4, 10, 11, 12]] := rfl
  have hn0_0 : isNormCNF [[6, 8], [6, 14], [8, 9, 10], [9, 11, 13], [12, 13, 14], [4, 10, 11, 12]] = true := rfl
  have hr1_0 : restrictCNF [[6, 8], [6, 14], [8, 9, 10], [12, 13, 14], [0, 9, 11, 13], [4, 10, 11, 12]] 0 true = [[6, 8], [6, 14], [8, 9, 10], [12, 13, 14], [4, 10, 11, 12]] := rfl
  have hn1_0 : isNormCNF [[6, 8], [6, 14], [8, 9, 10], [12, 13, 14], [4, 10, 11, 12]] = true := rfl
  have hr0_4 : restrictCNF [[6, 8], [6, 14], [8, 9, 10], [12, 13, 14], [0, 9, 11, 13], [4, 10, 11, 12]] 4 false = [[6, 8], [6, 14], [8, 9, 10], [10, 11, 12], [12, 13, 14], [0, 9, 11, 13]] := rfl
  have hn0_4 : isNormCNF [[6, 8], [6, 14], [8, 9, 10], [10, 11, 12], [12, 13, 14], [0, 9, 11, 13]] = true := rfl
  have hr1_4 : restrictCNF [[6, 8], [6, 14], [8, 9, 10], [12, 13, 14], [0, 9, 11, 13], [4, 10, 11, 12]] 4 true = [[6, 8], [6, 14], [8, 9, 10], [12, 13, 14], [0, 9, 11, 13]] := rfl
  have hn1_4 : isNormCNF [[6, 8], [6, 14], [8, 9, 10], [12, 13, 14], [0, 9, 11, 13]] = true := rfl
  have hr0_6 : restrictCNF [[6, 8], [6, 14], [8, 9, 10], [12, 13, 14], [0, 9, 11, 13], [4, 10, 11, 12]] 6 false = [[8], [14], [0, 9, 11, 13], [4, 10, 11, 12]] := rfl
  have hn0_6 : isNormCNF [[8], [14], [0, 9, 11, 13], [4, 10, 11, 12]] = true := rfl
  have hr1_6 : restrictCNF [[6, 8], [6, 14], [8, 9, 10], [12, 13, 14], [0, 9, 11, 13], [4, 10, 11, 12]] 6 true = [[8, 9, 10], [12, 13, 14], [0, 9, 11, 13], [4, 10, 11, 12]] := rfl
  have hr0_8 : restrictCNF [[6, 8], [6, 14], [8, 9, 10], [12, 13, 14], [0, 9, 11, 13], [4, 10, 11, 12]] 8 false = [[6], [9, 10], [12, 13, 14], [0, 9, 11, 13], [4, 10, 11, 12]] := rfl
  have hn0_8 : isNormCNF [[6], [9, 10], [12, 13, 14], [0, 9, 11, 13], [4, 10, 11, 12]] = true := rfl
  have hr1_8 : restrictCNF [[6, 8], [6, 14], [8, 9, 10], [12, 13, 14], [0, 9, 11, 13], [4, 10, 11, 12]] 8 true = [[6, 14], [12, 13, 14], [0, 9, 11, 13], [4, 10, 11, 12]] := rfl
  have hn1_8 : isNormCNF [[6, 14], [12, 13, 14], [0, 9, 11, 13], [4, 10, 11, 12]] = true := rfl
  have hr0_9 : restrictCNF [[6, 8], [6, 14], [8, 9, 10], [12, 13, 14], [0, 9, 11, 13], [4, 10, 11, 12]] 9 false = [[6, 8], [6, 14], [8, 10], [0, 11, 13], [12, 13, 14], [4, 10, 11, 12]] := rfl
  have hn0_9 : isNormCNF [[6, 8], [6, 14], [8, 10], [0, 11, 13], [12, 13, 14], [4, 10, 11, 12]] = true := rfl
  have hr1_9 : restrictCNF [[6, 8], [6, 14], [8, 9, 10], [12, 13, 14], [0, 9, 11, 13], [4, 10, 11, 12]] 9 true = [[6, 8], [6, 14], [12, 13, 14], [4, 10, 11, 12]] := rfl
  have hn1_9 : isNormCNF [[6, 8], [6, 14], [12, 13, 14], [4, 10, 11, 12]] = true := rfl
  have hr0_10 : restrictCNF [[6, 8], [6, 14], [8, 9, 10], [12, 13, 14], [0, 9, 11, 13], [4, 10, 11, 12]] 10 false = [[6, 8], [6, 14], [8, 9], [4, 11, 12], [12, 13, 14], [0, 9, 11, 13]] := rfl
  have hn0_10 : isNormCNF [[6, 8], [6, 14], [8, 9], [4, 11, 12], [12, 13, 14], [0, 9, 11, 13]] = true := rfl
  have hr1_10 : restrictCNF [[6, 8], [6, 14], [8, 9, 10], [12, 13, 14], [0, 9, 11, 13], [4, 10, 11, 12]] 10 true = [[6, 8], [6, 14], [12, 13, 14], [0, 9, 11, 13]] := rfl
  have hn1_10 : isNormCNF [[6, 8], [6, 14], [12, 13, 14], [0, 9, 11, 13]] = true := rfl
  have hr0_11 : restrictCNF [[6, 8], [6, 14], [8, 9, 10], [12, 13, 14], [0, 9, 11, 13], [4, 10, 11, 12]] 11 false = [[6, 8], [6, 14], [0, 9, 13], [4, 10, 12], [8, 9, 10], [12, 13, 14]] := rfl
  have hn0_11 : isNormCNF [[6, 8], [6, 14], [0, 9, 13], [4, 10, 12], [8, 9, 10], [12, 13, 14]] = true := rfl
  have hr1_11 : restrictCNF [[6, 8], [6, 14], [8, 9, 10], [12, 13, 14], [0, 9, 11, 13], [4, 10, 11, 12]] 11 true = [[6, 8], [6, 14], [8, 9, 10], [12, 13, 14]] := rfl
  have hn1_11 : isNormCNF [[6, 8], [6, 14], [8, 9, 10], [12, 13, 14]] = true := rfl
  have hr0_12 : restrictCNF [[6, 8], [6, 14], [8, 9, 10], [12, 13, 14], [0, 9, 11, 13], [4, 10, 11, 12]] 12 false = [[6, 8], [6, 14], [13, 14], [4, 10, 11], [8, 9, 10], [0, 9, 11, 13]] := rfl
  have hn0_12 : isNormCNF [[6, 8], [6, 14], [13, 14], [4, 10, 11], [8, 9, 10], [0, 9, 11, 13]] = true := rfl
  have hr1_12 : restrictCNF [[6, 8], [6, 14], [8, 9, 10], [12, 13, 14], [0, 9, 11, 13], [4, 10, 11, 12]] 12 true = [[6, 8], [6, 14], [8, 9, 10], [0, 9, 11, 13]] := rfl
  have hn1_12 : isNormCNF [[6, 8], [6, 14], [8, 9, 10], [0, 9, 11, 13]] = true := rfl
  have hr0_13 : restrictCNF [[6, 8], [6, 14], [8, 9, 10], [12, 13, 14], [0, 9, 11, 13], [4, 10, 11, 12]] 13 false = [[6, 8], [6, 14], [12, 14], [0, 9, 11], [8, 9, 10], [4, 10, 11, 12]] := rfl
  have hn0_13 : isNormCNF [[6, 8], [6, 14], [12, 14], [0, 9, 11], [8, 9, 10], [4, 10, 11, 12]] = true := rfl
  have hr1_13 : restrictCNF [[6, 8], [6, 14], [8, 9, 10], [12, 13, 14], [0, 9, 11, 13], [4, 10, 11, 12]] 13 true = [[6, 8], [6, 14], [8, 9, 10], [4, 10, 11, 12]] := rfl
  have hn1_13 : isNormCNF [[6, 8], [6, 14], [8, 9, 10], [4, 10, 11, 12]] = true := rfl
  have hr0_14 : restrictCNF [[6, 8], [6, 14], [8, 9, 10], [12, 13, 14], [0, 9, 11, 13], [4, 10, 11, 12]] 14 false = [[6], [12, 13], [8, 9, 10], [0, 9, 11, 13], [4, 10, 11, 12]] := rfl
  have hn0_14 : isNormCNF [[6], [12, 13], [8, 9, 10], [0, 9, 11, 13], [4, 10, 11, 12]] = true := rfl
  have hr1_14 : restrictCNF [[6, 8], [6, 14], [8, 9, 10], [12, 13, 14], [0, 9, 11, 13], [4, 10, 11, 12]] 14 true = [[6, 8], [8, 9, 10], [0, 9, 11, 13], [4, 10, 11, 12]] := rfl
  have hn1_14 : isNormCNF [[6, 8], [8, 9, 10], [0, 9, 11, 13], [4, 10, 11, 12]] = true := rfl
  cnf_first_gate (vs := [0, 4, 6, 8, 9, 10, 11, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_W5_spk_p_383) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_W5_spk_p_383) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_W5_spk_p_305) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_W5_spk_p_305)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_W5_spk_p_383) (fg_km2_d2 hn hn0_0 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_W5_spk_p_104) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_W5_spk_p_305) (fg_km2_d2 hn hn1_0 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_W5_spk_p_104)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_296) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_383) (fg_km2_d2 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_296) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_305)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_383) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_W5_spk_p_383) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_305) (fg_km4 hn hn1_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_261)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_383) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_383) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_305) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_305)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_73) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_W5_spk_p_383) (fg_km2_d2 hn hn1_0 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_73) (fg_km4 hn hn1_0 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_73)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_383) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_383) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_305) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_305)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_219) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_W5_spk_p_383) (fg_km2_d2 hn hn1_0 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_219) (fg_km4 hn hn1_0 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_219)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_320) (fg_km1_d2 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_383) (fg_km2_d2 hn hn1_0 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_320) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_305)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_W5_spk_p_355) (fg_km2_d2 hn hn0_4 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_W5_spk_p_104) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_W5_spk_p_298) (fg_km2_d2 hn hn1_4 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_W5_spk_p_104)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_296) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_355) (fg_km2_d2 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_296) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_298)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_355) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_355) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_298) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_298)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_355) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_W5_spk_p_355) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_298) (fg_km4 hn hn1_4 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_145)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_73) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_W5_spk_p_355) (fg_km2_d2 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_73) (fg_km4 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_73)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_178) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_W5_spk_p_355) (fg_km2_d2 hn hn1_4 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_178) (fg_km4 hn hn1_4 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_178)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_219) (fg_km1_d2 hn hn1_13 hr0_4 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_355) (fg_km2_d2 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_219) (fg_km1_d2 hn hn1_13 hr1_4 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_298)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_320) (fg_km1_d2 hn hn1_14 hr0_4 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_355) (fg_km2_d2 hn hn1_4 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_320) (fg_km1_d2 hn hn1_14 hr1_4 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_298)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_296) (fg_km6 hn hn0_6 hr0_6 hr1_8 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_272 rfl (le_of_ble rfl) s_W5_spk_p_296) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_104) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_104)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_261) (fg_km4 hn hn0_6 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_261) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_104) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_104)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_145) (fg_km4 hn hn0_6 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_145) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_104) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_104)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_73) (fg_km4 hn hn0_6 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_73) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_104) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_104)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_178) (fg_km4 hn hn0_6 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_178) (fg_km1_d2 hn hn0_12 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_104) (fg_km1_d2 hn hn1_12 hr1_6 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_104)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_219) (fg_km4 hn hn0_6 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_219) (fg_km1_d2 hn hn0_13 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_104) (fg_km1_d2 hn hn1_13 hr1_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_104)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_320) (fg_km6 hn hn0_6 hr0_6 hr1_14 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_326 rfl (le_of_ble rfl) s_W5_spk_p_320) (fg_km1_d2 hn hn0_14 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_104) (fg_km1_d2 hn hn1_14 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_104)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_296) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_296) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_261) (fg_km4 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_261)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_296) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_296) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_145) (fg_km4 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_145)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_73) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_296) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_73) (fg_km4 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_73)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_296) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_296) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_178) (fg_km4 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_178)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_219) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_296) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_219) (fg_km4 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_219)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_296) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_296) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_320) (fg_km5 hn hn1_14 hr1_8 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_272 rfl (le_of_ble rfl) s_W5_spk_p_296)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_261) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_261) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_145) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_261)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_73) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_261) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_73) (fg_km4 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_73)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_178) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_261) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_178) (fg_km4 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_178)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_219) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_261) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_219) (fg_km4 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_219)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_320) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_261) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_320) (fg_km3 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_261)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_73) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_145) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_73) (fg_km4 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_73)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_178) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_145) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_178) (fg_km4 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_178)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_219) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_145) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_219) (fg_km4 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_219)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_320) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_145) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_320) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_145)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_73) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_73) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_178) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_73)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_219) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_73) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_219) (fg_km4 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_219)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_73) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_73) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_320) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_73)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_219) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_178) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_219) (fg_km4 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_219)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_320) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_178) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_320) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_178)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_219) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_219) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_320) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_219)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_W5_spk_p_385 : FcLB (evalCNF [[6, 8], [6, 14], [12, 13, 14], [0, 9, 11, 13], [3, 8, 9, 10], [4, 10, 11, 12]]) 15 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_384

theorem s_W5_spk_p_386 : FcLB (evalCNF [[6, 14], [6, 7, 8], [12, 13, 14], [3, 8, 9, 10], [4, 10, 11, 12], [0, 7, 9, 11, 13]]) 16 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_385

theorem s_W5_spk_p_387 : FcLB (evalCNF [[7]]) 0 :=
  cnf_triv [[7]]

theorem s_W5_spk_p_388 : FcLB (evalCNF [[7, 8]]) 1 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_387

theorem s_W5_spk_p_389 : FcLB (evalCNF [[8], [9]]) 1 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_288

theorem s_W5_spk_p_390 : FcLB (evalCNF [[7]]) 0 :=
  cnf_triv [[7]]

theorem s_W5_spk_p_391 : FcLB (evalCNF [[7], [8]]) 1 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_390

theorem s_W5_spk_p_392 : FcLB (evalCNF [[7, 8], [7, 9], [8, 9]]) 4 :=
  have hn : isNormCNF [[7, 8], [7, 9], [8, 9]] = true := rfl
  have hr0_7 : restrictCNF [[7, 8], [7, 9], [8, 9]] 7 false = [[8], [9]] := rfl
  have hr1_7 : restrictCNF [[7, 8], [7, 9], [8, 9]] 7 true = [[8, 9]] := rfl
  have hr0_8 : restrictCNF [[7, 8], [7, 9], [8, 9]] 8 false = [[7], [9]] := rfl
  have hn0_8 : isNormCNF [[7], [9]] = true := rfl
  have hr1_8 : restrictCNF [[7, 8], [7, 9], [8, 9]] 8 true = [[7, 9]] := rfl
  have hn1_8 : isNormCNF [[7, 9]] = true := rfl
  have hr0_9 : restrictCNF [[7, 8], [7, 9], [8, 9]] 9 false = [[7], [8]] := rfl
  have hn0_9 : isNormCNF [[7], [8]] = true := rfl
  have hr1_9 : restrictCNF [[7, 8], [7, 9], [8, 9]] 9 true = [[7, 8]] := rfl
  have hn1_9 : isNormCNF [[7, 8]] = true := rfl
  cnf_first_gate (vs := [7, 8, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_389) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_389) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_133) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_133)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_389) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_389) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_133) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_133)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_391) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_388) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_391) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_388)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩

theorem s_W5_spk_p_393 : FcLB (evalCNF [[7, 8], [7, 9], [8, 9, 10]]) 5 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_392

theorem s_W5_spk_p_394 : FcLB (evalCNF [[12], [7, 8], [7, 9], [8, 9, 10]]) 6 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_393

theorem s_W5_spk_p_395 : FcLB (evalCNF [[7, 8], [7, 9], [10, 12], [8, 9, 10]]) 6 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_393

theorem s_W5_spk_p_396 : FcLB (evalCNF [[7, 8], [7, 9], [10, 12], [12, 14], [8, 9, 10]]) 8 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W5_spk_p_394 s_W5_spk_p_395

theorem s_W5_spk_p_397 : FcLB (evalCNF [[7, 8], [7, 9], [12, 14], [4, 10, 12], [8, 9, 10]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_396

theorem s_W5_spk_p_398 : FcLB (evalCNF [[7, 9], [12, 14], [4, 10, 12], [6, 7, 8], [8, 9, 10]]) 10 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_397

theorem s_W5_spk_p_399 : FcLB (evalCNF [[9, 13], [10, 12], [12, 13]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_400 : FcLB (evalCNF [[8], [9, 13], [10, 12], [12, 13]]) 5 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_399

theorem s_W5_spk_p_401 : FcLB (evalCNF [[6, 8], [9, 13], [10, 12], [12, 13], [8, 9, 10]]) 7 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W5_spk_p_400 s_W5_spk_p_327

theorem s_W5_spk_p_402 : FcLB (evalCNF [[6, 8], [10, 12], [8, 9, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_403 : FcLB (evalCNF [[6, 8], [10, 12]]) 3 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_210

theorem s_W5_spk_p_404 : FcLB (evalCNF [[9], [6, 8], [10, 12]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_403

theorem s_W5_spk_p_405 : FcLB (evalCNF [[10], [9, 13]]) 2 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_59

theorem s_W5_spk_p_406 : FcLB (evalCNF [[9, 13], [10, 12]]) 3 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_405

theorem s_W5_spk_p_407 : FcLB (evalCNF [[8], [9, 13], [10, 12]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_406

theorem s_W5_spk_p_408 : FcLB (evalCNF [[8], [9], [10, 12]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_248

theorem s_W5_spk_p_409 : FcLB (evalCNF [[6, 8], [9, 13], [10, 12], [8, 9, 10]]) 7 :=
  cnf_f1_pair_cc (v1 := 13) (v2 := 6) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_W5_spk_p_402 s_W5_spk_p_356 s_W5_spk_p_404 s_W5_spk_p_407 s_W5_spk_p_408

theorem s_W5_spk_p_410 : FcLB (evalCNF [[6, 8], [9, 13], [10, 12], [8, 9, 10], [12, 13, 14]]) 9 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W5_spk_p_401 s_W5_spk_p_409

theorem s_W5_spk_p_411 : FcLB (evalCNF [[6, 8], [9, 13], [4, 10, 12], [8, 9, 10], [12, 13, 14]]) 10 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_410

theorem s_W5_spk_p_412 : FcLB (evalCNF [[7, 9]]) 1 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_13

theorem s_W5_spk_p_413 : FcLB (evalCNF [[7, 8]]) 1 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_36

theorem s_W5_spk_p_414 : FcLB (evalCNF [[7], [9]]) 1 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_288

theorem s_W5_spk_p_415 : FcLB (evalCNF [[8]]) 0 :=
  cnf_triv [[8]]

theorem s_W5_spk_p_416 : FcLB (evalCNF [[7], [8]]) 1 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_415

theorem s_W5_spk_p_417 : FcLB (evalCNF [[7, 8], [7, 9], [8, 9]]) 4 :=
  have hn : isNormCNF [[7, 8], [7, 9], [8, 9]] = true := rfl
  have hr0_7 : restrictCNF [[7, 8], [7, 9], [8, 9]] 7 false = [[8], [9]] := rfl
  have hn0_7 : isNormCNF [[8], [9]] = true := rfl
  have hr1_7 : restrictCNF [[7, 8], [7, 9], [8, 9]] 7 true = [[8, 9]] := rfl
  have hn1_7 : isNormCNF [[8, 9]] = true := rfl
  have hr0_8 : restrictCNF [[7, 8], [7, 9], [8, 9]] 8 false = [[7], [9]] := rfl
  have hr1_8 : restrictCNF [[7, 8], [7, 9], [8, 9]] 8 true = [[7, 9]] := rfl
  have hr0_9 : restrictCNF [[7, 8], [7, 9], [8, 9]] 9 false = [[7], [8]] := rfl
  have hn0_9 : isNormCNF [[7], [8]] = true := rfl
  have hr1_9 : restrictCNF [[7, 8], [7, 9], [8, 9]] 9 true = [[7, 8]] := rfl
  have hn1_9 : isNormCNF [[7, 8]] = true := rfl
  cnf_first_gate (vs := [7, 8, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_414) (fg_km2_d2 hn hn0_7 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_412) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_414) (fg_km2_d2 hn hn1_7 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_412)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_416) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_413) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_416) (fg_km2_d2 hn hn1_7 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_413)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_414) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_414) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_412) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_412)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩

theorem s_W5_spk_p_418 : FcLB (evalCNF [[7, 8], [8, 9], [7, 9, 13]]) 5 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_417

theorem s_W5_spk_p_419 : FcLB (evalCNF [[12], [7, 8], [8, 9], [7, 9, 13]]) 6 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_418

theorem s_W5_spk_p_420 : FcLB (evalCNF [[7, 8], [8, 9], [12, 13], [7, 9, 13]]) 6 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_418

theorem s_W5_spk_p_421 : FcLB (evalCNF [[4, 12], [7, 8], [8, 9], [12, 13], [7, 9, 13]]) 8 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W5_spk_p_419 s_W5_spk_p_420

theorem s_W5_spk_p_422 : FcLB (evalCNF [[4, 12], [7, 8], [8, 9], [7, 9, 13], [12, 13, 14]]) 9 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_421

theorem s_W5_spk_p_423 : FcLB (evalCNF [[4, 12], [8, 9], [6, 7, 8], [7, 9, 13], [12, 13, 14]]) 10 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_422

theorem s_W5_spk_p_424 : FcLB (evalCNF [[7, 13], [10, 12], [12, 13]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_425 : FcLB (evalCNF [[7, 8], [8, 10], [10, 12]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_426 : FcLB (evalCNF [[7, 8], [7, 13], [12, 13]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_427 : FcLB (evalCNF [[8, 10], [10, 12], [12, 13]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_428 : FcLB (evalCNF [[7, 8], [7, 13], [8, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_429 : FcLB (evalCNF [[8], [13], [10, 12]]) 3 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_248

theorem s_W5_spk_p_430 : FcLB (evalCNF [[7], [12], [8, 10]]) 3 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_251

theorem s_W5_spk_p_431 : FcLB (evalCNF [[7, 13]]) 1 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_55

theorem s_W5_spk_p_432 : FcLB (evalCNF [[12], [7, 13]]) 2 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_431

theorem s_W5_spk_p_433 : FcLB (evalCNF [[8], [12], [7, 13]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_432

theorem s_W5_spk_p_434 : FcLB (evalCNF [[7], [12, 13]]) 2 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_74

theorem s_W5_spk_p_435 : FcLB (evalCNF [[7], [10], [12, 13]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_434

theorem s_W5_spk_p_436 : FcLB (evalCNF [[7, 8], [7, 13], [8, 10], [10, 12], [12, 13]]) 7 :=
  have hn : isNormCNF [[7, 8], [7, 13], [8, 10], [10, 12], [12, 13]] = true := rfl
  have hr0_7 : restrictCNF [[7, 8], [7, 13], [8, 10], [10, 12], [12, 13]] 7 false = [[8], [13], [10, 12]] := rfl
  have hn0_7 : isNormCNF [[8], [13], [10, 12]] = true := rfl
  have hr1_7 : restrictCNF [[7, 8], [7, 13], [8, 10], [10, 12], [12, 13]] 7 true = [[8, 10], [10, 12], [12, 13]] := rfl
  have hn1_7 : isNormCNF [[8, 10], [10, 12], [12, 13]] = true := rfl
  have hr0_8 : restrictCNF [[7, 8], [7, 13], [8, 10], [10, 12], [12, 13]] 8 false = [[7], [10], [12, 13]] := rfl
  have hn0_8 : isNormCNF [[7], [10], [12, 13]] = true := rfl
  have hr1_8 : restrictCNF [[7, 8], [7, 13], [8, 10], [10, 12], [12, 13]] 8 true = [[7, 13], [10, 12], [12, 13]] := rfl
  have hn1_8 : isNormCNF [[7, 13], [10, 12], [12, 13]] = true := rfl
  have hr0_10 : restrictCNF [[7, 8], [7, 13], [8, 10], [10, 12], [12, 13]] 10 false = [[8], [12], [7, 13]] := rfl
  have hn0_10 : isNormCNF [[8], [12], [7, 13]] = true := rfl
  have hr1_10 : restrictCNF [[7, 8], [7, 13], [8, 10], [10, 12], [12, 13]] 10 true = [[7, 8], [7, 13], [12, 13]] := rfl
  have hn1_10 : isNormCNF [[7, 8], [7, 13], [12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[7, 8], [7, 13], [8, 10], [10, 12], [12, 13]] 12 false = [[10], [13], [7, 8]] := rfl
  have hn0_12 : isNormCNF [[10], [13], [7, 8]] = true := rfl
  have hr1_12 : restrictCNF [[7, 8], [7, 13], [8, 10], [10, 12], [12, 13]] 12 true = [[7, 8], [7, 13], [8, 10]] := rfl
  have hn1_12 : isNormCNF [[7, 8], [7, 13], [8, 10]] = true := rfl
  have hr0_13 : restrictCNF [[7, 8], [7, 13], [8, 10], [10, 12], [12, 13]] 13 false = [[7], [12], [8, 10]] := rfl
  have hn0_13 : isNormCNF [[7], [12], [8, 10]] = true := rfl
  have hr1_13 : restrictCNF [[7, 8], [7, 13], [8, 10], [10, 12], [12, 13]] 13 true = [[7, 8], [8, 10], [10, 12]] := rfl
  cnf_first_gate (vs := [7, 8, 10, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_429 rfl (le_of_ble rfl) s_W5_spk_p_427) (fg_km2_d2 hn hn0_7 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_424) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_427) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_427)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_7 hr0_7 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_433 rfl (le_of_ble rfl) s_W5_spk_p_426) (fg_km2_d2 hn hn0_7 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_426) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_427) (fg_km2_d2 hn hn1_7 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_426)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_429 rfl (le_of_ble rfl) s_W5_spk_p_427) (fg_km2_d2 hn hn0_7 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_428) (fg_km1_d2 hn hn0_12 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_427) (fg_km1_d2 hn hn1_12 hr1_7 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_427)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_7 hr0_7 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_430 rfl (le_of_ble rfl) s_W5_spk_p_425) (fg_km2_d2 hn hn0_7 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_425) (fg_km1_d2 hn hn0_13 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_427) (fg_km2_d2 hn hn1_7 hr1_7 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_425)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_433 rfl (le_of_ble rfl) s_W5_spk_p_426) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_426) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_424) (fg_km2_d2 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_426)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_435 rfl (le_of_ble rfl) s_W5_spk_p_424) (fg_km2_d2 hn hn0_8 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_428) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_424) (fg_km1_d2 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_424)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_430 rfl (le_of_ble rfl) s_W5_spk_p_425) (fg_km2_d2 hn hn0_8 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_425) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_424) (fg_km2_d2 hn hn1_8 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_425)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_433 rfl (le_of_ble rfl) s_W5_spk_p_426) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_428) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_426) (fg_km1_d2 hn hn1_12 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_426)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_430 rfl (le_of_ble rfl) s_W5_spk_p_425) (fg_km2_d2 hn hn0_10 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_425) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_426) (fg_km2_d2 hn hn1_10 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_425)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_430 rfl (le_of_ble rfl) s_W5_spk_p_425) (fg_km2_d2 hn hn0_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_425) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_428) (fg_km2_d2 hn hn1_12 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_425)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_W5_spk_p_437 : FcLB (evalCNF [[7, 8], [7, 13], [8, 10], [12, 13], [4, 10, 12]]) 8 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_436

theorem s_W5_spk_p_438 : FcLB (evalCNF [[7, 8], [7, 13], [8, 10], [4, 10, 12], [12, 13, 14]]) 9 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_437

theorem s_W5_spk_p_439 : FcLB (evalCNF [[7, 13], [8, 10], [4, 10, 12], [6, 7, 8], [12, 13, 14]]) 10 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_438

theorem s_W5_spk_p_440 : FcLB (evalCNF [[9, 10], [10, 12], [12, 13]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_441 : FcLB (evalCNF [[7], [9, 10], [10, 12], [12, 13]]) 5 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_440

theorem s_W5_spk_p_442 : FcLB (evalCNF [[9, 10], [10, 12], [12, 13], [7, 9, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_443 : FcLB (evalCNF [[6, 7], [9, 10], [10, 12], [12, 13], [7, 9, 13]]) 7 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W5_spk_p_441 s_W5_spk_p_442

theorem s_W5_spk_p_444 : FcLB (evalCNF [[6, 7], [12, 13], [7, 9, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_445 : FcLB (evalCNF [[9, 10], [12, 13], [7, 9, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_446 : FcLB (evalCNF [[6, 7]]) 1 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_387

theorem s_W5_spk_p_447 : FcLB (evalCNF [[13], [6, 7]]) 2 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_446

theorem s_W5_spk_p_448 : FcLB (evalCNF [[6, 7], [12, 13]]) 3 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_447

theorem s_W5_spk_p_449 : FcLB (evalCNF [[9], [6, 7], [12, 13]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_448

theorem s_W5_spk_p_450 : FcLB (evalCNF [[13], [9, 10]]) 2 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_93

theorem s_W5_spk_p_451 : FcLB (evalCNF [[9, 10], [12, 13]]) 3 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_450

theorem s_W5_spk_p_452 : FcLB (evalCNF [[7], [9, 10], [12, 13]]) 4 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_451

theorem s_W5_spk_p_453 : FcLB (evalCNF [[7], [9], [12, 13]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_434

theorem s_W5_spk_p_454 : FcLB (evalCNF [[6, 7], [9, 10], [12, 13], [7, 9, 13]]) 7 :=
  cnf_f1_pair_cc (v1 := 10) (v2 := 6) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_W5_spk_p_444 s_W5_spk_p_445 s_W5_spk_p_449 s_W5_spk_p_452 s_W5_spk_p_453

theorem s_W5_spk_p_455 : FcLB (evalCNF [[6, 7], [9, 10], [12, 13], [4, 10, 12], [7, 9, 13]]) 9 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W5_spk_p_443 s_W5_spk_p_454

theorem s_W5_spk_p_456 : FcLB (evalCNF [[6, 7], [9, 10], [4, 10, 12], [7, 9, 13], [12, 13, 14]]) 10 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_455

theorem s_W5_spk_p_457 : FcLB (evalCNF [[7, 8], [7, 9], [8, 9]]) 4 :=
  have hn : isNormCNF [[7, 8], [7, 9], [8, 9]] = true := rfl
  have hr0_7 : restrictCNF [[7, 8], [7, 9], [8, 9]] 7 false = [[8], [9]] := rfl
  have hn0_7 : isNormCNF [[8], [9]] = true := rfl
  have hr1_7 : restrictCNF [[7, 8], [7, 9], [8, 9]] 7 true = [[8, 9]] := rfl
  have hn1_7 : isNormCNF [[8, 9]] = true := rfl
  have hr0_8 : restrictCNF [[7, 8], [7, 9], [8, 9]] 8 false = [[7], [9]] := rfl
  have hn0_8 : isNormCNF [[7], [9]] = true := rfl
  have hr1_8 : restrictCNF [[7, 8], [7, 9], [8, 9]] 8 true = [[7, 9]] := rfl
  have hn1_8 : isNormCNF [[7, 9]] = true := rfl
  have hr0_9 : restrictCNF [[7, 8], [7, 9], [8, 9]] 9 false = [[7], [8]] := rfl
  have hr1_9 : restrictCNF [[7, 8], [7, 9], [8, 9]] 9 true = [[7, 8]] := rfl
  cnf_first_gate (vs := [7, 8, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_389) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_389) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_133) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_133)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_391) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_388) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_391) (fg_km2_d2 hn hn1_7 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_388)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_391) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_388) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_391) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_388)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩

theorem s_W5_spk_p_458 : FcLB (evalCNF [[7, 9], [8, 9], [6, 7, 8]]) 5 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_457

theorem s_W5_spk_p_459 : FcLB (evalCNF [[8, 9], [6, 7, 8], [7, 9, 13]]) 6 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_458

theorem s_W5_spk_p_460 : FcLB (evalCNF [[6, 7, 8], [7, 9, 13], [8, 9, 10]]) 7 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_459

theorem s_W5_spk_p_461 : FcLB (evalCNF [[10, 12], [6, 7, 8], [7, 9, 13], [8, 9, 10]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_460

theorem s_W5_spk_p_462 : FcLB (evalCNF [[4, 10, 12], [6, 7, 8], [7, 9, 13], [8, 9, 10]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_461

theorem s_W5_spk_p_463 : FcLB (evalCNF [[4, 10], [6, 8], [8, 9, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_464 : FcLB (evalCNF [[4]]) 0 :=
  cnf_triv [[4]]

theorem s_W5_spk_p_465 : FcLB (evalCNF [[4, 10]]) 1 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_464

theorem s_W5_spk_p_466 : FcLB (evalCNF [[8], [4, 10]]) 2 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_465

theorem s_W5_spk_p_467 : FcLB (evalCNF [[4, 10], [6, 8]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_466

theorem s_W5_spk_p_468 : FcLB (evalCNF [[9], [4, 10], [6, 8]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_467

theorem s_W5_spk_p_469 : FcLB (evalCNF [[4, 10], [6, 8], [9, 13], [8, 9, 10]]) 7 :=
  cnf_f1_pair_cc (v1 := 4) (v2 := 13) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_W5_spk_p_329 s_W5_spk_p_463 s_W5_spk_p_332 s_W5_spk_p_468 s_W5_spk_p_336

theorem s_W5_spk_p_470 : FcLB (evalCNF [[4, 10], [6, 8], [9, 13], [13, 14], [8, 9, 10]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_469

theorem s_W5_spk_p_471 : FcLB (evalCNF [[7, 9]]) 1 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_387

theorem s_W5_spk_p_472 : FcLB (evalCNF [[7], [9]]) 1 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_390

theorem s_W5_spk_p_473 : FcLB (evalCNF [[8], [9]]) 1 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_415

theorem s_W5_spk_p_474 : FcLB (evalCNF [[7, 8], [7, 9], [8, 9]]) 4 :=
  have hn : isNormCNF [[7, 8], [7, 9], [8, 9]] = true := rfl
  have hr0_7 : restrictCNF [[7, 8], [7, 9], [8, 9]] 7 false = [[8], [9]] := rfl
  have hn0_7 : isNormCNF [[8], [9]] = true := rfl
  have hr1_7 : restrictCNF [[7, 8], [7, 9], [8, 9]] 7 true = [[8, 9]] := rfl
  have hn1_7 : isNormCNF [[8, 9]] = true := rfl
  have hr0_8 : restrictCNF [[7, 8], [7, 9], [8, 9]] 8 false = [[7], [9]] := rfl
  have hr1_8 : restrictCNF [[7, 8], [7, 9], [8, 9]] 8 true = [[7, 9]] := rfl
  have hr0_9 : restrictCNF [[7, 8], [7, 9], [8, 9]] 9 false = [[7], [8]] := rfl
  have hn0_9 : isNormCNF [[7], [8]] = true := rfl
  have hr1_9 : restrictCNF [[7, 8], [7, 9], [8, 9]] 9 true = [[7, 8]] := rfl
  have hn1_9 : isNormCNF [[7, 8]] = true := rfl
  cnf_first_gate (vs := [7, 8, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_472) (fg_km2_d2 hn hn0_7 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_471) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_472) (fg_km2_d2 hn hn1_7 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_471)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_473) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_473) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_171) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_171)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_472) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_472) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_471) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_471)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩

theorem s_W5_spk_p_475 : FcLB (evalCNF [[7, 8], [8, 9], [7, 9, 13]]) 5 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_474

theorem s_W5_spk_p_476 : FcLB (evalCNF [[8, 9], [6, 7, 8], [7, 9, 13]]) 6 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_475

theorem s_W5_spk_p_477 : FcLB (evalCNF [[8, 9], [13, 14], [6, 7, 8], [7, 9, 13]]) 7 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_476

theorem s_W5_spk_p_478 : FcLB (evalCNF [[4], [8, 9], [13, 14], [6, 7, 8], [7, 9, 13]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_477

theorem s_W5_spk_p_479 : FcLB (evalCNF [[6, 7], [9, 10], [7, 9, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_480 : FcLB (evalCNF [[6, 7], [13, 14], [7, 9, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_481 : FcLB (evalCNF [[7], [9, 10]]) 2 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_286

theorem s_W5_spk_p_482 : FcLB (evalCNF [[6, 7], [9, 10]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_481

theorem s_W5_spk_p_483 : FcLB (evalCNF [[13], [6, 7], [9, 10]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_482

theorem s_W5_spk_p_484 : FcLB (evalCNF [[7], [13, 14]]) 2 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_138

theorem s_W5_spk_p_485 : FcLB (evalCNF [[6, 7], [13, 14]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_484

theorem s_W5_spk_p_486 : FcLB (evalCNF [[9], [6, 7], [13, 14]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_485

theorem s_W5_spk_p_487 : FcLB (evalCNF [[9], [6, 7]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_446

theorem s_W5_spk_p_488 : FcLB (evalCNF [[9], [13], [6, 7]]) 3 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_487

theorem s_W5_spk_p_489 : FcLB (evalCNF [[6, 7], [9, 10], [13, 14], [7, 9, 13]]) 7 :=
  cnf_f1_pair_cc (v1 := 14) (v2 := 10) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_W5_spk_p_479 s_W5_spk_p_480 s_W5_spk_p_483 s_W5_spk_p_486 s_W5_spk_p_488

theorem s_W5_spk_p_490 : FcLB (evalCNF [[4, 10], [6, 7], [9, 10], [13, 14], [7, 9, 13]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_489

theorem s_W5_spk_p_491 : FcLB (evalCNF [[4, 10], [7, 8], [8, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_492 : FcLB (evalCNF [[13], [4, 10], [7, 8], [8, 10]]) 5 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_491

theorem s_W5_spk_p_493 : FcLB (evalCNF [[4, 10], [7, 8], [7, 13], [8, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_494 : FcLB (evalCNF [[4, 10], [7, 8], [7, 13], [8, 10], [13, 14]]) 7 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W5_spk_p_492 s_W5_spk_p_493

theorem s_W5_spk_p_495 : FcLB (evalCNF [[4, 10], [7, 13], [8, 10], [13, 14], [6, 7, 8]]) 8 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_494

theorem s_W5_spk_p_496 : FcLB (evalCNF [[7, 8], [7, 9], [8, 9]]) 4 :=
  have hn : isNormCNF [[7, 8], [7, 9], [8, 9]] = true := rfl
  have hr0_7 : restrictCNF [[7, 8], [7, 9], [8, 9]] 7 false = [[8], [9]] := rfl
  have hn0_7 : isNormCNF [[8], [9]] = true := rfl
  have hr1_7 : restrictCNF [[7, 8], [7, 9], [8, 9]] 7 true = [[8, 9]] := rfl
  have hn1_7 : isNormCNF [[8, 9]] = true := rfl
  have hr0_8 : restrictCNF [[7, 8], [7, 9], [8, 9]] 8 false = [[7], [9]] := rfl
  have hn0_8 : isNormCNF [[7], [9]] = true := rfl
  have hr1_8 : restrictCNF [[7, 8], [7, 9], [8, 9]] 8 true = [[7, 9]] := rfl
  have hn1_8 : isNormCNF [[7, 9]] = true := rfl
  have hr0_9 : restrictCNF [[7, 8], [7, 9], [8, 9]] 9 false = [[7], [8]] := rfl
  have hr1_9 : restrictCNF [[7, 8], [7, 9], [8, 9]] 9 true = [[7, 8]] := rfl
  cnf_first_gate (vs := [7, 8, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_414) (fg_km2_d2 hn hn0_7 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_412) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_414) (fg_km2_d2 hn hn1_7 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_412)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_416) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_413) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_416) (fg_km2_d2 hn hn1_7 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_413)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_416) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_413) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_416) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_413)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩

theorem s_W5_spk_p_497 : FcLB (evalCNF [[7, 9], [8, 9], [6, 7, 8]]) 5 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_496

theorem s_W5_spk_p_498 : FcLB (evalCNF [[7, 9], [6, 7, 8], [8, 9, 10]]) 6 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_497

theorem s_W5_spk_p_499 : FcLB (evalCNF [[6, 7, 8], [7, 9, 13], [8, 9, 10]]) 7 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_498

end FcKernel.Certs
