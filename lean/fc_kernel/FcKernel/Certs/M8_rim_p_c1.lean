import FcKernel.CertHelpers
import FcKernel.Certs.M8_rim_p_c0

namespace FcKernel.Certs

theorem s_M8_rim_p_250 : FcLB (evalCNF [[10, 15], [12, 13], [12, 16], [13, 14], [14, 15]]) 7 :=
  cnf_split2 (v := 16) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_248 s_M8_rim_p_249

theorem s_M8_rim_p_251 : FcLB (evalCNF [[10, 15], [12, 16], [13, 14], [14, 15], [12, 13, 17]]) 8 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_250

theorem s_M8_rim_p_252 : FcLB (evalCNF [[10, 15], [12, 16], [14, 15], [12, 13, 17], [13, 14, 18]]) 9 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_251

theorem s_M8_rim_p_253 : FcLB (evalCNF [[10, 15], [14, 15], [14, 18]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_254 : FcLB (evalCNF [[9], [10, 15], [14, 15], [14, 18]]) 5 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_253

theorem s_M8_rim_p_255 : FcLB (evalCNF [[10, 15], [14, 15], [14, 18], [9, 10, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_256 : FcLB (evalCNF [[9, 17], [10, 15], [14, 15], [14, 18], [9, 10, 18]]) 7 :=
  cnf_split2 (v := 17) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_254 s_M8_rim_p_255

theorem s_M8_rim_p_257 : FcLB (evalCNF [[12], [9, 17], [10, 15], [14, 15], [14, 18], [9, 10, 18]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_256

theorem s_M8_rim_p_258 : FcLB (evalCNF [[9, 17], [10, 15], [12, 17], [14, 15], [14, 18], [9, 10, 18]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_256

theorem s_M8_rim_p_259 : FcLB (evalCNF [[9, 17], [10, 15], [12, 16], [12, 17], [14, 15], [14, 18], [9, 10, 18]]) 10 :=
  cnf_split2 (v := 16) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_257 s_M8_rim_p_258

theorem s_M8_rim_p_260 : FcLB (evalCNF [[9, 17], [10, 15], [14, 15], [9, 10, 18], [12, 13, 17], [13, 14, 18]]) 10 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_233

theorem s_M8_rim_p_261 : FcLB (evalCNF [[9, 17], [9, 18], [13, 17], [13, 14, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_262 : FcLB (evalCNF [[9, 17], [9, 18], [13, 18]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_263 : FcLB (evalCNF [[9, 17], [9, 18], [13, 14, 18]]) 5 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_262

theorem s_M8_rim_p_264 : FcLB (evalCNF [[9, 17], [9, 18], [12, 13, 17], [13, 14, 18]]) 7 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_261 s_M8_rim_p_263

theorem s_M8_rim_p_265 : FcLB (evalCNF [[9, 17], [9, 18], [12, 16], [12, 13, 17], [13, 14, 18]]) 8 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_264

theorem s_M8_rim_p_266 : FcLB (evalCNF [[15], [9, 17], [9, 18], [12, 16], [12, 13, 17], [13, 14, 18]]) 9 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_265

theorem s_M8_rim_p_267 : FcLB (evalCNF [[10, 15], [12, 13], [12, 16], [14, 15], [13, 14, 18]]) 8 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_18

theorem s_M8_rim_p_268 : FcLB (evalCNF [[9], [10, 15], [12, 13], [12, 16], [14, 15], [13, 14, 18]]) 9 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_267

theorem s_M8_rim_p_269 : FcLB (evalCNF [[15], [9, 17], [12, 16], [13, 18], [9, 10, 18], [12, 13, 17]]) 10 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_210

theorem s_M8_rim_p_270 : FcLB (evalCNF [[9, 10], [9, 17], [10, 15], [14, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_271 : FcLB (evalCNF [[9, 10], [9, 17], [13, 14], [13, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_272 : FcLB (evalCNF [[9, 17], [13, 14], [13, 17], [14, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_273 : FcLB (evalCNF [[9, 10], [10, 15], [13, 14], [14, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_274 : FcLB (evalCNF [[9, 10], [10, 15]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_M8_rim_p_275 : FcLB (evalCNF [[14], [9, 10], [10, 15]]) 3 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_274

theorem s_M8_rim_p_276 : FcLB (evalCNF [[14], [17], [9, 10], [10, 15]]) 4 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_275

theorem s_M8_rim_p_277 : FcLB (evalCNF [[9, 10], [9, 17]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_M8_rim_p_278 : FcLB (evalCNF [[13], [9, 10], [9, 17]]) 3 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_277

theorem s_M8_rim_p_279 : FcLB (evalCNF [[13], [15], [9, 10], [9, 17]]) 4 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_278

theorem s_M8_rim_p_280 : FcLB (evalCNF [[13, 14], [13, 17]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_M8_rim_p_281 : FcLB (evalCNF [[9], [13, 14], [13, 17]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_280

theorem s_M8_rim_p_282 : FcLB (evalCNF [[9], [15], [13, 14], [13, 17]]) 4 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_281

theorem s_M8_rim_p_283 : FcLB (evalCNF [[9, 17], [13, 17]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_M8_rim_p_284 : FcLB (evalCNF [[14], [9, 17], [13, 17]]) 3 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_283

theorem s_M8_rim_p_285 : FcLB (evalCNF [[10], [14], [9, 17], [13, 17]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_284

theorem s_M8_rim_p_286 : FcLB (evalCNF [[9, 10], [9, 17], [10, 15], [13, 14], [13, 17], [14, 15]]) 8 :=
  have hn : isNormCNF [[9, 10], [9, 17], [10, 15], [13, 14], [13, 17], [14, 15]] = true := rfl
  have hr0_9 : restrictCNF [[9, 10], [9, 17], [10, 15], [13, 14], [13, 17], [14, 15]] 9 false = [[10], [17], [13, 14], [14, 15]] := rfl
  have hn0_9 : isNormCNF [[10], [17], [13, 14], [14, 15]] = true := rfl
  have hr1_9 : restrictCNF [[9, 10], [9, 17], [10, 15], [13, 14], [13, 17], [14, 15]] 9 true = [[10, 15], [13, 14], [13, 17], [14, 15]] := rfl
  have hr0_10 : restrictCNF [[9, 10], [9, 17], [10, 15], [13, 14], [13, 17], [14, 15]] 10 false = [[9], [15], [13, 14], [13, 17]] := rfl
  have hn0_10 : isNormCNF [[9], [15], [13, 14], [13, 17]] = true := rfl
  have hr1_10 : restrictCNF [[9, 10], [9, 17], [10, 15], [13, 14], [13, 17], [14, 15]] 10 true = [[9, 17], [13, 14], [13, 17], [14, 15]] := rfl
  have hn1_10 : isNormCNF [[9, 17], [13, 14], [13, 17], [14, 15]] = true := rfl
  have hr0_13 : restrictCNF [[9, 10], [9, 17], [10, 15], [13, 14], [13, 17], [14, 15]] 13 false = [[14], [17], [9, 10], [10, 15]] := rfl
  have hn0_13 : isNormCNF [[14], [17], [9, 10], [10, 15]] = true := rfl
  have hr1_13 : restrictCNF [[9, 10], [9, 17], [10, 15], [13, 14], [13, 17], [14, 15]] 13 true = [[9, 10], [9, 17], [10, 15], [14, 15]] := rfl
  have hn1_13 : isNormCNF [[9, 10], [9, 17], [10, 15], [14, 15]] = true := rfl
  have hr0_14 : restrictCNF [[9, 10], [9, 17], [10, 15], [13, 14], [13, 17], [14, 15]] 14 false = [[13], [15], [9, 10], [9, 17]] := rfl
  have hn0_14 : isNormCNF [[13], [15], [9, 10], [9, 17]] = true := rfl
  have hr1_14 : restrictCNF [[9, 10], [9, 17], [10, 15], [13, 14], [13, 17], [14, 15]] 14 true = [[9, 10], [9, 17], [10, 15], [13, 17]] := rfl
  have hn1_14 : isNormCNF [[9, 10], [9, 17], [10, 15], [13, 17]] = true := rfl
  have hr0_15 : restrictCNF [[9, 10], [9, 17], [10, 15], [13, 14], [13, 17], [14, 15]] 15 false = [[10], [14], [9, 17], [13, 17]] := rfl
  have hn0_15 : isNormCNF [[10], [14], [9, 17], [13, 17]] = true := rfl
  have hr1_15 : restrictCNF [[9, 10], [9, 17], [10, 15], [13, 14], [13, 17], [14, 15]] 15 true = [[9, 10], [9, 17], [13, 14], [13, 17]] := rfl
  have hn1_15 : isNormCNF [[9, 10], [9, 17], [13, 14], [13, 17]] = true := rfl
  have hr0_17 : restrictCNF [[9, 10], [9, 17], [10, 15], [13, 14], [13, 17], [14, 15]] 17 false = [[9], [13], [10, 15], [14, 15]] := rfl
  have hn0_17 : isNormCNF [[9], [13], [10, 15], [14, 15]] = true := rfl
  have hr1_17 : restrictCNF [[9, 10], [9, 17], [10, 15], [13, 14], [13, 17], [14, 15]] 17 true = [[9, 10], [10, 15], [13, 14], [14, 15]] := rfl
  have hn1_17 : isNormCNF [[9, 10], [10, 15], [13, 14], [14, 15]] = true := rfl
  cnf_first_gate (vs := [9, 10, 13, 14, 15, 17]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_231 rfl (le_of_ble rfl) s_M8_rim_p_215) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_272) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_215) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_215)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_231 rfl (le_of_ble rfl) s_M8_rim_p_215) (fg_km2_d2 hn hn0_9 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_270) (fg_km1_d2 hn hn0_13 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_215) (fg_km1_d2 hn hn1_13 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_215)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_231 rfl (le_of_ble rfl) s_M8_rim_p_215) (fg_km2_d2 hn hn0_9 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_216) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_215) (fg_km1_d2 hn hn1_14 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_215)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_9 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_231 rfl (le_of_ble rfl) s_M8_rim_p_215) (fg_km2_d2 hn hn0_9 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_271) (fg_km1_d2 hn hn0_15 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_215) (fg_km1_d2 hn hn1_15 hr1_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_215)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_9 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_231 rfl (le_of_ble rfl) s_M8_rim_p_215) (fg_km2_d2 hn hn0_9 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_273) (fg_km1_d2 hn hn0_17 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_215) (fg_km1_d2 hn hn1_17 hr1_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_215)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_276 rfl (le_of_ble rfl) s_M8_rim_p_270) (fg_km2_d2 hn hn0_10 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_270) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_272) (fg_km2_d2 hn hn1_10 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_270)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_279 rfl (le_of_ble rfl) s_M8_rim_p_216) (fg_km2_d2 hn hn0_10 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_216) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_272) (fg_km2_d2 hn hn1_10 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_216)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_285 rfl (le_of_ble rfl) s_M8_rim_p_271) (fg_km2_d2 hn hn0_10 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_271) (fg_km1_d2 hn hn0_15 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_272) (fg_km2_d2 hn hn1_10 hr1_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_271)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_10 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_282 rfl (le_of_ble rfl) s_M8_rim_p_272) (fg_km2_d2 hn hn0_10 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_273) (fg_km1_d2 hn hn0_17 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_272) (fg_km1_d2 hn hn1_17 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_272)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_279 rfl (le_of_ble rfl) s_M8_rim_p_216) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_216) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_270) (fg_km2_d2 hn hn1_13 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_216)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_13 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_276 rfl (le_of_ble rfl) s_M8_rim_p_270) (fg_km2_d2 hn hn0_13 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_271) (fg_km1_d2 hn hn0_15 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_270) (fg_km1_d2 hn hn1_15 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_270)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_13 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_276 rfl (le_of_ble rfl) s_M8_rim_p_270) (fg_km2_d2 hn hn0_13 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_273) (fg_km1_d2 hn hn0_17 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_270) (fg_km1_d2 hn hn1_17 hr1_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_270)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_14 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_279 rfl (le_of_ble rfl) s_M8_rim_p_216) (fg_km2_d2 hn hn0_14 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_271) (fg_km1_d2 hn hn0_15 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_216) (fg_km1_d2 hn hn1_15 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_216)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_14 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_279 rfl (le_of_ble rfl) s_M8_rim_p_216) (fg_km2_d2 hn hn0_14 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_273) (fg_km1_d2 hn hn0_17 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_216) (fg_km1_d2 hn hn1_17 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_216)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_15 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_285 rfl (le_of_ble rfl) s_M8_rim_p_271) (fg_km2_d2 hn hn0_15 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_273) (fg_km1_d2 hn hn0_17 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_271) (fg_km1_d2 hn hn1_17 hr1_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_271)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_M8_rim_p_287 : FcLB (evalCNF [[9, 10], [9, 17], [10, 15], [13, 14], [14, 15], [12, 13, 17]]) 9 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_286

theorem s_M8_rim_p_288 : FcLB (evalCNF [[9, 10], [9, 17], [10, 15], [12, 16], [13, 14], [14, 15], [12, 13, 17]]) 10 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_287

theorem s_M8_rim_p_289 : FcLB (evalCNF [[9, 17], [10, 15], [14, 15], [9, 10, 18], [13, 14, 18]]) 8 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_244

theorem s_M8_rim_p_290 : FcLB (evalCNF [[12], [9, 17], [10, 15], [14, 15], [9, 10, 18], [13, 14, 18]]) 9 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_289

set_option maxHeartbeats 4000000 in
theorem s_M8_rim_p_291 : FcLB (evalCNF [[9, 17], [10, 15], [12, 16], [14, 15], [9, 10, 18], [12, 13, 17], [13, 14, 18]]) 12 :=
  have hn : isNormCNF [[9, 17], [10, 15], [12, 16], [14, 15], [9, 10, 18], [12, 13, 17], [13, 14, 18]] = true := rfl
  have hr0_9 : restrictCNF [[9, 17], [10, 15], [12, 16], [14, 15], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 9 false = [[17], [10, 15], [10, 18], [12, 16], [14, 15], [13, 14, 18]] := rfl
  have hn0_9 : isNormCNF [[17], [10, 15], [10, 18], [12, 16], [14, 15], [13, 14, 18]] = true := rfl
  have hr1_9 : restrictCNF [[9, 17], [10, 15], [12, 16], [14, 15], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 9 true = [[10, 15], [12, 16], [14, 15], [12, 13, 17], [13, 14, 18]] := rfl
  have hn1_9 : isNormCNF [[10, 15], [12, 16], [14, 15], [12, 13, 17], [13, 14, 18]] = true := rfl
  have hr0_10 : restrictCNF [[9, 17], [10, 15], [12, 16], [14, 15], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 10 false = [[15], [9, 17], [9, 18], [12, 16], [12, 13, 17], [13, 14, 18]] := rfl
  have hn0_10 : isNormCNF [[15], [9, 17], [9, 18], [12, 16], [12, 13, 17], [13, 14, 18]] = true := rfl
  have hr1_10 : restrictCNF [[9, 17], [10, 15], [12, 16], [14, 15], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 10 true = [[9, 17], [12, 16], [14, 15], [12, 13, 17], [13, 14, 18]] := rfl
  have hn1_10 : isNormCNF [[9, 17], [12, 16], [14, 15], [12, 13, 17], [13, 14, 18]] = true := rfl
  have hr0_12 : restrictCNF [[9, 17], [10, 15], [12, 16], [14, 15], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 12 false = [[16], [9, 17], [10, 15], [13, 17], [14, 15], [9, 10, 18], [13, 14, 18]] := rfl
  have hr1_12 : restrictCNF [[9, 17], [10, 15], [12, 16], [14, 15], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 12 true = [[9, 17], [10, 15], [14, 15], [9, 10, 18], [13, 14, 18]] := rfl
  have hn1_12 : isNormCNF [[9, 17], [10, 15], [14, 15], [9, 10, 18], [13, 14, 18]] = true := rfl
  have hr0_13 : restrictCNF [[9, 17], [10, 15], [12, 16], [14, 15], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 13 false = [[9, 17], [10, 15], [12, 16], [12, 17], [14, 15], [14, 18], [9, 10, 18]] := rfl
  have hn0_13 : isNormCNF [[9, 17], [10, 15], [12, 16], [12, 17], [14, 15], [14, 18], [9, 10, 18]] = true := rfl
  have hr1_13 : restrictCNF [[9, 17], [10, 15], [12, 16], [14, 15], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 13 true = [[9, 17], [10, 15], [12, 16], [14, 15], [9, 10, 18]] := rfl
  have hn1_13 : isNormCNF [[9, 17], [10, 15], [12, 16], [14, 15], [9, 10, 18]] = true := rfl
  have hr0_14 : restrictCNF [[9, 17], [10, 15], [12, 16], [14, 15], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 14 false = [[15], [9, 17], [12, 16], [13, 18], [9, 10, 18], [12, 13, 17]] := rfl
  have hn0_14 : isNormCNF [[15], [9, 17], [12, 16], [13, 18], [9, 10, 18], [12, 13, 17]] = true := rfl
  have hr1_14 : restrictCNF [[9, 17], [10, 15], [12, 16], [14, 15], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 14 true = [[9, 17], [10, 15], [12, 16], [9, 10, 18], [12, 13, 17]] := rfl
  have hn1_14 : isNormCNF [[9, 17], [10, 15], [12, 16], [9, 10, 18], [12, 13, 17]] = true := rfl
  have hr0_15 : restrictCNF [[9, 17], [10, 15], [12, 16], [14, 15], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 15 false = [[10], [14], [9, 17], [12, 16], [12, 13, 17]] := rfl
  have hn0_15 : isNormCNF [[10], [14], [9, 17], [12, 16], [12, 13, 17]] = true := rfl
  have hr1_15 : restrictCNF [[9, 17], [10, 15], [12, 16], [14, 15], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 15 true = [[9, 17], [12, 16], [9, 10, 18], [12, 13, 17], [13, 14, 18]] := rfl
  have hn1_15 : isNormCNF [[9, 17], [12, 16], [9, 10, 18], [12, 13, 17], [13, 14, 18]] = true := rfl
  have hr0_16 : restrictCNF [[9, 17], [10, 15], [12, 16], [14, 15], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 16 false = [[12], [9, 17], [10, 15], [14, 15], [9, 10, 18], [13, 14, 18]] := rfl
  have hn0_16 : isNormCNF [[12], [9, 17], [10, 15], [14, 15], [9, 10, 18], [13, 14, 18]] = true := rfl
  have hr1_16 : restrictCNF [[9, 17], [10, 15], [12, 16], [14, 15], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 16 true = [[9, 17], [10, 15], [14, 15], [9, 10, 18], [12, 13, 17], [13, 14, 18]] := rfl
  have hn1_16 : isNormCNF [[9, 17], [10, 15], [14, 15], [9, 10, 18], [12, 13, 17], [13, 14, 18]] = true := rfl
  have hr0_17 : restrictCNF [[9, 17], [10, 15], [12, 16], [14, 15], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 17 false = [[9], [10, 15], [12, 13], [12, 16], [14, 15], [13, 14, 18]] := rfl
  have hn0_17 : isNormCNF [[9], [10, 15], [12, 13], [12, 16], [14, 15], [13, 14, 18]] = true := rfl
  have hr1_17 : restrictCNF [[9, 17], [10, 15], [12, 16], [14, 15], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 17 true = [[10, 15], [12, 16], [14, 15], [9, 10, 18], [13, 14, 18]] := rfl
  have hn1_17 : isNormCNF [[10, 15], [12, 16], [14, 15], [9, 10, 18], [13, 14, 18]] = true := rfl
  have hr0_18 : restrictCNF [[9, 17], [10, 15], [12, 16], [14, 15], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 18 false = [[9, 10], [9, 17], [10, 15], [12, 16], [13, 14], [14, 15], [12, 13, 17]] := rfl
  have hn0_18 : isNormCNF [[9, 10], [9, 17], [10, 15], [12, 16], [13, 14], [14, 15], [12, 13, 17]] = true := rfl
  have hr1_18 : restrictCNF [[9, 17], [10, 15], [12, 16], [14, 15], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 18 true = [[9, 17], [10, 15], [12, 16], [14, 15], [12, 13, 17]] := rfl
  have hn1_18 : isNormCNF [[9, 17], [10, 15], [12, 16], [14, 15], [12, 13, 17]] = true := rfl
  cnf_first_gate (vs := [9, 10, 12, 13, 14, 15, 16, 17, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_266) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_194) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_266) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_194)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_234) (fg_km4 hn hn0_9 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_234) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_234) (fg_km1_d2 hn hn1_12 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_252)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_259) (fg_km4 hn hn0_9 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_259) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_259) (fg_km1_d2 hn hn1_13 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_252)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_269) (fg_km2_d2 hn hn0_9 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_240) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_269) (fg_km2_d2 hn hn1_9 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_240)) (forall_mem_cons (forall_bool2 (fg_km4 hn hn0_9 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_211) (fg_km2_d2 hn hn0_9 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_211) (fg_km1_d2 hn hn0_15 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_252) (fg_km2_d2 hn hn1_9 hr1_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_211)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_290) (fg_km2_d2 hn hn0_9 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_260) (fg_km2_d2 hn hn1_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_290) (fg_km2_d2 hn hn1_9 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_260)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_268) (fg_km2_d2 hn hn0_9 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_246) (fg_km2_d2 hn hn1_9 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_268) (fg_km2_d2 hn hn1_9 hr1_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_246)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_288) (fg_km4 hn hn0_9 hr0_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_288) (fg_km2_d2 hn hn1_9 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_288) (fg_km1_d2 hn hn1_18 hr1_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_252)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_234) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_266) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_234) (fg_km1_d2 hn hn1_12 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_194)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_259) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_266) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_259) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_194)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_266) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_266) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_194) (fg_km1_d2 hn hn1_14 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_194)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_266) (fg_km1_d2 hn hn1_15 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_266) (fg_km1_d2 hn hn0_15 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_194) (fg_km1_d2 hn hn1_15 hr1_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_194)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_290) (fg_km2_d2 hn hn0_10 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_260) (fg_km2_d2 hn hn1_10 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_290) (fg_km2_d2 hn hn1_10 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_260)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_266) (fg_km1_d2 hn hn1_17 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_266) (fg_km1_d2 hn hn0_17 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_194) (fg_km1_d2 hn hn1_17 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_194)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_266) (fg_km1_d2 hn hn1_18 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_266) (fg_km1_d2 hn hn0_18 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_194) (fg_km1_d2 hn hn1_18 hr1_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_194)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_234) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_234) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_259) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_234)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_234) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_234) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_269) (fg_km2_d2 hn hn1_12 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_240)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_234) (fg_km1_d2 hn hn1_15 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_234) (fg_km3 hn hn0_15 hr0_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_234) (fg_km2_d2 hn hn1_12 hr1_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_211)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_234) (fg_km1_d2 hn hn1_16 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_234) (fg_km3 hn hn0_16 hr0_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_234) (fg_km2_d1 hn hr1_16 rfl (le_of_ble rfl) s_M8_rim_p_260)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_234) (fg_km1_d2 hn hn1_17 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_234) (fg_km2_d2 hn hn1_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_268) (fg_km2_d2 hn hn1_12 hr1_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_246)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_234) (fg_km1_d2 hn hn1_18 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_234) (fg_km2_d2 hn hn1_12 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_288) (fg_km3 hn hn1_18 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_234)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_259) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_259) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_269) (fg_km2_d2 hn hn1_13 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_240)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_259) (fg_km1_d2 hn hn1_15 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_259) (fg_km3 hn hn0_15 hr0_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_259) (fg_km2_d2 hn hn1_13 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_211)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_259) (fg_km1_d2 hn hn1_16 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_259) (fg_km2_d2 hn hn1_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_290) (fg_km2_d2 hn hn1_13 hr1_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_260)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_259) (fg_km1_d2 hn hn1_17 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_259) (fg_km2_d2 hn hn1_13 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_268) (fg_km2_d2 hn hn1_13 hr1_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_246)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_259) (fg_km1_d2 hn hn1_18 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_259) (fg_km2_d2 hn hn1_13 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_288) (fg_km3 hn hn1_18 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_259)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_269) (fg_km1_d2 hn hn1_15 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_269) (fg_km1_d2 hn hn0_15 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_240) (fg_km1_d2 hn hn1_15 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_240)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_290) (fg_km2_d2 hn hn0_14 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_260) (fg_km2_d2 hn hn1_14 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_290) (fg_km2_d2 hn hn1_14 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_260)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_269) (fg_km1_d2 hn hn1_17 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_269) (fg_km1_d2 hn hn0_17 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_240) (fg_km1_d2 hn hn1_17 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_240)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_269) (fg_km1_d2 hn hn1_18 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_269) (fg_km1_d2 hn hn0_18 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_240) (fg_km1_d2 hn hn1_18 hr1_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_240)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_290) (fg_km2_d2 hn hn0_15 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_260) (fg_km2_d2 hn hn1_15 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_290) (fg_km2_d2 hn hn1_15 hr1_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_260)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_268) (fg_km2_d2 hn hn0_15 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_246) (fg_km1_d2 hn hn0_17 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_211) (fg_km1_d2 hn hn1_17 hr1_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_211)) (forall_mem_cons (forall_bool2 (fg_km2_d1 hn hr0_18 rfl (le_of_ble rfl) s_M8_rim_p_288) (fg_km3 hn hn1_18 hr1_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_211) (fg_km1_d2 hn hn0_18 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_211) (fg_km1_d2 hn hn1_18 hr1_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_211)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_290) (fg_km1_d2 hn hn1_17 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_290) (fg_km1_d2 hn hn0_17 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_260) (fg_km1_d2 hn hn1_17 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_260)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_290) (fg_km1_d2 hn hn1_18 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_290) (fg_km1_d2 hn hn0_18 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_260) (fg_km1_d2 hn hn1_18 hr1_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_260)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_17 hr0_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_288) (fg_km1_d2 hn hn1_18 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_268) (fg_km2_d2 hn hn1_17 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_288) (fg_km1_d2 hn hn1_18 hr1_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_246)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rim_p_292 : FcLB (evalCNF [[10, 15], [12, 16], [14, 15], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]]) 13 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_291

theorem s_M8_rim_p_293 : FcLB (evalCNF [[8, 9], [13, 18], [9, 10, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_294 : FcLB (evalCNF [[8, 9], [10, 15], [9, 10, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_295 : FcLB (evalCNF [[9], [13, 18]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_72

theorem s_M8_rim_p_296 : FcLB (evalCNF [[8, 9], [13, 18]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_295

theorem s_M8_rim_p_297 : FcLB (evalCNF [[10], [8, 9], [13, 18]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_296

theorem s_M8_rim_p_298 : FcLB (evalCNF [[15]]) 0 :=
  cnf_triv [[15]]

theorem s_M8_rim_p_299 : FcLB (evalCNF [[10, 15]]) 1 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_298

theorem s_M8_rim_p_300 : FcLB (evalCNF [[9], [10, 15]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_299

theorem s_M8_rim_p_301 : FcLB (evalCNF [[8, 9], [10, 15]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_300

theorem s_M8_rim_p_302 : FcLB (evalCNF [[18], [8, 9], [10, 15]]) 4 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_301

theorem s_M8_rim_p_303 : FcLB (evalCNF [[8, 9]]) 1 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_92

theorem s_M8_rim_p_304 : FcLB (evalCNF [[18], [8, 9]]) 2 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_303

theorem s_M8_rim_p_305 : FcLB (evalCNF [[10], [18], [8, 9]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_304

theorem s_M8_rim_p_306 : FcLB (evalCNF [[8, 9], [10, 15], [13, 18], [9, 10, 18]]) 7 :=
  cnf_f1_pair_cc (v1 := 15) (v2 := 13) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_293 s_M8_rim_p_294 s_M8_rim_p_297 s_M8_rim_p_302 s_M8_rim_p_305

theorem s_M8_rim_p_307 : FcLB (evalCNF [[12], [8, 9], [10, 15], [13, 18], [9, 10, 18]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_306

theorem s_M8_rim_p_308 : FcLB (evalCNF [[8, 9], [10, 15], [12, 13], [13, 18], [9, 10, 18]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_306

theorem s_M8_rim_p_309 : FcLB (evalCNF [[8, 9], [10, 15], [12, 13], [12, 16], [13, 18], [9, 10, 18]]) 10 :=
  cnf_split2 (v := 16) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_307 s_M8_rim_p_308

theorem s_M8_rim_p_310 : FcLB (evalCNF [[8, 9], [10, 15], [12, 13], [12, 16], [9, 10, 18], [13, 14, 18]]) 11 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_309

theorem s_M8_rim_p_311 : FcLB (evalCNF [[9, 17], [10, 15], [9, 10, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_312 : FcLB (evalCNF [[10, 15], [14, 18], [9, 10, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_313 : FcLB (evalCNF [[9, 17], [10, 15]]) 3 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_94

theorem s_M8_rim_p_314 : FcLB (evalCNF [[18], [9, 17], [10, 15]]) 4 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_313

theorem s_M8_rim_p_315 : FcLB (evalCNF [[14]]) 0 :=
  cnf_triv [[14]]

theorem s_M8_rim_p_316 : FcLB (evalCNF [[14, 18]]) 1 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_315

theorem s_M8_rim_p_317 : FcLB (evalCNF [[10], [14, 18]]) 2 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_316

theorem s_M8_rim_p_318 : FcLB (evalCNF [[10, 15], [14, 18]]) 3 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_317

theorem s_M8_rim_p_319 : FcLB (evalCNF [[9], [10, 15], [14, 18]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_318

theorem s_M8_rim_p_320 : FcLB (evalCNF [[9], [18], [10, 15]]) 3 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_84

theorem s_M8_rim_p_321 : FcLB (evalCNF [[9, 17], [10, 15], [14, 18], [9, 10, 18]]) 7 :=
  cnf_f1_pair_cc (v1 := 14) (v2 := 17) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_311 s_M8_rim_p_312 s_M8_rim_p_314 s_M8_rim_p_319 s_M8_rim_p_320

theorem s_M8_rim_p_322 : FcLB (evalCNF [[12], [9, 17], [10, 15], [14, 18], [9, 10, 18]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_321

theorem s_M8_rim_p_323 : FcLB (evalCNF [[9, 17], [10, 15], [12, 17], [14, 18], [9, 10, 18]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_321

theorem s_M8_rim_p_324 : FcLB (evalCNF [[9, 17], [10, 15], [12, 16], [12, 17], [14, 18], [9, 10, 18]]) 10 :=
  cnf_split2 (v := 16) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_322 s_M8_rim_p_323

theorem s_M8_rim_p_325 : FcLB (evalCNF [[10, 15], [12, 16], [12, 17], [14, 18], [8, 9, 17], [9, 10, 18]]) 11 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_324

theorem s_M8_rim_p_326 : FcLB (evalCNF [[9, 17], [12, 16], [12, 13, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_327 : FcLB (evalCNF [[12, 16], [13, 14], [12, 13, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_328 : FcLB (evalCNF [[9, 17], [12, 16]]) 3 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_190

theorem s_M8_rim_p_329 : FcLB (evalCNF [[13], [9, 17], [12, 16]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_328

theorem s_M8_rim_p_330 : FcLB (evalCNF [[13, 14]]) 1 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_315

theorem s_M8_rim_p_331 : FcLB (evalCNF [[12], [13, 14]]) 2 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_330

theorem s_M8_rim_p_332 : FcLB (evalCNF [[12, 16], [13, 14]]) 3 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_331

theorem s_M8_rim_p_333 : FcLB (evalCNF [[17], [12, 16], [13, 14]]) 4 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_332

theorem s_M8_rim_p_334 : FcLB (evalCNF [[13], [17], [12, 16]]) 3 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_184

theorem s_M8_rim_p_335 : FcLB (evalCNF [[9, 17], [12, 16], [13, 14], [12, 13, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 14) (v2 := 9) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_326 s_M8_rim_p_327 s_M8_rim_p_329 s_M8_rim_p_333 s_M8_rim_p_334

theorem s_M8_rim_p_336 : FcLB (evalCNF [[10], [9, 17], [12, 16], [13, 14], [12, 13, 17]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_335

theorem s_M8_rim_p_337 : FcLB (evalCNF [[9, 10], [9, 17], [12, 16], [13, 14], [12, 13, 17]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_335

theorem s_M8_rim_p_338 : FcLB (evalCNF [[9, 10], [9, 17], [10, 15], [12, 16], [13, 14], [12, 13, 17]]) 10 :=
  cnf_split2 (v := 15) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_336 s_M8_rim_p_337

theorem s_M8_rim_p_339 : FcLB (evalCNF [[9, 10], [10, 15], [12, 16], [13, 14], [8, 9, 17], [12, 13, 17]]) 11 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_338

theorem s_M8_rim_p_340 : FcLB (evalCNF [[12, 16], [13, 18], [12, 13, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_341 : FcLB (evalCNF [[8, 17], [12, 16], [12, 13, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_342 : FcLB (evalCNF [[12, 16], [13, 18]]) 3 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_207

theorem s_M8_rim_p_343 : FcLB (evalCNF [[17], [12, 16], [13, 18]]) 4 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_342

theorem s_M8_rim_p_344 : FcLB (evalCNF [[8]]) 0 :=
  cnf_triv [[8]]

theorem s_M8_rim_p_345 : FcLB (evalCNF [[8, 17]]) 1 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_344

theorem s_M8_rim_p_346 : FcLB (evalCNF [[12], [8, 17]]) 2 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_345

theorem s_M8_rim_p_347 : FcLB (evalCNF [[8, 17], [12, 16]]) 3 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_346

theorem s_M8_rim_p_348 : FcLB (evalCNF [[13], [8, 17], [12, 16]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_347

theorem s_M8_rim_p_349 : FcLB (evalCNF [[13], [17], [12, 16]]) 3 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_201

theorem s_M8_rim_p_350 : FcLB (evalCNF [[8, 17], [12, 16], [13, 18], [12, 13, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 8) (v2 := 18) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_340 s_M8_rim_p_341 s_M8_rim_p_343 s_M8_rim_p_348 s_M8_rim_p_349

theorem s_M8_rim_p_351 : FcLB (evalCNF [[10], [8, 17], [12, 16], [13, 18], [12, 13, 17]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_350

theorem s_M8_rim_p_352 : FcLB (evalCNF [[8, 17], [10, 18], [12, 16], [13, 18], [12, 13, 17]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_350

theorem s_M8_rim_p_353 : FcLB (evalCNF [[8, 17], [10, 15], [10, 18], [12, 16], [13, 18], [12, 13, 17]]) 10 :=
  cnf_split2 (v := 15) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_351 s_M8_rim_p_352

theorem s_M8_rim_p_354 : FcLB (evalCNF [[8, 17], [10, 15], [10, 18], [12, 16], [12, 13, 17], [13, 14, 18]]) 11 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_353

theorem s_M8_rim_p_355 : FcLB (evalCNF [[13, 14]]) 1 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_87

theorem s_M8_rim_p_356 : FcLB (evalCNF [[12], [13, 14]]) 2 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_355

theorem s_M8_rim_p_357 : FcLB (evalCNF [[12, 16], [13, 14]]) 3 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_356

theorem s_M8_rim_p_358 : FcLB (evalCNF [[17], [12, 16], [13, 14]]) 4 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_357

theorem s_M8_rim_p_359 : FcLB (evalCNF [[8, 17], [12, 16], [13, 14], [12, 13, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 8) (v2 := 14) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_327 s_M8_rim_p_341 s_M8_rim_p_358 s_M8_rim_p_348 s_M8_rim_p_349

theorem s_M8_rim_p_360 : FcLB (evalCNF [[12, 16], [13, 14], [8, 9, 17], [12, 13, 17]]) 8 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_359

theorem s_M8_rim_p_361 : FcLB (evalCNF [[12, 16], [8, 9, 17], [12, 13, 17], [13, 14, 18]]) 9 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_360

theorem s_M8_rim_p_362 : FcLB (evalCNF [[9, 18], [13, 17], [13, 14, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_363 : FcLB (evalCNF [[9, 18], [13, 17], [8, 9, 17], [13, 14, 18]]) 7 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_261 s_M8_rim_p_362

theorem s_M8_rim_p_364 : FcLB (evalCNF [[9, 18], [8, 9, 17], [12, 13, 17], [13, 14, 18]]) 8 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_363

theorem s_M8_rim_p_365 : FcLB (evalCNF [[9, 18], [12, 16], [8, 9, 17], [12, 13, 17], [13, 14, 18]]) 9 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_364

theorem s_M8_rim_p_366 : FcLB (evalCNF [[15], [9, 18], [12, 16], [8, 9, 17], [12, 13, 17], [13, 14, 18]]) 10 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_365

theorem s_M8_rim_p_367 : FcLB (evalCNF [[9, 10], [9, 17], [10, 15]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_368 : FcLB (evalCNF [[12], [9, 10], [9, 17], [10, 15]]) 5 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_367

theorem s_M8_rim_p_369 : FcLB (evalCNF [[9, 10], [9, 17], [10, 15], [12, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_370 : FcLB (evalCNF [[9, 10], [9, 17], [10, 15], [12, 16], [12, 17]]) 7 :=
  cnf_split2 (v := 16) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_368 s_M8_rim_p_369

theorem s_M8_rim_p_371 : FcLB (evalCNF [[9, 10], [9, 17], [10, 15], [12, 16], [12, 13, 17]]) 8 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_370

theorem s_M8_rim_p_372 : FcLB (evalCNF [[9, 17], [10, 15], [12, 16], [9, 10, 18], [12, 13, 17]]) 9 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_371

theorem s_M8_rim_p_373 : FcLB (evalCNF [[10, 15], [12, 16], [8, 9, 17], [9, 10, 18], [12, 13, 17]]) 10 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_372

theorem s_M8_rim_p_374 : FcLB (evalCNF [[12], [9, 17], [9, 18], [13, 18]]) 5 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_262

theorem s_M8_rim_p_375 : FcLB (evalCNF [[9, 17], [9, 18], [13, 18], [12, 13, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_376 : FcLB (evalCNF [[9, 17], [9, 18], [12, 16], [13, 18], [12, 13, 17]]) 7 :=
  cnf_split2 (v := 16) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_374 s_M8_rim_p_375

theorem s_M8_rim_p_377 : FcLB (evalCNF [[9, 17], [12, 16], [13, 18], [9, 10, 18], [12, 13, 17]]) 9 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_376 s_M8_rim_p_192

theorem s_M8_rim_p_378 : FcLB (evalCNF [[12, 16], [13, 18], [8, 9, 17], [9, 10, 18], [12, 13, 17]]) 10 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_377

theorem s_M8_rim_p_379 : FcLB (evalCNF [[12, 16], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]]) 11 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_378

theorem s_M8_rim_p_380 : FcLB (evalCNF [[12, 13], [12, 16], [13, 18]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_381 : FcLB (evalCNF [[10], [12, 13], [12, 16], [13, 18]]) 5 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_380

theorem s_M8_rim_p_382 : FcLB (evalCNF [[10, 18], [12, 13], [12, 16], [13, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_383 : FcLB (evalCNF [[10, 15], [10, 18], [12, 13], [12, 16], [13, 18]]) 7 :=
  cnf_split2 (v := 15) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_381 s_M8_rim_p_382

theorem s_M8_rim_p_384 : FcLB (evalCNF [[10, 15], [12, 13], [12, 16], [13, 18], [9, 10, 18]]) 8 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_383

theorem s_M8_rim_p_385 : FcLB (evalCNF [[10, 15], [12, 16], [13, 18], [9, 10, 18], [12, 13, 17]]) 9 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_384

theorem s_M8_rim_p_386 : FcLB (evalCNF [[10, 15], [12, 16], [9, 10, 18], [12, 13, 17], [13, 14, 18]]) 10 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_385

theorem s_M8_rim_p_387 : FcLB (evalCNF [[10, 15], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]]) 11 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_98

theorem s_M8_rim_p_388 : FcLB (evalCNF [[9, 17], [9, 18], [13, 17], [13, 14, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_389 : FcLB (evalCNF [[9, 18], [13, 17], [13, 14, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_390 : FcLB (evalCNF [[9, 18], [13, 17], [8, 9, 17], [13, 14, 18]]) 7 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_388 s_M8_rim_p_389

theorem s_M8_rim_p_391 : FcLB (evalCNF [[13, 17], [8, 9, 17], [9, 10, 18], [13, 14, 18]]) 8 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_390

theorem s_M8_rim_p_392 : FcLB (evalCNF [[10, 15], [13, 17], [8, 9, 17], [9, 10, 18], [13, 14, 18]]) 9 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_391

theorem s_M8_rim_p_393 : FcLB (evalCNF [[16], [10, 15], [13, 17], [8, 9, 17], [9, 10, 18], [13, 14, 18]]) 10 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_392

theorem s_M8_rim_p_394 : FcLB (evalCNF [[10, 15], [13, 18], [9, 10, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_395 : FcLB (evalCNF [[8, 9], [10, 15], [9, 10, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_396 : FcLB (evalCNF [[10, 15], [13, 18]]) 3 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_73

theorem s_M8_rim_p_397 : FcLB (evalCNF [[9], [10, 15], [13, 18]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_396

theorem s_M8_rim_p_398 : FcLB (evalCNF [[8, 9]]) 1 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_344

theorem s_M8_rim_p_399 : FcLB (evalCNF [[10], [8, 9]]) 2 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_398

theorem s_M8_rim_p_400 : FcLB (evalCNF [[8, 9], [10, 15]]) 3 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_399

theorem s_M8_rim_p_401 : FcLB (evalCNF [[18], [8, 9], [10, 15]]) 4 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_400

theorem s_M8_rim_p_402 : FcLB (evalCNF [[9], [18], [10, 15]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_63

theorem s_M8_rim_p_403 : FcLB (evalCNF [[8, 9], [10, 15], [13, 18], [9, 10, 18]]) 7 :=
  cnf_f1_pair_cc (v1 := 8) (v2 := 13) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_394 s_M8_rim_p_395 s_M8_rim_p_397 s_M8_rim_p_401 s_M8_rim_p_402

theorem s_M8_rim_p_404 : FcLB (evalCNF [[10, 15], [13, 18], [8, 9, 17], [9, 10, 18]]) 8 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_403

theorem s_M8_rim_p_405 : FcLB (evalCNF [[10, 15], [8, 9, 17], [9, 10, 18], [13, 14, 18]]) 9 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_404

theorem s_M8_rim_p_406 : FcLB (evalCNF [[12], [10, 15], [8, 9, 17], [9, 10, 18], [13, 14, 18]]) 10 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_405

theorem s_M8_rim_p_407 : FcLB (evalCNF [[12], [13, 18]]) 2 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_72

theorem s_M8_rim_p_408 : FcLB (evalCNF [[12, 16], [13, 18]]) 3 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_407

theorem s_M8_rim_p_409 : FcLB (evalCNF [[17], [12, 16], [13, 18]]) 4 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_408

theorem s_M8_rim_p_410 : FcLB (evalCNF [[9, 17], [12, 16], [13, 18], [12, 13, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 18) (v2 := 9) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_326 s_M8_rim_p_340 s_M8_rim_p_329 s_M8_rim_p_409 s_M8_rim_p_334

theorem s_M8_rim_p_411 : FcLB (evalCNF [[9, 17], [12, 16], [12, 13, 17], [13, 14, 18]]) 8 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_410

theorem s_M8_rim_p_412 : FcLB (evalCNF [[12, 16], [8, 9, 17], [12, 13, 17], [13, 14, 18]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_411

theorem s_M8_rim_p_413 : FcLB (evalCNF [[10], [12, 16], [8, 9, 17], [12, 13, 17], [13, 14, 18]]) 10 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_412

theorem s_M8_rim_p_414 : FcLB (evalCNF [[10, 15], [12, 16], [13, 18], [8, 9, 17], [9, 10, 18], [12, 13, 17]]) 11 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_98

theorem s_M8_rim_p_415 : FcLB (evalCNF [[9, 17], [10, 15], [12, 16], [9, 10, 18], [12, 13, 17], [13, 14, 18]]) 11 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_211

theorem s_M8_rim_p_416 : FcLB (evalCNF [[9, 17], [10, 15], [9, 10, 18], [13, 14, 18]]) 8 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_321

theorem s_M8_rim_p_417 : FcLB (evalCNF [[10, 15], [8, 9, 17], [9, 10, 18], [13, 14, 18]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_416

set_option maxHeartbeats 4000000 in
theorem s_M8_rim_p_418 : FcLB (evalCNF [[10, 15], [12, 16], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]]) 13 :=
  have hn : isNormCNF [[10, 15], [12, 16], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] = true := rfl
  have hr0_8 : restrictCNF [[10, 15], [12, 16], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 8 false = [[9, 17], [10, 15], [12, 16], [9, 10, 18], [12, 13, 17], [13, 14, 18]] := rfl
  have hn0_8 : isNormCNF [[9, 17], [10, 15], [12, 16], [9, 10, 18], [12, 13, 17], [13, 14, 18]] = true := rfl
  have hr1_8 : restrictCNF [[10, 15], [12, 16], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 8 true = [[10, 15], [12, 16], [9, 10, 18], [12, 13, 17], [13, 14, 18]] := rfl
  have hn1_8 : isNormCNF [[10, 15], [12, 16], [9, 10, 18], [12, 13, 17], [13, 14, 18]] = true := rfl
  have hr0_9 : restrictCNF [[10, 15], [12, 16], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 9 false = [[8, 17], [10, 15], [10, 18], [12, 16], [12, 13, 17], [13, 14, 18]] := rfl
  have hn0_9 : isNormCNF [[8, 17], [10, 15], [10, 18], [12, 16], [12, 13, 17], [13, 14, 18]] = true := rfl
  have hr1_9 : restrictCNF [[10, 15], [12, 16], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 9 true = [[10, 15], [12, 16], [12, 13, 17], [13, 14, 18]] := rfl
  have hn1_9 : isNormCNF [[10, 15], [12, 16], [12, 13, 17], [13, 14, 18]] = true := rfl
  have hr0_10 : restrictCNF [[10, 15], [12, 16], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 10 false = [[15], [9, 18], [12, 16], [8, 9, 17], [12, 13, 17], [13, 14, 18]] := rfl
  have hn0_10 : isNormCNF [[15], [9, 18], [12, 16], [8, 9, 17], [12, 13, 17], [13, 14, 18]] = true := rfl
  have hr1_10 : restrictCNF [[10, 15], [12, 16], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 10 true = [[12, 16], [8, 9, 17], [12, 13, 17], [13, 14, 18]] := rfl
  have hn1_10 : isNormCNF [[12, 16], [8, 9, 17], [12, 13, 17], [13, 14, 18]] = true := rfl
  have hr0_12 : restrictCNF [[10, 15], [12, 16], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 12 false = [[16], [10, 15], [13, 17], [8, 9, 17], [9, 10, 18], [13, 14, 18]] := rfl
  have hn0_12 : isNormCNF [[16], [10, 15], [13, 17], [8, 9, 17], [9, 10, 18], [13, 14, 18]] = true := rfl
  have hr1_12 : restrictCNF [[10, 15], [12, 16], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 12 true = [[10, 15], [8, 9, 17], [9, 10, 18], [13, 14, 18]] := rfl
  have hn1_12 : isNormCNF [[10, 15], [8, 9, 17], [9, 10, 18], [13, 14, 18]] = true := rfl
  have hr0_13 : restrictCNF [[10, 15], [12, 16], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 13 false = [[10, 15], [12, 16], [12, 17], [14, 18], [8, 9, 17], [9, 10, 18]] := rfl
  have hn0_13 : isNormCNF [[10, 15], [12, 16], [12, 17], [14, 18], [8, 9, 17], [9, 10, 18]] = true := rfl
  have hr1_13 : restrictCNF [[10, 15], [12, 16], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 13 true = [[10, 15], [12, 16], [8, 9, 17], [9, 10, 18]] := rfl
  have hn1_13 : isNormCNF [[10, 15], [12, 16], [8, 9, 17], [9, 10, 18]] = true := rfl
  have hr0_14 : restrictCNF [[10, 15], [12, 16], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 14 false = [[10, 15], [12, 16], [13, 18], [8, 9, 17], [9, 10, 18], [12, 13, 17]] := rfl
  have hn0_14 : isNormCNF [[10, 15], [12, 16], [13, 18], [8, 9, 17], [9, 10, 18], [12, 13, 17]] = true := rfl
  have hr1_14 : restrictCNF [[10, 15], [12, 16], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 14 true = [[10, 15], [12, 16], [8, 9, 17], [9, 10, 18], [12, 13, 17]] := rfl
  have hn1_14 : isNormCNF [[10, 15], [12, 16], [8, 9, 17], [9, 10, 18], [12, 13, 17]] = true := rfl
  have hr0_15 : restrictCNF [[10, 15], [12, 16], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 15 false = [[10], [12, 16], [8, 9, 17], [12, 13, 17], [13, 14, 18]] := rfl
  have hn0_15 : isNormCNF [[10], [12, 16], [8, 9, 17], [12, 13, 17], [13, 14, 18]] = true := rfl
  have hr1_15 : restrictCNF [[10, 15], [12, 16], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 15 true = [[12, 16], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] := rfl
  have hr0_16 : restrictCNF [[10, 15], [12, 16], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 16 false = [[12], [10, 15], [8, 9, 17], [9, 10, 18], [13, 14, 18]] := rfl
  have hn0_16 : isNormCNF [[12], [10, 15], [8, 9, 17], [9, 10, 18], [13, 14, 18]] = true := rfl
  have hr1_16 : restrictCNF [[10, 15], [12, 16], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 16 true = [[10, 15], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] := rfl
  have hn1_16 : isNormCNF [[10, 15], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] = true := rfl
  have hr0_17 : restrictCNF [[10, 15], [12, 16], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 17 false = [[8, 9], [10, 15], [12, 13], [12, 16], [9, 10, 18], [13, 14, 18]] := rfl
  have hn0_17 : isNormCNF [[8, 9], [10, 15], [12, 13], [12, 16], [9, 10, 18], [13, 14, 18]] = true := rfl
  have hr1_17 : restrictCNF [[10, 15], [12, 16], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 17 true = [[10, 15], [12, 16], [9, 10, 18], [13, 14, 18]] := rfl
  have hn1_17 : isNormCNF [[10, 15], [12, 16], [9, 10, 18], [13, 14, 18]] = true := rfl
  have hr0_18 : restrictCNF [[10, 15], [12, 16], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 18 false = [[9, 10], [10, 15], [12, 16], [13, 14], [8, 9, 17], [12, 13, 17]] := rfl
  have hn0_18 : isNormCNF [[9, 10], [10, 15], [12, 16], [13, 14], [8, 9, 17], [12, 13, 17]] = true := rfl
  have hr1_18 : restrictCNF [[10, 15], [12, 16], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 18 true = [[10, 15], [12, 16], [8, 9, 17], [12, 13, 17]] := rfl
  have hn1_18 : isNormCNF [[10, 15], [12, 16], [8, 9, 17], [12, 13, 17]] = true := rfl
  cnf_first_gate (vs := [8, 9, 10, 12, 13, 14, 15, 16, 17, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_415) (fg_km1_d1 hn hr0_8 rfl (le_of_ble rfl) s_M8_rim_p_415) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_386) (fg_km4 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_354)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_415) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_415) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_386) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_386)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_415) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_415) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_386) (fg_km1_d2 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_386)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_325) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_415) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_325) (fg_km1_d2 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_386)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_414) (fg_km2_d2 hn hn0_8 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_373) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_414) (fg_km2_d2 hn hn1_8 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_373)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_413) (fg_km2_d2 hn hn0_8 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_379) (fg_km2_d2 hn hn1_8 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_413) (fg_km2_d2 hn hn1_8 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_379)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_406) (fg_km2_d2 hn hn0_8 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_387) (fg_km2_d2 hn hn1_8 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_406) (fg_km2_d2 hn hn1_8 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_387)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_310) (fg_km1_d1 hn hr0_8 rfl (le_of_ble rfl) s_M8_rim_p_415) (fg_km2_d2 hn hn1_8 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_310) (fg_km4 hn hn1_8 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_310)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_339) (fg_km1_d2 hn hn1_18 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_415) (fg_km2_d2 hn hn1_8 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_339) (fg_km1_d2 hn hn1_18 hr1_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_386)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_366) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_354) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_366) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_354)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_393) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_354) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_393) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_354)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_325) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_354) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_325) (fg_km4 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_325)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_414) (fg_km2_d2 hn hn0_9 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_373) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_414) (fg_km2_d2 hn hn1_9 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_373)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_413) (fg_km2_d2 hn hn0_9 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_379) (fg_km2_d2 hn hn1_9 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_413) (fg_km2_d2 hn hn1_9 hr1_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_379)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_406) (fg_km2_d2 hn hn0_9 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_387) (fg_km2_d2 hn hn1_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_406) (fg_km2_d2 hn hn1_9 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_387)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_310) (fg_km1_d2 hn hn1_17 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_354) (fg_km2_d2 hn hn1_9 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_310) (fg_km4 hn hn1_9 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_310)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_339) (fg_km1_d2 hn hn1_18 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_354) (fg_km2_d2 hn hn1_9 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_339) (fg_km4 hn hn1_9 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_339)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_366) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_366) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_393) (fg_km5 hn hn1_12 hr1_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_361 rfl (le_of_ble rfl) s_M8_rim_p_366)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_325) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_366) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_325) (fg_km4 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_325)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_414) (fg_km2_d2 hn hn0_10 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_373) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_414) (fg_km2_d2 hn hn1_10 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_373)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_413) (fg_km2_d2 hn hn0_10 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_379) (fg_km5 hn hn0_15 hr1_10 hr0_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_361 rfl (le_of_ble rfl) s_M8_rim_p_366) (fg_km2_d1 hn hr1_15 rfl (le_of_ble rfl) s_M8_rim_p_379)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_406) (fg_km2_d2 hn hn0_10 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_387) (fg_km2_d2 hn hn1_10 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_406) (fg_km2_d2 hn hn1_10 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_387)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_310) (fg_km1_d2 hn hn1_17 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_366) (fg_km2_d2 hn hn1_10 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_310) (fg_km4 hn hn1_10 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_310)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_339) (fg_km1_d2 hn hn1_18 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_366) (fg_km2_d2 hn hn1_10 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_339) (fg_km4 hn hn1_10 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_339)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_325) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_393) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_325) (fg_km4 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_325)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_414) (fg_km2_d2 hn hn0_12 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_373) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_414) (fg_km2_d2 hn hn1_12 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_373)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_413) (fg_km2_d2 hn hn0_12 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_379) (fg_km2_d2 hn hn1_12 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_413) (fg_km2_d2 hn hn1_12 hr1_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_379)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_406) (fg_km2_d2 hn hn0_12 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_387) (fg_km5 hn hn0_16 hr1_12 hr0_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_417 rfl (le_of_ble rfl) s_M8_rim_p_393) (fg_km2_d1 hn hr1_16 rfl (le_of_ble rfl) s_M8_rim_p_387)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_310) (fg_km1_d2 hn hn1_17 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_393) (fg_km2_d2 hn hn1_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_310) (fg_km4 hn hn1_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_310)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_339) (fg_km1_d2 hn hn1_18 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_393) (fg_km2_d2 hn hn1_12 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_339) (fg_km4 hn hn1_12 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_339)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_414) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_373) (fg_km2_d1 hn hr0_14 rfl (le_of_ble rfl) s_M8_rim_p_414) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_325)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_413) (fg_km2_d2 hn hn0_13 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_379) (fg_km2_d2 hn hn1_13 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_413) (fg_km2_d2 hn hn1_13 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_379)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_325) (fg_km1_d2 hn hn1_16 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_325) (fg_km2_d2 hn hn1_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_406) (fg_km2_d2 hn hn1_13 hr1_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_387)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_310) (fg_km1_d2 hn hn1_17 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_325) (fg_km2_d2 hn hn1_13 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_310) (fg_km4 hn hn1_13 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_310)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_339) (fg_km1_d2 hn hn1_18 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_325) (fg_km2_d2 hn hn1_13 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_339) (fg_km4 hn hn1_13 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_339)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_413) (fg_km2_d2 hn hn0_14 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_379) (fg_km2_d2 hn hn1_14 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_413) (fg_km2_d2 hn hn1_14 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_379)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_414) (fg_km1_d2 hn hn1_16 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_414) (fg_km1_d2 hn hn0_16 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_373) (fg_km1_d2 hn hn1_16 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_373)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_414) (fg_km1_d2 hn hn1_17 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_414) (fg_km1_d2 hn hn0_17 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_373) (fg_km1_d2 hn hn1_17 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_373)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_414) (fg_km1_d1 hn hr0_14 rfl (le_of_ble rfl) s_M8_rim_p_414) (fg_km1_d2 hn hn0_18 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_373) (fg_km4 hn hn1_14 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_339)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_413) (fg_km1_d2 hn hn1_16 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_413) (fg_km1_d2 hn hn0_16 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_379) (fg_km1_d2 hn hn1_16 hr1_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_379)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_413) (fg_km1_d2 hn hn1_17 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_413) (fg_km1_d2 hn hn0_17 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_379) (fg_km1_d2 hn hn1_17 hr1_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_379)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_413) (fg_km1_d2 hn hn1_18 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_413) (fg_km1_d2 hn hn0_18 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_379) (fg_km1_d2 hn hn1_18 hr1_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_379)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_16 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_310) (fg_km1_d2 hn hn1_17 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_406) (fg_km2_d2 hn hn1_16 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_310) (fg_km1_d2 hn hn1_17 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_387)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_16 hr0_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_339) (fg_km1_d2 hn hn1_18 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_406) (fg_km2_d2 hn hn1_16 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_339) (fg_km1_d2 hn hn1_18 hr1_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_387)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_17 hr0_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_339) (fg_km1_d2 hn hn1_18 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_310) (fg_km2_d2 hn hn1_17 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_339) (fg_km4 hn hn1_17 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_339)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rim_p_419 : FcLB (evalCNF [[10, 15], [12, 16], [0, 14, 15], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]]) 15 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_292 s_M8_rim_p_418

theorem s_M8_rim_p_420 : FcLB (evalCNF [[10, 15], [12, 16], [0, 14, 15], [1, 8, 16], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]]) 17 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_179 s_M8_rim_p_419

theorem s_M8_rim_p_421 : FcLB (evalCNF [[10, 15], [12, 16], [0, 14, 15], [1, 8, 16], [9, 10, 18], [12, 13, 17], [13, 14, 18], [2, 8, 9, 17]]) 18 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_420

theorem s_M8_rim_p_422 : FcLB (evalCNF [[10, 15], [12, 16], [0, 14, 15], [1, 8, 16], [9, 10, 18], [13, 14, 18], [2, 8, 9, 17], [6, 12, 13, 17]]) 19 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_421

theorem s_M8_rim_p_423 : FcLB (evalCNF [[10, 15], [12, 16], [0, 14, 15], [1, 8, 16], [9, 10, 18], [2, 8, 9, 17], [6, 12, 13, 17], [7, 13, 14, 18]]) 20 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_422

theorem s_M8_rim_p_424 : FcLB (evalCNF [[10, 15], [12, 16], [0, 14, 15], [1, 8, 16], [2, 8, 9, 17], [3, 9, 10, 18], [6, 12, 13, 17], [7, 13, 14, 18]]) 21 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_423

theorem s_M8_rim_p_425 : FcLB (evalCNF [[8, 16], [10, 11], [11, 16]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_426 : FcLB (evalCNF [[17], [8, 16], [10, 11], [11, 16]]) 5 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_425

theorem s_M8_rim_p_427 : FcLB (evalCNF [[8, 16], [8, 17], [10, 11], [11, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_428 : FcLB (evalCNF [[8, 16], [8, 17], [10, 11], [11, 16], [13, 17]]) 7 :=
  cnf_split2 (v := 13) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_426 s_M8_rim_p_427

theorem s_M8_rim_p_429 : FcLB (evalCNF [[10, 11], [10, 18], [13, 18]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_430 : FcLB (evalCNF [[17], [10, 11], [10, 18], [13, 18]]) 5 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_429

theorem s_M8_rim_p_431 : FcLB (evalCNF [[10, 11], [10, 18], [13, 17], [13, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_432 : FcLB (evalCNF [[8, 17], [10, 11], [10, 18], [13, 17], [13, 18]]) 7 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_430 s_M8_rim_p_431

theorem s_M8_rim_p_433 : FcLB (evalCNF [[8, 17], [13, 17], [13, 18]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_434 : FcLB (evalCNF [[16], [8, 17], [13, 17], [13, 18]]) 5 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_433

theorem s_M8_rim_p_435 : FcLB (evalCNF [[8, 16], [8, 17], [13, 17], [13, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_436 : FcLB (evalCNF [[8, 16], [8, 17], [11, 16], [13, 17], [13, 18]]) 7 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_434 s_M8_rim_p_435

theorem s_M8_rim_p_437 : FcLB (evalCNF [[10, 11], [10, 18], [11, 16]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_438 : FcLB (evalCNF [[8], [10, 11], [10, 18], [11, 16]]) 5 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_437

theorem s_M8_rim_p_439 : FcLB (evalCNF [[8, 16], [10, 11], [10, 18], [11, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_440 : FcLB (evalCNF [[8, 16], [8, 17], [10, 11], [10, 18], [11, 16]]) 7 :=
  cnf_split2 (v := 17) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_438 s_M8_rim_p_439

theorem s_M8_rim_p_441 : FcLB (evalCNF [[10, 18], [13, 17], [13, 18]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_442 : FcLB (evalCNF [[8], [10, 18], [13, 17], [13, 18]]) 5 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_441

theorem s_M8_rim_p_443 : FcLB (evalCNF [[8, 17], [10, 18], [13, 17], [13, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_444 : FcLB (evalCNF [[8, 16], [8, 17], [10, 18], [13, 17], [13, 18]]) 7 :=
  cnf_split2 (v := 16) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_442 s_M8_rim_p_443

theorem s_M8_rim_p_445 : FcLB (evalCNF [[10, 18], [13, 17], [13, 18]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_446 : FcLB (evalCNF [[11], [10, 18], [13, 17], [13, 18]]) 5 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_445

theorem s_M8_rim_p_447 : FcLB (evalCNF [[10, 11], [10, 18], [13, 17], [13, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_448 : FcLB (evalCNF [[10, 11], [10, 18], [11, 16], [13, 17], [13, 18]]) 7 :=
  cnf_split2 (v := 16) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_446 s_M8_rim_p_447

theorem s_M8_rim_p_449 : FcLB (evalCNF [[8, 16], [10, 11], [11, 16]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_450 : FcLB (evalCNF [[18], [8, 16], [10, 11], [11, 16]]) 5 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_449

theorem s_M8_rim_p_451 : FcLB (evalCNF [[8, 16], [10, 11], [10, 18], [11, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_452 : FcLB (evalCNF [[8, 16], [10, 11], [10, 18], [11, 16], [13, 18]]) 7 :=
  cnf_split2 (v := 13) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_450 s_M8_rim_p_451

theorem s_M8_rim_p_453 : FcLB (evalCNF [[16], [10, 11], [10, 18], [13, 18]]) 5 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_429

theorem s_M8_rim_p_454 : FcLB (evalCNF [[16], [17], [10, 11], [10, 18], [13, 18]]) 6 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_453

theorem s_M8_rim_p_455 : FcLB (evalCNF [[8], [10, 18], [13, 17], [13, 18]]) 5 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_445

theorem s_M8_rim_p_456 : FcLB (evalCNF [[8], [11], [10, 18], [13, 17], [13, 18]]) 6 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_455

theorem s_M8_rim_p_457 : FcLB (evalCNF [[8, 16], [8, 17], [13, 17]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_458 : FcLB (evalCNF [[18], [8, 16], [8, 17], [13, 17]]) 5 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_457

theorem s_M8_rim_p_459 : FcLB (evalCNF [[11], [18], [8, 16], [8, 17], [13, 17]]) 6 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_458

theorem s_M8_rim_p_460 : FcLB (evalCNF [[17], [18], [8, 16], [10, 11], [11, 16]]) 6 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_450

theorem s_M8_rim_p_461 : FcLB (evalCNF [[10], [16], [8, 17], [13, 17], [13, 18]]) 6 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_434

theorem s_M8_rim_p_462 : FcLB (evalCNF [[8, 16], [8, 17], [11, 16]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_463 : FcLB (evalCNF [[13], [8, 16], [8, 17], [11, 16]]) 5 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_462

theorem s_M8_rim_p_464 : FcLB (evalCNF [[10], [13], [8, 16], [8, 17], [11, 16]]) 6 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_463

theorem s_M8_rim_p_465 : FcLB (evalCNF [[8, 16], [8, 17], [10, 11], [10, 18], [11, 16], [13, 17], [13, 18]]) 10 :=
  have hn : isNormCNF [[8, 16], [8, 17], [10, 11], [10, 18], [11, 16], [13, 17], [13, 18]] = true := rfl
  have hr0_8 : restrictCNF [[8, 16], [8, 17], [10, 11], [10, 18], [11, 16], [13, 17], [13, 18]] 8 false = [[16], [17], [10, 11], [10, 18], [13, 18]] := rfl
  have hn0_8 : isNormCNF [[16], [17], [10, 11], [10, 18], [13, 18]] = true := rfl
  have hr1_8 : restrictCNF [[8, 16], [8, 17], [10, 11], [10, 18], [11, 16], [13, 17], [13, 18]] 8 true = [[10, 11], [10, 18], [11, 16], [13, 17], [13, 18]] := rfl
  have hn1_8 : isNormCNF [[10, 11], [10, 18], [11, 16], [13, 17], [13, 18]] = true := rfl
  have hr0_10 : restrictCNF [[8, 16], [8, 17], [10, 11], [10, 18], [11, 16], [13, 17], [13, 18]] 10 false = [[11], [18], [8, 16], [8, 17], [13, 17]] := rfl
  have hn0_10 : isNormCNF [[11], [18], [8, 16], [8, 17], [13, 17]] = true := rfl
  have hr1_10 : restrictCNF [[8, 16], [8, 17], [10, 11], [10, 18], [11, 16], [13, 17], [13, 18]] 10 true = [[8, 16], [8, 17], [11, 16], [13, 17], [13, 18]] := rfl
  have hn1_10 : isNormCNF [[8, 16], [8, 17], [11, 16], [13, 17], [13, 18]] = true := rfl
  have hr0_11 : restrictCNF [[8, 16], [8, 17], [10, 11], [10, 18], [11, 16], [13, 17], [13, 18]] 11 false = [[10], [16], [8, 17], [13, 17], [13, 18]] := rfl
  have hn0_11 : isNormCNF [[10], [16], [8, 17], [13, 17], [13, 18]] = true := rfl
  have hr1_11 : restrictCNF [[8, 16], [8, 17], [10, 11], [10, 18], [11, 16], [13, 17], [13, 18]] 11 true = [[8, 16], [8, 17], [10, 18], [13, 17], [13, 18]] := rfl
  have hn1_11 : isNormCNF [[8, 16], [8, 17], [10, 18], [13, 17], [13, 18]] = true := rfl
  have hr0_13 : restrictCNF [[8, 16], [8, 17], [10, 11], [10, 18], [11, 16], [13, 17], [13, 18]] 13 false = [[17], [18], [8, 16], [10, 11], [11, 16]] := rfl
  have hn0_13 : isNormCNF [[17], [18], [8, 16], [10, 11], [11, 16]] = true := rfl
  have hr1_13 : restrictCNF [[8, 16], [8, 17], [10, 11], [10, 18], [11, 16], [13, 17], [13, 18]] 13 true = [[8, 16], [8, 17], [10, 11], [10, 18], [11, 16]] := rfl
  have hr0_16 : restrictCNF [[8, 16], [8, 17], [10, 11], [10, 18], [11, 16], [13, 17], [13, 18]] 16 false = [[8], [11], [10, 18], [13, 17], [13, 18]] := rfl
  have hn0_16 : isNormCNF [[8], [11], [10, 18], [13, 17], [13, 18]] = true := rfl
  have hr1_16 : restrictCNF [[8, 16], [8, 17], [10, 11], [10, 18], [11, 16], [13, 17], [13, 18]] 16 true = [[8, 17], [10, 11], [10, 18], [13, 17], [13, 18]] := rfl
  have hn1_16 : isNormCNF [[8, 17], [10, 11], [10, 18], [13, 17], [13, 18]] = true := rfl
  have hr0_17 : restrictCNF [[8, 16], [8, 17], [10, 11], [10, 18], [11, 16], [13, 17], [13, 18]] 17 false = [[8], [13], [10, 11], [10, 18], [11, 16]] := rfl
  have hn0_17 : isNormCNF [[8], [13], [10, 11], [10, 18], [11, 16]] = true := rfl
  have hr1_17 : restrictCNF [[8, 16], [8, 17], [10, 11], [10, 18], [11, 16], [13, 17], [13, 18]] 17 true = [[8, 16], [10, 11], [10, 18], [11, 16], [13, 18]] := rfl
  have hn1_17 : isNormCNF [[8, 16], [10, 11], [10, 18], [11, 16], [13, 18]] = true := rfl
  have hr0_18 : restrictCNF [[8, 16], [8, 17], [10, 11], [10, 18], [11, 16], [13, 17], [13, 18]] 18 false = [[10], [13], [8, 16], [8, 17], [11, 16]] := rfl
  have hn0_18 : isNormCNF [[10], [13], [8, 16], [8, 17], [11, 16]] = true := rfl
  have hr1_18 : restrictCNF [[8, 16], [8, 17], [10, 11], [10, 18], [11, 16], [13, 17], [13, 18]] 18 true = [[8, 16], [8, 17], [10, 11], [11, 16], [13, 17]] := rfl
  have hn1_18 : isNormCNF [[8, 16], [8, 17], [10, 11], [11, 16], [13, 17]] = true := rfl
  cnf_first_gate (vs := [8, 10, 11, 13, 16, 17, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_459 rfl (le_of_ble rfl) s_M8_rim_p_436) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_436) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_448) (fg_km2_d2 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_436)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_454 rfl (le_of_ble rfl) s_M8_rim_p_448) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_444) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_448) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_448)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_460 rfl (le_of_ble rfl) s_M8_rim_p_440) (fg_km2_d2 hn hn0_8 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_440) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_448) (fg_km2_d2 hn hn1_8 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_440)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_456 rfl (le_of_ble rfl) s_M8_rim_p_432) (fg_km2_d2 hn hn0_8 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_432) (fg_km1_d2 hn hn0_16 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_448) (fg_km2_d2 hn hn1_8 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_432)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_8 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_454 rfl (le_of_ble rfl) s_M8_rim_p_448) (fg_km2_d2 hn hn0_8 hr0_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_452) (fg_km1_d2 hn hn0_17 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_448) (fg_km1_d2 hn hn1_17 hr1_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_448)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_464 rfl (le_of_ble rfl) s_M8_rim_p_428) (fg_km2_d2 hn hn0_8 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_428) (fg_km1_d2 hn hn0_18 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_448) (fg_km2_d2 hn hn1_8 hr1_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_428)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_459 rfl (le_of_ble rfl) s_M8_rim_p_436) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_444) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_436) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_436)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_460 rfl (le_of_ble rfl) s_M8_rim_p_440) (fg_km2_d2 hn hn0_10 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_440) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_436) (fg_km2_d2 hn hn1_10 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_440)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_456 rfl (le_of_ble rfl) s_M8_rim_p_432) (fg_km2_d2 hn hn0_10 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_432) (fg_km1_d2 hn hn0_16 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_436) (fg_km2_d2 hn hn1_10 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_432)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_10 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_459 rfl (le_of_ble rfl) s_M8_rim_p_436) (fg_km2_d2 hn hn0_10 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_452) (fg_km1_d2 hn hn0_17 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_436) (fg_km1_d2 hn hn1_17 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_436)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_10 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_459 rfl (le_of_ble rfl) s_M8_rim_p_436) (fg_km2_d2 hn hn0_10 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_428) (fg_km1_d2 hn hn0_18 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_436) (fg_km1_d2 hn hn1_18 hr1_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_436)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_460 rfl (le_of_ble rfl) s_M8_rim_p_440) (fg_km2_d2 hn hn0_11 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_440) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_444) (fg_km2_d2 hn hn1_11 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_440)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_456 rfl (le_of_ble rfl) s_M8_rim_p_432) (fg_km2_d2 hn hn0_11 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_432) (fg_km1_d2 hn hn0_16 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_444) (fg_km2_d2 hn hn1_11 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_432)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_11 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_461 rfl (le_of_ble rfl) s_M8_rim_p_444) (fg_km2_d2 hn hn0_11 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_452) (fg_km1_d2 hn hn0_17 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_444) (fg_km1_d2 hn hn1_17 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_444)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_464 rfl (le_of_ble rfl) s_M8_rim_p_428) (fg_km2_d2 hn hn0_11 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_428) (fg_km1_d2 hn hn0_18 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_444) (fg_km2_d2 hn hn1_11 hr1_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_428)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_460 rfl (le_of_ble rfl) s_M8_rim_p_440) (fg_km2_d2 hn hn0_13 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_432) (fg_km1_d2 hn hn0_16 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_440) (fg_km1_d2 hn hn1_16 hr1_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_440)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_13 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_460 rfl (le_of_ble rfl) s_M8_rim_p_440) (fg_km2_d2 hn hn0_13 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_452) (fg_km1_d2 hn hn0_17 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_440) (fg_km1_d2 hn hn1_17 hr1_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_440)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_13 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_460 rfl (le_of_ble rfl) s_M8_rim_p_440) (fg_km2_d2 hn hn0_13 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_428) (fg_km1_d2 hn hn0_18 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_440) (fg_km1_d2 hn hn1_18 hr1_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_440)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_16 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_456 rfl (le_of_ble rfl) s_M8_rim_p_432) (fg_km2_d2 hn hn0_16 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_452) (fg_km1_d2 hn hn0_17 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_432) (fg_km1_d2 hn hn1_17 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_432)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_16 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_456 rfl (le_of_ble rfl) s_M8_rim_p_432) (fg_km2_d2 hn hn0_16 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_428) (fg_km1_d2 hn hn0_18 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_432) (fg_km1_d2 hn hn1_18 hr1_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_432)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_17 hr0_17 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_464 rfl (le_of_ble rfl) s_M8_rim_p_428) (fg_km2_d2 hn hn0_17 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_428) (fg_km1_d2 hn hn0_18 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_452) (fg_km2_d2 hn hn1_17 hr1_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_428)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rim_p_466 : FcLB (evalCNF [[8, 16], [8, 17], [10, 11], [10, 18], [13, 18], [11, 12, 16], [12, 13, 17]]) 11 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_465

theorem s_M8_rim_p_467 : FcLB (evalCNF [[8, 16], [10, 11], [13, 18], [8, 9, 17], [9, 10, 18], [11, 12, 16], [12, 13, 17]]) 12 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_466

theorem s_M8_rim_p_468 : FcLB (evalCNF [[9, 10], [10, 11], [12, 17], [11, 12, 16]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_469 : FcLB (evalCNF [[8, 16], [8, 17], [12, 17], [11, 12, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_470 : FcLB (evalCNF [[8, 16], [12, 17], [11, 12, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_471 : FcLB (evalCNF [[8, 16], [12, 17], [8, 9, 17], [11, 12, 16]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_469 s_M8_rim_p_470

theorem s_M8_rim_p_472 : FcLB (evalCNF [[8, 16], [9, 10], [10, 11], [11, 12, 16]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_473 : FcLB (evalCNF [[9, 10], [10, 11], [12, 17], [8, 9, 17]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_474 : FcLB (evalCNF [[10, 11], [12, 17], [11, 12, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_475 : FcLB (evalCNF [[8, 16], [10, 11], [11, 12, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_476 : FcLB (evalCNF [[12, 17]]) 1 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_182

theorem s_M8_rim_p_477 : FcLB (evalCNF [[11], [12, 17]]) 2 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_476

theorem s_M8_rim_p_478 : FcLB (evalCNF [[10, 11], [12, 17]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_477

theorem s_M8_rim_p_479 : FcLB (evalCNF [[16], [10, 11], [12, 17]]) 4 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_478

theorem s_M8_rim_p_480 : FcLB (evalCNF [[8, 16]]) 1 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_344

theorem s_M8_rim_p_481 : FcLB (evalCNF [[11], [8, 16]]) 2 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_480

theorem s_M8_rim_p_482 : FcLB (evalCNF [[8, 16], [10, 11]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_481

theorem s_M8_rim_p_483 : FcLB (evalCNF [[12], [8, 16], [10, 11]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_482

theorem s_M8_rim_p_484 : FcLB (evalCNF [[11]]) 0 :=
  cnf_triv [[11]]

theorem s_M8_rim_p_485 : FcLB (evalCNF [[10, 11]]) 1 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_484

theorem s_M8_rim_p_486 : FcLB (evalCNF [[12], [10, 11]]) 2 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_485

theorem s_M8_rim_p_487 : FcLB (evalCNF [[12], [16], [10, 11]]) 3 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_486

theorem s_M8_rim_p_488 : FcLB (evalCNF [[8, 16], [10, 11], [12, 17], [11, 12, 16]]) 7 :=
  cnf_f1_pair_cc (v1 := 8) (v2 := 17) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_474 s_M8_rim_p_475 s_M8_rim_p_479 s_M8_rim_p_483 s_M8_rim_p_487

theorem s_M8_rim_p_489 : FcLB (evalCNF [[8, 16], [9, 10], [10, 11], [8, 9, 17]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_490 : FcLB (evalCNF [[8, 9], [8, 16], [9, 10], [10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_491 : FcLB (evalCNF [[12], [8, 9], [8, 16], [9, 10], [10, 11]]) 6 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_490

theorem s_M8_rim_p_492 : FcLB (evalCNF [[9, 10], [9, 17], [10, 11], [12, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_493 : FcLB (evalCNF [[16], [9, 10], [9, 17], [10, 11], [12, 17]]) 6 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_492

theorem s_M8_rim_p_494 : FcLB (evalCNF [[8, 16], [8, 17], [12, 17], [11, 12, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_495 : FcLB (evalCNF [[10], [8, 16], [8, 17], [12, 17], [11, 12, 16]]) 6 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_494

theorem s_M8_rim_p_496 : FcLB (evalCNF [[8, 16], [9, 10], [10, 11], [11, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_497 : FcLB (evalCNF [[17], [8, 16], [9, 10], [10, 11], [11, 16]]) 6 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_496

theorem s_M8_rim_p_498 : FcLB (evalCNF [[9, 10], [10, 11], [11, 12], [12, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_499 : FcLB (evalCNF [[8], [9, 10], [10, 11], [11, 12], [12, 17]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_498

end FcKernel.Certs
