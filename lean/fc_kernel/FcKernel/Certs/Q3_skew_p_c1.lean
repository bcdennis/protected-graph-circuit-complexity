import FcKernel.CertHelpers
import FcKernel.Certs.Q3_skew_p_c0

namespace FcKernel.Certs

theorem s_Q3_skew_p_250 : FcLB (evalCNF [[8, 9], [8, 12], [12, 13], [14, 16], [6, 15, 17], [9, 14, 15], [13, 16, 17]]) 12 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_240

theorem s_Q3_skew_p_251 : FcLB (evalCNF [[1], [8, 9], [8, 12], [12, 13], [14, 16], [6, 15, 17], [9, 14, 15], [13, 16, 17]]) 13 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_250

theorem s_Q3_skew_p_252 : FcLB (evalCNF [[1, 11], [8, 9], [8, 12], [12, 13], [15, 17], [9, 14, 15], [11, 14, 16], [13, 16, 17]]) 13 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_248

theorem s_Q3_skew_p_253 : FcLB (evalCNF [[13, 16], [14, 16]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Q3_skew_p_254 : FcLB (evalCNF [[12], [13, 16], [14, 16]]) 3 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_253

theorem s_Q3_skew_p_255 : FcLB (evalCNF [[9], [12], [13, 16], [14, 16]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_254

theorem s_Q3_skew_p_256 : FcLB (evalCNF [[9, 14], [12, 13], [13, 16], [14, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_skew_p_257 : FcLB (evalCNF [[8, 9], [9, 14], [13, 16], [14, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_skew_p_258 : FcLB (evalCNF [[8, 9], [8, 12], [12, 13], [13, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_skew_p_259 : FcLB (evalCNF [[8, 9], [8, 12], [9, 14], [12, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_skew_p_260 : FcLB (evalCNF [[12, 13], [13, 16]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Q3_skew_p_261 : FcLB (evalCNF [[14], [12, 13], [13, 16]]) 3 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_260

theorem s_Q3_skew_p_262 : FcLB (evalCNF [[8], [14], [12, 13], [13, 16]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_261

theorem s_Q3_skew_p_263 : FcLB (evalCNF [[9, 14], [14, 16]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Q3_skew_p_264 : FcLB (evalCNF [[13], [9, 14], [14, 16]]) 3 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_263

theorem s_Q3_skew_p_265 : FcLB (evalCNF [[8], [13], [9, 14], [14, 16]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_264

theorem s_Q3_skew_p_266 : FcLB (evalCNF [[16], [8, 9], [9, 14]]) 3 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_155

theorem s_Q3_skew_p_267 : FcLB (evalCNF [[12], [16], [8, 9], [9, 14]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_266

theorem s_Q3_skew_p_268 : FcLB (evalCNF [[16], [8, 12], [12, 13]]) 3 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_63

theorem s_Q3_skew_p_269 : FcLB (evalCNF [[9], [16], [8, 12], [12, 13]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_268

theorem s_Q3_skew_p_270 : FcLB (evalCNF [[8, 9], [8, 12], [9, 14], [12, 13], [13, 16], [14, 16]]) 8 :=
  have hn : isNormCNF [[8, 9], [8, 12], [9, 14], [12, 13], [13, 16], [14, 16]] = true := rfl
  have hr0_8 : restrictCNF [[8, 9], [8, 12], [9, 14], [12, 13], [13, 16], [14, 16]] 8 false = [[9], [12], [13, 16], [14, 16]] := rfl
  have hn0_8 : isNormCNF [[9], [12], [13, 16], [14, 16]] = true := rfl
  have hr1_8 : restrictCNF [[8, 9], [8, 12], [9, 14], [12, 13], [13, 16], [14, 16]] 8 true = [[9, 14], [12, 13], [13, 16], [14, 16]] := rfl
  have hr0_9 : restrictCNF [[8, 9], [8, 12], [9, 14], [12, 13], [13, 16], [14, 16]] 9 false = [[8], [14], [12, 13], [13, 16]] := rfl
  have hn0_9 : isNormCNF [[8], [14], [12, 13], [13, 16]] = true := rfl
  have hr1_9 : restrictCNF [[8, 9], [8, 12], [9, 14], [12, 13], [13, 16], [14, 16]] 9 true = [[8, 12], [12, 13], [13, 16], [14, 16]] := rfl
  have hn1_9 : isNormCNF [[8, 12], [12, 13], [13, 16], [14, 16]] = true := rfl
  have hr0_12 : restrictCNF [[8, 9], [8, 12], [9, 14], [12, 13], [13, 16], [14, 16]] 12 false = [[8], [13], [9, 14], [14, 16]] := rfl
  have hn0_12 : isNormCNF [[8], [13], [9, 14], [14, 16]] = true := rfl
  have hr1_12 : restrictCNF [[8, 9], [8, 12], [9, 14], [12, 13], [13, 16], [14, 16]] 12 true = [[8, 9], [9, 14], [13, 16], [14, 16]] := rfl
  have hn1_12 : isNormCNF [[8, 9], [9, 14], [13, 16], [14, 16]] = true := rfl
  have hr0_13 : restrictCNF [[8, 9], [8, 12], [9, 14], [12, 13], [13, 16], [14, 16]] 13 false = [[12], [16], [8, 9], [9, 14]] := rfl
  have hn0_13 : isNormCNF [[12], [16], [8, 9], [9, 14]] = true := rfl
  have hr1_13 : restrictCNF [[8, 9], [8, 12], [9, 14], [12, 13], [13, 16], [14, 16]] 13 true = [[8, 9], [8, 12], [9, 14], [14, 16]] := rfl
  have hn1_13 : isNormCNF [[8, 9], [8, 12], [9, 14], [14, 16]] = true := rfl
  have hr0_14 : restrictCNF [[8, 9], [8, 12], [9, 14], [12, 13], [13, 16], [14, 16]] 14 false = [[9], [16], [8, 12], [12, 13]] := rfl
  have hn0_14 : isNormCNF [[9], [16], [8, 12], [12, 13]] = true := rfl
  have hr1_14 : restrictCNF [[8, 9], [8, 12], [9, 14], [12, 13], [13, 16], [14, 16]] 14 true = [[8, 9], [8, 12], [12, 13], [13, 16]] := rfl
  have hn1_14 : isNormCNF [[8, 9], [8, 12], [12, 13], [13, 16]] = true := rfl
  have hr0_16 : restrictCNF [[8, 9], [8, 12], [9, 14], [12, 13], [13, 16], [14, 16]] 16 false = [[13], [14], [8, 9], [8, 12]] := rfl
  have hn0_16 : isNormCNF [[13], [14], [8, 9], [8, 12]] = true := rfl
  have hr1_16 : restrictCNF [[8, 9], [8, 12], [9, 14], [12, 13], [13, 16], [14, 16]] 16 true = [[8, 9], [8, 12], [9, 14], [12, 13]] := rfl
  have hn1_16 : isNormCNF [[8, 9], [8, 12], [9, 14], [12, 13]] = true := rfl
  cnf_first_gate (vs := [8, 9, 12, 13, 14, 16]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_skew_p_255 rfl (le_of_ble rfl) s_Q3_skew_p_256) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_Q3_skew_p_233) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_skew_p_256) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_Q3_skew_p_256)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_255 rfl (le_of_ble rfl) s_Q3_skew_p_256) (fg_km2_d2 hn hn0_8 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_257) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_256) (fg_km1_d2 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_256)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_255 rfl (le_of_ble rfl) s_Q3_skew_p_256) (fg_km2_d2 hn hn0_8 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_228) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_256) (fg_km1_d2 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_256)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_255 rfl (le_of_ble rfl) s_Q3_skew_p_256) (fg_km2_d2 hn hn0_8 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_258) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_256) (fg_km1_d2 hn hn1_14 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_256)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_8 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_255 rfl (le_of_ble rfl) s_Q3_skew_p_256) (fg_km2_d2 hn hn0_8 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_259) (fg_km1_d2 hn hn0_16 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_256) (fg_km1_d2 hn hn1_16 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_256)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_262 rfl (le_of_ble rfl) s_Q3_skew_p_233) (fg_km2_d2 hn hn0_9 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_257) (fg_km1_d2 hn hn0_12 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_233) (fg_km1_d2 hn hn1_12 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_233)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_262 rfl (le_of_ble rfl) s_Q3_skew_p_233) (fg_km2_d2 hn hn0_9 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_228) (fg_km1_d2 hn hn0_13 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_233) (fg_km1_d2 hn hn1_13 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_233)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_262 rfl (le_of_ble rfl) s_Q3_skew_p_233) (fg_km2_d2 hn hn0_9 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_258) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_233) (fg_km1_d2 hn hn1_14 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_233)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_262 rfl (le_of_ble rfl) s_Q3_skew_p_233) (fg_km2_d2 hn hn0_9 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_259) (fg_km1_d2 hn hn0_16 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_233) (fg_km1_d2 hn hn1_16 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_233)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_265 rfl (le_of_ble rfl) s_Q3_skew_p_257) (fg_km2_d2 hn hn0_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_228) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_257) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_257)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_265 rfl (le_of_ble rfl) s_Q3_skew_p_257) (fg_km2_d2 hn hn0_12 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_258) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_257) (fg_km1_d2 hn hn1_14 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_257)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_265 rfl (le_of_ble rfl) s_Q3_skew_p_257) (fg_km2_d2 hn hn0_12 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_259) (fg_km1_d2 hn hn0_16 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_257) (fg_km1_d2 hn hn1_16 hr1_12 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_257)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_267 rfl (le_of_ble rfl) s_Q3_skew_p_228) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_258) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_228) (fg_km1_d2 hn hn1_14 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_228)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_267 rfl (le_of_ble rfl) s_Q3_skew_p_228) (fg_km2_d2 hn hn0_13 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_259) (fg_km1_d2 hn hn0_16 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_228) (fg_km1_d2 hn hn1_16 hr1_13 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_228)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_14 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_269 rfl (le_of_ble rfl) s_Q3_skew_p_258) (fg_km2_d2 hn hn0_14 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_259) (fg_km1_d2 hn hn0_16 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_258) (fg_km1_d2 hn hn1_16 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_258)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_Q3_skew_p_271 : FcLB (evalCNF [[8, 9], [8, 12], [9, 14], [12, 13], [14, 16], [13, 16, 17]]) 9 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_270

theorem s_Q3_skew_p_272 : FcLB (evalCNF [[8, 9], [8, 12], [12, 13], [14, 16], [9, 14, 15], [13, 16, 17]]) 10 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_271

theorem s_Q3_skew_p_273 : FcLB (evalCNF [[8, 9], [8, 12], [12, 13], [9, 14, 15], [11, 14, 16], [13, 16, 17]]) 11 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_272

theorem s_Q3_skew_p_274 : FcLB (evalCNF [[1, 11], [8, 9], [8, 12], [12, 13], [9, 14, 15], [11, 14, 16], [13, 16, 17]]) 12 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_273

theorem s_Q3_skew_p_275 : FcLB (evalCNF [[8, 12], [12, 13], [13, 16]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_skew_p_276 : FcLB (evalCNF [[9], [8, 12], [12, 13], [13, 16]]) 5 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_275

theorem s_Q3_skew_p_277 : FcLB (evalCNF [[8, 9], [8, 12], [9, 14], [12, 13], [13, 16]]) 7 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_skew_p_276 s_Q3_skew_p_258

theorem s_Q3_skew_p_278 : FcLB (evalCNF [[8, 9], [8, 12], [9, 14], [12, 13], [13, 16, 17]]) 8 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_277

theorem s_Q3_skew_p_279 : FcLB (evalCNF [[6, 17], [8, 9], [8, 12], [9, 14], [12, 13], [13, 16, 17]]) 9 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_278

theorem s_Q3_skew_p_280 : FcLB (evalCNF [[11], [6, 17], [8, 9], [8, 12], [9, 14], [12, 13], [13, 16, 17]]) 10 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_279

theorem s_Q3_skew_p_281 : FcLB (evalCNF [[8, 9], [8, 12], [9, 14], [12, 13], [11, 14, 16], [13, 16, 17]]) 10 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_271

theorem s_Q3_skew_p_282 : FcLB (evalCNF [[6, 17], [8, 9], [8, 12], [9, 14], [12, 13], [11, 14, 16], [13, 16, 17]]) 11 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_281

theorem s_Q3_skew_p_283 : FcLB (evalCNF [[6, 17], [8, 9], [8, 12], [9, 14], [12, 13], [14, 16], [13, 16, 17]]) 10 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_271

theorem s_Q3_skew_p_284 : FcLB (evalCNF [[1], [6, 17], [8, 9], [8, 12], [9, 14], [12, 13], [14, 16], [13, 16, 17]]) 11 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_283

theorem s_Q3_skew_p_285 : FcLB (evalCNF [[8, 9], [8, 12], [12, 13]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_skew_p_286 : FcLB (evalCNF [[14], [8, 9], [8, 12], [12, 13]]) 5 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_285

theorem s_Q3_skew_p_287 : FcLB (evalCNF [[8, 9], [8, 12], [9, 14], [11, 14], [12, 13]]) 7 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_skew_p_286 s_Q3_skew_p_259

theorem s_Q3_skew_p_288 : FcLB (evalCNF [[8, 9], [8, 12], [9, 14], [12, 13], [11, 14, 16]]) 8 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_287

theorem s_Q3_skew_p_289 : FcLB (evalCNF [[1, 11], [8, 9], [8, 12], [9, 14], [12, 13], [11, 14, 16]]) 9 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_288

theorem s_Q3_skew_p_290 : FcLB (evalCNF [[17], [1, 11], [8, 9], [8, 12], [9, 14], [12, 13], [11, 14, 16]]) 10 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_289

theorem s_Q3_skew_p_291 : FcLB (evalCNF [[1, 11], [8, 9], [8, 12], [9, 14], [12, 13], [11, 14, 16], [13, 16, 17]]) 11 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_281

theorem s_Q3_skew_p_292 : FcLB (evalCNF [[8, 9], [8, 12], [9, 14], [12, 13], [13, 16], [11, 14, 16]]) 9 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_270

theorem s_Q3_skew_p_293 : FcLB (evalCNF [[1, 11], [8, 9], [8, 12], [9, 14], [12, 13], [13, 16], [11, 14, 16]]) 10 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_292

theorem s_Q3_skew_p_294 : FcLB (evalCNF [[6], [1, 11], [8, 9], [8, 12], [9, 14], [12, 13], [13, 16], [11, 14, 16]]) 11 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_293

theorem s_Q3_skew_p_295 : FcLB (evalCNF [[11, 16], [12, 13], [13, 16, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_skew_p_296 : FcLB (evalCNF [[6, 17], [12, 13], [13, 16, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_skew_p_297 : FcLB (evalCNF [[11]]) 0 :=
  cnf_triv [[11]]

theorem s_Q3_skew_p_298 : FcLB (evalCNF [[11, 16]]) 1 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_297

theorem s_Q3_skew_p_299 : FcLB (evalCNF [[12], [11, 16]]) 2 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_298

theorem s_Q3_skew_p_300 : FcLB (evalCNF [[11, 16], [12, 13]]) 3 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_299

theorem s_Q3_skew_p_301 : FcLB (evalCNF [[17], [11, 16], [12, 13]]) 4 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_300

theorem s_Q3_skew_p_302 : FcLB (evalCNF [[6]]) 0 :=
  cnf_triv [[6]]

theorem s_Q3_skew_p_303 : FcLB (evalCNF [[6, 17]]) 1 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_302

theorem s_Q3_skew_p_304 : FcLB (evalCNF [[12], [6, 17]]) 2 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_303

theorem s_Q3_skew_p_305 : FcLB (evalCNF [[6, 17], [12, 13]]) 3 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_304

theorem s_Q3_skew_p_306 : FcLB (evalCNF [[16], [6, 17], [12, 13]]) 4 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_305

theorem s_Q3_skew_p_307 : FcLB (evalCNF [[12]]) 0 :=
  cnf_triv [[12]]

theorem s_Q3_skew_p_308 : FcLB (evalCNF [[12, 13]]) 1 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_307

theorem s_Q3_skew_p_309 : FcLB (evalCNF [[17], [12, 13]]) 2 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_308

theorem s_Q3_skew_p_310 : FcLB (evalCNF [[16], [17], [12, 13]]) 3 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_309

theorem s_Q3_skew_p_311 : FcLB (evalCNF [[6, 17], [11, 16], [12, 13], [13, 16, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 6) (v2 := 11) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Q3_skew_p_295 s_Q3_skew_p_296 s_Q3_skew_p_301 s_Q3_skew_p_306 s_Q3_skew_p_310

theorem s_Q3_skew_p_312 : FcLB (evalCNF [[6, 17], [12, 13], [11, 14, 16], [13, 16, 17]]) 8 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_311

theorem s_Q3_skew_p_313 : FcLB (evalCNF [[6, 17], [9, 14], [12, 13], [11, 14, 16], [13, 16, 17]]) 9 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_312

theorem s_Q3_skew_p_314 : FcLB (evalCNF [[1, 11], [6, 17], [12, 13], [11, 14, 16], [13, 16, 17]]) 9 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_312

theorem s_Q3_skew_p_315 : FcLB (evalCNF [[9], [6, 17], [12, 13], [13, 16, 17]]) 6 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_296

theorem s_Q3_skew_p_316 : FcLB (evalCNF [[6, 17], [9, 14], [12, 13], [13, 16, 17]]) 7 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_315

theorem s_Q3_skew_p_317 : FcLB (evalCNF [[11], [6, 17], [9, 14], [12, 13], [13, 16, 17]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_316

theorem s_Q3_skew_p_318 : FcLB (evalCNF [[1], [6, 17], [12, 13], [13, 16, 17]]) 6 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_296

theorem s_Q3_skew_p_319 : FcLB (evalCNF [[1, 11], [6, 17], [12, 13], [13, 16, 17]]) 7 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_318

theorem s_Q3_skew_p_320 : FcLB (evalCNF [[14], [1, 11], [6, 17], [12, 13], [13, 16, 17]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_319

theorem s_Q3_skew_p_321 : FcLB (evalCNF [[14], [6, 17], [12, 13], [13, 16, 17]]) 6 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_296

theorem s_Q3_skew_p_322 : FcLB (evalCNF [[11], [14], [6, 17], [12, 13], [13, 16, 17]]) 7 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_321

theorem s_Q3_skew_p_323 : FcLB (evalCNF [[1, 11], [6, 17], [9, 14], [12, 13], [11, 14, 16], [13, 16, 17]]) 11 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 9) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Q3_skew_p_313 s_Q3_skew_p_314 s_Q3_skew_p_317 s_Q3_skew_p_320 s_Q3_skew_p_322

theorem s_Q3_skew_p_324 : FcLB (evalCNF [[6, 17], [8, 12], [11, 16], [12, 13], [13, 16, 17]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_311

theorem s_Q3_skew_p_325 : FcLB (evalCNF [[6, 17], [8, 12], [12, 13], [11, 14, 16], [13, 16, 17]]) 9 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_324

theorem s_Q3_skew_p_326 : FcLB (evalCNF [[1, 11], [6, 17], [8, 12], [12, 13], [11, 14, 16], [13, 16, 17]]) 10 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_325

theorem s_Q3_skew_p_327 : FcLB (evalCNF [[17], [8, 9], [9, 14], [14, 16]]) 5 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_226

theorem s_Q3_skew_p_328 : FcLB (evalCNF [[8, 9], [9, 14], [14, 16], [16, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_skew_p_329 : FcLB (evalCNF [[6, 17], [8, 9], [9, 14], [14, 16], [16, 17]]) 7 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_skew_p_327 s_Q3_skew_p_328

theorem s_Q3_skew_p_330 : FcLB (evalCNF [[6, 17], [8, 9], [9, 14], [14, 16], [13, 16, 17]]) 8 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_329

theorem s_Q3_skew_p_331 : FcLB (evalCNF [[6, 17], [8, 9], [9, 14], [11, 14, 16], [13, 16, 17]]) 9 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_330

theorem s_Q3_skew_p_332 : FcLB (evalCNF [[1, 11], [6, 17], [8, 9], [9, 14], [11, 14, 16], [13, 16, 17]]) 10 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_331

theorem s_Q3_skew_p_333 : FcLB (evalCNF [[6, 17], [8, 9], [9, 14], [16, 17], [11, 14, 16]]) 8 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_329

theorem s_Q3_skew_p_334 : FcLB (evalCNF [[1, 11], [6, 17], [8, 9], [9, 14], [16, 17], [11, 14, 16]]) 9 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_333

theorem s_Q3_skew_p_335 : FcLB (evalCNF [[12], [1, 11], [6, 17], [8, 9], [9, 14], [16, 17], [11, 14, 16]]) 10 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_334

theorem s_Q3_skew_p_336 : FcLB (evalCNF [[8, 9], [8, 12], [9, 14]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_skew_p_337 : FcLB (evalCNF [[11], [8, 9], [8, 12], [9, 14]]) 5 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_336

theorem s_Q3_skew_p_338 : FcLB (evalCNF [[1, 11], [8, 9], [8, 12], [9, 14], [11, 14]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_skew_p_337 s_Q3_skew_p_148

theorem s_Q3_skew_p_339 : FcLB (evalCNF [[1, 11], [8, 9], [8, 12], [9, 14], [11, 14, 16]]) 8 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_338

theorem s_Q3_skew_p_340 : FcLB (evalCNF [[6], [1, 11], [8, 9], [8, 12], [9, 14], [11, 14, 16]]) 9 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_339

theorem s_Q3_skew_p_341 : FcLB (evalCNF [[1, 11], [6, 17], [8, 9], [8, 12], [9, 14], [11, 14, 16]]) 10 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_340

theorem s_Q3_skew_p_342 : FcLB (evalCNF [[1, 11], [6, 17], [8, 12], [11, 16], [12, 13], [13, 16, 17]]) 9 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_324

theorem s_Q3_skew_p_343 : FcLB (evalCNF [[9], [1, 11], [6, 17], [8, 12], [11, 16], [12, 13], [13, 16, 17]]) 10 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_342

theorem s_Q3_skew_p_344 : FcLB (evalCNF [[17], [8, 9], [8, 12], [12, 13]]) 5 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_285

theorem s_Q3_skew_p_345 : FcLB (evalCNF [[6, 17], [8, 9], [8, 12], [12, 13], [13, 17]]) 7 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_skew_p_344 s_Q3_skew_p_52

theorem s_Q3_skew_p_346 : FcLB (evalCNF [[6, 17], [8, 9], [8, 12], [12, 13], [13, 16, 17]]) 8 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_345

theorem s_Q3_skew_p_347 : FcLB (evalCNF [[1], [6, 17], [8, 9], [8, 12], [12, 13], [13, 16, 17]]) 9 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_346

theorem s_Q3_skew_p_348 : FcLB (evalCNF [[1, 11], [6, 17], [8, 9], [8, 12], [12, 13], [13, 16, 17]]) 10 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_347

theorem s_Q3_skew_p_349 : FcLB (evalCNF [[17], [8, 9], [8, 12], [9, 14], [11, 14], [12, 13]]) 8 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_287

theorem s_Q3_skew_p_350 : FcLB (evalCNF [[8, 12], [12, 13], [13, 17]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_skew_p_351 : FcLB (evalCNF [[9], [8, 12], [12, 13], [13, 17]]) 5 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_350

theorem s_Q3_skew_p_352 : FcLB (evalCNF [[8, 9], [8, 12], [9, 14], [12, 13], [13, 17]]) 7 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_skew_p_351 s_Q3_skew_p_52

theorem s_Q3_skew_p_353 : FcLB (evalCNF [[8, 9], [8, 12], [9, 14], [11, 14], [12, 13], [13, 17]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_352

theorem s_Q3_skew_p_354 : FcLB (evalCNF [[6, 17], [8, 9], [8, 12], [9, 14], [11, 14], [12, 13], [13, 17]]) 10 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_skew_p_349 s_Q3_skew_p_353

theorem s_Q3_skew_p_355 : FcLB (evalCNF [[1, 11], [6, 17], [8, 9], [8, 12], [9, 14], [11, 14], [12, 13], [13, 17]]) 11 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_354

theorem s_Q3_skew_p_356 : FcLB (evalCNF [[8], [14], [1, 11], [6, 17], [12, 13], [13, 16, 17]]) 9 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_320

theorem s_Q3_skew_p_357 : FcLB (evalCNF [[1, 11], [6, 17], [8, 9], [8, 12], [9, 14], [12, 13], [11, 14, 16], [13, 16, 17]]) 13 :=
  have hn : isNormCNF [[1, 11], [6, 17], [8, 9], [8, 12], [9, 14], [12, 13], [11, 14, 16], [13, 16, 17]] = true := rfl
  have hr0_1 : restrictCNF [[1, 11], [6, 17], [8, 9], [8, 12], [9, 14], [12, 13], [11, 14, 16], [13, 16, 17]] 1 false = [[11], [6, 17], [8, 9], [8, 12], [9, 14], [12, 13], [13, 16, 17]] := rfl
  have hn0_1 : isNormCNF [[11], [6, 17], [8, 9], [8, 12], [9, 14], [12, 13], [13, 16, 17]] = true := rfl
  have hr1_1 : restrictCNF [[1, 11], [6, 17], [8, 9], [8, 12], [9, 14], [12, 13], [11, 14, 16], [13, 16, 17]] 1 true = [[6, 17], [8, 9], [8, 12], [9, 14], [12, 13], [11, 14, 16], [13, 16, 17]] := rfl
  have hr0_6 : restrictCNF [[1, 11], [6, 17], [8, 9], [8, 12], [9, 14], [12, 13], [11, 14, 16], [13, 16, 17]] 6 false = [[17], [1, 11], [8, 9], [8, 12], [9, 14], [12, 13], [11, 14, 16]] := rfl
  have hn0_6 : isNormCNF [[17], [1, 11], [8, 9], [8, 12], [9, 14], [12, 13], [11, 14, 16]] = true := rfl
  have hr1_6 : restrictCNF [[1, 11], [6, 17], [8, 9], [8, 12], [9, 14], [12, 13], [11, 14, 16], [13, 16, 17]] 6 true = [[1, 11], [8, 9], [8, 12], [9, 14], [12, 13], [11, 14, 16], [13, 16, 17]] := rfl
  have hn1_6 : isNormCNF [[1, 11], [8, 9], [8, 12], [9, 14], [12, 13], [11, 14, 16], [13, 16, 17]] = true := rfl
  have hr0_8 : restrictCNF [[1, 11], [6, 17], [8, 9], [8, 12], [9, 14], [12, 13], [11, 14, 16], [13, 16, 17]] 8 false = [[9], [12], [1, 11], [6, 17], [11, 14, 16], [13, 16, 17]] := rfl
  have hn0_8 : isNormCNF [[9], [12], [1, 11], [6, 17], [11, 14, 16], [13, 16, 17]] = true := rfl
  have hr1_8 : restrictCNF [[1, 11], [6, 17], [8, 9], [8, 12], [9, 14], [12, 13], [11, 14, 16], [13, 16, 17]] 8 true = [[1, 11], [6, 17], [9, 14], [12, 13], [11, 14, 16], [13, 16, 17]] := rfl
  have hn1_8 : isNormCNF [[1, 11], [6, 17], [9, 14], [12, 13], [11, 14, 16], [13, 16, 17]] = true := rfl
  have hr0_9 : restrictCNF [[1, 11], [6, 17], [8, 9], [8, 12], [9, 14], [12, 13], [11, 14, 16], [13, 16, 17]] 9 false = [[8], [14], [1, 11], [6, 17], [12, 13], [13, 16, 17]] := rfl
  have hn0_9 : isNormCNF [[8], [14], [1, 11], [6, 17], [12, 13], [13, 16, 17]] = true := rfl
  have hr1_9 : restrictCNF [[1, 11], [6, 17], [8, 9], [8, 12], [9, 14], [12, 13], [11, 14, 16], [13, 16, 17]] 9 true = [[1, 11], [6, 17], [8, 12], [12, 13], [11, 14, 16], [13, 16, 17]] := rfl
  have hn1_9 : isNormCNF [[1, 11], [6, 17], [8, 12], [12, 13], [11, 14, 16], [13, 16, 17]] = true := rfl
  have hr0_11 : restrictCNF [[1, 11], [6, 17], [8, 9], [8, 12], [9, 14], [12, 13], [11, 14, 16], [13, 16, 17]] 11 false = [[1], [6, 17], [8, 9], [8, 12], [9, 14], [12, 13], [14, 16], [13, 16, 17]] := rfl
  have hn0_11 : isNormCNF [[1], [6, 17], [8, 9], [8, 12], [9, 14], [12, 13], [14, 16], [13, 16, 17]] = true := rfl
  have hr1_11 : restrictCNF [[1, 11], [6, 17], [8, 9], [8, 12], [9, 14], [12, 13], [11, 14, 16], [13, 16, 17]] 11 true = [[6, 17], [8, 9], [8, 12], [9, 14], [12, 13], [13, 16, 17]] := rfl
  have hn1_11 : isNormCNF [[6, 17], [8, 9], [8, 12], [9, 14], [12, 13], [13, 16, 17]] = true := rfl
  have hr0_12 : restrictCNF [[1, 11], [6, 17], [8, 9], [8, 12], [9, 14], [12, 13], [11, 14, 16], [13, 16, 17]] 12 false = [[8], [13], [1, 11], [6, 17], [9, 14], [11, 14, 16]] := rfl
  have hn0_12 : isNormCNF [[8], [13], [1, 11], [6, 17], [9, 14], [11, 14, 16]] = true := rfl
  have hr1_12 : restrictCNF [[1, 11], [6, 17], [8, 9], [8, 12], [9, 14], [12, 13], [11, 14, 16], [13, 16, 17]] 12 true = [[1, 11], [6, 17], [8, 9], [9, 14], [11, 14, 16], [13, 16, 17]] := rfl
  have hn1_12 : isNormCNF [[1, 11], [6, 17], [8, 9], [9, 14], [11, 14, 16], [13, 16, 17]] = true := rfl
  have hr0_13 : restrictCNF [[1, 11], [6, 17], [8, 9], [8, 12], [9, 14], [12, 13], [11, 14, 16], [13, 16, 17]] 13 false = [[12], [1, 11], [6, 17], [8, 9], [9, 14], [16, 17], [11, 14, 16]] := rfl
  have hn0_13 : isNormCNF [[12], [1, 11], [6, 17], [8, 9], [9, 14], [16, 17], [11, 14, 16]] = true := rfl
  have hr1_13 : restrictCNF [[1, 11], [6, 17], [8, 9], [8, 12], [9, 14], [12, 13], [11, 14, 16], [13, 16, 17]] 13 true = [[1, 11], [6, 17], [8, 9], [8, 12], [9, 14], [11, 14, 16]] := rfl
  have hn1_13 : isNormCNF [[1, 11], [6, 17], [8, 9], [8, 12], [9, 14], [11, 14, 16]] = true := rfl
  have hr0_14 : restrictCNF [[1, 11], [6, 17], [8, 9], [8, 12], [9, 14], [12, 13], [11, 14, 16], [13, 16, 17]] 14 false = [[9], [1, 11], [6, 17], [8, 12], [11, 16], [12, 13], [13, 16, 17]] := rfl
  have hn0_14 : isNormCNF [[9], [1, 11], [6, 17], [8, 12], [11, 16], [12, 13], [13, 16, 17]] = true := rfl
  have hr1_14 : restrictCNF [[1, 11], [6, 17], [8, 9], [8, 12], [9, 14], [12, 13], [11, 14, 16], [13, 16, 17]] 14 true = [[1, 11], [6, 17], [8, 9], [8, 12], [12, 13], [13, 16, 17]] := rfl
  have hn1_14 : isNormCNF [[1, 11], [6, 17], [8, 9], [8, 12], [12, 13], [13, 16, 17]] = true := rfl
  have hr0_16 : restrictCNF [[1, 11], [6, 17], [8, 9], [8, 12], [9, 14], [12, 13], [11, 14, 16], [13, 16, 17]] 16 false = [[1, 11], [6, 17], [8, 9], [8, 12], [9, 14], [11, 14], [12, 13], [13, 17]] := rfl
  have hn0_16 : isNormCNF [[1, 11], [6, 17], [8, 9], [8, 12], [9, 14], [11, 14], [12, 13], [13, 17]] = true := rfl
  have hr1_16 : restrictCNF [[1, 11], [6, 17], [8, 9], [8, 12], [9, 14], [12, 13], [11, 14, 16], [13, 16, 17]] 16 true = [[1, 11], [6, 17], [8, 9], [8, 12], [9, 14], [12, 13]] := rfl
  have hn1_16 : isNormCNF [[1, 11], [6, 17], [8, 9], [8, 12], [9, 14], [12, 13]] = true := rfl
  have hr0_17 : restrictCNF [[1, 11], [6, 17], [8, 9], [8, 12], [9, 14], [12, 13], [11, 14, 16], [13, 16, 17]] 17 false = [[6], [1, 11], [8, 9], [8, 12], [9, 14], [12, 13], [13, 16], [11, 14, 16]] := rfl
  have hn0_17 : isNormCNF [[6], [1, 11], [8, 9], [8, 12], [9, 14], [12, 13], [13, 16], [11, 14, 16]] = true := rfl
  have hr1_17 : restrictCNF [[1, 11], [6, 17], [8, 9], [8, 12], [9, 14], [12, 13], [11, 14, 16], [13, 16, 17]] 17 true = [[1, 11], [8, 9], [8, 12], [9, 14], [12, 13], [11, 14, 16]] := rfl
  have hn1_17 : isNormCNF [[1, 11], [8, 9], [8, 12], [9, 14], [12, 13], [11, 14, 16]] = true := rfl
  cnf_first_gate (vs := [1, 6, 8, 9, 11, 12, 13, 14, 16, 17]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_Q3_skew_p_280) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_Q3_skew_p_280) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_Q3_skew_p_282) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_Q3_skew_p_282)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_Q3_skew_p_280) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_Q3_skew_p_280) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_Q3_skew_p_282) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_Q3_skew_p_282)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_skew_p_280) (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_Q3_skew_p_280) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_skew_p_282) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_Q3_skew_p_282)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_skew_p_280) (fg_km4 hn hn0_1 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_skew_p_284) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_skew_p_282) (fg_km1_d1 hn hr1_1 rfl (le_of_ble rfl) s_Q3_skew_p_282)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_280) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_280) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_282) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_282)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_280) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_280) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_282) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_282)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_280) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_280) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_282) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_282)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_1 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_280) (fg_km1_d2 hn hn1_16 hr0_1 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_280) (fg_km1_d2 hn hn0_16 hr1_1 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_282) (fg_km1_d2 hn hn1_16 hr1_1 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_282)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_1 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_280) (fg_km1_d2 hn hn1_17 hr0_1 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_280) (fg_km1_d2 hn hn0_17 hr1_1 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_282) (fg_km1_d2 hn hn1_17 hr1_1 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_282)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_Q3_skew_p_290) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_Q3_skew_p_290) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_Q3_skew_p_291) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_Q3_skew_p_291)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_skew_p_290) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_Q3_skew_p_290) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_skew_p_291) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_Q3_skew_p_291)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_skew_p_290) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_skew_p_290) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_skew_p_291) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_skew_p_291)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_290) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_290) (fg_km1_d2 hn hn0_12 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_291) (fg_km1_d2 hn hn1_12 hr1_6 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_291)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_290) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_290) (fg_km1_d2 hn hn0_13 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_291) (fg_km1_d2 hn hn1_13 hr1_6 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_291)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_290) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_290) (fg_km1_d2 hn hn0_14 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_291) (fg_km1_d2 hn hn1_14 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_291)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_6 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_290) (fg_km1_d2 hn hn1_16 hr0_6 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_290) (fg_km1_d2 hn hn0_16 hr1_6 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_291) (fg_km1_d2 hn hn1_16 hr1_6 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_291)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_6 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_290) (fg_km4 hn hn0_6 hr0_6 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_294) (fg_km1_d2 hn hn0_17 hr1_6 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_291) (fg_km1_d1 hn hr1_6 rfl (le_of_ble rfl) s_Q3_skew_p_291)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km3 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_skew_p_323) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_Q3_skew_p_326) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_skew_p_323) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_Q3_skew_p_323)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_skew_p_284) (fg_km3 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_skew_p_323) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_skew_p_323) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_skew_p_323)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_323) (fg_km2_d2 hn hn0_8 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_332) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_323) (fg_km1_d2 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_323)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_335) (fg_km2_d2 hn hn0_8 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_341) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_323) (fg_km1_d2 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_323)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_343) (fg_km2_d2 hn hn0_8 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_348) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_323) (fg_km1_d2 hn hn1_14 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_323)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_355) (fg_km3 hn hn1_16 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_323) (fg_km1_d2 hn hn0_16 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_323) (fg_km1_d2 hn hn1_16 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_323)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_294) (fg_km3 hn hn1_17 hr1_8 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_323) (fg_km1_d2 hn hn0_17 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_323) (fg_km1_d2 hn hn1_17 hr1_8 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_323)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_skew_p_284) (fg_km4 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_skew_p_284) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_skew_p_326) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_skew_p_326)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_356 rfl (le_of_ble rfl) s_Q3_skew_p_326) (fg_km2_d2 hn hn0_9 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_332) (fg_km1_d2 hn hn0_12 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_326) (fg_km1_d2 hn hn1_12 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_326)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_335) (fg_km2_d2 hn hn0_9 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_341) (fg_km1_d2 hn hn0_13 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_326) (fg_km1_d2 hn hn1_13 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_326)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_343) (fg_km2_d2 hn hn0_9 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_348) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_326) (fg_km1_d2 hn hn1_14 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_326)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_355) (fg_km4 hn hn0_9 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_355) (fg_km1_d2 hn hn0_16 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_326) (fg_km1_d2 hn hn1_16 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_326)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_294) (fg_km4 hn hn0_9 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_294) (fg_km1_d2 hn hn0_17 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_326) (fg_km1_d2 hn hn1_17 hr1_9 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_326)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_284) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_284) (fg_km3 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_284) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_332)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_284) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_284) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_335) (fg_km2_d2 hn hn1_11 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_341)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_284) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_284) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_343) (fg_km2_d2 hn hn1_11 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_348)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_11 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_284) (fg_km1_d2 hn hn1_16 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_284) (fg_km2_d2 hn hn1_11 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_355) (fg_km3 hn hn1_16 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_284)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_11 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_284) (fg_km1_d2 hn hn1_17 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_284) (fg_km2_d2 hn hn1_11 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_294) (fg_km3 hn hn1_17 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_284)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_335) (fg_km2_d2 hn hn0_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_341) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_332) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_332)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_343) (fg_km2_d2 hn hn0_12 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_348) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_332) (fg_km1_d2 hn hn1_14 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_332)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_355) (fg_km4 hn hn0_12 hr0_12 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_355) (fg_km1_d2 hn hn0_16 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_332) (fg_km1_d2 hn hn1_16 hr1_12 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_332)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_294) (fg_km4 hn hn0_12 hr0_12 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_294) (fg_km1_d2 hn hn0_17 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_332) (fg_km1_d2 hn hn1_17 hr1_12 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_332)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_335) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_335) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_341) (fg_km1_d2 hn hn1_14 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_341)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_13 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_335) (fg_km1_d2 hn hn1_16 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_335) (fg_km1_d2 hn hn0_16 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_341) (fg_km1_d2 hn hn1_16 hr1_13 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_341)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_335) (fg_km1_d2 hn hn1_17 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_335) (fg_km1_d2 hn hn0_17 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_341) (fg_km1_d2 hn hn1_17 hr1_13 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_341)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_343) (fg_km1_d2 hn hn1_16 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_343) (fg_km1_d2 hn hn0_16 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_348) (fg_km1_d2 hn hn1_16 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_348)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_343) (fg_km1_d2 hn hn1_17 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_343) (fg_km1_d2 hn hn0_17 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_348) (fg_km1_d2 hn hn1_17 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_348)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_355) (fg_km1_d2 hn hn1_17 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_355) (fg_km2_d2 hn hn1_16 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_294) (fg_km3 hn hn1_17 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_355)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_Q3_skew_p_358 : FcLB (evalCNF [[8, 9], [8, 12], [12, 13], [13, 16], [9, 14, 15]]) 8 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_277

theorem s_Q3_skew_p_359 : FcLB (evalCNF [[6, 15], [8, 9], [8, 12], [12, 13], [13, 16], [9, 14, 15]]) 9 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_358

theorem s_Q3_skew_p_360 : FcLB (evalCNF [[11], [6, 15], [8, 9], [8, 12], [12, 13], [13, 16], [9, 14, 15]]) 10 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_359

theorem s_Q3_skew_p_361 : FcLB (evalCNF [[8, 9], [8, 12], [12, 13], [13, 16], [14, 16], [9, 14, 15]]) 9 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_270

theorem s_Q3_skew_p_362 : FcLB (evalCNF [[8, 9], [8, 12], [12, 13], [13, 16], [9, 14, 15], [11, 14, 16]]) 10 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_361

theorem s_Q3_skew_p_363 : FcLB (evalCNF [[6, 15], [8, 9], [8, 12], [12, 13], [13, 16], [9, 14, 15], [11, 14, 16]]) 11 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_362

theorem s_Q3_skew_p_364 : FcLB (evalCNF [[6, 15], [8, 9], [8, 12], [12, 13], [13, 16], [14, 16], [9, 14, 15]]) 10 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_361

theorem s_Q3_skew_p_365 : FcLB (evalCNF [[1], [6, 15], [8, 9], [8, 12], [12, 13], [13, 16], [14, 16], [9, 14, 15]]) 11 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_364

theorem s_Q3_skew_p_366 : FcLB (evalCNF [[11, 16], [12, 13], [13, 16]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_skew_p_367 : FcLB (evalCNF [[8], [11, 16], [12, 13], [13, 16]]) 5 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_366

theorem s_Q3_skew_p_368 : FcLB (evalCNF [[8, 12], [11, 16], [12, 13], [13, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_skew_p_369 : FcLB (evalCNF [[8, 9], [8, 12], [11, 16], [12, 13], [13, 16]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_skew_p_367 s_Q3_skew_p_368

theorem s_Q3_skew_p_370 : FcLB (evalCNF [[8, 9], [8, 12], [12, 13], [13, 16], [11, 14, 16]]) 8 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_369

theorem s_Q3_skew_p_371 : FcLB (evalCNF [[1, 11], [8, 9], [8, 12], [12, 13], [13, 16], [11, 14, 16]]) 9 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_370

theorem s_Q3_skew_p_372 : FcLB (evalCNF [[15], [1, 11], [8, 9], [8, 12], [12, 13], [13, 16], [11, 14, 16]]) 10 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_371

theorem s_Q3_skew_p_373 : FcLB (evalCNF [[1, 11], [8, 9], [8, 12], [12, 13], [13, 16], [9, 14, 15], [11, 14, 16]]) 11 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_362

theorem s_Q3_skew_p_374 : FcLB (evalCNF [[15], [12, 13], [13, 16], [14, 16]]) 5 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_231

theorem s_Q3_skew_p_375 : FcLB (evalCNF [[12, 13], [13, 16], [14, 15], [14, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_skew_p_376 : FcLB (evalCNF [[6, 15], [12, 13], [13, 16], [14, 15], [14, 16]]) 7 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_skew_p_374 s_Q3_skew_p_375

theorem s_Q3_skew_p_377 : FcLB (evalCNF [[6, 15], [12, 13], [13, 16], [14, 15], [11, 14, 16]]) 8 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_376

theorem s_Q3_skew_p_378 : FcLB (evalCNF [[1, 11], [6, 15], [12, 13], [13, 16], [14, 15], [11, 14, 16]]) 9 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_377

theorem s_Q3_skew_p_379 : FcLB (evalCNF [[8], [1, 11], [6, 15], [12, 13], [13, 16], [14, 15], [11, 14, 16]]) 10 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_378

theorem s_Q3_skew_p_380 : FcLB (evalCNF [[11], [8, 12], [12, 13], [13, 16]]) 5 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_275

theorem s_Q3_skew_p_381 : FcLB (evalCNF [[1, 11], [8, 12], [11, 16], [12, 13], [13, 16]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_skew_p_380 s_Q3_skew_p_368

theorem s_Q3_skew_p_382 : FcLB (evalCNF [[1, 11], [8, 12], [12, 13], [13, 16], [11, 14, 16]]) 8 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_381

theorem s_Q3_skew_p_383 : FcLB (evalCNF [[6], [1, 11], [8, 12], [12, 13], [13, 16], [11, 14, 16]]) 9 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_382

theorem s_Q3_skew_p_384 : FcLB (evalCNF [[1, 11], [6, 15], [8, 12], [12, 13], [13, 16], [11, 14, 16]]) 10 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_383

theorem s_Q3_skew_p_385 : FcLB (evalCNF [[6, 15], [12, 13], [13, 16], [9, 14, 15], [11, 14, 16]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_377

theorem s_Q3_skew_p_386 : FcLB (evalCNF [[1, 11], [6, 15], [12, 13], [13, 16], [9, 14, 15], [11, 14, 16]]) 10 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_385

theorem s_Q3_skew_p_387 : FcLB (evalCNF [[8, 9], [14, 16], [9, 14, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_skew_p_388 : FcLB (evalCNF [[6, 15], [14, 16], [9, 14, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_skew_p_389 : FcLB (evalCNF [[14]]) 0 :=
  cnf_triv [[14]]

theorem s_Q3_skew_p_390 : FcLB (evalCNF [[14, 16]]) 1 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_389

theorem s_Q3_skew_p_391 : FcLB (evalCNF [[8], [14, 16]]) 2 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_390

theorem s_Q3_skew_p_392 : FcLB (evalCNF [[8, 9], [14, 16]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_391

theorem s_Q3_skew_p_393 : FcLB (evalCNF [[15], [8, 9], [14, 16]]) 4 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_392

theorem s_Q3_skew_p_394 : FcLB (evalCNF [[6], [14, 16]]) 2 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_390

theorem s_Q3_skew_p_395 : FcLB (evalCNF [[6, 15], [14, 16]]) 3 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_394

theorem s_Q3_skew_p_396 : FcLB (evalCNF [[9], [6, 15], [14, 16]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_395

theorem s_Q3_skew_p_397 : FcLB (evalCNF [[15], [14, 16]]) 2 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_390

theorem s_Q3_skew_p_398 : FcLB (evalCNF [[9], [15], [14, 16]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_397

theorem s_Q3_skew_p_399 : FcLB (evalCNF [[6, 15], [8, 9], [14, 16], [9, 14, 15]]) 7 :=
  cnf_f1_pair_cc (v1 := 6) (v2 := 8) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Q3_skew_p_387 s_Q3_skew_p_388 s_Q3_skew_p_393 s_Q3_skew_p_396 s_Q3_skew_p_398

theorem s_Q3_skew_p_400 : FcLB (evalCNF [[6, 15], [8, 9], [13, 16], [14, 16], [9, 14, 15]]) 8 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_399

theorem s_Q3_skew_p_401 : FcLB (evalCNF [[6, 15], [8, 9], [13, 16], [9, 14, 15], [11, 14, 16]]) 9 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_400

theorem s_Q3_skew_p_402 : FcLB (evalCNF [[8, 9], [11, 14], [9, 14, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_skew_p_403 : FcLB (evalCNF [[6, 15], [11, 14], [9, 14, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_skew_p_404 : FcLB (evalCNF [[11]]) 0 :=
  cnf_triv [[11]]

theorem s_Q3_skew_p_405 : FcLB (evalCNF [[11, 14]]) 1 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_404

theorem s_Q3_skew_p_406 : FcLB (evalCNF [[8], [11, 14]]) 2 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_405

theorem s_Q3_skew_p_407 : FcLB (evalCNF [[8, 9], [11, 14]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_406

theorem s_Q3_skew_p_408 : FcLB (evalCNF [[15], [8, 9], [11, 14]]) 4 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_407

theorem s_Q3_skew_p_409 : FcLB (evalCNF [[6]]) 0 :=
  cnf_triv [[6]]

theorem s_Q3_skew_p_410 : FcLB (evalCNF [[6, 15]]) 1 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_409

theorem s_Q3_skew_p_411 : FcLB (evalCNF [[11], [6, 15]]) 2 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_410

theorem s_Q3_skew_p_412 : FcLB (evalCNF [[6, 15], [11, 14]]) 3 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_411

theorem s_Q3_skew_p_413 : FcLB (evalCNF [[9], [6, 15], [11, 14]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_412

theorem s_Q3_skew_p_414 : FcLB (evalCNF [[15], [11, 14]]) 2 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_405

theorem s_Q3_skew_p_415 : FcLB (evalCNF [[9], [15], [11, 14]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_414

theorem s_Q3_skew_p_416 : FcLB (evalCNF [[6, 15], [8, 9], [11, 14], [9, 14, 15]]) 7 :=
  cnf_f1_pair_cc (v1 := 6) (v2 := 8) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Q3_skew_p_402 s_Q3_skew_p_403 s_Q3_skew_p_408 s_Q3_skew_p_413 s_Q3_skew_p_415

theorem s_Q3_skew_p_417 : FcLB (evalCNF [[6, 15], [8, 9], [9, 14, 15], [11, 14, 16]]) 8 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_416

theorem s_Q3_skew_p_418 : FcLB (evalCNF [[1, 11], [6, 15], [8, 9], [9, 14, 15], [11, 14, 16]]) 9 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_417

theorem s_Q3_skew_p_419 : FcLB (evalCNF [[6, 15], [8, 9], [9, 14, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_skew_p_420 : FcLB (evalCNF [[13], [6, 15], [8, 9], [9, 14, 15]]) 6 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_419

theorem s_Q3_skew_p_421 : FcLB (evalCNF [[6, 15], [8, 9], [13, 16], [9, 14, 15]]) 7 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_420

theorem s_Q3_skew_p_422 : FcLB (evalCNF [[11], [6, 15], [8, 9], [13, 16], [9, 14, 15]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_421

theorem s_Q3_skew_p_423 : FcLB (evalCNF [[1], [6, 15], [8, 9], [9, 14, 15]]) 6 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_419

theorem s_Q3_skew_p_424 : FcLB (evalCNF [[1, 11], [6, 15], [8, 9], [9, 14, 15]]) 7 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_423

theorem s_Q3_skew_p_425 : FcLB (evalCNF [[16], [1, 11], [6, 15], [8, 9], [9, 14, 15]]) 8 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_424

theorem s_Q3_skew_p_426 : FcLB (evalCNF [[16], [6, 15], [8, 9], [9, 14, 15]]) 6 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_419

theorem s_Q3_skew_p_427 : FcLB (evalCNF [[11], [16], [6, 15], [8, 9], [9, 14, 15]]) 7 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_426

theorem s_Q3_skew_p_428 : FcLB (evalCNF [[1, 11], [6, 15], [8, 9], [13, 16], [9, 14, 15], [11, 14, 16]]) 11 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 13) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Q3_skew_p_401 s_Q3_skew_p_418 s_Q3_skew_p_422 s_Q3_skew_p_425 s_Q3_skew_p_427

theorem s_Q3_skew_p_429 : FcLB (evalCNF [[1, 11], [13, 16], [11, 14, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_skew_p_430 : FcLB (evalCNF [[6], [1, 11], [13, 16], [11, 14, 16]]) 6 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_429

theorem s_Q3_skew_p_431 : FcLB (evalCNF [[1, 11], [6, 15], [13, 16], [11, 14, 16]]) 7 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_430

theorem s_Q3_skew_p_432 : FcLB (evalCNF [[12], [1, 11], [6, 15], [13, 16], [11, 14, 16]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_431

theorem s_Q3_skew_p_433 : FcLB (evalCNF [[9], [12], [1, 11], [6, 15], [13, 16], [11, 14, 16]]) 9 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_432

theorem s_Q3_skew_p_434 : FcLB (evalCNF [[6, 15], [8, 9], [8, 12], [11, 14], [9, 14, 15]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_416

theorem s_Q3_skew_p_435 : FcLB (evalCNF [[6, 15], [8, 9], [8, 12], [9, 14, 15], [11, 14, 16]]) 9 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_434

theorem s_Q3_skew_p_436 : FcLB (evalCNF [[1, 11], [6, 15], [8, 9], [8, 12], [9, 14, 15], [11, 14, 16]]) 10 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_435

theorem s_Q3_skew_p_437 : FcLB (evalCNF [[15], [8, 9], [8, 12], [11, 16], [12, 13], [13, 16]]) 8 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_369

theorem s_Q3_skew_p_438 : FcLB (evalCNF [[8, 9], [8, 12], [9, 15], [12, 13], [13, 16]]) 7 :=
  cnf_split2 (v := 15) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_skew_p_276 s_Q3_skew_p_258

theorem s_Q3_skew_p_439 : FcLB (evalCNF [[8, 9], [8, 12], [9, 15], [11, 16], [12, 13], [13, 16]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_438

theorem s_Q3_skew_p_440 : FcLB (evalCNF [[6, 15], [8, 9], [8, 12], [9, 15], [11, 16], [12, 13], [13, 16]]) 10 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_skew_p_437 s_Q3_skew_p_439

theorem s_Q3_skew_p_441 : FcLB (evalCNF [[1, 11], [6, 15], [8, 9], [8, 12], [9, 15], [11, 16], [12, 13], [13, 16]]) 11 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_440

theorem s_Q3_skew_p_442 : FcLB (evalCNF [[1, 11], [6, 15], [8, 9], [8, 12], [11, 14], [9, 14, 15]]) 9 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_434

theorem s_Q3_skew_p_443 : FcLB (evalCNF [[13], [1, 11], [6, 15], [8, 9], [8, 12], [11, 14], [9, 14, 15]]) 10 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_442

theorem s_Q3_skew_p_444 : FcLB (evalCNF [[15], [8, 9], [8, 12], [12, 13]]) 5 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_285

theorem s_Q3_skew_p_445 : FcLB (evalCNF [[6, 15], [8, 9], [8, 12], [9, 15], [12, 13]]) 7 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_skew_p_444 s_Q3_skew_p_53

theorem s_Q3_skew_p_446 : FcLB (evalCNF [[6, 15], [8, 9], [8, 12], [12, 13], [9, 14, 15]]) 8 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_445

theorem s_Q3_skew_p_447 : FcLB (evalCNF [[1], [6, 15], [8, 9], [8, 12], [12, 13], [9, 14, 15]]) 9 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_446

theorem s_Q3_skew_p_448 : FcLB (evalCNF [[1, 11], [6, 15], [8, 9], [8, 12], [12, 13], [9, 14, 15]]) 10 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_447

theorem s_Q3_skew_p_449 : FcLB (evalCNF [[1, 11], [6, 15], [8, 9], [8, 12], [12, 13], [13, 16], [9, 14, 15], [11, 14, 16]]) 13 :=
  have hn : isNormCNF [[1, 11], [6, 15], [8, 9], [8, 12], [12, 13], [13, 16], [9, 14, 15], [11, 14, 16]] = true := rfl
  have hr0_1 : restrictCNF [[1, 11], [6, 15], [8, 9], [8, 12], [12, 13], [13, 16], [9, 14, 15], [11, 14, 16]] 1 false = [[11], [6, 15], [8, 9], [8, 12], [12, 13], [13, 16], [9, 14, 15]] := rfl
  have hn0_1 : isNormCNF [[11], [6, 15], [8, 9], [8, 12], [12, 13], [13, 16], [9, 14, 15]] = true := rfl
  have hr1_1 : restrictCNF [[1, 11], [6, 15], [8, 9], [8, 12], [12, 13], [13, 16], [9, 14, 15], [11, 14, 16]] 1 true = [[6, 15], [8, 9], [8, 12], [12, 13], [13, 16], [9, 14, 15], [11, 14, 16]] := rfl
  have hr0_6 : restrictCNF [[1, 11], [6, 15], [8, 9], [8, 12], [12, 13], [13, 16], [9, 14, 15], [11, 14, 16]] 6 false = [[15], [1, 11], [8, 9], [8, 12], [12, 13], [13, 16], [11, 14, 16]] := rfl
  have hn0_6 : isNormCNF [[15], [1, 11], [8, 9], [8, 12], [12, 13], [13, 16], [11, 14, 16]] = true := rfl
  have hr1_6 : restrictCNF [[1, 11], [6, 15], [8, 9], [8, 12], [12, 13], [13, 16], [9, 14, 15], [11, 14, 16]] 6 true = [[1, 11], [8, 9], [8, 12], [12, 13], [13, 16], [9, 14, 15], [11, 14, 16]] := rfl
  have hn1_6 : isNormCNF [[1, 11], [8, 9], [8, 12], [12, 13], [13, 16], [9, 14, 15], [11, 14, 16]] = true := rfl
  have hr0_8 : restrictCNF [[1, 11], [6, 15], [8, 9], [8, 12], [12, 13], [13, 16], [9, 14, 15], [11, 14, 16]] 8 false = [[9], [12], [1, 11], [6, 15], [13, 16], [11, 14, 16]] := rfl
  have hn0_8 : isNormCNF [[9], [12], [1, 11], [6, 15], [13, 16], [11, 14, 16]] = true := rfl
  have hr1_8 : restrictCNF [[1, 11], [6, 15], [8, 9], [8, 12], [12, 13], [13, 16], [9, 14, 15], [11, 14, 16]] 8 true = [[1, 11], [6, 15], [12, 13], [13, 16], [9, 14, 15], [11, 14, 16]] := rfl
  have hn1_8 : isNormCNF [[1, 11], [6, 15], [12, 13], [13, 16], [9, 14, 15], [11, 14, 16]] = true := rfl
  have hr0_9 : restrictCNF [[1, 11], [6, 15], [8, 9], [8, 12], [12, 13], [13, 16], [9, 14, 15], [11, 14, 16]] 9 false = [[8], [1, 11], [6, 15], [12, 13], [13, 16], [14, 15], [11, 14, 16]] := rfl
  have hn0_9 : isNormCNF [[8], [1, 11], [6, 15], [12, 13], [13, 16], [14, 15], [11, 14, 16]] = true := rfl
  have hr1_9 : restrictCNF [[1, 11], [6, 15], [8, 9], [8, 12], [12, 13], [13, 16], [9, 14, 15], [11, 14, 16]] 9 true = [[1, 11], [6, 15], [8, 12], [12, 13], [13, 16], [11, 14, 16]] := rfl
  have hn1_9 : isNormCNF [[1, 11], [6, 15], [8, 12], [12, 13], [13, 16], [11, 14, 16]] = true := rfl
  have hr0_11 : restrictCNF [[1, 11], [6, 15], [8, 9], [8, 12], [12, 13], [13, 16], [9, 14, 15], [11, 14, 16]] 11 false = [[1], [6, 15], [8, 9], [8, 12], [12, 13], [13, 16], [14, 16], [9, 14, 15]] := rfl
  have hn0_11 : isNormCNF [[1], [6, 15], [8, 9], [8, 12], [12, 13], [13, 16], [14, 16], [9, 14, 15]] = true := rfl
  have hr1_11 : restrictCNF [[1, 11], [6, 15], [8, 9], [8, 12], [12, 13], [13, 16], [9, 14, 15], [11, 14, 16]] 11 true = [[6, 15], [8, 9], [8, 12], [12, 13], [13, 16], [9, 14, 15]] := rfl
  have hn1_11 : isNormCNF [[6, 15], [8, 9], [8, 12], [12, 13], [13, 16], [9, 14, 15]] = true := rfl
  have hr0_12 : restrictCNF [[1, 11], [6, 15], [8, 9], [8, 12], [12, 13], [13, 16], [9, 14, 15], [11, 14, 16]] 12 false = [[8], [13], [1, 11], [6, 15], [9, 14, 15], [11, 14, 16]] := rfl
  have hn0_12 : isNormCNF [[8], [13], [1, 11], [6, 15], [9, 14, 15], [11, 14, 16]] = true := rfl
  have hr1_12 : restrictCNF [[1, 11], [6, 15], [8, 9], [8, 12], [12, 13], [13, 16], [9, 14, 15], [11, 14, 16]] 12 true = [[1, 11], [6, 15], [8, 9], [13, 16], [9, 14, 15], [11, 14, 16]] := rfl
  have hn1_12 : isNormCNF [[1, 11], [6, 15], [8, 9], [13, 16], [9, 14, 15], [11, 14, 16]] = true := rfl
  have hr0_13 : restrictCNF [[1, 11], [6, 15], [8, 9], [8, 12], [12, 13], [13, 16], [9, 14, 15], [11, 14, 16]] 13 false = [[12], [16], [1, 11], [6, 15], [8, 9], [9, 14, 15]] := rfl
  have hn0_13 : isNormCNF [[12], [16], [1, 11], [6, 15], [8, 9], [9, 14, 15]] = true := rfl
  have hr1_13 : restrictCNF [[1, 11], [6, 15], [8, 9], [8, 12], [12, 13], [13, 16], [9, 14, 15], [11, 14, 16]] 13 true = [[1, 11], [6, 15], [8, 9], [8, 12], [9, 14, 15], [11, 14, 16]] := rfl
  have hn1_13 : isNormCNF [[1, 11], [6, 15], [8, 9], [8, 12], [9, 14, 15], [11, 14, 16]] = true := rfl
  have hr0_14 : restrictCNF [[1, 11], [6, 15], [8, 9], [8, 12], [12, 13], [13, 16], [9, 14, 15], [11, 14, 16]] 14 false = [[1, 11], [6, 15], [8, 9], [8, 12], [9, 15], [11, 16], [12, 13], [13, 16]] := rfl
  have hn0_14 : isNormCNF [[1, 11], [6, 15], [8, 9], [8, 12], [9, 15], [11, 16], [12, 13], [13, 16]] = true := rfl
  have hr1_14 : restrictCNF [[1, 11], [6, 15], [8, 9], [8, 12], [12, 13], [13, 16], [9, 14, 15], [11, 14, 16]] 14 true = [[1, 11], [6, 15], [8, 9], [8, 12], [12, 13], [13, 16]] := rfl
  have hn1_14 : isNormCNF [[1, 11], [6, 15], [8, 9], [8, 12], [12, 13], [13, 16]] = true := rfl
  have hr0_15 : restrictCNF [[1, 11], [6, 15], [8, 9], [8, 12], [12, 13], [13, 16], [9, 14, 15], [11, 14, 16]] 15 false = [[6], [1, 11], [8, 9], [8, 12], [9, 14], [12, 13], [13, 16], [11, 14, 16]] := rfl
  have hn0_15 : isNormCNF [[6], [1, 11], [8, 9], [8, 12], [9, 14], [12, 13], [13, 16], [11, 14, 16]] = true := rfl
  have hr1_15 : restrictCNF [[1, 11], [6, 15], [8, 9], [8, 12], [12, 13], [13, 16], [9, 14, 15], [11, 14, 16]] 15 true = [[1, 11], [8, 9], [8, 12], [12, 13], [13, 16], [11, 14, 16]] := rfl
  have hn1_15 : isNormCNF [[1, 11], [8, 9], [8, 12], [12, 13], [13, 16], [11, 14, 16]] = true := rfl
  have hr0_16 : restrictCNF [[1, 11], [6, 15], [8, 9], [8, 12], [12, 13], [13, 16], [9, 14, 15], [11, 14, 16]] 16 false = [[13], [1, 11], [6, 15], [8, 9], [8, 12], [11, 14], [9, 14, 15]] := rfl
  have hn0_16 : isNormCNF [[13], [1, 11], [6, 15], [8, 9], [8, 12], [11, 14], [9, 14, 15]] = true := rfl
  have hr1_16 : restrictCNF [[1, 11], [6, 15], [8, 9], [8, 12], [12, 13], [13, 16], [9, 14, 15], [11, 14, 16]] 16 true = [[1, 11], [6, 15], [8, 9], [8, 12], [12, 13], [9, 14, 15]] := rfl
  have hn1_16 : isNormCNF [[1, 11], [6, 15], [8, 9], [8, 12], [12, 13], [9, 14, 15]] = true := rfl
  cnf_first_gate (vs := [1, 6, 8, 9, 11, 12, 13, 14, 15, 16]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_Q3_skew_p_360) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_Q3_skew_p_360) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_Q3_skew_p_363) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_Q3_skew_p_363)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_Q3_skew_p_360) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_Q3_skew_p_360) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_Q3_skew_p_363) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_Q3_skew_p_363)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_skew_p_360) (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_Q3_skew_p_360) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_skew_p_363) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_Q3_skew_p_363)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_skew_p_360) (fg_km4 hn hn0_1 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_skew_p_365) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_skew_p_363) (fg_km1_d1 hn hr1_1 rfl (le_of_ble rfl) s_Q3_skew_p_363)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_360) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_360) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_363) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_363)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_360) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_360) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_363) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_363)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_360) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_360) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_363) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_363)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_1 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_skew_p_360) (fg_km1_d2 hn hn1_15 hr0_1 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_skew_p_360) (fg_km1_d2 hn hn0_15 hr1_1 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_skew_p_363) (fg_km1_d2 hn hn1_15 hr1_1 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_skew_p_363)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_1 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_360) (fg_km1_d2 hn hn1_16 hr0_1 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_360) (fg_km1_d2 hn hn0_16 hr1_1 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_363) (fg_km1_d2 hn hn1_16 hr1_1 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_363)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_Q3_skew_p_372) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_Q3_skew_p_372) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_Q3_skew_p_373) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_Q3_skew_p_373)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_skew_p_372) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_Q3_skew_p_372) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_skew_p_373) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_Q3_skew_p_373)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_skew_p_372) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_skew_p_372) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_skew_p_373) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_skew_p_373)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_372) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_372) (fg_km1_d2 hn hn0_12 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_373) (fg_km1_d2 hn hn1_12 hr1_6 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_373)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_372) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_372) (fg_km1_d2 hn hn0_13 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_373) (fg_km1_d2 hn hn1_13 hr1_6 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_373)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_372) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_372) (fg_km1_d2 hn hn0_14 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_373) (fg_km1_d2 hn hn1_14 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_373)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_6 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_skew_p_372) (fg_km4 hn hn0_6 hr0_6 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_skew_p_294) (fg_km1_d2 hn hn0_15 hr1_6 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_skew_p_373) (fg_km1_d1 hn hr1_6 rfl (le_of_ble rfl) s_Q3_skew_p_373)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_6 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_372) (fg_km1_d2 hn hn1_16 hr0_6 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_372) (fg_km1_d2 hn hn0_16 hr1_6 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_373) (fg_km1_d2 hn hn1_16 hr1_6 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_373)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_skew_p_379) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_Q3_skew_p_384) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_skew_p_386) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_Q3_skew_p_386)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_skew_p_365) (fg_km4 hn hn0_8 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_skew_p_365) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_skew_p_386) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_skew_p_386)) (forall_mem_cons (forall_bool2 (fg_km4 hn hn0_8 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_428) (fg_km2_d2 hn hn0_8 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_428) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_386) (fg_km1_d2 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_386)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_433 rfl (le_of_ble rfl) s_Q3_skew_p_386) (fg_km2_d2 hn hn0_8 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_436) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_386) (fg_km1_d2 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_386)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_441) (fg_km4 hn hn0_8 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_441) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_386) (fg_km1_d2 hn hn1_14 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_386)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_skew_p_294) (fg_km4 hn hn0_8 hr0_8 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_skew_p_294) (fg_km1_d2 hn hn0_15 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_skew_p_386) (fg_km1_d2 hn hn1_15 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_skew_p_386)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_443) (fg_km2_d2 hn hn0_8 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_448) (fg_km1_d2 hn hn0_16 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_386) (fg_km1_d2 hn hn1_16 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_386)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_skew_p_379) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_skew_p_379) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_skew_p_384) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_skew_p_384)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_379) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_379) (fg_km1_d2 hn hn0_12 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_384) (fg_km1_d2 hn hn1_12 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_384)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_379) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_379) (fg_km1_d2 hn hn0_13 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_384) (fg_km1_d2 hn hn1_13 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_384)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_379) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_379) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_384) (fg_km1_d2 hn hn1_14 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_384)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_9 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_skew_p_379) (fg_km1_d2 hn hn1_15 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_skew_p_379) (fg_km1_d2 hn hn0_15 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_skew_p_384) (fg_km1_d2 hn hn1_15 hr1_9 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_skew_p_384)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_379) (fg_km1_d2 hn hn1_16 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_379) (fg_km1_d2 hn hn0_16 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_384) (fg_km1_d2 hn hn1_16 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_384)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_365) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_365) (fg_km3 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_365) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_428)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_365) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_365) (fg_km3 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_365) (fg_km2_d2 hn hn1_11 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_436)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_365) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_365) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_441) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_365)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_11 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_skew_p_365) (fg_km1_d2 hn hn1_15 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_skew_p_365) (fg_km2_d2 hn hn1_11 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_skew_p_294) (fg_km3 hn hn1_15 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_skew_p_365)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_11 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_365) (fg_km1_d2 hn hn1_16 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_365) (fg_km2_d2 hn hn1_11 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_443) (fg_km2_d2 hn hn1_11 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_448)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km3 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_428) (fg_km2_d2 hn hn0_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_436) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_428) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_428)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_441) (fg_km3 hn hn1_14 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_428) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_428) (fg_km1_d2 hn hn1_14 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_428)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_skew_p_294) (fg_km3 hn hn1_15 hr1_12 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_skew_p_428) (fg_km1_d2 hn hn0_15 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_skew_p_428) (fg_km1_d2 hn hn1_15 hr1_12 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_skew_p_428)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_443) (fg_km2_d2 hn hn0_12 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_448) (fg_km1_d2 hn hn0_16 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_428) (fg_km1_d2 hn hn1_16 hr1_12 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_428)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_441) (fg_km4 hn hn0_13 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_441) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_436) (fg_km1_d2 hn hn1_14 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_436)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_skew_p_294) (fg_km4 hn hn0_13 hr0_13 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_skew_p_294) (fg_km1_d2 hn hn0_15 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_skew_p_436) (fg_km1_d2 hn hn1_15 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_skew_p_436)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_443) (fg_km2_d2 hn hn0_13 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_448) (fg_km1_d2 hn hn0_16 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_436) (fg_km1_d2 hn hn1_16 hr1_13 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_436)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_14 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_skew_p_441) (fg_km1_d2 hn hn1_15 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_skew_p_441) (fg_km2_d2 hn hn1_14 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_skew_p_294) (fg_km3 hn hn1_15 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_skew_p_441)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_441) (fg_km1_d2 hn hn1_16 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_441) (fg_km2_d2 hn hn1_14 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_443) (fg_km2_d2 hn hn1_14 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_448)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_294) (fg_km1_d2 hn hn1_16 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_294) (fg_km2_d2 hn hn1_15 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_443) (fg_km2_d2 hn hn1_15 hr1_15 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_448)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_Q3_skew_p_450 : FcLB (evalCNF [[14, 15], [15, 17], [16, 17]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_skew_p_451 : FcLB (evalCNF [[11], [14, 15], [15, 17], [16, 17]]) 5 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_450

theorem s_Q3_skew_p_452 : FcLB (evalCNF [[14, 15], [15, 17], [16, 17], [11, 14, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_skew_p_453 : FcLB (evalCNF [[1, 11], [14, 15], [15, 17], [16, 17], [11, 14, 16]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_skew_p_451 s_Q3_skew_p_452

theorem s_Q3_skew_p_454 : FcLB (evalCNF [[14, 15], [16, 17], [11, 14, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_skew_p_455 : FcLB (evalCNF [[1, 11], [16, 17], [11, 14, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_skew_p_456 : FcLB (evalCNF [[16]]) 0 :=
  cnf_triv [[16]]

theorem s_Q3_skew_p_457 : FcLB (evalCNF [[16, 17]]) 1 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_456

theorem s_Q3_skew_p_458 : FcLB (evalCNF [[14], [16, 17]]) 2 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_457

theorem s_Q3_skew_p_459 : FcLB (evalCNF [[14, 15], [16, 17]]) 3 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_458

theorem s_Q3_skew_p_460 : FcLB (evalCNF [[11], [14, 15], [16, 17]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_459

theorem s_Q3_skew_p_461 : FcLB (evalCNF [[1], [16, 17]]) 2 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_457

theorem s_Q3_skew_p_462 : FcLB (evalCNF [[1, 11], [16, 17]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_461

theorem s_Q3_skew_p_463 : FcLB (evalCNF [[14], [1, 11], [16, 17]]) 4 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_462

theorem s_Q3_skew_p_464 : FcLB (evalCNF [[11], [14], [16, 17]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_458

theorem s_Q3_skew_p_465 : FcLB (evalCNF [[1, 11], [14, 15], [16, 17], [11, 14, 16]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 15) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Q3_skew_p_454 s_Q3_skew_p_455 s_Q3_skew_p_460 s_Q3_skew_p_463 s_Q3_skew_p_464

theorem s_Q3_skew_p_466 : FcLB (evalCNF [[1, 11], [14, 15], [16, 17], [6, 15, 17], [11, 14, 16]]) 9 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_skew_p_453 s_Q3_skew_p_465

theorem s_Q3_skew_p_467 : FcLB (evalCNF [[1, 11], [14, 15], [6, 15, 17], [11, 14, 16], [13, 16, 17]]) 10 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_466

theorem s_Q3_skew_p_468 : FcLB (evalCNF [[1, 11], [12, 13], [14, 15], [6, 15, 17], [11, 14, 16], [13, 16, 17]]) 11 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_467

theorem s_Q3_skew_p_469 : FcLB (evalCNF [[8], [1, 11], [12, 13], [14, 15], [6, 15, 17], [11, 14, 16], [13, 16, 17]]) 12 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_468

theorem s_Q3_skew_p_470 : FcLB (evalCNF [[1, 11], [8, 12], [12, 13], [6, 15, 17], [11, 14, 16], [13, 16, 17]]) 11 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_326

theorem s_Q3_skew_p_471 : FcLB (evalCNF [[12, 13], [15, 17], [9, 14, 15], [11, 14, 16], [13, 16, 17]]) 10 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_217

theorem s_Q3_skew_p_472 : FcLB (evalCNF [[12, 13], [6, 15, 17], [9, 14, 15], [11, 14, 16], [13, 16, 17]]) 11 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_471

theorem s_Q3_skew_p_473 : FcLB (evalCNF [[1, 11], [12, 13], [6, 15, 17], [9, 14, 15], [11, 14, 16], [13, 16, 17]]) 12 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_472

theorem s_Q3_skew_p_474 : FcLB (evalCNF [[1, 11], [6, 15, 17], [9, 14, 15], [11, 14, 16], [13, 16, 17]]) 11 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_467

theorem s_Q3_skew_p_475 : FcLB (evalCNF [[8, 9], [6, 15, 17], [9, 14, 15], [11, 14, 16], [13, 16, 17]]) 11 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_93

theorem s_Q3_skew_p_476 : FcLB (evalCNF [[1, 11], [8, 9], [6, 15, 17], [9, 14, 15], [11, 14, 16], [13, 16, 17]]) 12 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_475

theorem s_Q3_skew_p_477 : FcLB (evalCNF [[1, 11], [16, 17], [6, 15, 17], [9, 14, 15], [11, 14, 16]]) 10 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_466

theorem s_Q3_skew_p_478 : FcLB (evalCNF [[1, 11], [8, 9], [16, 17], [6, 15, 17], [9, 14, 15], [11, 14, 16]]) 11 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_477

theorem s_Q3_skew_p_479 : FcLB (evalCNF [[12], [1, 11], [8, 9], [16, 17], [6, 15, 17], [9, 14, 15], [11, 14, 16]]) 12 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_478

theorem s_Q3_skew_p_480 : FcLB (evalCNF [[1, 11], [8, 9], [8, 12], [6, 15, 17], [9, 14, 15], [11, 14, 16]]) 11 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_436

theorem s_Q3_skew_p_481 : FcLB (evalCNF [[11], [8, 9], [8, 12], [9, 15], [12, 13], [15, 17], [13, 16, 17]]) 10 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_67

theorem s_Q3_skew_p_482 : FcLB (evalCNF [[8, 9], [8, 12], [9, 15], [11, 16], [12, 13], [15, 17], [13, 16, 17]]) 10 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_67

theorem s_Q3_skew_p_483 : FcLB (evalCNF [[1, 11], [8, 9], [8, 12], [9, 15], [11, 16], [12, 13], [15, 17], [13, 16, 17]]) 12 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_skew_p_481 s_Q3_skew_p_482

theorem s_Q3_skew_p_484 : FcLB (evalCNF [[1, 11], [8, 9], [8, 12], [9, 15], [11, 16], [12, 13], [6, 15, 17], [13, 16, 17]]) 13 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_483

theorem s_Q3_skew_p_485 : FcLB (evalCNF [[8, 9], [8, 12], [12, 13], [13, 17], [15, 17], [9, 14, 15]]) 9 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_66

theorem s_Q3_skew_p_486 : FcLB (evalCNF [[11], [8, 9], [8, 12], [12, 13], [13, 17], [15, 17], [9, 14, 15]]) 10 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_485

theorem s_Q3_skew_p_487 : FcLB (evalCNF [[8, 9], [8, 12], [11, 14], [12, 13], [13, 17], [15, 17], [9, 14, 15]]) 10 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_485

theorem s_Q3_skew_p_488 : FcLB (evalCNF [[1, 11], [8, 9], [8, 12], [11, 14], [12, 13], [13, 17], [15, 17], [9, 14, 15]]) 12 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_skew_p_486 s_Q3_skew_p_487

theorem s_Q3_skew_p_489 : FcLB (evalCNF [[1, 11], [8, 9], [8, 12], [11, 14], [12, 13], [13, 17], [6, 15, 17], [9, 14, 15]]) 13 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_488

theorem s_Q3_skew_p_490 : FcLB (evalCNF [[1, 11], [8, 9], [8, 12], [12, 13], [6, 15, 17], [9, 14, 15], [11, 14, 16], [13, 16, 17]]) 15 :=
  have hn : isNormCNF [[1, 11], [8, 9], [8, 12], [12, 13], [6, 15, 17], [9, 14, 15], [11, 14, 16], [13, 16, 17]] = true := rfl
  have hr0_1 : restrictCNF [[1, 11], [8, 9], [8, 12], [12, 13], [6, 15, 17], [9, 14, 15], [11, 14, 16], [13, 16, 17]] 1 false = [[11], [8, 9], [8, 12], [12, 13], [6, 15, 17], [9, 14, 15], [13, 16, 17]] := rfl
  have hn0_1 : isNormCNF [[11], [8, 9], [8, 12], [12, 13], [6, 15, 17], [9, 14, 15], [13, 16, 17]] = true := rfl
  have hr1_1 : restrictCNF [[1, 11], [8, 9], [8, 12], [12, 13], [6, 15, 17], [9, 14, 15], [11, 14, 16], [13, 16, 17]] 1 true = [[8, 9], [8, 12], [12, 13], [6, 15, 17], [9, 14, 15], [11, 14, 16], [13, 16, 17]] := rfl
  have hr0_6 : restrictCNF [[1, 11], [8, 9], [8, 12], [12, 13], [6, 15, 17], [9, 14, 15], [11, 14, 16], [13, 16, 17]] 6 false = [[1, 11], [8, 9], [8, 12], [12, 13], [15, 17], [9, 14, 15], [11, 14, 16], [13, 16, 17]] := rfl
  have hn0_6 : isNormCNF [[1, 11], [8, 9], [8, 12], [12, 13], [15, 17], [9, 14, 15], [11, 14, 16], [13, 16, 17]] = true := rfl
  have hr1_6 : restrictCNF [[1, 11], [8, 9], [8, 12], [12, 13], [6, 15, 17], [9, 14, 15], [11, 14, 16], [13, 16, 17]] 6 true = [[1, 11], [8, 9], [8, 12], [12, 13], [9, 14, 15], [11, 14, 16], [13, 16, 17]] := rfl
  have hn1_6 : isNormCNF [[1, 11], [8, 9], [8, 12], [12, 13], [9, 14, 15], [11, 14, 16], [13, 16, 17]] = true := rfl
  have hr0_8 : restrictCNF [[1, 11], [8, 9], [8, 12], [12, 13], [6, 15, 17], [9, 14, 15], [11, 14, 16], [13, 16, 17]] 8 false = [[9], [12], [1, 11], [6, 15, 17], [11, 14, 16], [13, 16, 17]] := rfl
  have hn0_8 : isNormCNF [[9], [12], [1, 11], [6, 15, 17], [11, 14, 16], [13, 16, 17]] = true := rfl
  have hr1_8 : restrictCNF [[1, 11], [8, 9], [8, 12], [12, 13], [6, 15, 17], [9, 14, 15], [11, 14, 16], [13, 16, 17]] 8 true = [[1, 11], [12, 13], [6, 15, 17], [9, 14, 15], [11, 14, 16], [13, 16, 17]] := rfl
  have hn1_8 : isNormCNF [[1, 11], [12, 13], [6, 15, 17], [9, 14, 15], [11, 14, 16], [13, 16, 17]] = true := rfl
  have hr0_9 : restrictCNF [[1, 11], [8, 9], [8, 12], [12, 13], [6, 15, 17], [9, 14, 15], [11, 14, 16], [13, 16, 17]] 9 false = [[8], [1, 11], [12, 13], [14, 15], [6, 15, 17], [11, 14, 16], [13, 16, 17]] := rfl
  have hn0_9 : isNormCNF [[8], [1, 11], [12, 13], [14, 15], [6, 15, 17], [11, 14, 16], [13, 16, 17]] = true := rfl
  have hr1_9 : restrictCNF [[1, 11], [8, 9], [8, 12], [12, 13], [6, 15, 17], [9, 14, 15], [11, 14, 16], [13, 16, 17]] 9 true = [[1, 11], [8, 12], [12, 13], [6, 15, 17], [11, 14, 16], [13, 16, 17]] := rfl
  have hn1_9 : isNormCNF [[1, 11], [8, 12], [12, 13], [6, 15, 17], [11, 14, 16], [13, 16, 17]] = true := rfl
  have hr0_11 : restrictCNF [[1, 11], [8, 9], [8, 12], [12, 13], [6, 15, 17], [9, 14, 15], [11, 14, 16], [13, 16, 17]] 11 false = [[1], [8, 9], [8, 12], [12, 13], [14, 16], [6, 15, 17], [9, 14, 15], [13, 16, 17]] := rfl
  have hn0_11 : isNormCNF [[1], [8, 9], [8, 12], [12, 13], [14, 16], [6, 15, 17], [9, 14, 15], [13, 16, 17]] = true := rfl
  have hr1_11 : restrictCNF [[1, 11], [8, 9], [8, 12], [12, 13], [6, 15, 17], [9, 14, 15], [11, 14, 16], [13, 16, 17]] 11 true = [[8, 9], [8, 12], [12, 13], [6, 15, 17], [9, 14, 15], [13, 16, 17]] := rfl
  have hn1_11 : isNormCNF [[8, 9], [8, 12], [12, 13], [6, 15, 17], [9, 14, 15], [13, 16, 17]] = true := rfl
  have hr0_12 : restrictCNF [[1, 11], [8, 9], [8, 12], [12, 13], [6, 15, 17], [9, 14, 15], [11, 14, 16], [13, 16, 17]] 12 false = [[8], [13], [1, 11], [6, 15, 17], [9, 14, 15], [11, 14, 16]] := rfl
  have hn0_12 : isNormCNF [[8], [13], [1, 11], [6, 15, 17], [9, 14, 15], [11, 14, 16]] = true := rfl
  have hr1_12 : restrictCNF [[1, 11], [8, 9], [8, 12], [12, 13], [6, 15, 17], [9, 14, 15], [11, 14, 16], [13, 16, 17]] 12 true = [[1, 11], [8, 9], [6, 15, 17], [9, 14, 15], [11, 14, 16], [13, 16, 17]] := rfl
  have hn1_12 : isNormCNF [[1, 11], [8, 9], [6, 15, 17], [9, 14, 15], [11, 14, 16], [13, 16, 17]] = true := rfl
  have hr0_13 : restrictCNF [[1, 11], [8, 9], [8, 12], [12, 13], [6, 15, 17], [9, 14, 15], [11, 14, 16], [13, 16, 17]] 13 false = [[12], [1, 11], [8, 9], [16, 17], [6, 15, 17], [9, 14, 15], [11, 14, 16]] := rfl
  have hn0_13 : isNormCNF [[12], [1, 11], [8, 9], [16, 17], [6, 15, 17], [9, 14, 15], [11, 14, 16]] = true := rfl
  have hr1_13 : restrictCNF [[1, 11], [8, 9], [8, 12], [12, 13], [6, 15, 17], [9, 14, 15], [11, 14, 16], [13, 16, 17]] 13 true = [[1, 11], [8, 9], [8, 12], [6, 15, 17], [9, 14, 15], [11, 14, 16]] := rfl
  have hn1_13 : isNormCNF [[1, 11], [8, 9], [8, 12], [6, 15, 17], [9, 14, 15], [11, 14, 16]] = true := rfl
  have hr0_14 : restrictCNF [[1, 11], [8, 9], [8, 12], [12, 13], [6, 15, 17], [9, 14, 15], [11, 14, 16], [13, 16, 17]] 14 false = [[1, 11], [8, 9], [8, 12], [9, 15], [11, 16], [12, 13], [6, 15, 17], [13, 16, 17]] := rfl
  have hn0_14 : isNormCNF [[1, 11], [8, 9], [8, 12], [9, 15], [11, 16], [12, 13], [6, 15, 17], [13, 16, 17]] = true := rfl
  have hr1_14 : restrictCNF [[1, 11], [8, 9], [8, 12], [12, 13], [6, 15, 17], [9, 14, 15], [11, 14, 16], [13, 16, 17]] 14 true = [[1, 11], [8, 9], [8, 12], [12, 13], [6, 15, 17], [13, 16, 17]] := rfl
  have hn1_14 : isNormCNF [[1, 11], [8, 9], [8, 12], [12, 13], [6, 15, 17], [13, 16, 17]] = true := rfl
  have hr0_15 : restrictCNF [[1, 11], [8, 9], [8, 12], [12, 13], [6, 15, 17], [9, 14, 15], [11, 14, 16], [13, 16, 17]] 15 false = [[1, 11], [6, 17], [8, 9], [8, 12], [9, 14], [12, 13], [11, 14, 16], [13, 16, 17]] := rfl
  have hn0_15 : isNormCNF [[1, 11], [6, 17], [8, 9], [8, 12], [9, 14], [12, 13], [11, 14, 16], [13, 16, 17]] = true := rfl
  have hr1_15 : restrictCNF [[1, 11], [8, 9], [8, 12], [12, 13], [6, 15, 17], [9, 14, 15], [11, 14, 16], [13, 16, 17]] 15 true = [[1, 11], [8, 9], [8, 12], [12, 13], [11, 14, 16], [13, 16, 17]] := rfl
  have hn1_15 : isNormCNF [[1, 11], [8, 9], [8, 12], [12, 13], [11, 14, 16], [13, 16, 17]] = true := rfl
  have hr0_16 : restrictCNF [[1, 11], [8, 9], [8, 12], [12, 13], [6, 15, 17], [9, 14, 15], [11, 14, 16], [13, 16, 17]] 16 false = [[1, 11], [8, 9], [8, 12], [11, 14], [12, 13], [13, 17], [6, 15, 17], [9, 14, 15]] := rfl
  have hn0_16 : isNormCNF [[1, 11], [8, 9], [8, 12], [11, 14], [12, 13], [13, 17], [6, 15, 17], [9, 14, 15]] = true := rfl
  have hr1_16 : restrictCNF [[1, 11], [8, 9], [8, 12], [12, 13], [6, 15, 17], [9, 14, 15], [11, 14, 16], [13, 16, 17]] 16 true = [[1, 11], [8, 9], [8, 12], [12, 13], [6, 15, 17], [9, 14, 15]] := rfl
  have hn1_16 : isNormCNF [[1, 11], [8, 9], [8, 12], [12, 13], [6, 15, 17], [9, 14, 15]] = true := rfl
  have hr0_17 : restrictCNF [[1, 11], [8, 9], [8, 12], [12, 13], [6, 15, 17], [9, 14, 15], [11, 14, 16], [13, 16, 17]] 17 false = [[1, 11], [6, 15], [8, 9], [8, 12], [12, 13], [13, 16], [9, 14, 15], [11, 14, 16]] := rfl
  have hn0_17 : isNormCNF [[1, 11], [6, 15], [8, 9], [8, 12], [12, 13], [13, 16], [9, 14, 15], [11, 14, 16]] = true := rfl
  have hr1_17 : restrictCNF [[1, 11], [8, 9], [8, 12], [12, 13], [6, 15, 17], [9, 14, 15], [11, 14, 16], [13, 16, 17]] 17 true = [[1, 11], [8, 9], [8, 12], [12, 13], [9, 14, 15], [11, 14, 16]] := rfl
  have hn1_17 : isNormCNF [[1, 11], [8, 9], [8, 12], [12, 13], [9, 14, 15], [11, 14, 16]] = true := rfl
  cnf_first_gate (vs := [1, 6, 8, 9, 11, 12, 13, 14, 15, 16, 17]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_Q3_skew_p_247) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_Q3_skew_p_247) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_Q3_skew_p_249) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_Q3_skew_p_249)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_Q3_skew_p_247) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_Q3_skew_p_247) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_Q3_skew_p_249) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_Q3_skew_p_249)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_skew_p_247) (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_Q3_skew_p_247) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_skew_p_249) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_Q3_skew_p_249)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_skew_p_247) (fg_km4 hn hn0_1 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_skew_p_251) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_skew_p_249) (fg_km1_d1 hn hr1_1 rfl (le_of_ble rfl) s_Q3_skew_p_249)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_247) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_247) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_249) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_249)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_247) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_247) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_249) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_249)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_247) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_247) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_249) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_249)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_1 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_skew_p_247) (fg_km1_d2 hn hn1_15 hr0_1 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_skew_p_247) (fg_km1_d2 hn hn0_15 hr1_1 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_skew_p_249) (fg_km1_d2 hn hn1_15 hr1_1 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_skew_p_249)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_1 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_247) (fg_km1_d2 hn hn1_16 hr0_1 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_247) (fg_km1_d2 hn hn0_16 hr1_1 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_249) (fg_km1_d2 hn hn1_16 hr1_1 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_249)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_1 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_247) (fg_km1_d2 hn hn1_17 hr0_1 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_247) (fg_km1_d2 hn hn0_17 hr1_1 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_249) (fg_km1_d2 hn hn1_17 hr1_1 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_249)) forall_mem_nil)))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_Q3_skew_p_252) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_Q3_skew_p_252) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_Q3_skew_p_274) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_Q3_skew_p_274)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_skew_p_252) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_Q3_skew_p_252) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_skew_p_274) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_Q3_skew_p_274)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_skew_p_252) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_skew_p_252) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_skew_p_274) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_skew_p_274)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_252) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_252) (fg_km1_d2 hn hn0_12 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_274) (fg_km1_d2 hn hn1_12 hr1_6 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_274)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_252) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_252) (fg_km1_d2 hn hn0_13 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_274) (fg_km1_d2 hn hn1_13 hr1_6 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_274)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_252) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_252) (fg_km1_d2 hn hn0_14 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_274) (fg_km1_d2 hn hn1_14 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_274)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_6 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_skew_p_252) (fg_km1_d1 hn hr0_6 rfl (le_of_ble rfl) s_Q3_skew_p_252) (fg_km1_d2 hn hn0_15 hr1_6 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_skew_p_274) (fg_km4 hn hn1_6 hr1_6 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_skew_p_357)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_6 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_252) (fg_km1_d2 hn hn1_16 hr0_6 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_252) (fg_km1_d2 hn hn0_16 hr1_6 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_274) (fg_km1_d2 hn hn1_16 hr1_6 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_274)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_6 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_252) (fg_km1_d1 hn hr0_6 rfl (le_of_ble rfl) s_Q3_skew_p_252) (fg_km1_d2 hn hn0_17 hr1_6 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_274) (fg_km4 hn hn1_6 hr1_6 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_449)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_skew_p_469) (fg_km6 hn hn0_8 hr0_8 hr1_9 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_skew_p_470 rfl (le_of_ble rfl) s_Q3_skew_p_469) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_skew_p_473) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_Q3_skew_p_473)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_skew_p_251) (fg_km4 hn hn0_8 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_skew_p_251) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_skew_p_473) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_skew_p_473)) (forall_mem_cons (forall_bool2 (fg_km9' (dx := 2) (dy := 2) (cv := true) (dv := true) hn hn1_8 hr0_8 hr0_12 hr1_8 rfl (Or.inr ⟨rfl, hn0_12, rfl⟩) (Or.inr ⟨rfl, hn0_8, rfl⟩) rfl (le_of_ble rfl) s_Q3_skew_p_474) (fg_km2_d2 hn hn0_8 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_476) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_473) (fg_km1_d2 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_473)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_479) (fg_km6 hn hn0_8 hr0_8 hr1_13 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_480 rfl (le_of_ble rfl) s_Q3_skew_p_479) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_473) (fg_km1_d2 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_473)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_484) (fg_km4 hn hn0_8 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_484) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_473) (fg_km1_d2 hn hn1_14 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_473)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_skew_p_357) (fg_km4 hn hn0_8 hr0_8 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_skew_p_357) (fg_km1_d2 hn hn0_15 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_skew_p_473) (fg_km1_d2 hn hn1_15 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_skew_p_473)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_489) (fg_km4 hn hn0_8 hr0_8 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_489) (fg_km1_d2 hn hn0_16 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_473) (fg_km1_d2 hn hn1_16 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_473)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_449) (fg_km4 hn hn0_8 hr0_8 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_449) (fg_km1_d2 hn hn0_17 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_473) (fg_km1_d2 hn hn1_17 hr1_8 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_473)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_skew_p_469) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_skew_p_469) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_skew_p_251) (fg_km4 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_skew_p_251)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_469) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_469) (fg_km5 hn hn0_12 hr1_9 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_470 rfl (le_of_ble rfl) s_Q3_skew_p_469) (fg_km2_d2 hn hn1_9 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_476)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_469) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_469) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_479) (fg_km5 hn hn1_13 hr1_9 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_470 rfl (le_of_ble rfl) s_Q3_skew_p_469)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_469) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_469) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_484) (fg_km4 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_484)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_9 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_skew_p_469) (fg_km1_d2 hn hn1_15 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_skew_p_469) (fg_km2_d2 hn hn1_9 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_skew_p_357) (fg_km4 hn hn1_9 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_skew_p_357)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_469) (fg_km1_d2 hn hn1_16 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_469) (fg_km2_d2 hn hn1_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_489) (fg_km4 hn hn1_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_489)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_469) (fg_km1_d2 hn hn1_17 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_469) (fg_km2_d2 hn hn1_9 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_449) (fg_km4 hn hn1_9 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_449)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_251) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_251) (fg_km3 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_251) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_476)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_251) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_251) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_479) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_251)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_251) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_251) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_484) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_251)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_11 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_skew_p_251) (fg_km1_d2 hn hn1_15 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_skew_p_251) (fg_km2_d2 hn hn1_11 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_skew_p_357) (fg_km3 hn hn1_15 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_skew_p_251)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_11 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_251) (fg_km1_d2 hn hn1_16 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_251) (fg_km2_d2 hn hn1_11 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_489) (fg_km3 hn hn1_16 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_251)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_11 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_251) (fg_km1_d2 hn hn1_17 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_251) (fg_km2_d2 hn hn1_11 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_449) (fg_km3 hn hn1_17 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_251)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_479) (fg_km6 hn hn0_12 hr0_12 hr1_13 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_480 rfl (le_of_ble rfl) s_Q3_skew_p_479) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_476) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_476)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_484) (fg_km4 hn hn0_12 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_484) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_476) (fg_km1_d2 hn hn1_14 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_476)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_skew_p_357) (fg_km4 hn hn0_12 hr0_12 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_skew_p_357) (fg_km1_d2 hn hn0_15 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_skew_p_476) (fg_km1_d2 hn hn1_15 hr1_12 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_skew_p_476)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_489) (fg_km4 hn hn0_12 hr0_12 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_489) (fg_km1_d2 hn hn0_16 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_476) (fg_km1_d2 hn hn1_16 hr1_12 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_476)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_449) (fg_km4 hn hn0_12 hr0_12 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_449) (fg_km1_d2 hn hn0_17 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_476) (fg_km1_d2 hn hn1_17 hr1_12 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_476)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_479) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_479) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_484) (fg_km4 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_484)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_13 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_skew_p_479) (fg_km1_d2 hn hn1_15 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_skew_p_479) (fg_km2_d2 hn hn1_13 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_skew_p_357) (fg_km4 hn hn1_13 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_skew_p_357)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_13 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_479) (fg_km1_d2 hn hn1_16 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_479) (fg_km2_d2 hn hn1_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_489) (fg_km4 hn hn1_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_489)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_479) (fg_km1_d2 hn hn1_17 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_479) (fg_km2_d2 hn hn1_13 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_449) (fg_km4 hn hn1_13 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_449)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_14 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_skew_p_484) (fg_km1_d2 hn hn1_15 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_skew_p_484) (fg_km2_d2 hn hn1_14 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_skew_p_357) (fg_km3 hn hn1_15 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_skew_p_484)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_484) (fg_km1_d2 hn hn1_16 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_484) (fg_km2_d2 hn hn1_14 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_489) (fg_km3 hn hn1_16 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_484)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_484) (fg_km1_d2 hn hn1_17 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_484) (fg_km2_d2 hn hn1_14 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_449) (fg_km3 hn hn1_17 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_484)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_357) (fg_km1_d2 hn hn1_16 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_357) (fg_km2_d2 hn hn1_15 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_489) (fg_km3 hn hn1_16 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_357)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_15 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_357) (fg_km1_d2 hn hn1_17 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_357) (fg_km2_d2 hn hn1_15 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_449) (fg_km3 hn hn1_17 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_357)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_489) (fg_km1_d2 hn hn1_17 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_489) (fg_km2_d2 hn hn1_16 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_449) (fg_km3 hn hn1_17 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_489)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_Q3_skew_p_491 : FcLB (evalCNF [[1, 11], [8, 9], [8, 12], [12, 13], [6, 15, 17], [9, 14, 15], [11, 14, 16], [7, 13, 16, 17]]) 16 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_490

theorem s_Q3_skew_p_492 : FcLB (evalCNF [[1, 11], [8, 9], [8, 12], [12, 13], [6, 15, 17], [9, 14, 15], [5, 11, 14, 16], [7, 13, 16, 17]]) 17 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_491

theorem s_Q3_skew_p_493 : FcLB (evalCNF [[8, 9], [8, 12], [14, 16], [6, 15, 17], [9, 14, 15], [10, 12, 13], [13, 16, 17]]) 13 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_241

theorem s_Q3_skew_p_494 : FcLB (evalCNF [[1, 10], [8, 9], [8, 12], [14, 16], [6, 15, 17], [9, 14, 15], [10, 12, 13], [13, 16, 17]]) 14 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_493

theorem s_Q3_skew_p_495 : FcLB (evalCNF [[1, 10], [8, 9], [8, 12], [9, 15], [13, 17], [15, 17], [10, 12, 13]]) 10 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_171

theorem s_Q3_skew_p_496 : FcLB (evalCNF [[1, 10], [13, 17], [10, 12, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_skew_p_497 : FcLB (evalCNF [[1], [13, 17]]) 2 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_181

theorem s_Q3_skew_p_498 : FcLB (evalCNF [[1, 10], [13, 17]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_497

theorem s_Q3_skew_p_499 : FcLB (evalCNF [[12], [1, 10], [13, 17]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_498

end FcKernel.Certs
