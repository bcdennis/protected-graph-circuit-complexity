import FcKernel.CertHelpers
import FcKernel.Certs.K5_p_c0

namespace FcKernel.Certs

theorem s_K5_p_250 : FcLB (evalCNF [[8, 11], [9, 11], [9, 12]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_251 : FcLB (evalCNF [[7, 12], [9, 11], [9, 12]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_252 : FcLB (evalCNF [[7, 8], [7, 12], [8, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_253 : FcLB (evalCNF [[7, 8], [7, 12], [9, 12]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_254 : FcLB (evalCNF [[7, 8], [8, 11], [9, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_255 : FcLB (evalCNF [[9]]) 0 :=
  cnf_triv [[9]]

theorem s_K5_p_256 : FcLB (evalCNF [[9, 12]]) 1 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_255

theorem s_K5_p_257 : FcLB (evalCNF [[11], [9, 12]]) 2 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_256

theorem s_K5_p_258 : FcLB (evalCNF [[7], [11], [9, 12]]) 3 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_257

theorem s_K5_p_259 : FcLB (evalCNF [[12], [7, 8]]) 2 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_50

theorem s_K5_p_260 : FcLB (evalCNF [[11], [12], [7, 8]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_259

theorem s_K5_p_261 : FcLB (evalCNF [[7]]) 0 :=
  cnf_triv [[7]]

theorem s_K5_p_262 : FcLB (evalCNF [[7, 12]]) 1 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_261

theorem s_K5_p_263 : FcLB (evalCNF [[9], [7, 12]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_262

theorem s_K5_p_264 : FcLB (evalCNF [[8], [9], [7, 12]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_263

theorem s_K5_p_265 : FcLB (evalCNF [[7, 8], [7, 12], [8, 11], [9, 11], [9, 12]]) 7 :=
  have hn : isNormCNF [[7, 8], [7, 12], [8, 11], [9, 11], [9, 12]] = true := rfl
  have hr0_7 : restrictCNF [[7, 8], [7, 12], [8, 11], [9, 11], [9, 12]] 7 false = [[8], [12], [9, 11]] := rfl
  have hn0_7 : isNormCNF [[8], [12], [9, 11]] = true := rfl
  have hr1_7 : restrictCNF [[7, 8], [7, 12], [8, 11], [9, 11], [9, 12]] 7 true = [[8, 11], [9, 11], [9, 12]] := rfl
  have hr0_8 : restrictCNF [[7, 8], [7, 12], [8, 11], [9, 11], [9, 12]] 8 false = [[7], [11], [9, 12]] := rfl
  have hn0_8 : isNormCNF [[7], [11], [9, 12]] = true := rfl
  have hr1_8 : restrictCNF [[7, 8], [7, 12], [8, 11], [9, 11], [9, 12]] 8 true = [[7, 12], [9, 11], [9, 12]] := rfl
  have hn1_8 : isNormCNF [[7, 12], [9, 11], [9, 12]] = true := rfl
  have hr0_9 : restrictCNF [[7, 8], [7, 12], [8, 11], [9, 11], [9, 12]] 9 false = [[11], [12], [7, 8]] := rfl
  have hn0_9 : isNormCNF [[11], [12], [7, 8]] = true := rfl
  have hr1_9 : restrictCNF [[7, 8], [7, 12], [8, 11], [9, 11], [9, 12]] 9 true = [[7, 8], [7, 12], [8, 11]] := rfl
  have hn1_9 : isNormCNF [[7, 8], [7, 12], [8, 11]] = true := rfl
  have hr0_11 : restrictCNF [[7, 8], [7, 12], [8, 11], [9, 11], [9, 12]] 11 false = [[8], [9], [7, 12]] := rfl
  have hn0_11 : isNormCNF [[8], [9], [7, 12]] = true := rfl
  have hr1_11 : restrictCNF [[7, 8], [7, 12], [8, 11], [9, 11], [9, 12]] 11 true = [[7, 8], [7, 12], [9, 12]] := rfl
  have hn1_11 : isNormCNF [[7, 8], [7, 12], [9, 12]] = true := rfl
  have hr0_12 : restrictCNF [[7, 8], [7, 12], [8, 11], [9, 11], [9, 12]] 12 false = [[7], [9], [8, 11]] := rfl
  have hn0_12 : isNormCNF [[7], [9], [8, 11]] = true := rfl
  have hr1_12 : restrictCNF [[7, 8], [7, 12], [8, 11], [9, 11], [9, 12]] 12 true = [[7, 8], [8, 11], [9, 11]] := rfl
  have hn1_12 : isNormCNF [[7, 8], [8, 11], [9, 11]] = true := rfl
  cnf_first_gate (vs := [7, 8, 9, 11, 12]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_249 rfl (le_of_ble rfl) s_K5_p_250) (fg_km2_d2 hn hn0_7 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_251) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_250) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_250)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_249 rfl (le_of_ble rfl) s_K5_p_250) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_252) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_250) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_250)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_249 rfl (le_of_ble rfl) s_K5_p_250) (fg_km2_d2 hn hn0_7 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_253) (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_250) (fg_km1_d2 hn hn1_11 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_250)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_249 rfl (le_of_ble rfl) s_K5_p_250) (fg_km2_d2 hn hn0_7 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_254) (fg_km1_d2 hn hn0_12 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_250) (fg_km1_d2 hn hn1_12 hr1_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_250)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_258 rfl (le_of_ble rfl) s_K5_p_251) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_252) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_251) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_251)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_258 rfl (le_of_ble rfl) s_K5_p_251) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_253) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_251) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_251)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_258 rfl (le_of_ble rfl) s_K5_p_251) (fg_km2_d2 hn hn0_8 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_254) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_251) (fg_km1_d2 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_251)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_260 rfl (le_of_ble rfl) s_K5_p_252) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_253) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_252) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_252)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_260 rfl (le_of_ble rfl) s_K5_p_252) (fg_km2_d2 hn hn0_9 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_254) (fg_km1_d2 hn hn0_12 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_252) (fg_km1_d2 hn hn1_12 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_252)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_264 rfl (le_of_ble rfl) s_K5_p_253) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_254) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_253) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_253)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_K5_p_266 : FcLB (evalCNF [[7, 8], [9, 11], [9, 12], [7, 12, 14], [8, 11, 14]]) 8 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_265

theorem s_K5_p_267 : FcLB (evalCNF [[7, 8], [7, 12], [9, 11], [8, 11, 13], [9, 12, 13]]) 8 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_265

theorem s_K5_p_268 : FcLB (evalCNF [[7, 12], [9, 11], [9, 12, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_269 : FcLB (evalCNF [[9, 11], [7, 12, 14], [9, 12, 13]]) 6 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_268

theorem s_K5_p_270 : FcLB (evalCNF [[7, 8], [12, 13], [7, 12, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_271 : FcLB (evalCNF [[11], [7, 8], [12, 13], [7, 12, 14]]) 6 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_270

theorem s_K5_p_272 : FcLB (evalCNF [[7, 8], [9, 11], [7, 12, 14], [9, 12, 13], [8, 11, 13, 14]]) 10 :=
  have hn : isNormCNF [[7, 8], [9, 11], [7, 12, 14], [9, 12, 13], [8, 11, 13, 14]] = true := rfl
  have hr0_7 : restrictCNF [[7, 8], [9, 11], [7, 12, 14], [9, 12, 13], [8, 11, 13, 14]] 7 false = [[8], [9, 11], [12, 14], [9, 12, 13]] := rfl
  have hn0_7 : isNormCNF [[8], [9, 11], [12, 14], [9, 12, 13]] = true := rfl
  have hr1_7 : restrictCNF [[7, 8], [9, 11], [7, 12, 14], [9, 12, 13], [8, 11, 13, 14]] 7 true = [[9, 11], [9, 12, 13], [8, 11, 13, 14]] := rfl
  have hr0_8 : restrictCNF [[7, 8], [9, 11], [7, 12, 14], [9, 12, 13], [8, 11, 13, 14]] 8 false = [[7], [9, 11], [9, 12, 13], [11, 13, 14]] := rfl
  have hn0_8 : isNormCNF [[7], [9, 11], [9, 12, 13], [11, 13, 14]] = true := rfl
  have hr1_8 : restrictCNF [[7, 8], [9, 11], [7, 12, 14], [9, 12, 13], [8, 11, 13, 14]] 8 true = [[9, 11], [7, 12, 14], [9, 12, 13]] := rfl
  have hn1_8 : isNormCNF [[9, 11], [7, 12, 14], [9, 12, 13]] = true := rfl
  have hr0_9 : restrictCNF [[7, 8], [9, 11], [7, 12, 14], [9, 12, 13], [8, 11, 13, 14]] 9 false = [[11], [7, 8], [12, 13], [7, 12, 14]] := rfl
  have hn0_9 : isNormCNF [[11], [7, 8], [12, 13], [7, 12, 14]] = true := rfl
  have hr1_9 : restrictCNF [[7, 8], [9, 11], [7, 12, 14], [9, 12, 13], [8, 11, 13, 14]] 9 true = [[7, 8], [7, 12, 14], [8, 11, 13, 14]] := rfl
  have hn1_9 : isNormCNF [[7, 8], [7, 12, 14], [8, 11, 13, 14]] = true := rfl
  have hr0_11 : restrictCNF [[7, 8], [9, 11], [7, 12, 14], [9, 12, 13], [8, 11, 13, 14]] 11 false = [[9], [7, 8], [7, 12, 14], [8, 13, 14]] := rfl
  have hn0_11 : isNormCNF [[9], [7, 8], [7, 12, 14], [8, 13, 14]] = true := rfl
  have hr1_11 : restrictCNF [[7, 8], [9, 11], [7, 12, 14], [9, 12, 13], [8, 11, 13, 14]] 11 true = [[7, 8], [7, 12, 14], [9, 12, 13]] := rfl
  have hn1_11 : isNormCNF [[7, 8], [7, 12, 14], [9, 12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[7, 8], [9, 11], [7, 12, 14], [9, 12, 13], [8, 11, 13, 14]] 12 false = [[7, 8], [7, 14], [9, 11], [9, 13], [8, 11, 13, 14]] := rfl
  have hn0_12 : isNormCNF [[7, 8], [7, 14], [9, 11], [9, 13], [8, 11, 13, 14]] = true := rfl
  have hr1_12 : restrictCNF [[7, 8], [9, 11], [7, 12, 14], [9, 12, 13], [8, 11, 13, 14]] 12 true = [[7, 8], [9, 11], [8, 11, 13, 14]] := rfl
  have hn1_12 : isNormCNF [[7, 8], [9, 11], [8, 11, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[7, 8], [9, 11], [7, 12, 14], [9, 12, 13], [8, 11, 13, 14]] 13 false = [[7, 8], [9, 11], [9, 12], [7, 12, 14], [8, 11, 14]] := rfl
  have hn0_13 : isNormCNF [[7, 8], [9, 11], [9, 12], [7, 12, 14], [8, 11, 14]] = true := rfl
  have hr1_13 : restrictCNF [[7, 8], [9, 11], [7, 12, 14], [9, 12, 13], [8, 11, 13, 14]] 13 true = [[7, 8], [9, 11], [7, 12, 14]] := rfl
  have hn1_13 : isNormCNF [[7, 8], [9, 11], [7, 12, 14]] = true := rfl
  have hr0_14 : restrictCNF [[7, 8], [9, 11], [7, 12, 14], [9, 12, 13], [8, 11, 13, 14]] 14 false = [[7, 8], [7, 12], [9, 11], [8, 11, 13], [9, 12, 13]] := rfl
  have hn0_14 : isNormCNF [[7, 8], [7, 12], [9, 11], [8, 11, 13], [9, 12, 13]] = true := rfl
  have hr1_14 : restrictCNF [[7, 8], [9, 11], [7, 12, 14], [9, 12, 13], [8, 11, 13, 14]] 14 true = [[7, 8], [9, 11], [9, 12, 13]] := rfl
  have hn1_14 : isNormCNF [[7, 8], [9, 11], [9, 12, 13]] = true := rfl
  cnf_first_gate (vs := [7, 8, 9, 11, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_237) (fg_km5 hn hn1_8 hr0_7 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_239 rfl (le_of_ble rfl) s_K5_p_242) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_242) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_242)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_239 rfl (le_of_ble rfl) s_K5_p_242) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_245) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_242) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_242)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_247) (fg_km5 hn hn1_11 hr0_7 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_239 rfl (le_of_ble rfl) s_K5_p_242) (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_242) (fg_km1_d2 hn hn1_11 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_242)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_37) (fg_km4 hn hn0_7 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_37) (fg_km1_d2 hn hn0_12 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_242) (fg_km1_d2 hn hn1_12 hr1_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_242)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_266) (fg_km4 hn hn0_7 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_266) (fg_km1_d2 hn hn0_13 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_242) (fg_km1_d2 hn hn1_13 hr1_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_242)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_267) (fg_km4 hn hn0_7 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_267) (fg_km1_d2 hn hn0_14 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_242) (fg_km1_d2 hn hn1_14 hr1_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_242)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_237) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_237) (fg_km5 hn hn0_9 hr1_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_269 rfl (le_of_ble rfl) s_K5_p_237) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_245)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_237) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_237) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_247) (fg_km5 hn hn1_11 hr1_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_269 rfl (le_of_ble rfl) s_K5_p_237)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_237) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_237) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_37) (fg_km4 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_37)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_237) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_237) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_266) (fg_km4 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_266)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_237) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_237) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_267) (fg_km4 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_267)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_247) (fg_km5 hn hn1_11 hr0_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_271 rfl (le_of_ble rfl) s_K5_p_245) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_245) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_245)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_37) (fg_km4 hn hn0_9 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_37) (fg_km1_d2 hn hn0_12 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_245) (fg_km1_d2 hn hn1_12 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_245)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_266) (fg_km4 hn hn0_9 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_266) (fg_km1_d2 hn hn0_13 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_245) (fg_km1_d2 hn hn1_13 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_245)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_267) (fg_km4 hn hn0_9 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_267) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_245) (fg_km1_d2 hn hn1_14 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_245)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_247) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_247) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_37) (fg_km4 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_37)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_247) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_247) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_266) (fg_km4 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_266)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_247) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_247) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_267) (fg_km4 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_267)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_37) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_37) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_266) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_37)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_37) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_37) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_267) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_37)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_266) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_266) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_267) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_266)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_273 : FcLB (evalCNF [[14]]) 0 :=
  cnf_triv [[14]]

theorem s_K5_p_274 : FcLB (evalCNF [[13], [14]]) 1 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_273

theorem s_K5_p_275 : FcLB (evalCNF [[13]]) 0 :=
  cnf_triv [[13]]

theorem s_K5_p_276 : FcLB (evalCNF [[13, 14]]) 1 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_275

theorem s_K5_p_277 : FcLB (evalCNF [[14]]) 0 :=
  cnf_triv [[14]]

theorem s_K5_p_278 : FcLB (evalCNF [[12], [14]]) 1 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_277

theorem s_K5_p_279 : FcLB (evalCNF [[12]]) 0 :=
  cnf_triv [[12]]

theorem s_K5_p_280 : FcLB (evalCNF [[12, 14]]) 1 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_279

theorem s_K5_p_281 : FcLB (evalCNF [[12, 13], [12, 14], [13, 14]]) 4 :=
  have hn : isNormCNF [[12, 13], [12, 14], [13, 14]] = true := rfl
  have hr0_12 : restrictCNF [[12, 13], [12, 14], [13, 14]] 12 false = [[13], [14]] := rfl
  have hr1_12 : restrictCNF [[12, 13], [12, 14], [13, 14]] 12 true = [[13, 14]] := rfl
  have hr0_13 : restrictCNF [[12, 13], [12, 14], [13, 14]] 13 false = [[12], [14]] := rfl
  have hn0_13 : isNormCNF [[12], [14]] = true := rfl
  have hr1_13 : restrictCNF [[12, 13], [12, 14], [13, 14]] 13 true = [[12, 14]] := rfl
  have hn1_13 : isNormCNF [[12, 14]] = true := rfl
  have hr0_14 : restrictCNF [[12, 13], [12, 14], [13, 14]] 14 false = [[12], [13]] := rfl
  have hn0_14 : isNormCNF [[12], [13]] = true := rfl
  have hr1_14 : restrictCNF [[12, 13], [12, 14], [13, 14]] 14 true = [[12, 13]] := rfl
  have hn1_14 : isNormCNF [[12, 13]] = true := rfl
  cnf_first_gate (vs := [12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_274) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_274) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_276) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_276)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_274) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_274) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_276) (fg_km1_d2 hn hn1_14 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_276)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_278) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_278) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_280) (fg_km1_d2 hn hn1_14 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_280)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩

theorem s_K5_p_282 : FcLB (evalCNF [[12, 13], [12, 14], [11, 13, 14]]) 5 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_281

theorem s_K5_p_283 : FcLB (evalCNF [[12, 14], [9, 12, 13], [11, 13, 14]]) 6 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_282

theorem s_K5_p_284 : FcLB (evalCNF [[5], [12, 14], [9, 12, 13], [11, 13, 14]]) 7 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_283

theorem s_K5_p_285 : FcLB (evalCNF [[12, 14], [13, 14], [9, 12, 13]]) 5 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_281

theorem s_K5_p_286 : FcLB (evalCNF [[12, 14], [8, 13, 14], [9, 12, 13]]) 6 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_285

theorem s_K5_p_287 : FcLB (evalCNF [[12, 14], [9, 12, 13], [8, 11, 13, 14]]) 7 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_286

theorem s_K5_p_288 : FcLB (evalCNF [[5], [12, 13], [12, 14], [11, 13, 14]]) 6 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_282

theorem s_K5_p_289 : FcLB (evalCNF [[12, 13], [12, 14], [8, 13, 14]]) 5 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_281

theorem s_K5_p_290 : FcLB (evalCNF [[12, 13], [12, 14], [8, 11, 13, 14]]) 6 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_289

theorem s_K5_p_291 : FcLB (evalCNF [[5], [12, 13], [12, 14], [8, 13, 14]]) 6 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_289

theorem s_K5_p_292 : FcLB (evalCNF [[11]]) 0 :=
  cnf_triv [[11]]

theorem s_K5_p_293 : FcLB (evalCNF [[8], [11]]) 1 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_292

theorem s_K5_p_294 : FcLB (evalCNF [[8]]) 0 :=
  cnf_triv [[8]]

theorem s_K5_p_295 : FcLB (evalCNF [[8, 11]]) 1 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_294

theorem s_K5_p_296 : FcLB (evalCNF [[11]]) 0 :=
  cnf_triv [[11]]

theorem s_K5_p_297 : FcLB (evalCNF [[5], [11]]) 1 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_296

theorem s_K5_p_298 : FcLB (evalCNF [[5]]) 0 :=
  cnf_triv [[5]]

theorem s_K5_p_299 : FcLB (evalCNF [[5, 11]]) 1 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_298

theorem s_K5_p_300 : FcLB (evalCNF [[5, 8], [5, 11], [8, 11]]) 4 :=
  have hn : isNormCNF [[5, 8], [5, 11], [8, 11]] = true := rfl
  have hr0_5 : restrictCNF [[5, 8], [5, 11], [8, 11]] 5 false = [[8], [11]] := rfl
  have hr1_5 : restrictCNF [[5, 8], [5, 11], [8, 11]] 5 true = [[8, 11]] := rfl
  have hr0_8 : restrictCNF [[5, 8], [5, 11], [8, 11]] 8 false = [[5], [11]] := rfl
  have hn0_8 : isNormCNF [[5], [11]] = true := rfl
  have hr1_8 : restrictCNF [[5, 8], [5, 11], [8, 11]] 8 true = [[5, 11]] := rfl
  have hn1_8 : isNormCNF [[5, 11]] = true := rfl
  have hr0_11 : restrictCNF [[5, 8], [5, 11], [8, 11]] 11 false = [[5], [8]] := rfl
  have hn0_11 : isNormCNF [[5], [8]] = true := rfl
  have hr1_11 : restrictCNF [[5, 8], [5, 11], [8, 11]] 11 true = [[5, 8]] := rfl
  have hn1_11 : isNormCNF [[5, 8]] = true := rfl
  cnf_first_gate (vs := [5, 8, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_293) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_293) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_295) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_295)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_293) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_293) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_295) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_295)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_297) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_297) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_299) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_299)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩

theorem s_K5_p_301 : FcLB (evalCNF [[5, 8], [5, 11], [8, 11, 13]]) 5 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_300

theorem s_K5_p_302 : FcLB (evalCNF [[5, 8], [5, 11], [8, 11, 13, 14]]) 6 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_301

theorem s_K5_p_303 : FcLB (evalCNF [[5, 8], [5, 11], [8, 11, 14]]) 5 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_300

theorem s_K5_p_304 : FcLB (evalCNF [[12], [5, 8], [5, 11], [8, 11, 14]]) 6 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_303

theorem s_K5_p_305 : FcLB (evalCNF [[12], [5, 8], [5, 11], [8, 11, 13]]) 6 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_301

theorem s_K5_p_306 : FcLB (evalCNF [[5, 8], [5, 11], [12, 13], [12, 14], [8, 11, 13, 14]]) 8 :=
  have hn : isNormCNF [[5, 8], [5, 11], [12, 13], [12, 14], [8, 11, 13, 14]] = true := rfl
  have hr0_5 : restrictCNF [[5, 8], [5, 11], [12, 13], [12, 14], [8, 11, 13, 14]] 5 false = [[8], [11], [12, 13], [12, 14]] := rfl
  have hn0_5 : isNormCNF [[8], [11], [12, 13], [12, 14]] = true := rfl
  have hr1_5 : restrictCNF [[5, 8], [5, 11], [12, 13], [12, 14], [8, 11, 13, 14]] 5 true = [[12, 13], [12, 14], [8, 11, 13, 14]] := rfl
  have hr0_8 : restrictCNF [[5, 8], [5, 11], [12, 13], [12, 14], [8, 11, 13, 14]] 8 false = [[5], [12, 13], [12, 14], [11, 13, 14]] := rfl
  have hn0_8 : isNormCNF [[5], [12, 13], [12, 14], [11, 13, 14]] = true := rfl
  have hr1_8 : restrictCNF [[5, 8], [5, 11], [12, 13], [12, 14], [8, 11, 13, 14]] 8 true = [[5, 11], [12, 13], [12, 14]] := rfl
  have hn1_8 : isNormCNF [[5, 11], [12, 13], [12, 14]] = true := rfl
  have hr0_11 : restrictCNF [[5, 8], [5, 11], [12, 13], [12, 14], [8, 11, 13, 14]] 11 false = [[5], [12, 13], [12, 14], [8, 13, 14]] := rfl
  have hn0_11 : isNormCNF [[5], [12, 13], [12, 14], [8, 13, 14]] = true := rfl
  have hr1_11 : restrictCNF [[5, 8], [5, 11], [12, 13], [12, 14], [8, 11, 13, 14]] 11 true = [[5, 8], [12, 13], [12, 14]] := rfl
  have hn1_11 : isNormCNF [[5, 8], [12, 13], [12, 14]] = true := rfl
  have hr0_12 : restrictCNF [[5, 8], [5, 11], [12, 13], [12, 14], [8, 11, 13, 14]] 12 false = [[13], [14], [5, 8], [5, 11]] := rfl
  have hn0_12 : isNormCNF [[13], [14], [5, 8], [5, 11]] = true := rfl
  have hr1_12 : restrictCNF [[5, 8], [5, 11], [12, 13], [12, 14], [8, 11, 13, 14]] 12 true = [[5, 8], [5, 11], [8, 11, 13, 14]] := rfl
  have hn1_12 : isNormCNF [[5, 8], [5, 11], [8, 11, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[5, 8], [5, 11], [12, 13], [12, 14], [8, 11, 13, 14]] 13 false = [[12], [5, 8], [5, 11], [8, 11, 14]] := rfl
  have hn0_13 : isNormCNF [[12], [5, 8], [5, 11], [8, 11, 14]] = true := rfl
  have hr1_13 : restrictCNF [[5, 8], [5, 11], [12, 13], [12, 14], [8, 11, 13, 14]] 13 true = [[5, 8], [5, 11], [12, 14]] := rfl
  have hn1_13 : isNormCNF [[5, 8], [5, 11], [12, 14]] = true := rfl
  have hr0_14 : restrictCNF [[5, 8], [5, 11], [12, 13], [12, 14], [8, 11, 13, 14]] 14 false = [[12], [5, 8], [5, 11], [8, 11, 13]] := rfl
  have hn0_14 : isNormCNF [[12], [5, 8], [5, 11], [8, 11, 13]] = true := rfl
  have hr1_14 : restrictCNF [[5, 8], [5, 11], [12, 13], [12, 14], [8, 11, 13, 14]] 14 true = [[5, 8], [5, 11], [12, 13]] := rfl
  have hn1_14 : isNormCNF [[5, 8], [5, 11], [12, 13]] = true := rfl
  cnf_first_gate (vs := [5, 8, 11, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_288) (fg_km3 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_290) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_290) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_290)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_291) (fg_km3 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_290) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_290) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_290)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_12 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_290) (fg_km2_d2 hn hn0_5 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_302) (fg_km1_d2 hn hn0_12 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_290) (fg_km1_d2 hn hn1_12 hr1_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_290)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_304) (fg_km3 hn hn1_13 hr1_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_290) (fg_km1_d2 hn hn0_13 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_290) (fg_km1_d2 hn hn1_13 hr1_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_290)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_305) (fg_km3 hn hn1_14 hr1_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_290) (fg_km1_d2 hn hn0_14 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_290) (fg_km1_d2 hn hn1_14 hr1_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_290)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_288) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_288) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_291) (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_288)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_288) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_288) (fg_km3 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_288) (fg_km2_d2 hn hn1_8 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_302)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_288) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_288) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_304) (fg_km3 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_288)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_288) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_288) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_305) (fg_km3 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_288)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_291) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_291) (fg_km3 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_291) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_302)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_291) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_291) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_304) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_291)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_291) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_291) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_305) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_291)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_304) (fg_km3 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_302) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_302) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_302)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_305) (fg_km3 hn hn1_14 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_302) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_302) (fg_km1_d2 hn hn1_14 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_302)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_304) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_304) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_305) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_304)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_K5_p_307 : FcLB (evalCNF [[9], [12, 14]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_280

theorem s_K5_p_308 : FcLB (evalCNF [[8], [9], [12, 14]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_307

theorem s_K5_p_309 : FcLB (evalCNF [[8, 14], [9, 12], [12, 14]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_310 : FcLB (evalCNF [[5, 9], [9, 12], [12, 14]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_311 : FcLB (evalCNF [[5, 8], [8, 14], [12, 14]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_312 : FcLB (evalCNF [[5, 8], [5, 9], [8, 14]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_313 : FcLB (evalCNF [[5, 8], [5, 9], [9, 12]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_314 : FcLB (evalCNF [[14], [9, 12]]) 2 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_256

theorem s_K5_p_315 : FcLB (evalCNF [[5], [14], [9, 12]]) 3 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_314

theorem s_K5_p_316 : FcLB (evalCNF [[12], [8, 14]]) 2 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_20

theorem s_K5_p_317 : FcLB (evalCNF [[5], [12], [8, 14]]) 3 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_316

theorem s_K5_p_318 : FcLB (evalCNF [[5]]) 0 :=
  cnf_triv [[5]]

theorem s_K5_p_319 : FcLB (evalCNF [[5, 8]]) 1 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_318

theorem s_K5_p_320 : FcLB (evalCNF [[14], [5, 8]]) 2 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_319

theorem s_K5_p_321 : FcLB (evalCNF [[9], [14], [5, 8]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_320

theorem s_K5_p_322 : FcLB (evalCNF [[5, 8], [5, 9], [8, 14], [9, 12], [12, 14]]) 7 :=
  have hn : isNormCNF [[5, 8], [5, 9], [8, 14], [9, 12], [12, 14]] = true := rfl
  have hr0_5 : restrictCNF [[5, 8], [5, 9], [8, 14], [9, 12], [12, 14]] 5 false = [[8], [9], [12, 14]] := rfl
  have hn0_5 : isNormCNF [[8], [9], [12, 14]] = true := rfl
  have hr1_5 : restrictCNF [[5, 8], [5, 9], [8, 14], [9, 12], [12, 14]] 5 true = [[8, 14], [9, 12], [12, 14]] := rfl
  have hr0_8 : restrictCNF [[5, 8], [5, 9], [8, 14], [9, 12], [12, 14]] 8 false = [[5], [14], [9, 12]] := rfl
  have hn0_8 : isNormCNF [[5], [14], [9, 12]] = true := rfl
  have hr1_8 : restrictCNF [[5, 8], [5, 9], [8, 14], [9, 12], [12, 14]] 8 true = [[5, 9], [9, 12], [12, 14]] := rfl
  have hn1_8 : isNormCNF [[5, 9], [9, 12], [12, 14]] = true := rfl
  have hr0_9 : restrictCNF [[5, 8], [5, 9], [8, 14], [9, 12], [12, 14]] 9 false = [[5], [12], [8, 14]] := rfl
  have hn0_9 : isNormCNF [[5], [12], [8, 14]] = true := rfl
  have hr1_9 : restrictCNF [[5, 8], [5, 9], [8, 14], [9, 12], [12, 14]] 9 true = [[5, 8], [8, 14], [12, 14]] := rfl
  have hn1_9 : isNormCNF [[5, 8], [8, 14], [12, 14]] = true := rfl
  have hr0_12 : restrictCNF [[5, 8], [5, 9], [8, 14], [9, 12], [12, 14]] 12 false = [[9], [14], [5, 8]] := rfl
  have hn0_12 : isNormCNF [[9], [14], [5, 8]] = true := rfl
  have hr1_12 : restrictCNF [[5, 8], [5, 9], [8, 14], [9, 12], [12, 14]] 12 true = [[5, 8], [5, 9], [8, 14]] := rfl
  have hn1_12 : isNormCNF [[5, 8], [5, 9], [8, 14]] = true := rfl
  have hr0_14 : restrictCNF [[5, 8], [5, 9], [8, 14], [9, 12], [12, 14]] 14 false = [[8], [12], [5, 9]] := rfl
  have hn0_14 : isNormCNF [[8], [12], [5, 9]] = true := rfl
  have hr1_14 : restrictCNF [[5, 8], [5, 9], [8, 14], [9, 12], [12, 14]] 14 true = [[5, 8], [5, 9], [9, 12]] := rfl
  have hn1_14 : isNormCNF [[5, 8], [5, 9], [9, 12]] = true := rfl
  cnf_first_gate (vs := [5, 8, 9, 12, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_308 rfl (le_of_ble rfl) s_K5_p_309) (fg_km2_d2 hn hn0_5 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_310) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_309) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_309)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_308 rfl (le_of_ble rfl) s_K5_p_309) (fg_km2_d2 hn hn0_5 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_311) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_309) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_309)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_5 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_308 rfl (le_of_ble rfl) s_K5_p_309) (fg_km2_d2 hn hn0_5 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_312) (fg_km1_d2 hn hn0_12 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_309) (fg_km1_d2 hn hn1_12 hr1_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_309)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_5 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_308 rfl (le_of_ble rfl) s_K5_p_309) (fg_km2_d2 hn hn0_5 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_313) (fg_km1_d2 hn hn0_14 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_309) (fg_km1_d2 hn hn1_14 hr1_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_309)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_315 rfl (le_of_ble rfl) s_K5_p_310) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_311) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_310) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_310)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_315 rfl (le_of_ble rfl) s_K5_p_310) (fg_km2_d2 hn hn0_8 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_312) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_310) (fg_km1_d2 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_310)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_315 rfl (le_of_ble rfl) s_K5_p_310) (fg_km2_d2 hn hn0_8 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_313) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_310) (fg_km1_d2 hn hn1_14 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_310)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_317 rfl (le_of_ble rfl) s_K5_p_311) (fg_km2_d2 hn hn0_9 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_312) (fg_km1_d2 hn hn0_12 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_311) (fg_km1_d2 hn hn1_12 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_311)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_317 rfl (le_of_ble rfl) s_K5_p_311) (fg_km2_d2 hn hn0_9 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_313) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_311) (fg_km1_d2 hn hn1_14 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_311)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_321 rfl (le_of_ble rfl) s_K5_p_312) (fg_km2_d2 hn hn0_12 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_313) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_312) (fg_km1_d2 hn hn1_14 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_312)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_K5_p_323 : FcLB (evalCNF [[5, 8], [5, 9], [12, 14], [8, 13, 14], [9, 12, 13]]) 8 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_322

theorem s_K5_p_324 : FcLB (evalCNF [[5, 8], [5, 9, 11], [8, 11, 13]]) 6 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_301

theorem s_K5_p_325 : FcLB (evalCNF [[5, 8], [5, 9, 11], [8, 11, 13, 14]]) 7 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_324

theorem s_K5_p_326 : FcLB (evalCNF [[5, 8], [9, 12], [12, 14], [5, 9, 11], [8, 11, 14]]) 8 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_322

theorem s_K5_p_327 : FcLB (evalCNF [[12], [5, 8], [5, 9, 11], [8, 11, 13]]) 7 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_324

theorem s_K5_p_328 : FcLB (evalCNF [[5, 9], [12, 14], [9, 12, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_329 : FcLB (evalCNF [[12, 14], [5, 9, 11], [9, 12, 13]]) 6 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_328

theorem s_K5_p_330 : FcLB (evalCNF [[5, 8], [9, 13], [5, 9, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_331 : FcLB (evalCNF [[14], [5, 8], [9, 13], [5, 9, 11]]) 6 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_330

theorem s_K5_p_332 : FcLB (evalCNF [[5, 8], [12, 14], [5, 9, 11], [9, 12, 13], [8, 11, 13, 14]]) 10 :=
  have hn : isNormCNF [[5, 8], [12, 14], [5, 9, 11], [9, 12, 13], [8, 11, 13, 14]] = true := rfl
  have hr0_5 : restrictCNF [[5, 8], [12, 14], [5, 9, 11], [9, 12, 13], [8, 11, 13, 14]] 5 false = [[8], [9, 11], [12, 14], [9, 12, 13]] := rfl
  have hn0_5 : isNormCNF [[8], [9, 11], [12, 14], [9, 12, 13]] = true := rfl
  have hr1_5 : restrictCNF [[5, 8], [12, 14], [5, 9, 11], [9, 12, 13], [8, 11, 13, 14]] 5 true = [[12, 14], [9, 12, 13], [8, 11, 13, 14]] := rfl
  have hr0_8 : restrictCNF [[5, 8], [12, 14], [5, 9, 11], [9, 12, 13], [8, 11, 13, 14]] 8 false = [[5], [12, 14], [9, 12, 13], [11, 13, 14]] := rfl
  have hn0_8 : isNormCNF [[5], [12, 14], [9, 12, 13], [11, 13, 14]] = true := rfl
  have hr1_8 : restrictCNF [[5, 8], [12, 14], [5, 9, 11], [9, 12, 13], [8, 11, 13, 14]] 8 true = [[12, 14], [5, 9, 11], [9, 12, 13]] := rfl
  have hn1_8 : isNormCNF [[12, 14], [5, 9, 11], [9, 12, 13]] = true := rfl
  have hr0_9 : restrictCNF [[5, 8], [12, 14], [5, 9, 11], [9, 12, 13], [8, 11, 13, 14]] 9 false = [[5, 8], [5, 11], [12, 13], [12, 14], [8, 11, 13, 14]] := rfl
  have hn0_9 : isNormCNF [[5, 8], [5, 11], [12, 13], [12, 14], [8, 11, 13, 14]] = true := rfl
  have hr1_9 : restrictCNF [[5, 8], [12, 14], [5, 9, 11], [9, 12, 13], [8, 11, 13, 14]] 9 true = [[5, 8], [12, 14], [8, 11, 13, 14]] := rfl
  have hn1_9 : isNormCNF [[5, 8], [12, 14], [8, 11, 13, 14]] = true := rfl
  have hr0_11 : restrictCNF [[5, 8], [12, 14], [5, 9, 11], [9, 12, 13], [8, 11, 13, 14]] 11 false = [[5, 8], [5, 9], [12, 14], [8, 13, 14], [9, 12, 13]] := rfl
  have hn0_11 : isNormCNF [[5, 8], [5, 9], [12, 14], [8, 13, 14], [9, 12, 13]] = true := rfl
  have hr1_11 : restrictCNF [[5, 8], [12, 14], [5, 9, 11], [9, 12, 13], [8, 11, 13, 14]] 11 true = [[5, 8], [12, 14], [9, 12, 13]] := rfl
  have hn1_11 : isNormCNF [[5, 8], [12, 14], [9, 12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[5, 8], [12, 14], [5, 9, 11], [9, 12, 13], [8, 11, 13, 14]] 12 false = [[14], [5, 8], [9, 13], [5, 9, 11]] := rfl
  have hn0_12 : isNormCNF [[14], [5, 8], [9, 13], [5, 9, 11]] = true := rfl
  have hr1_12 : restrictCNF [[5, 8], [12, 14], [5, 9, 11], [9, 12, 13], [8, 11, 13, 14]] 12 true = [[5, 8], [5, 9, 11], [8, 11, 13, 14]] := rfl
  have hn1_12 : isNormCNF [[5, 8], [5, 9, 11], [8, 11, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[5, 8], [12, 14], [5, 9, 11], [9, 12, 13], [8, 11, 13, 14]] 13 false = [[5, 8], [9, 12], [12, 14], [5, 9, 11], [8, 11, 14]] := rfl
  have hn0_13 : isNormCNF [[5, 8], [9, 12], [12, 14], [5, 9, 11], [8, 11, 14]] = true := rfl
  have hr1_13 : restrictCNF [[5, 8], [12, 14], [5, 9, 11], [9, 12, 13], [8, 11, 13, 14]] 13 true = [[5, 8], [12, 14], [5, 9, 11]] := rfl
  have hn1_13 : isNormCNF [[5, 8], [12, 14], [5, 9, 11]] = true := rfl
  have hr0_14 : restrictCNF [[5, 8], [12, 14], [5, 9, 11], [9, 12, 13], [8, 11, 13, 14]] 14 false = [[12], [5, 8], [5, 9, 11], [8, 11, 13]] := rfl
  have hn0_14 : isNormCNF [[12], [5, 8], [5, 9, 11], [8, 11, 13]] = true := rfl
  have hr1_14 : restrictCNF [[5, 8], [12, 14], [5, 9, 11], [9, 12, 13], [8, 11, 13, 14]] 14 true = [[5, 8], [5, 9, 11], [9, 12, 13]] := rfl
  have hn1_14 : isNormCNF [[5, 8], [5, 9, 11], [9, 12, 13]] = true := rfl
  cnf_first_gate (vs := [5, 8, 9, 11, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_284) (fg_km5 hn hn1_8 hr0_5 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_239 rfl (le_of_ble rfl) s_K5_p_287) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_287) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_287)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_306) (fg_km4 hn hn0_5 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_306) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_287) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_287)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_323) (fg_km4 hn hn0_5 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_323) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_287) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_287)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_5 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_239 rfl (le_of_ble rfl) s_K5_p_287) (fg_km2_d2 hn hn0_5 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_325) (fg_km1_d2 hn hn0_12 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_287) (fg_km1_d2 hn hn1_12 hr1_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_287)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_326) (fg_km4 hn hn0_5 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_326) (fg_km1_d2 hn hn0_13 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_287) (fg_km1_d2 hn hn1_13 hr1_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_287)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_327) (fg_km5 hn hn1_14 hr0_5 hr1_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_239 rfl (le_of_ble rfl) s_K5_p_287) (fg_km1_d2 hn hn0_14 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_287) (fg_km1_d2 hn hn1_14 hr1_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_287)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_284) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_284) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_306) (fg_km4 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_306)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_284) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_284) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_323) (fg_km4 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_323)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_284) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_284) (fg_km5 hn hn0_12 hr1_8 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_329 rfl (le_of_ble rfl) s_K5_p_284) (fg_km2_d2 hn hn1_8 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_325)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_284) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_284) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_326) (fg_km4 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_326)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_284) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_284) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_327) (fg_km5 hn hn1_14 hr1_8 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_329 rfl (le_of_ble rfl) s_K5_p_284)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_306) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_306) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_323) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_306)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_306) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_306) (fg_km3 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_306) (fg_km2_d2 hn hn1_9 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_325)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_306) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_306) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_326) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_306)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_306) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_306) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_327) (fg_km3 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_306)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_323) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_323) (fg_km3 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_323) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_325)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_323) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_323) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_326) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_323)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_323) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_323) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_327) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_323)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_326) (fg_km4 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_326) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_325) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_325)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_327) (fg_km5 hn hn1_14 hr0_12 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_331 rfl (le_of_ble rfl) s_K5_p_325) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_325) (fg_km1_d2 hn hn1_14 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_325)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_326) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_326) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_327) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_326)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_333 : FcLB (evalCNF [[7, 12, 14], [9, 12, 13], [11, 13, 14]]) 7 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_283

theorem s_K5_p_334 : FcLB (evalCNF [[5, 9, 11], [9, 12, 13], [11, 13, 14]]) 7 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_236

theorem s_K5_p_335 : FcLB (evalCNF [[12]]) 0 :=
  cnf_triv [[12]]

theorem s_K5_p_336 : FcLB (evalCNF [[12, 13]]) 1 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_335

theorem s_K5_p_337 : FcLB (evalCNF [[11], [12, 13]]) 2 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_336

theorem s_K5_p_338 : FcLB (evalCNF [[7], [11], [12, 13]]) 3 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_337

theorem s_K5_p_339 : FcLB (evalCNF [[7, 12], [11, 13], [12, 13]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_340 : FcLB (evalCNF [[5, 11], [11, 13], [12, 13]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_341 : FcLB (evalCNF [[5, 7], [7, 12], [12, 13]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_342 : FcLB (evalCNF [[5, 7], [5, 11], [11, 13]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_343 : FcLB (evalCNF [[5, 7], [5, 11], [7, 12]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_344 : FcLB (evalCNF [[12], [11, 13]]) 2 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3

theorem s_K5_p_345 : FcLB (evalCNF [[5], [12], [11, 13]]) 3 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_344

theorem s_K5_p_346 : FcLB (evalCNF [[13], [7, 12]]) 2 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_262

theorem s_K5_p_347 : FcLB (evalCNF [[5], [13], [7, 12]]) 3 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_346

theorem s_K5_p_348 : FcLB (evalCNF [[13], [5, 11]]) 2 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_299

theorem s_K5_p_349 : FcLB (evalCNF [[7], [13], [5, 11]]) 3 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_348

theorem s_K5_p_350 : FcLB (evalCNF [[5, 7], [5, 11], [7, 12], [11, 13], [12, 13]]) 7 :=
  have hn : isNormCNF [[5, 7], [5, 11], [7, 12], [11, 13], [12, 13]] = true := rfl
  have hr0_5 : restrictCNF [[5, 7], [5, 11], [7, 12], [11, 13], [12, 13]] 5 false = [[7], [11], [12, 13]] := rfl
  have hn0_5 : isNormCNF [[7], [11], [12, 13]] = true := rfl
  have hr1_5 : restrictCNF [[5, 7], [5, 11], [7, 12], [11, 13], [12, 13]] 5 true = [[7, 12], [11, 13], [12, 13]] := rfl
  have hr0_7 : restrictCNF [[5, 7], [5, 11], [7, 12], [11, 13], [12, 13]] 7 false = [[5], [12], [11, 13]] := rfl
  have hn0_7 : isNormCNF [[5], [12], [11, 13]] = true := rfl
  have hr1_7 : restrictCNF [[5, 7], [5, 11], [7, 12], [11, 13], [12, 13]] 7 true = [[5, 11], [11, 13], [12, 13]] := rfl
  have hn1_7 : isNormCNF [[5, 11], [11, 13], [12, 13]] = true := rfl
  have hr0_11 : restrictCNF [[5, 7], [5, 11], [7, 12], [11, 13], [12, 13]] 11 false = [[5], [13], [7, 12]] := rfl
  have hn0_11 : isNormCNF [[5], [13], [7, 12]] = true := rfl
  have hr1_11 : restrictCNF [[5, 7], [5, 11], [7, 12], [11, 13], [12, 13]] 11 true = [[5, 7], [7, 12], [12, 13]] := rfl
  have hn1_11 : isNormCNF [[5, 7], [7, 12], [12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[5, 7], [5, 11], [7, 12], [11, 13], [12, 13]] 12 false = [[7], [13], [5, 11]] := rfl
  have hn0_12 : isNormCNF [[7], [13], [5, 11]] = true := rfl
  have hr1_12 : restrictCNF [[5, 7], [5, 11], [7, 12], [11, 13], [12, 13]] 12 true = [[5, 7], [5, 11], [11, 13]] := rfl
  have hn1_12 : isNormCNF [[5, 7], [5, 11], [11, 13]] = true := rfl
  have hr0_13 : restrictCNF [[5, 7], [5, 11], [7, 12], [11, 13], [12, 13]] 13 false = [[11], [12], [5, 7]] := rfl
  have hn0_13 : isNormCNF [[11], [12], [5, 7]] = true := rfl
  have hr1_13 : restrictCNF [[5, 7], [5, 11], [7, 12], [11, 13], [12, 13]] 13 true = [[5, 7], [5, 11], [7, 12]] := rfl
  have hn1_13 : isNormCNF [[5, 7], [5, 11], [7, 12]] = true := rfl
  cnf_first_gate (vs := [5, 7, 11, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_338 rfl (le_of_ble rfl) s_K5_p_339) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_340) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_339) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_339)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_338 rfl (le_of_ble rfl) s_K5_p_339) (fg_km2_d2 hn hn0_5 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_341) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_339) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_339)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_5 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_338 rfl (le_of_ble rfl) s_K5_p_339) (fg_km2_d2 hn hn0_5 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_342) (fg_km1_d2 hn hn0_12 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_339) (fg_km1_d2 hn hn1_12 hr1_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_339)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_5 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_338 rfl (le_of_ble rfl) s_K5_p_339) (fg_km2_d2 hn hn0_5 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_343) (fg_km1_d2 hn hn0_13 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_339) (fg_km1_d2 hn hn1_13 hr1_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_339)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_345 rfl (le_of_ble rfl) s_K5_p_340) (fg_km2_d2 hn hn0_7 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_341) (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_340) (fg_km1_d2 hn hn1_11 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_340)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_345 rfl (le_of_ble rfl) s_K5_p_340) (fg_km2_d2 hn hn0_7 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_342) (fg_km1_d2 hn hn0_12 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_340) (fg_km1_d2 hn hn1_12 hr1_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_340)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_345 rfl (le_of_ble rfl) s_K5_p_340) (fg_km2_d2 hn hn0_7 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_343) (fg_km1_d2 hn hn0_13 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_340) (fg_km1_d2 hn hn1_13 hr1_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_340)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_347 rfl (le_of_ble rfl) s_K5_p_341) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_342) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_341) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_341)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_347 rfl (le_of_ble rfl) s_K5_p_341) (fg_km2_d2 hn hn0_11 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_343) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_341) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_341)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_349 rfl (le_of_ble rfl) s_K5_p_342) (fg_km2_d2 hn hn0_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_343) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_342) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_342)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_K5_p_351 : FcLB (evalCNF [[5, 7], [5, 11], [12, 13], [7, 12, 14], [11, 13, 14]]) 8 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_350

theorem s_K5_p_352 : FcLB (evalCNF [[9], [13, 14]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_276

theorem s_K5_p_353 : FcLB (evalCNF [[7], [9], [13, 14]]) 3 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_352

theorem s_K5_p_354 : FcLB (evalCNF [[7, 14], [9, 13], [13, 14]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_355 : FcLB (evalCNF [[5, 9], [9, 13], [13, 14]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_356 : FcLB (evalCNF [[5, 7], [7, 14], [13, 14]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_357 : FcLB (evalCNF [[5, 7], [5, 9], [7, 14]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_358 : FcLB (evalCNF [[5, 7], [5, 9], [9, 13]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_359 : FcLB (evalCNF [[14], [9, 13]]) 2 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7

theorem s_K5_p_360 : FcLB (evalCNF [[5], [14], [9, 13]]) 3 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_359

theorem s_K5_p_361 : FcLB (evalCNF [[13], [7, 14]]) 2 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_24

theorem s_K5_p_362 : FcLB (evalCNF [[5], [13], [7, 14]]) 3 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_361

theorem s_K5_p_363 : FcLB (evalCNF [[5]]) 0 :=
  cnf_triv [[5]]

theorem s_K5_p_364 : FcLB (evalCNF [[5, 7]]) 1 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_363

theorem s_K5_p_365 : FcLB (evalCNF [[14], [5, 7]]) 2 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_364

theorem s_K5_p_366 : FcLB (evalCNF [[9], [14], [5, 7]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_365

theorem s_K5_p_367 : FcLB (evalCNF [[5, 7], [5, 9], [7, 14], [9, 13], [13, 14]]) 7 :=
  have hn : isNormCNF [[5, 7], [5, 9], [7, 14], [9, 13], [13, 14]] = true := rfl
  have hr0_5 : restrictCNF [[5, 7], [5, 9], [7, 14], [9, 13], [13, 14]] 5 false = [[7], [9], [13, 14]] := rfl
  have hn0_5 : isNormCNF [[7], [9], [13, 14]] = true := rfl
  have hr1_5 : restrictCNF [[5, 7], [5, 9], [7, 14], [9, 13], [13, 14]] 5 true = [[7, 14], [9, 13], [13, 14]] := rfl
  have hr0_7 : restrictCNF [[5, 7], [5, 9], [7, 14], [9, 13], [13, 14]] 7 false = [[5], [14], [9, 13]] := rfl
  have hn0_7 : isNormCNF [[5], [14], [9, 13]] = true := rfl
  have hr1_7 : restrictCNF [[5, 7], [5, 9], [7, 14], [9, 13], [13, 14]] 7 true = [[5, 9], [9, 13], [13, 14]] := rfl
  have hn1_7 : isNormCNF [[5, 9], [9, 13], [13, 14]] = true := rfl
  have hr0_9 : restrictCNF [[5, 7], [5, 9], [7, 14], [9, 13], [13, 14]] 9 false = [[5], [13], [7, 14]] := rfl
  have hn0_9 : isNormCNF [[5], [13], [7, 14]] = true := rfl
  have hr1_9 : restrictCNF [[5, 7], [5, 9], [7, 14], [9, 13], [13, 14]] 9 true = [[5, 7], [7, 14], [13, 14]] := rfl
  have hn1_9 : isNormCNF [[5, 7], [7, 14], [13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[5, 7], [5, 9], [7, 14], [9, 13], [13, 14]] 13 false = [[9], [14], [5, 7]] := rfl
  have hn0_13 : isNormCNF [[9], [14], [5, 7]] = true := rfl
  have hr1_13 : restrictCNF [[5, 7], [5, 9], [7, 14], [9, 13], [13, 14]] 13 true = [[5, 7], [5, 9], [7, 14]] := rfl
  have hn1_13 : isNormCNF [[5, 7], [5, 9], [7, 14]] = true := rfl
  have hr0_14 : restrictCNF [[5, 7], [5, 9], [7, 14], [9, 13], [13, 14]] 14 false = [[7], [13], [5, 9]] := rfl
  have hn0_14 : isNormCNF [[7], [13], [5, 9]] = true := rfl
  have hr1_14 : restrictCNF [[5, 7], [5, 9], [7, 14], [9, 13], [13, 14]] 14 true = [[5, 7], [5, 9], [9, 13]] := rfl
  have hn1_14 : isNormCNF [[5, 7], [5, 9], [9, 13]] = true := rfl
  cnf_first_gate (vs := [5, 7, 9, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_353 rfl (le_of_ble rfl) s_K5_p_354) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_355) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_354) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_354)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_353 rfl (le_of_ble rfl) s_K5_p_354) (fg_km2_d2 hn hn0_5 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_356) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_354) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_354)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_5 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_353 rfl (le_of_ble rfl) s_K5_p_354) (fg_km2_d2 hn hn0_5 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_357) (fg_km1_d2 hn hn0_13 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_354) (fg_km1_d2 hn hn1_13 hr1_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_354)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_5 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_353 rfl (le_of_ble rfl) s_K5_p_354) (fg_km2_d2 hn hn0_5 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_358) (fg_km1_d2 hn hn0_14 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_354) (fg_km1_d2 hn hn1_14 hr1_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_354)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_360 rfl (le_of_ble rfl) s_K5_p_355) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_356) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_355) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_355)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_360 rfl (le_of_ble rfl) s_K5_p_355) (fg_km2_d2 hn hn0_7 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_357) (fg_km1_d2 hn hn0_13 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_355) (fg_km1_d2 hn hn1_13 hr1_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_355)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_360 rfl (le_of_ble rfl) s_K5_p_355) (fg_km2_d2 hn hn0_7 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_358) (fg_km1_d2 hn hn0_14 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_355) (fg_km1_d2 hn hn1_14 hr1_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_355)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_362 rfl (le_of_ble rfl) s_K5_p_356) (fg_km2_d2 hn hn0_9 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_357) (fg_km1_d2 hn hn0_13 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_356) (fg_km1_d2 hn hn1_13 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_356)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_362 rfl (le_of_ble rfl) s_K5_p_356) (fg_km2_d2 hn hn0_9 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_358) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_356) (fg_km1_d2 hn hn1_14 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_356)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_366 rfl (le_of_ble rfl) s_K5_p_357) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_358) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_357) (fg_km1_d2 hn hn1_14 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_357)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_K5_p_368 : FcLB (evalCNF [[5, 7], [5, 9], [13, 14], [7, 12, 14], [9, 12, 13]]) 8 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_367

theorem s_K5_p_369 : FcLB (evalCNF [[5, 7], [7, 14], [9, 13], [5, 9, 11], [11, 13, 14]]) 8 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_367

theorem s_K5_p_370 : FcLB (evalCNF [[9, 11], [9, 12], [11, 14]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_371 : FcLB (evalCNF [[7], [9, 11], [9, 12], [11, 14]]) 5 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_370

theorem s_K5_p_372 : FcLB (evalCNF [[9, 12], [11, 14], [7, 12, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_373 : FcLB (evalCNF [[9, 12], [11, 14], [12, 14]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_374 : FcLB (evalCNF [[5], [9, 12], [11, 14], [12, 14]]) 5 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_373

theorem s_K5_p_375 : FcLB (evalCNF [[9, 12], [11, 14], [5, 9, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_376 : FcLB (evalCNF [[5, 7], [5, 11], [11, 14]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_377 : FcLB (evalCNF [[12], [5, 7], [5, 11], [11, 14]]) 5 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_376

theorem s_K5_p_378 : FcLB (evalCNF [[5, 7], [11, 14], [7, 12, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_379 : FcLB (evalCNF [[5, 7], [5, 9], [9, 12]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_380 : FcLB (evalCNF [[14], [5, 7], [5, 9], [9, 12]]) 5 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_379

theorem s_K5_p_381 : FcLB (evalCNF [[5, 7], [9, 12], [7, 12, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_382 : FcLB (evalCNF [[5, 7], [7, 14], [11, 14]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_383 : FcLB (evalCNF [[9], [5, 7], [7, 14], [11, 14]]) 5 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_382

theorem s_K5_p_384 : FcLB (evalCNF [[5, 7], [11, 14], [5, 9, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_385 : FcLB (evalCNF [[5, 7], [9, 12], [11, 14], [5, 9, 11], [7, 12, 14]]) 8 :=
  have hn : isNormCNF [[5, 7], [9, 12], [11, 14], [5, 9, 11], [7, 12, 14]] = true := rfl
  have hr0_5 : restrictCNF [[5, 7], [9, 12], [11, 14], [5, 9, 11], [7, 12, 14]] 5 false = [[7], [9, 11], [9, 12], [11, 14]] := rfl
  have hr1_5 : restrictCNF [[5, 7], [9, 12], [11, 14], [5, 9, 11], [7, 12, 14]] 5 true = [[9, 12], [11, 14], [7, 12, 14]] := rfl
  have hr0_7 : restrictCNF [[5, 7], [9, 12], [11, 14], [5, 9, 11], [7, 12, 14]] 7 false = [[5], [9, 12], [11, 14], [12, 14]] := rfl
  have hn0_7 : isNormCNF [[5], [9, 12], [11, 14], [12, 14]] = true := rfl
  have hr1_7 : restrictCNF [[5, 7], [9, 12], [11, 14], [5, 9, 11], [7, 12, 14]] 7 true = [[9, 12], [11, 14], [5, 9, 11]] := rfl
  have hn1_7 : isNormCNF [[9, 12], [11, 14], [5, 9, 11]] = true := rfl
  have hr0_9 : restrictCNF [[5, 7], [9, 12], [11, 14], [5, 9, 11], [7, 12, 14]] 9 false = [[12], [5, 7], [5, 11], [11, 14]] := rfl
  have hn0_9 : isNormCNF [[12], [5, 7], [5, 11], [11, 14]] = true := rfl
  have hr1_9 : restrictCNF [[5, 7], [9, 12], [11, 14], [5, 9, 11], [7, 12, 14]] 9 true = [[5, 7], [11, 14], [7, 12, 14]] := rfl
  have hn1_9 : isNormCNF [[5, 7], [11, 14], [7, 12, 14]] = true := rfl
  have hr0_11 : restrictCNF [[5, 7], [9, 12], [11, 14], [5, 9, 11], [7, 12, 14]] 11 false = [[14], [5, 7], [5, 9], [9, 12]] := rfl
  have hn0_11 : isNormCNF [[14], [5, 7], [5, 9], [9, 12]] = true := rfl
  have hr1_11 : restrictCNF [[5, 7], [9, 12], [11, 14], [5, 9, 11], [7, 12, 14]] 11 true = [[5, 7], [9, 12], [7, 12, 14]] := rfl
  have hn1_11 : isNormCNF [[5, 7], [9, 12], [7, 12, 14]] = true := rfl
  have hr0_12 : restrictCNF [[5, 7], [9, 12], [11, 14], [5, 9, 11], [7, 12, 14]] 12 false = [[9], [5, 7], [7, 14], [11, 14]] := rfl
  have hn0_12 : isNormCNF [[9], [5, 7], [7, 14], [11, 14]] = true := rfl
  have hr1_12 : restrictCNF [[5, 7], [9, 12], [11, 14], [5, 9, 11], [7, 12, 14]] 12 true = [[5, 7], [11, 14], [5, 9, 11]] := rfl
  have hn1_12 : isNormCNF [[5, 7], [11, 14], [5, 9, 11]] = true := rfl
  have hr0_14 : restrictCNF [[5, 7], [9, 12], [11, 14], [5, 9, 11], [7, 12, 14]] 14 false = [[11], [5, 7], [7, 12], [9, 12]] := rfl
  have hn0_14 : isNormCNF [[11], [5, 7], [7, 12], [9, 12]] = true := rfl
  have hr1_14 : restrictCNF [[5, 7], [9, 12], [11, 14], [5, 9, 11], [7, 12, 14]] 14 true = [[5, 7], [9, 12], [5, 9, 11]] := rfl
  have hn1_14 : isNormCNF [[5, 7], [9, 12], [5, 9, 11]] = true := rfl
  cnf_first_gate (vs := [5, 7, 9, 11, 12, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_371) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_371) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_372) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_372)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_371) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_371) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_372) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_372)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_371) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_371) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_372) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_372)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_371) (fg_km1_d2 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_371) (fg_km1_d2 hn hn0_12 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_372) (fg_km1_d2 hn hn1_12 hr1_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_372)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_371) (fg_km1_d2 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_371) (fg_km1_d2 hn hn0_14 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_372) (fg_km1_d2 hn hn1_14 hr1_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_372)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_374) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_374) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_375) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_375)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_374) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_374) (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_375) (fg_km1_d2 hn hn1_11 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_375)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_374) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_374) (fg_km1_d2 hn hn0_12 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_375) (fg_km1_d2 hn hn1_12 hr1_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_375)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_374) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_374) (fg_km1_d2 hn hn0_14 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_375) (fg_km1_d2 hn hn1_14 hr1_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_375)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_377) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_377) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_378) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_378)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_377) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_377) (fg_km1_d2 hn hn0_12 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_378) (fg_km1_d2 hn hn1_12 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_378)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_377) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_377) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_378) (fg_km1_d2 hn hn1_14 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_378)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_380) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_380) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_381) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_381)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_380) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_380) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_381) (fg_km1_d2 hn hn1_14 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_381)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_383) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_383) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_384) (fg_km1_d2 hn hn1_14 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_384)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_K5_p_386 : FcLB (evalCNF [[5, 7], [7, 12], [11, 13], [5, 9, 11], [9, 12, 13]]) 8 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_350

theorem s_K5_p_387 : FcLB (evalCNF [[5, 7], [5, 9, 11], [7, 12, 14], [9, 12, 13], [11, 13, 14]]) 10 :=
  have hn : isNormCNF [[5, 7], [5, 9, 11], [7, 12, 14], [9, 12, 13], [11, 13, 14]] = true := rfl
  have hr0_5 : restrictCNF [[5, 7], [5, 9, 11], [7, 12, 14], [9, 12, 13], [11, 13, 14]] 5 false = [[7], [9, 11], [9, 12, 13], [11, 13, 14]] := rfl
  have hr1_5 : restrictCNF [[5, 7], [5, 9, 11], [7, 12, 14], [9, 12, 13], [11, 13, 14]] 5 true = [[7, 12, 14], [9, 12, 13], [11, 13, 14]] := rfl
  have hr0_7 : restrictCNF [[5, 7], [5, 9, 11], [7, 12, 14], [9, 12, 13], [11, 13, 14]] 7 false = [[5], [12, 14], [9, 12, 13], [11, 13, 14]] := rfl
  have hn0_7 : isNormCNF [[5], [12, 14], [9, 12, 13], [11, 13, 14]] = true := rfl
  have hr1_7 : restrictCNF [[5, 7], [5, 9, 11], [7, 12, 14], [9, 12, 13], [11, 13, 14]] 7 true = [[5, 9, 11], [9, 12, 13], [11, 13, 14]] := rfl
  have hn1_7 : isNormCNF [[5, 9, 11], [9, 12, 13], [11, 13, 14]] = true := rfl
  have hr0_9 : restrictCNF [[5, 7], [5, 9, 11], [7, 12, 14], [9, 12, 13], [11, 13, 14]] 9 false = [[5, 7], [5, 11], [12, 13], [7, 12, 14], [11, 13, 14]] := rfl
  have hn0_9 : isNormCNF [[5, 7], [5, 11], [12, 13], [7, 12, 14], [11, 13, 14]] = true := rfl
  have hr1_9 : restrictCNF [[5, 7], [5, 9, 11], [7, 12, 14], [9, 12, 13], [11, 13, 14]] 9 true = [[5, 7], [7, 12, 14], [11, 13, 14]] := rfl
  have hn1_9 : isNormCNF [[5, 7], [7, 12, 14], [11, 13, 14]] = true := rfl
  have hr0_11 : restrictCNF [[5, 7], [5, 9, 11], [7, 12, 14], [9, 12, 13], [11, 13, 14]] 11 false = [[5, 7], [5, 9], [13, 14], [7, 12, 14], [9, 12, 13]] := rfl
  have hn0_11 : isNormCNF [[5, 7], [5, 9], [13, 14], [7, 12, 14], [9, 12, 13]] = true := rfl
  have hr1_11 : restrictCNF [[5, 7], [5, 9, 11], [7, 12, 14], [9, 12, 13], [11, 13, 14]] 11 true = [[5, 7], [7, 12, 14], [9, 12, 13]] := rfl
  have hn1_11 : isNormCNF [[5, 7], [7, 12, 14], [9, 12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[5, 7], [5, 9, 11], [7, 12, 14], [9, 12, 13], [11, 13, 14]] 12 false = [[5, 7], [7, 14], [9, 13], [5, 9, 11], [11, 13, 14]] := rfl
  have hn0_12 : isNormCNF [[5, 7], [7, 14], [9, 13], [5, 9, 11], [11, 13, 14]] = true := rfl
  have hr1_12 : restrictCNF [[5, 7], [5, 9, 11], [7, 12, 14], [9, 12, 13], [11, 13, 14]] 12 true = [[5, 7], [5, 9, 11], [11, 13, 14]] := rfl
  have hn1_12 : isNormCNF [[5, 7], [5, 9, 11], [11, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[5, 7], [5, 9, 11], [7, 12, 14], [9, 12, 13], [11, 13, 14]] 13 false = [[5, 7], [9, 12], [11, 14], [5, 9, 11], [7, 12, 14]] := rfl
  have hn0_13 : isNormCNF [[5, 7], [9, 12], [11, 14], [5, 9, 11], [7, 12, 14]] = true := rfl
  have hr1_13 : restrictCNF [[5, 7], [5, 9, 11], [7, 12, 14], [9, 12, 13], [11, 13, 14]] 13 true = [[5, 7], [5, 9, 11], [7, 12, 14]] := rfl
  have hn1_13 : isNormCNF [[5, 7], [5, 9, 11], [7, 12, 14]] = true := rfl
  have hr0_14 : restrictCNF [[5, 7], [5, 9, 11], [7, 12, 14], [9, 12, 13], [11, 13, 14]] 14 false = [[5, 7], [7, 12], [11, 13], [5, 9, 11], [9, 12, 13]] := rfl
  have hn0_14 : isNormCNF [[5, 7], [7, 12], [11, 13], [5, 9, 11], [9, 12, 13]] = true := rfl
  have hr1_14 : restrictCNF [[5, 7], [5, 9, 11], [7, 12, 14], [9, 12, 13], [11, 13, 14]] 14 true = [[5, 7], [5, 9, 11], [9, 12, 13]] := rfl
  have hn1_14 : isNormCNF [[5, 7], [5, 9, 11], [9, 12, 13]] = true := rfl
  cnf_first_gate (vs := [5, 7, 9, 11, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_237) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_237) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_333) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_333)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_237) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_237) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_333) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_333)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_237) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_237) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_333) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_333)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_237) (fg_km1_d2 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_237) (fg_km1_d2 hn hn0_12 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_333) (fg_km1_d2 hn hn1_12 hr1_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_333)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_237) (fg_km1_d2 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_237) (fg_km1_d2 hn hn0_13 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_333) (fg_km1_d2 hn hn1_13 hr1_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_333)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_237) (fg_km1_d2 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_237) (fg_km1_d2 hn hn0_14 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_333) (fg_km1_d2 hn hn1_14 hr1_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_333)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_284) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_284) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_334) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_334)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_284) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_284) (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_334) (fg_km1_d2 hn hn1_11 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_334)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_284) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_284) (fg_km1_d2 hn hn0_12 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_334) (fg_km1_d2 hn hn1_12 hr1_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_334)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_284) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_284) (fg_km1_d2 hn hn0_13 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_334) (fg_km1_d2 hn hn1_13 hr1_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_334)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_284) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_284) (fg_km1_d2 hn hn0_14 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_334) (fg_km1_d2 hn hn1_14 hr1_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_334)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_351) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_351) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_368) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_351)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_351) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_351) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_369) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_351)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_351) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_351) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_385) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_351)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_351) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_351) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_386) (fg_km3 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_351)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_368) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_368) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_369) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_368)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_368) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_368) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_385) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_368)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_368) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_368) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_386) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_368)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_369) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_369) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_385) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_369)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_369) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_369) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_386) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_369)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_385) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_385) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_386) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_385)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_388 : FcLB (evalCNF [[12, 13], [7, 12, 14], [8, 13, 14]]) 6 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_289

theorem s_K5_p_389 : FcLB (evalCNF [[12, 13], [7, 12, 14], [8, 11, 13, 14]]) 7 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_388

theorem s_K5_p_390 : FcLB (evalCNF [[5], [12, 13], [7, 12, 14], [8, 13, 14]]) 7 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_388

theorem s_K5_p_391 : FcLB (evalCNF [[5, 11], [5, 7, 8], [8, 11, 13]]) 6 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_301

theorem s_K5_p_392 : FcLB (evalCNF [[5, 11], [5, 7, 8], [8, 11, 13, 14]]) 7 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_391

theorem s_K5_p_393 : FcLB (evalCNF [[5, 11], [5, 7, 8], [8, 11, 14]]) 6 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_303

theorem s_K5_p_394 : FcLB (evalCNF [[12], [5, 11], [5, 7, 8], [8, 11, 14]]) 7 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_393

theorem s_K5_p_395 : FcLB (evalCNF [[5, 11], [7, 12], [12, 13], [5, 7, 8], [8, 11, 13]]) 8 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_350

theorem s_K5_p_396 : FcLB (evalCNF [[5, 7], [12, 13], [7, 12, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_397 : FcLB (evalCNF [[12, 13], [5, 7, 8], [7, 12, 14]]) 6 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_396

theorem s_K5_p_398 : FcLB (evalCNF [[5, 11], [7, 14], [5, 7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_399 : FcLB (evalCNF [[13], [5, 11], [7, 14], [5, 7, 8]]) 6 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_398

theorem s_K5_p_400 : FcLB (evalCNF [[5, 11], [12, 13], [5, 7, 8], [7, 12, 14], [8, 11, 13, 14]]) 10 :=
  have hn : isNormCNF [[5, 11], [12, 13], [5, 7, 8], [7, 12, 14], [8, 11, 13, 14]] = true := rfl
  have hr0_5 : restrictCNF [[5, 11], [12, 13], [5, 7, 8], [7, 12, 14], [8, 11, 13, 14]] 5 false = [[11], [7, 8], [12, 13], [7, 12, 14]] := rfl
  have hn0_5 : isNormCNF [[11], [7, 8], [12, 13], [7, 12, 14]] = true := rfl
  have hr1_5 : restrictCNF [[5, 11], [12, 13], [5, 7, 8], [7, 12, 14], [8, 11, 13, 14]] 5 true = [[12, 13], [7, 12, 14], [8, 11, 13, 14]] := rfl
  have hr0_7 : restrictCNF [[5, 11], [12, 13], [5, 7, 8], [7, 12, 14], [8, 11, 13, 14]] 7 false = [[5, 8], [5, 11], [12, 13], [12, 14], [8, 11, 13, 14]] := rfl
  have hn0_7 : isNormCNF [[5, 8], [5, 11], [12, 13], [12, 14], [8, 11, 13, 14]] = true := rfl
  have hr1_7 : restrictCNF [[5, 11], [12, 13], [5, 7, 8], [7, 12, 14], [8, 11, 13, 14]] 7 true = [[5, 11], [12, 13], [8, 11, 13, 14]] := rfl
  have hn1_7 : isNormCNF [[5, 11], [12, 13], [8, 11, 13, 14]] = true := rfl
  have hr0_8 : restrictCNF [[5, 11], [12, 13], [5, 7, 8], [7, 12, 14], [8, 11, 13, 14]] 8 false = [[5, 7], [5, 11], [12, 13], [7, 12, 14], [11, 13, 14]] := rfl
  have hn0_8 : isNormCNF [[5, 7], [5, 11], [12, 13], [7, 12, 14], [11, 13, 14]] = true := rfl
  have hr1_8 : restrictCNF [[5, 11], [12, 13], [5, 7, 8], [7, 12, 14], [8, 11, 13, 14]] 8 true = [[5, 11], [12, 13], [7, 12, 14]] := rfl
  have hn1_8 : isNormCNF [[5, 11], [12, 13], [7, 12, 14]] = true := rfl
  have hr0_11 : restrictCNF [[5, 11], [12, 13], [5, 7, 8], [7, 12, 14], [8, 11, 13, 14]] 11 false = [[5], [12, 13], [7, 12, 14], [8, 13, 14]] := rfl
  have hn0_11 : isNormCNF [[5], [12, 13], [7, 12, 14], [8, 13, 14]] = true := rfl
  have hr1_11 : restrictCNF [[5, 11], [12, 13], [5, 7, 8], [7, 12, 14], [8, 11, 13, 14]] 11 true = [[12, 13], [5, 7, 8], [7, 12, 14]] := rfl
  have hn1_11 : isNormCNF [[12, 13], [5, 7, 8], [7, 12, 14]] = true := rfl
  have hr0_12 : restrictCNF [[5, 11], [12, 13], [5, 7, 8], [7, 12, 14], [8, 11, 13, 14]] 12 false = [[13], [5, 11], [7, 14], [5, 7, 8]] := rfl
  have hn0_12 : isNormCNF [[13], [5, 11], [7, 14], [5, 7, 8]] = true := rfl
  have hr1_12 : restrictCNF [[5, 11], [12, 13], [5, 7, 8], [7, 12, 14], [8, 11, 13, 14]] 12 true = [[5, 11], [5, 7, 8], [8, 11, 13, 14]] := rfl
  have hn1_12 : isNormCNF [[5, 11], [5, 7, 8], [8, 11, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[5, 11], [12, 13], [5, 7, 8], [7, 12, 14], [8, 11, 13, 14]] 13 false = [[12], [5, 11], [5, 7, 8], [8, 11, 14]] := rfl
  have hn0_13 : isNormCNF [[12], [5, 11], [5, 7, 8], [8, 11, 14]] = true := rfl
  have hr1_13 : restrictCNF [[5, 11], [12, 13], [5, 7, 8], [7, 12, 14], [8, 11, 13, 14]] 13 true = [[5, 11], [5, 7, 8], [7, 12, 14]] := rfl
  have hn1_13 : isNormCNF [[5, 11], [5, 7, 8], [7, 12, 14]] = true := rfl
  have hr0_14 : restrictCNF [[5, 11], [12, 13], [5, 7, 8], [7, 12, 14], [8, 11, 13, 14]] 14 false = [[5, 11], [7, 12], [12, 13], [5, 7, 8], [8, 11, 13]] := rfl
  have hn0_14 : isNormCNF [[5, 11], [7, 12], [12, 13], [5, 7, 8], [8, 11, 13]] = true := rfl
  have hr1_14 : restrictCNF [[5, 11], [12, 13], [5, 7, 8], [7, 12, 14], [8, 11, 13, 14]] 14 true = [[5, 11], [12, 13], [5, 7, 8]] := rfl
  have hn1_14 : isNormCNF [[5, 11], [12, 13], [5, 7, 8]] = true := rfl
  cnf_first_gate (vs := [5, 7, 8, 11, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_306) (fg_km4 hn hn0_5 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_306) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_389) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_389)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_351) (fg_km4 hn hn0_5 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_351) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_389) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_389)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_390) (fg_km5 hn hn1_11 hr0_5 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_271 rfl (le_of_ble rfl) s_K5_p_389) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_389) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_389)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_5 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_271 rfl (le_of_ble rfl) s_K5_p_389) (fg_km2_d2 hn hn0_5 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_392) (fg_km1_d2 hn hn0_12 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_389) (fg_km1_d2 hn hn1_12 hr1_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_389)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_394) (fg_km5 hn hn1_13 hr0_5 hr1_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_271 rfl (le_of_ble rfl) s_K5_p_389) (fg_km1_d2 hn hn0_13 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_389) (fg_km1_d2 hn hn1_13 hr1_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_389)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_395) (fg_km4 hn hn0_5 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_395) (fg_km1_d2 hn hn0_14 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_389) (fg_km1_d2 hn hn1_14 hr1_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_389)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_306) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_306) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_351) (fg_km3 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_306)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_306) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_306) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_390) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_306)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_306) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_306) (fg_km3 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_306) (fg_km2_d2 hn hn1_7 hr1_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_392)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_306) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_306) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_394) (fg_km3 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_306)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_306) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_306) (fg_km2_d2 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_395) (fg_km3 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_306)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_351) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_351) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_390) (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_351)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_351) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_351) (fg_km3 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_351) (fg_km2_d2 hn hn1_8 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_392)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_351) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_351) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_394) (fg_km3 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_351)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_351) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_351) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_395) (fg_km3 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_351)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_390) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_390) (fg_km5 hn hn0_12 hr1_11 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_397 rfl (le_of_ble rfl) s_K5_p_390) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_392)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_390) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_390) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_394) (fg_km5 hn hn1_13 hr1_11 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_397 rfl (le_of_ble rfl) s_K5_p_390)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_390) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_390) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_395) (fg_km4 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_395)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_394) (fg_km5 hn hn1_13 hr0_12 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_399 rfl (le_of_ble rfl) s_K5_p_392) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_392) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_392)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_395) (fg_km4 hn hn0_12 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_395) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_392) (fg_km1_d2 hn hn1_14 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_392)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_394) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_394) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_395) (fg_km4 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_395)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_401 : FcLB (evalCNF [[7, 12, 14], [8, 13, 14], [9, 12, 13]]) 7 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_286

theorem s_K5_p_402 : FcLB (evalCNF [[5, 7, 8], [7, 12, 14], [8, 13, 14]]) 7 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_246

theorem s_K5_p_403 : FcLB (evalCNF [[5, 9], [7, 14], [9, 13], [5, 7, 8], [8, 13, 14]]) 8 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_367

theorem s_K5_p_404 : FcLB (evalCNF [[5, 9], [8, 14], [9, 12], [5, 7, 8], [7, 12, 14]]) 8 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_322

theorem s_K5_p_405 : FcLB (evalCNF [[7, 8], [7, 12], [8, 13]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_406 : FcLB (evalCNF [[9], [7, 8], [7, 12], [8, 13]]) 5 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_405

theorem s_K5_p_407 : FcLB (evalCNF [[7, 12], [8, 13], [9, 12, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_408 : FcLB (evalCNF [[5, 8], [5, 9], [8, 13]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_409 : FcLB (evalCNF [[12], [5, 8], [5, 9], [8, 13]]) 5 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_408

theorem s_K5_p_410 : FcLB (evalCNF [[5, 9], [8, 13], [9, 12, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_411 : FcLB (evalCNF [[5, 7], [5, 9], [7, 12]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_412 : FcLB (evalCNF [[13], [5, 7], [5, 9], [7, 12]]) 5 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_411

theorem s_K5_p_413 : FcLB (evalCNF [[5, 9], [7, 12], [9, 12, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_414 : FcLB (evalCNF [[7, 12], [8, 13], [12, 13]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_415 : FcLB (evalCNF [[5], [7, 12], [8, 13], [12, 13]]) 5 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_414

theorem s_K5_p_416 : FcLB (evalCNF [[7, 12], [8, 13], [5, 7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_417 : FcLB (evalCNF [[5, 9], [8, 13], [9, 13]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_418 : FcLB (evalCNF [[7], [5, 9], [8, 13], [9, 13]]) 5 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_417

theorem s_K5_p_419 : FcLB (evalCNF [[5, 9], [8, 13], [5, 7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_420 : FcLB (evalCNF [[5, 9], [7, 12], [8, 13], [5, 7, 8], [9, 12, 13]]) 8 :=
  have hn : isNormCNF [[5, 9], [7, 12], [8, 13], [5, 7, 8], [9, 12, 13]] = true := rfl
  have hr0_5 : restrictCNF [[5, 9], [7, 12], [8, 13], [5, 7, 8], [9, 12, 13]] 5 false = [[9], [7, 8], [7, 12], [8, 13]] := rfl
  have hr1_5 : restrictCNF [[5, 9], [7, 12], [8, 13], [5, 7, 8], [9, 12, 13]] 5 true = [[7, 12], [8, 13], [9, 12, 13]] := rfl
  have hr0_7 : restrictCNF [[5, 9], [7, 12], [8, 13], [5, 7, 8], [9, 12, 13]] 7 false = [[12], [5, 8], [5, 9], [8, 13]] := rfl
  have hn0_7 : isNormCNF [[12], [5, 8], [5, 9], [8, 13]] = true := rfl
  have hr1_7 : restrictCNF [[5, 9], [7, 12], [8, 13], [5, 7, 8], [9, 12, 13]] 7 true = [[5, 9], [8, 13], [9, 12, 13]] := rfl
  have hn1_7 : isNormCNF [[5, 9], [8, 13], [9, 12, 13]] = true := rfl
  have hr0_8 : restrictCNF [[5, 9], [7, 12], [8, 13], [5, 7, 8], [9, 12, 13]] 8 false = [[13], [5, 7], [5, 9], [7, 12]] := rfl
  have hn0_8 : isNormCNF [[13], [5, 7], [5, 9], [7, 12]] = true := rfl
  have hr1_8 : restrictCNF [[5, 9], [7, 12], [8, 13], [5, 7, 8], [9, 12, 13]] 8 true = [[5, 9], [7, 12], [9, 12, 13]] := rfl
  have hn1_8 : isNormCNF [[5, 9], [7, 12], [9, 12, 13]] = true := rfl
  have hr0_9 : restrictCNF [[5, 9], [7, 12], [8, 13], [5, 7, 8], [9, 12, 13]] 9 false = [[5], [7, 12], [8, 13], [12, 13]] := rfl
  have hn0_9 : isNormCNF [[5], [7, 12], [8, 13], [12, 13]] = true := rfl
  have hr1_9 : restrictCNF [[5, 9], [7, 12], [8, 13], [5, 7, 8], [9, 12, 13]] 9 true = [[7, 12], [8, 13], [5, 7, 8]] := rfl
  have hn1_9 : isNormCNF [[7, 12], [8, 13], [5, 7, 8]] = true := rfl
  have hr0_12 : restrictCNF [[5, 9], [7, 12], [8, 13], [5, 7, 8], [9, 12, 13]] 12 false = [[7], [5, 9], [8, 13], [9, 13]] := rfl
  have hn0_12 : isNormCNF [[7], [5, 9], [8, 13], [9, 13]] = true := rfl
  have hr1_12 : restrictCNF [[5, 9], [7, 12], [8, 13], [5, 7, 8], [9, 12, 13]] 12 true = [[5, 9], [8, 13], [5, 7, 8]] := rfl
  have hn1_12 : isNormCNF [[5, 9], [8, 13], [5, 7, 8]] = true := rfl
  have hr0_13 : restrictCNF [[5, 9], [7, 12], [8, 13], [5, 7, 8], [9, 12, 13]] 13 false = [[8], [5, 9], [7, 12], [9, 12]] := rfl
  have hn0_13 : isNormCNF [[8], [5, 9], [7, 12], [9, 12]] = true := rfl
  have hr1_13 : restrictCNF [[5, 9], [7, 12], [8, 13], [5, 7, 8], [9, 12, 13]] 13 true = [[5, 9], [7, 12], [5, 7, 8]] := rfl
  have hn1_13 : isNormCNF [[5, 9], [7, 12], [5, 7, 8]] = true := rfl
  cnf_first_gate (vs := [5, 7, 8, 9, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_406) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_406) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_407) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_407)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_406) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_406) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_407) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_407)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_406) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_406) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_407) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_407)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_406) (fg_km1_d2 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_406) (fg_km1_d2 hn hn0_12 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_407) (fg_km1_d2 hn hn1_12 hr1_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_407)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_406) (fg_km1_d2 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_406) (fg_km1_d2 hn hn0_13 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_407) (fg_km1_d2 hn hn1_13 hr1_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_407)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_409) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_409) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_410) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_410)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_409) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_409) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_410) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_410)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_409) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_409) (fg_km1_d2 hn hn0_12 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_410) (fg_km1_d2 hn hn1_12 hr1_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_410)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_409) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_409) (fg_km1_d2 hn hn0_13 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_410) (fg_km1_d2 hn hn1_13 hr1_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_410)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_412) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_412) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_413) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_413)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_412) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_412) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_413) (fg_km1_d2 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_413)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_412) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_412) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_413) (fg_km1_d2 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_413)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_415) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_415) (fg_km1_d2 hn hn0_12 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_416) (fg_km1_d2 hn hn1_12 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_416)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_415) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_415) (fg_km1_d2 hn hn0_13 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_416) (fg_km1_d2 hn hn1_13 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_416)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_418) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_418) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_419) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_419)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_K5_p_421 : FcLB (evalCNF [[5, 9], [5, 7, 8], [7, 12, 14], [8, 13, 14], [9, 12, 13]]) 10 :=
  have hn : isNormCNF [[5, 9], [5, 7, 8], [7, 12, 14], [8, 13, 14], [9, 12, 13]] = true := rfl
  have hr0_5 : restrictCNF [[5, 9], [5, 7, 8], [7, 12, 14], [8, 13, 14], [9, 12, 13]] 5 false = [[9], [7, 8], [7, 12, 14], [8, 13, 14]] := rfl
  have hr1_5 : restrictCNF [[5, 9], [5, 7, 8], [7, 12, 14], [8, 13, 14], [9, 12, 13]] 5 true = [[7, 12, 14], [8, 13, 14], [9, 12, 13]] := rfl
  have hr0_7 : restrictCNF [[5, 9], [5, 7, 8], [7, 12, 14], [8, 13, 14], [9, 12, 13]] 7 false = [[5, 8], [5, 9], [12, 14], [8, 13, 14], [9, 12, 13]] := rfl
  have hn0_7 : isNormCNF [[5, 8], [5, 9], [12, 14], [8, 13, 14], [9, 12, 13]] = true := rfl
  have hr1_7 : restrictCNF [[5, 9], [5, 7, 8], [7, 12, 14], [8, 13, 14], [9, 12, 13]] 7 true = [[5, 9], [8, 13, 14], [9, 12, 13]] := rfl
  have hn1_7 : isNormCNF [[5, 9], [8, 13, 14], [9, 12, 13]] = true := rfl
  have hr0_8 : restrictCNF [[5, 9], [5, 7, 8], [7, 12, 14], [8, 13, 14], [9, 12, 13]] 8 false = [[5, 7], [5, 9], [13, 14], [7, 12, 14], [9, 12, 13]] := rfl
  have hn0_8 : isNormCNF [[5, 7], [5, 9], [13, 14], [7, 12, 14], [9, 12, 13]] = true := rfl
  have hr1_8 : restrictCNF [[5, 9], [5, 7, 8], [7, 12, 14], [8, 13, 14], [9, 12, 13]] 8 true = [[5, 9], [7, 12, 14], [9, 12, 13]] := rfl
  have hn1_8 : isNormCNF [[5, 9], [7, 12, 14], [9, 12, 13]] = true := rfl
  have hr0_9 : restrictCNF [[5, 9], [5, 7, 8], [7, 12, 14], [8, 13, 14], [9, 12, 13]] 9 false = [[5], [12, 13], [7, 12, 14], [8, 13, 14]] := rfl
  have hn0_9 : isNormCNF [[5], [12, 13], [7, 12, 14], [8, 13, 14]] = true := rfl
  have hr1_9 : restrictCNF [[5, 9], [5, 7, 8], [7, 12, 14], [8, 13, 14], [9, 12, 13]] 9 true = [[5, 7, 8], [7, 12, 14], [8, 13, 14]] := rfl
  have hn1_9 : isNormCNF [[5, 7, 8], [7, 12, 14], [8, 13, 14]] = true := rfl
  have hr0_12 : restrictCNF [[5, 9], [5, 7, 8], [7, 12, 14], [8, 13, 14], [9, 12, 13]] 12 false = [[5, 9], [7, 14], [9, 13], [5, 7, 8], [8, 13, 14]] := rfl
  have hn0_12 : isNormCNF [[5, 9], [7, 14], [9, 13], [5, 7, 8], [8, 13, 14]] = true := rfl
  have hr1_12 : restrictCNF [[5, 9], [5, 7, 8], [7, 12, 14], [8, 13, 14], [9, 12, 13]] 12 true = [[5, 9], [5, 7, 8], [8, 13, 14]] := rfl
  have hn1_12 : isNormCNF [[5, 9], [5, 7, 8], [8, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[5, 9], [5, 7, 8], [7, 12, 14], [8, 13, 14], [9, 12, 13]] 13 false = [[5, 9], [8, 14], [9, 12], [5, 7, 8], [7, 12, 14]] := rfl
  have hn0_13 : isNormCNF [[5, 9], [8, 14], [9, 12], [5, 7, 8], [7, 12, 14]] = true := rfl
  have hr1_13 : restrictCNF [[5, 9], [5, 7, 8], [7, 12, 14], [8, 13, 14], [9, 12, 13]] 13 true = [[5, 9], [5, 7, 8], [7, 12, 14]] := rfl
  have hn1_13 : isNormCNF [[5, 9], [5, 7, 8], [7, 12, 14]] = true := rfl
  have hr0_14 : restrictCNF [[5, 9], [5, 7, 8], [7, 12, 14], [8, 13, 14], [9, 12, 13]] 14 false = [[5, 9], [7, 12], [8, 13], [5, 7, 8], [9, 12, 13]] := rfl
  have hn0_14 : isNormCNF [[5, 9], [7, 12], [8, 13], [5, 7, 8], [9, 12, 13]] = true := rfl
  have hr1_14 : restrictCNF [[5, 9], [5, 7, 8], [7, 12, 14], [8, 13, 14], [9, 12, 13]] 14 true = [[5, 9], [5, 7, 8], [9, 12, 13]] := rfl
  have hn1_14 : isNormCNF [[5, 9], [5, 7, 8], [9, 12, 13]] = true := rfl
  cnf_first_gate (vs := [5, 7, 8, 9, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_247) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_247) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_401) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_401)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_247) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_247) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_401) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_401)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_247) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_247) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_401) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_401)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_247) (fg_km1_d2 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_247) (fg_km1_d2 hn hn0_12 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_401) (fg_km1_d2 hn hn1_12 hr1_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_401)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_247) (fg_km1_d2 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_247) (fg_km1_d2 hn hn0_13 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_401) (fg_km1_d2 hn hn1_13 hr1_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_401)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_247) (fg_km1_d2 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_247) (fg_km1_d2 hn hn0_14 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_401) (fg_km1_d2 hn hn1_14 hr1_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_401)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_323) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_323) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_368) (fg_km3 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_323)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_323) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_323) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_390) (fg_km2_d2 hn hn1_7 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_402)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_323) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_323) (fg_km2_d2 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_403) (fg_km3 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_323)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_323) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_323) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_404) (fg_km3 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_323)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_323) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_323) (fg_km2_d2 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_420) (fg_km3 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_323)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_368) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_368) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_390) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_402)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_368) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_368) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_403) (fg_km3 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_368)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_368) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_368) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_404) (fg_km3 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_368)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_368) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_368) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_420) (fg_km3 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_368)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_390) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_390) (fg_km1_d2 hn hn0_12 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_402) (fg_km1_d2 hn hn1_12 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_402)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_390) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_390) (fg_km1_d2 hn hn0_13 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_402) (fg_km1_d2 hn hn1_13 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_402)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_390) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_390) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_402) (fg_km1_d2 hn hn1_14 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_402)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_403) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_403) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_404) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_403)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_403) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_403) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_420) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_403)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_404) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_404) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_420) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_404)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_422 : FcLB (evalCNF [[9, 13], [5, 9, 11], [8, 11, 13]]) 6 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_30

theorem s_K5_p_423 : FcLB (evalCNF [[9, 13], [5, 9, 11], [8, 11, 13, 14]]) 7 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_422

theorem s_K5_p_424 : FcLB (evalCNF [[7, 14], [5, 7, 8], [8, 11, 14]]) 6 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_26

theorem s_K5_p_425 : FcLB (evalCNF [[7, 14], [5, 7, 8], [8, 11, 13, 14]]) 7 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_424

theorem s_K5_p_426 : FcLB (evalCNF [[9], [7, 14], [5, 7, 8], [8, 11, 14]]) 7 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_424

theorem s_K5_p_427 : FcLB (evalCNF [[7], [9, 13], [5, 9, 11], [8, 11, 13]]) 7 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_422

theorem s_K5_p_428 : FcLB (evalCNF [[5, 9], [7, 14], [5, 7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_429 : FcLB (evalCNF [[7, 14], [5, 7, 8], [5, 9, 11]]) 6 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_428

theorem s_K5_p_430 : FcLB (evalCNF [[7, 14], [9, 13], [5, 7, 8], [5, 9, 11], [8, 11, 13, 14]]) 10 :=
  have hn : isNormCNF [[7, 14], [9, 13], [5, 7, 8], [5, 9, 11], [8, 11, 13, 14]] = true := rfl
  have hr0_5 : restrictCNF [[7, 14], [9, 13], [5, 7, 8], [5, 9, 11], [8, 11, 13, 14]] 5 false = [[7, 8], [7, 14], [9, 11], [9, 13], [8, 11, 13, 14]] := rfl
  have hr1_5 : restrictCNF [[7, 14], [9, 13], [5, 7, 8], [5, 9, 11], [8, 11, 13, 14]] 5 true = [[7, 14], [9, 13], [8, 11, 13, 14]] := rfl
  have hn1_5 : isNormCNF [[7, 14], [9, 13], [8, 11, 13, 14]] = true := rfl
  have hr0_7 : restrictCNF [[7, 14], [9, 13], [5, 7, 8], [5, 9, 11], [8, 11, 13, 14]] 7 false = [[14], [5, 8], [9, 13], [5, 9, 11]] := rfl
  have hn0_7 : isNormCNF [[14], [5, 8], [9, 13], [5, 9, 11]] = true := rfl
  have hr1_7 : restrictCNF [[7, 14], [9, 13], [5, 7, 8], [5, 9, 11], [8, 11, 13, 14]] 7 true = [[9, 13], [5, 9, 11], [8, 11, 13, 14]] := rfl
  have hn1_7 : isNormCNF [[9, 13], [5, 9, 11], [8, 11, 13, 14]] = true := rfl
  have hr0_8 : restrictCNF [[7, 14], [9, 13], [5, 7, 8], [5, 9, 11], [8, 11, 13, 14]] 8 false = [[5, 7], [7, 14], [9, 13], [5, 9, 11], [11, 13, 14]] := rfl
  have hn0_8 : isNormCNF [[5, 7], [7, 14], [9, 13], [5, 9, 11], [11, 13, 14]] = true := rfl
  have hr1_8 : restrictCNF [[7, 14], [9, 13], [5, 7, 8], [5, 9, 11], [8, 11, 13, 14]] 8 true = [[7, 14], [9, 13], [5, 9, 11]] := rfl
  have hn1_8 : isNormCNF [[7, 14], [9, 13], [5, 9, 11]] = true := rfl
  have hr0_9 : restrictCNF [[7, 14], [9, 13], [5, 7, 8], [5, 9, 11], [8, 11, 13, 14]] 9 false = [[13], [5, 11], [7, 14], [5, 7, 8]] := rfl
  have hn0_9 : isNormCNF [[13], [5, 11], [7, 14], [5, 7, 8]] = true := rfl
  have hr1_9 : restrictCNF [[7, 14], [9, 13], [5, 7, 8], [5, 9, 11], [8, 11, 13, 14]] 9 true = [[7, 14], [5, 7, 8], [8, 11, 13, 14]] := rfl
  have hn1_9 : isNormCNF [[7, 14], [5, 7, 8], [8, 11, 13, 14]] = true := rfl
  have hr0_11 : restrictCNF [[7, 14], [9, 13], [5, 7, 8], [5, 9, 11], [8, 11, 13, 14]] 11 false = [[5, 9], [7, 14], [9, 13], [5, 7, 8], [8, 13, 14]] := rfl
  have hn0_11 : isNormCNF [[5, 9], [7, 14], [9, 13], [5, 7, 8], [8, 13, 14]] = true := rfl
  have hr1_11 : restrictCNF [[7, 14], [9, 13], [5, 7, 8], [5, 9, 11], [8, 11, 13, 14]] 11 true = [[7, 14], [9, 13], [5, 7, 8]] := rfl
  have hn1_11 : isNormCNF [[7, 14], [9, 13], [5, 7, 8]] = true := rfl
  have hr0_13 : restrictCNF [[7, 14], [9, 13], [5, 7, 8], [5, 9, 11], [8, 11, 13, 14]] 13 false = [[9], [7, 14], [5, 7, 8], [8, 11, 14]] := rfl
  have hn0_13 : isNormCNF [[9], [7, 14], [5, 7, 8], [8, 11, 14]] = true := rfl
  have hr1_13 : restrictCNF [[7, 14], [9, 13], [5, 7, 8], [5, 9, 11], [8, 11, 13, 14]] 13 true = [[7, 14], [5, 7, 8], [5, 9, 11]] := rfl
  have hn1_13 : isNormCNF [[7, 14], [5, 7, 8], [5, 9, 11]] = true := rfl
  have hr0_14 : restrictCNF [[7, 14], [9, 13], [5, 7, 8], [5, 9, 11], [8, 11, 13, 14]] 14 false = [[7], [9, 13], [5, 9, 11], [8, 11, 13]] := rfl
  have hn0_14 : isNormCNF [[7], [9, 13], [5, 9, 11], [8, 11, 13]] = true := rfl
  have hr1_14 : restrictCNF [[7, 14], [9, 13], [5, 7, 8], [5, 9, 11], [8, 11, 13, 14]] 14 true = [[9, 13], [5, 7, 8], [5, 9, 11]] := rfl
  have hn1_14 : isNormCNF [[9, 13], [5, 7, 8], [5, 9, 11]] = true := rfl
  cnf_first_gate (vs := [5, 7, 8, 9, 11, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_37) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_37) (fg_km3 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_37) (fg_km2_d2 hn hn1_5 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_423)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_37) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_37) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_369) (fg_km3 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_37)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_37) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_37) (fg_km3 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_37) (fg_km2_d2 hn hn1_5 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_425)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_37) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_37) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_403) (fg_km3 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_37)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_37) (fg_km1_d2 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_37) (fg_km2_d2 hn hn1_5 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_426) (fg_km3 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_37)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_37) (fg_km1_d2 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_37) (fg_km2_d2 hn hn1_5 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_427) (fg_km3 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_37)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_369) (fg_km4 hn hn0_7 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_369) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_423) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_423)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_331 rfl (le_of_ble rfl) s_K5_p_423) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_425) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_423) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_423)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_403) (fg_km4 hn hn0_7 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_403) (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_423) (fg_km1_d2 hn hn1_11 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_423)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_426) (fg_km5 hn hn1_13 hr0_7 hr1_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_331 rfl (le_of_ble rfl) s_K5_p_423) (fg_km1_d2 hn hn0_13 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_423) (fg_km1_d2 hn hn1_13 hr1_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_423)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_427) (fg_km5 hn hn1_14 hr0_7 hr1_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_331 rfl (le_of_ble rfl) s_K5_p_423) (fg_km1_d2 hn hn0_14 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_423) (fg_km1_d2 hn hn1_14 hr1_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_423)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_369) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_369) (fg_km3 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_369) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_425)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_369) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_369) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_403) (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_369)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_369) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_369) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_426) (fg_km3 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_369)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_369) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_369) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_427) (fg_km3 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_369)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_403) (fg_km4 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_403) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_425) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_425)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_426) (fg_km5 hn hn1_13 hr0_9 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_399 rfl (le_of_ble rfl) s_K5_p_425) (fg_km1_d2 hn hn0_13 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_425) (fg_km1_d2 hn hn1_13 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_425)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_427) (fg_km5 hn hn1_14 hr0_9 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_399 rfl (le_of_ble rfl) s_K5_p_425) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_425) (fg_km1_d2 hn hn1_14 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_425)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_403) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_403) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_426) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_403)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_403) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_403) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_427) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_403)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_426) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_426) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_427) (fg_km5 hn hn1_14 hr1_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_429 rfl (le_of_ble rfl) s_K5_p_426)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_431 : FcLB (evalCNF [[5, 7, 8], [7, 12, 14], [8, 11, 14]]) 7 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_244

theorem s_K5_p_432 : FcLB (evalCNF [[5, 8], [5, 9, 11], [8, 11, 14]]) 6 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_303

theorem s_K5_p_433 : FcLB (evalCNF [[5, 7, 8], [5, 9, 11], [8, 11, 14]]) 7 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_432

theorem s_K5_p_434 : FcLB (evalCNF [[7, 12], [8, 11], [9, 12], [5, 7, 8], [5, 9, 11]]) 8 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_265

theorem s_K5_p_435 : FcLB (evalCNF [[9, 12], [5, 7, 8], [5, 9, 11], [7, 12, 14], [8, 11, 14]]) 10 :=
  have hn : isNormCNF [[9, 12], [5, 7, 8], [5, 9, 11], [7, 12, 14], [8, 11, 14]] = true := rfl
  have hr0_5 : restrictCNF [[9, 12], [5, 7, 8], [5, 9, 11], [7, 12, 14], [8, 11, 14]] 5 false = [[7, 8], [9, 11], [9, 12], [7, 12, 14], [8, 11, 14]] := rfl
  have hr1_5 : restrictCNF [[9, 12], [5, 7, 8], [5, 9, 11], [7, 12, 14], [8, 11, 14]] 5 true = [[9, 12], [7, 12, 14], [8, 11, 14]] := rfl
  have hn1_5 : isNormCNF [[9, 12], [7, 12, 14], [8, 11, 14]] = true := rfl
  have hr0_7 : restrictCNF [[9, 12], [5, 7, 8], [5, 9, 11], [7, 12, 14], [8, 11, 14]] 7 false = [[5, 8], [9, 12], [12, 14], [5, 9, 11], [8, 11, 14]] := rfl
  have hn0_7 : isNormCNF [[5, 8], [9, 12], [12, 14], [5, 9, 11], [8, 11, 14]] = true := rfl
  have hr1_7 : restrictCNF [[9, 12], [5, 7, 8], [5, 9, 11], [7, 12, 14], [8, 11, 14]] 7 true = [[9, 12], [5, 9, 11], [8, 11, 14]] := rfl
  have hn1_7 : isNormCNF [[9, 12], [5, 9, 11], [8, 11, 14]] = true := rfl
  have hr0_8 : restrictCNF [[9, 12], [5, 7, 8], [5, 9, 11], [7, 12, 14], [8, 11, 14]] 8 false = [[5, 7], [9, 12], [11, 14], [5, 9, 11], [7, 12, 14]] := rfl
  have hn0_8 : isNormCNF [[5, 7], [9, 12], [11, 14], [5, 9, 11], [7, 12, 14]] = true := rfl
  have hr1_8 : restrictCNF [[9, 12], [5, 7, 8], [5, 9, 11], [7, 12, 14], [8, 11, 14]] 8 true = [[9, 12], [5, 9, 11], [7, 12, 14]] := rfl
  have hn1_8 : isNormCNF [[9, 12], [5, 9, 11], [7, 12, 14]] = true := rfl
  have hr0_9 : restrictCNF [[9, 12], [5, 7, 8], [5, 9, 11], [7, 12, 14], [8, 11, 14]] 9 false = [[12], [5, 11], [5, 7, 8], [8, 11, 14]] := rfl
  have hn0_9 : isNormCNF [[12], [5, 11], [5, 7, 8], [8, 11, 14]] = true := rfl
  have hr1_9 : restrictCNF [[9, 12], [5, 7, 8], [5, 9, 11], [7, 12, 14], [8, 11, 14]] 9 true = [[5, 7, 8], [7, 12, 14], [8, 11, 14]] := rfl
  have hn1_9 : isNormCNF [[5, 7, 8], [7, 12, 14], [8, 11, 14]] = true := rfl
  have hr0_11 : restrictCNF [[9, 12], [5, 7, 8], [5, 9, 11], [7, 12, 14], [8, 11, 14]] 11 false = [[5, 9], [8, 14], [9, 12], [5, 7, 8], [7, 12, 14]] := rfl
  have hn0_11 : isNormCNF [[5, 9], [8, 14], [9, 12], [5, 7, 8], [7, 12, 14]] = true := rfl
  have hr1_11 : restrictCNF [[9, 12], [5, 7, 8], [5, 9, 11], [7, 12, 14], [8, 11, 14]] 11 true = [[9, 12], [5, 7, 8], [7, 12, 14]] := rfl
  have hn1_11 : isNormCNF [[9, 12], [5, 7, 8], [7, 12, 14]] = true := rfl
  have hr0_12 : restrictCNF [[9, 12], [5, 7, 8], [5, 9, 11], [7, 12, 14], [8, 11, 14]] 12 false = [[9], [7, 14], [5, 7, 8], [8, 11, 14]] := rfl
  have hn0_12 : isNormCNF [[9], [7, 14], [5, 7, 8], [8, 11, 14]] = true := rfl
  have hr1_12 : restrictCNF [[9, 12], [5, 7, 8], [5, 9, 11], [7, 12, 14], [8, 11, 14]] 12 true = [[5, 7, 8], [5, 9, 11], [8, 11, 14]] := rfl
  have hn1_12 : isNormCNF [[5, 7, 8], [5, 9, 11], [8, 11, 14]] = true := rfl
  have hr0_14 : restrictCNF [[9, 12], [5, 7, 8], [5, 9, 11], [7, 12, 14], [8, 11, 14]] 14 false = [[7, 12], [8, 11], [9, 12], [5, 7, 8], [5, 9, 11]] := rfl
  have hn0_14 : isNormCNF [[7, 12], [8, 11], [9, 12], [5, 7, 8], [5, 9, 11]] = true := rfl
  have hr1_14 : restrictCNF [[9, 12], [5, 7, 8], [5, 9, 11], [7, 12, 14], [8, 11, 14]] 14 true = [[9, 12], [5, 7, 8], [5, 9, 11]] := rfl
  have hn1_14 : isNormCNF [[9, 12], [5, 7, 8], [5, 9, 11]] = true := rfl
  cnf_first_gate (vs := [5, 7, 8, 9, 11, 12, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_266) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_266) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_326) (fg_km3 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_266)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_266) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_266) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_385) (fg_km3 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_266)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_266) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_266) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_394) (fg_km2_d2 hn hn1_5 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_431)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_266) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_266) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_404) (fg_km3 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_266)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_266) (fg_km1_d2 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_266) (fg_km2_d2 hn hn1_5 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_426) (fg_km2_d2 hn hn1_5 hr1_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_433)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_266) (fg_km1_d2 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_266) (fg_km2_d2 hn hn1_5 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_434) (fg_km3 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_266)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_326) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_326) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_385) (fg_km3 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_326)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_326) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_326) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_394) (fg_km2_d2 hn hn1_7 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_431)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_326) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_326) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_404) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_326)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_326) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_326) (fg_km2_d2 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_426) (fg_km2_d2 hn hn1_7 hr1_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_433)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_326) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_326) (fg_km2_d2 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_434) (fg_km3 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_326)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_385) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_385) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_394) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_431)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_385) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_385) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_404) (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_385)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_385) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_385) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_426) (fg_km2_d2 hn hn1_8 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_433)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_385) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_385) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_434) (fg_km3 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_385)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_394) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_394) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_431) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_431)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_394) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_394) (fg_km1_d2 hn hn0_12 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_431) (fg_km1_d2 hn hn1_12 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_431)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_394) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_394) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_431) (fg_km1_d2 hn hn1_14 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_431)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_404) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_404) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_426) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_433)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_404) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_404) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_434) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_404)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_426) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_426) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_433) (fg_km1_d2 hn hn1_14 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_433)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_436 : FcLB (evalCNF [[5, 9, 11], [8, 11, 13], [9, 12, 13]]) 7 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_241

theorem s_K5_p_437 : FcLB (evalCNF [[5, 7, 8], [5, 9, 11], [8, 11, 13]]) 7 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_324

theorem s_K5_p_438 : FcLB (evalCNF [[7, 12], [5, 7, 8], [5, 9, 11], [8, 11, 13], [9, 12, 13]]) 10 :=
  have hn : isNormCNF [[7, 12], [5, 7, 8], [5, 9, 11], [8, 11, 13], [9, 12, 13]] = true := rfl
  have hr0_5 : restrictCNF [[7, 12], [5, 7, 8], [5, 9, 11], [8, 11, 13], [9, 12, 13]] 5 false = [[7, 8], [7, 12], [9, 11], [8, 11, 13], [9, 12, 13]] := rfl
  have hr1_5 : restrictCNF [[7, 12], [5, 7, 8], [5, 9, 11], [8, 11, 13], [9, 12, 13]] 5 true = [[7, 12], [8, 11, 13], [9, 12, 13]] := rfl
  have hn1_5 : isNormCNF [[7, 12], [8, 11, 13], [9, 12, 13]] = true := rfl
  have hr0_7 : restrictCNF [[7, 12], [5, 7, 8], [5, 9, 11], [8, 11, 13], [9, 12, 13]] 7 false = [[12], [5, 8], [5, 9, 11], [8, 11, 13]] := rfl
  have hn0_7 : isNormCNF [[12], [5, 8], [5, 9, 11], [8, 11, 13]] = true := rfl
  have hr1_7 : restrictCNF [[7, 12], [5, 7, 8], [5, 9, 11], [8, 11, 13], [9, 12, 13]] 7 true = [[5, 9, 11], [8, 11, 13], [9, 12, 13]] := rfl
  have hn1_7 : isNormCNF [[5, 9, 11], [8, 11, 13], [9, 12, 13]] = true := rfl
  have hr0_8 : restrictCNF [[7, 12], [5, 7, 8], [5, 9, 11], [8, 11, 13], [9, 12, 13]] 8 false = [[5, 7], [7, 12], [11, 13], [5, 9, 11], [9, 12, 13]] := rfl
  have hn0_8 : isNormCNF [[5, 7], [7, 12], [11, 13], [5, 9, 11], [9, 12, 13]] = true := rfl
  have hr1_8 : restrictCNF [[7, 12], [5, 7, 8], [5, 9, 11], [8, 11, 13], [9, 12, 13]] 8 true = [[7, 12], [5, 9, 11], [9, 12, 13]] := rfl
  have hn1_8 : isNormCNF [[7, 12], [5, 9, 11], [9, 12, 13]] = true := rfl
  have hr0_9 : restrictCNF [[7, 12], [5, 7, 8], [5, 9, 11], [8, 11, 13], [9, 12, 13]] 9 false = [[5, 11], [7, 12], [12, 13], [5, 7, 8], [8, 11, 13]] := rfl
  have hn0_9 : isNormCNF [[5, 11], [7, 12], [12, 13], [5, 7, 8], [8, 11, 13]] = true := rfl
  have hr1_9 : restrictCNF [[7, 12], [5, 7, 8], [5, 9, 11], [8, 11, 13], [9, 12, 13]] 9 true = [[7, 12], [5, 7, 8], [8, 11, 13]] := rfl
  have hn1_9 : isNormCNF [[7, 12], [5, 7, 8], [8, 11, 13]] = true := rfl
  have hr0_11 : restrictCNF [[7, 12], [5, 7, 8], [5, 9, 11], [8, 11, 13], [9, 12, 13]] 11 false = [[5, 9], [7, 12], [8, 13], [5, 7, 8], [9, 12, 13]] := rfl
  have hn0_11 : isNormCNF [[5, 9], [7, 12], [8, 13], [5, 7, 8], [9, 12, 13]] = true := rfl
  have hr1_11 : restrictCNF [[7, 12], [5, 7, 8], [5, 9, 11], [8, 11, 13], [9, 12, 13]] 11 true = [[7, 12], [5, 7, 8], [9, 12, 13]] := rfl
  have hn1_11 : isNormCNF [[7, 12], [5, 7, 8], [9, 12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[7, 12], [5, 7, 8], [5, 9, 11], [8, 11, 13], [9, 12, 13]] 12 false = [[7], [9, 13], [5, 9, 11], [8, 11, 13]] := rfl
  have hn0_12 : isNormCNF [[7], [9, 13], [5, 9, 11], [8, 11, 13]] = true := rfl
  have hr1_12 : restrictCNF [[7, 12], [5, 7, 8], [5, 9, 11], [8, 11, 13], [9, 12, 13]] 12 true = [[5, 7, 8], [5, 9, 11], [8, 11, 13]] := rfl
  have hn1_12 : isNormCNF [[5, 7, 8], [5, 9, 11], [8, 11, 13]] = true := rfl
  have hr0_13 : restrictCNF [[7, 12], [5, 7, 8], [5, 9, 11], [8, 11, 13], [9, 12, 13]] 13 false = [[7, 12], [8, 11], [9, 12], [5, 7, 8], [5, 9, 11]] := rfl
  have hn0_13 : isNormCNF [[7, 12], [8, 11], [9, 12], [5, 7, 8], [5, 9, 11]] = true := rfl
  have hr1_13 : restrictCNF [[7, 12], [5, 7, 8], [5, 9, 11], [8, 11, 13], [9, 12, 13]] 13 true = [[7, 12], [5, 7, 8], [5, 9, 11]] := rfl
  have hn1_13 : isNormCNF [[7, 12], [5, 7, 8], [5, 9, 11]] = true := rfl
  cnf_first_gate (vs := [5, 7, 8, 9, 11, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_267) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_267) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_327) (fg_km2_d2 hn hn1_5 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_436)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_267) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_267) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_386) (fg_km3 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_267)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_267) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_267) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_395) (fg_km3 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_267)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_267) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_267) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_420) (fg_km3 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_267)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_267) (fg_km1_d2 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_267) (fg_km2_d2 hn hn1_5 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_427) (fg_km2_d2 hn hn1_5 hr1_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_437)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_267) (fg_km1_d2 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_267) (fg_km2_d2 hn hn1_5 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_434) (fg_km3 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_267)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_327) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_327) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_436) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_436)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_327) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_327) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_436) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_436)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_327) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_327) (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_436) (fg_km1_d2 hn hn1_11 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_436)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_327) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_327) (fg_km1_d2 hn hn0_12 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_436) (fg_km1_d2 hn hn1_12 hr1_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_436)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_327) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_327) (fg_km1_d2 hn hn0_13 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_436) (fg_km1_d2 hn hn1_13 hr1_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_436)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_386) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_386) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_395) (fg_km3 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_386)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_386) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_386) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_420) (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_386)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_386) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_386) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_427) (fg_km2_d2 hn hn1_8 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_437)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_386) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_386) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_434) (fg_km3 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_386)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_395) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_395) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_420) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_395)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_395) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_395) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_427) (fg_km2_d2 hn hn1_9 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_437)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_395) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_395) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_434) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_395)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_420) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_420) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_427) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_437)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_420) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_420) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_434) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_420)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_427) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_427) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_437) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_437)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_439 : FcLB (evalCNF [[5, 7, 8], [5, 9, 11], [7, 12, 14], [9, 12, 13], [8, 11, 13, 14]]) 12 :=
  have hn : isNormCNF [[5, 7, 8], [5, 9, 11], [7, 12, 14], [9, 12, 13], [8, 11, 13, 14]] = true := rfl
  have hr0_5 : restrictCNF [[5, 7, 8], [5, 9, 11], [7, 12, 14], [9, 12, 13], [8, 11, 13, 14]] 5 false = [[7, 8], [9, 11], [7, 12, 14], [9, 12, 13], [8, 11, 13, 14]] := rfl
  have hr1_5 : restrictCNF [[5, 7, 8], [5, 9, 11], [7, 12, 14], [9, 12, 13], [8, 11, 13, 14]] 5 true = [[7, 12, 14], [9, 12, 13], [8, 11, 13, 14]] := rfl
  have hn1_5 : isNormCNF [[7, 12, 14], [9, 12, 13], [8, 11, 13, 14]] = true := rfl
  have hr0_7 : restrictCNF [[5, 7, 8], [5, 9, 11], [7, 12, 14], [9, 12, 13], [8, 11, 13, 14]] 7 false = [[5, 8], [12, 14], [5, 9, 11], [9, 12, 13], [8, 11, 13, 14]] := rfl
  have hn0_7 : isNormCNF [[5, 8], [12, 14], [5, 9, 11], [9, 12, 13], [8, 11, 13, 14]] = true := rfl
  have hr1_7 : restrictCNF [[5, 7, 8], [5, 9, 11], [7, 12, 14], [9, 12, 13], [8, 11, 13, 14]] 7 true = [[5, 9, 11], [9, 12, 13], [8, 11, 13, 14]] := rfl
  have hn1_7 : isNormCNF [[5, 9, 11], [9, 12, 13], [8, 11, 13, 14]] = true := rfl
  have hr0_8 : restrictCNF [[5, 7, 8], [5, 9, 11], [7, 12, 14], [9, 12, 13], [8, 11, 13, 14]] 8 false = [[5, 7], [5, 9, 11], [7, 12, 14], [9, 12, 13], [11, 13, 14]] := rfl
  have hn0_8 : isNormCNF [[5, 7], [5, 9, 11], [7, 12, 14], [9, 12, 13], [11, 13, 14]] = true := rfl
  have hr1_8 : restrictCNF [[5, 7, 8], [5, 9, 11], [7, 12, 14], [9, 12, 13], [8, 11, 13, 14]] 8 true = [[5, 9, 11], [7, 12, 14], [9, 12, 13]] := rfl
  have hn1_8 : isNormCNF [[5, 9, 11], [7, 12, 14], [9, 12, 13]] = true := rfl
  have hr0_9 : restrictCNF [[5, 7, 8], [5, 9, 11], [7, 12, 14], [9, 12, 13], [8, 11, 13, 14]] 9 false = [[5, 11], [12, 13], [5, 7, 8], [7, 12, 14], [8, 11, 13, 14]] := rfl
  have hn0_9 : isNormCNF [[5, 11], [12, 13], [5, 7, 8], [7, 12, 14], [8, 11, 13, 14]] = true := rfl
  have hr1_9 : restrictCNF [[5, 7, 8], [5, 9, 11], [7, 12, 14], [9, 12, 13], [8, 11, 13, 14]] 9 true = [[5, 7, 8], [7, 12, 14], [8, 11, 13, 14]] := rfl
  have hn1_9 : isNormCNF [[5, 7, 8], [7, 12, 14], [8, 11, 13, 14]] = true := rfl
  have hr0_11 : restrictCNF [[5, 7, 8], [5, 9, 11], [7, 12, 14], [9, 12, 13], [8, 11, 13, 14]] 11 false = [[5, 9], [5, 7, 8], [7, 12, 14], [8, 13, 14], [9, 12, 13]] := rfl
  have hn0_11 : isNormCNF [[5, 9], [5, 7, 8], [7, 12, 14], [8, 13, 14], [9, 12, 13]] = true := rfl
  have hr1_11 : restrictCNF [[5, 7, 8], [5, 9, 11], [7, 12, 14], [9, 12, 13], [8, 11, 13, 14]] 11 true = [[5, 7, 8], [7, 12, 14], [9, 12, 13]] := rfl
  have hn1_11 : isNormCNF [[5, 7, 8], [7, 12, 14], [9, 12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[5, 7, 8], [5, 9, 11], [7, 12, 14], [9, 12, 13], [8, 11, 13, 14]] 12 false = [[7, 14], [9, 13], [5, 7, 8], [5, 9, 11], [8, 11, 13, 14]] := rfl
  have hn0_12 : isNormCNF [[7, 14], [9, 13], [5, 7, 8], [5, 9, 11], [8, 11, 13, 14]] = true := rfl
  have hr1_12 : restrictCNF [[5, 7, 8], [5, 9, 11], [7, 12, 14], [9, 12, 13], [8, 11, 13, 14]] 12 true = [[5, 7, 8], [5, 9, 11], [8, 11, 13, 14]] := rfl
  have hn1_12 : isNormCNF [[5, 7, 8], [5, 9, 11], [8, 11, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[5, 7, 8], [5, 9, 11], [7, 12, 14], [9, 12, 13], [8, 11, 13, 14]] 13 false = [[9, 12], [5, 7, 8], [5, 9, 11], [7, 12, 14], [8, 11, 14]] := rfl
  have hn0_13 : isNormCNF [[9, 12], [5, 7, 8], [5, 9, 11], [7, 12, 14], [8, 11, 14]] = true := rfl
  have hr1_13 : restrictCNF [[5, 7, 8], [5, 9, 11], [7, 12, 14], [9, 12, 13], [8, 11, 13, 14]] 13 true = [[5, 7, 8], [5, 9, 11], [7, 12, 14]] := rfl
  have hn1_13 : isNormCNF [[5, 7, 8], [5, 9, 11], [7, 12, 14]] = true := rfl
  have hr0_14 : restrictCNF [[5, 7, 8], [5, 9, 11], [7, 12, 14], [9, 12, 13], [8, 11, 13, 14]] 14 false = [[7, 12], [5, 7, 8], [5, 9, 11], [8, 11, 13], [9, 12, 13]] := rfl
  have hn0_14 : isNormCNF [[7, 12], [5, 7, 8], [5, 9, 11], [8, 11, 13], [9, 12, 13]] = true := rfl
  have hr1_14 : restrictCNF [[5, 7, 8], [5, 9, 11], [7, 12, 14], [9, 12, 13], [8, 11, 13, 14]] 14 true = [[5, 7, 8], [5, 9, 11], [9, 12, 13]] := rfl
  have hn1_14 : isNormCNF [[5, 7, 8], [5, 9, 11], [9, 12, 13]] = true := rfl
  cnf_first_gate (vs := [5, 7, 8, 9, 11, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_272) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_272) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_332) (fg_km3 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_272)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_272) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_272) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_387) (fg_km3 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_272)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_272) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_272) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_400) (fg_km3 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_272)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_272) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_272) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_421) (fg_km3 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_272)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_272) (fg_km1_d2 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_272) (fg_km2_d2 hn hn1_5 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_430) (fg_km3 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_272)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_272) (fg_km1_d2 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_272) (fg_km2_d2 hn hn1_5 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_435) (fg_km3 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_272)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_272) (fg_km1_d2 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_272) (fg_km2_d2 hn hn1_5 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_438) (fg_km3 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_272)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_332) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_332) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_387) (fg_km3 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_332)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_332) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_332) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_400) (fg_km3 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_332)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_332) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_332) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_421) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_332)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_332) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_332) (fg_km2_d2 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_430) (fg_km3 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_332)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_332) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_332) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_435) (fg_km3 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_332)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_332) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_332) (fg_km2_d2 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_438) (fg_km3 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_332)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_387) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_387) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_400) (fg_km3 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_387)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_387) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_387) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_421) (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_387)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_387) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_387) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_430) (fg_km3 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_387)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_387) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_387) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_435) (fg_km3 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_387)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_387) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_387) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_438) (fg_km3 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_387)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_400) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_400) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_421) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_400)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_400) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_400) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_430) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_400)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_400) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_400) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_435) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_400)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_400) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_400) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_438) (fg_km3 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_400)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_421) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_421) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_430) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_421)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_421) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_421) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_435) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_421)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_421) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_421) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_438) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_421)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_430) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_430) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_435) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_430)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_430) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_430) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_438) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_430)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_435) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_435) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_438) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_435)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_440 : FcLB (evalCNF [[5, 7, 8], [9, 12, 13], [5, 9, 10, 11], [7, 10, 12, 14], [8, 11, 13, 14]]) 13 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_439

theorem s_K5_p_441 : FcLB (evalCNF [[10, 11], [10, 12, 14], [11, 13, 14]]) 6 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_75

theorem s_K5_p_442 : FcLB (evalCNF [[6], [10, 11], [10, 12, 14], [11, 13, 14]]) 7 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_441

theorem s_K5_p_443 : FcLB (evalCNF [[10, 11], [12, 13], [10, 12, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_444 : FcLB (evalCNF [[8], [10, 11], [12, 13], [10, 12, 14]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_443

theorem s_K5_p_445 : FcLB (evalCNF [[10, 11], [11, 14], [10, 12, 14]]) 5 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_74

theorem s_K5_p_446 : FcLB (evalCNF [[10, 11], [8, 11, 14], [10, 12, 14]]) 6 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_445

theorem s_K5_p_447 : FcLB (evalCNF [[10, 11], [10, 12, 14], [8, 11, 13, 14]]) 7 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_446

theorem s_K5_p_448 : FcLB (evalCNF [[6, 8], [8, 13], [6, 12, 13]]) 5 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_90

theorem s_K5_p_449 : FcLB (evalCNF [[6, 8], [6, 12, 13], [8, 11, 13]]) 6 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_448

theorem s_K5_p_450 : FcLB (evalCNF [[6, 8], [6, 12, 13], [8, 11, 13, 14]]) 7 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_449

theorem s_K5_p_451 : FcLB (evalCNF [[6, 8], [6, 12, 13], [8, 13, 14]]) 6 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_93

theorem s_K5_p_452 : FcLB (evalCNF [[10], [6, 8], [6, 12, 13], [8, 13, 14]]) 7 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_451

theorem s_K5_p_453 : FcLB (evalCNF [[12], [10, 11]]) 2 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_127

theorem s_K5_p_454 : FcLB (evalCNF [[8], [12], [10, 11]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_453

theorem s_K5_p_455 : FcLB (evalCNF [[8, 11], [10, 11], [10, 12]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_456 : FcLB (evalCNF [[6, 12], [10, 11], [10, 12]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_457 : FcLB (evalCNF [[6, 8], [6, 12], [8, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_458 : FcLB (evalCNF [[6, 8], [6, 12], [10, 12]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_459 : FcLB (evalCNF [[6, 8], [8, 11], [10, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_460 : FcLB (evalCNF [[10]]) 0 :=
  cnf_triv [[10]]

theorem s_K5_p_461 : FcLB (evalCNF [[10, 12]]) 1 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_460

theorem s_K5_p_462 : FcLB (evalCNF [[11], [10, 12]]) 2 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_461

theorem s_K5_p_463 : FcLB (evalCNF [[6], [11], [10, 12]]) 3 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_462

theorem s_K5_p_464 : FcLB (evalCNF [[12], [6, 8]]) 2 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_112

theorem s_K5_p_465 : FcLB (evalCNF [[11], [12], [6, 8]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_464

theorem s_K5_p_466 : FcLB (evalCNF [[6]]) 0 :=
  cnf_triv [[6]]

theorem s_K5_p_467 : FcLB (evalCNF [[6, 12]]) 1 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_466

theorem s_K5_p_468 : FcLB (evalCNF [[10], [6, 12]]) 2 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_467

theorem s_K5_p_469 : FcLB (evalCNF [[8], [10], [6, 12]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_468

theorem s_K5_p_470 : FcLB (evalCNF [[6, 8], [6, 12], [8, 11], [10, 11], [10, 12]]) 7 :=
  have hn : isNormCNF [[6, 8], [6, 12], [8, 11], [10, 11], [10, 12]] = true := rfl
  have hr0_6 : restrictCNF [[6, 8], [6, 12], [8, 11], [10, 11], [10, 12]] 6 false = [[8], [12], [10, 11]] := rfl
  have hn0_6 : isNormCNF [[8], [12], [10, 11]] = true := rfl
  have hr1_6 : restrictCNF [[6, 8], [6, 12], [8, 11], [10, 11], [10, 12]] 6 true = [[8, 11], [10, 11], [10, 12]] := rfl
  have hr0_8 : restrictCNF [[6, 8], [6, 12], [8, 11], [10, 11], [10, 12]] 8 false = [[6], [11], [10, 12]] := rfl
  have hn0_8 : isNormCNF [[6], [11], [10, 12]] = true := rfl
  have hr1_8 : restrictCNF [[6, 8], [6, 12], [8, 11], [10, 11], [10, 12]] 8 true = [[6, 12], [10, 11], [10, 12]] := rfl
  have hn1_8 : isNormCNF [[6, 12], [10, 11], [10, 12]] = true := rfl
  have hr0_10 : restrictCNF [[6, 8], [6, 12], [8, 11], [10, 11], [10, 12]] 10 false = [[11], [12], [6, 8]] := rfl
  have hn0_10 : isNormCNF [[11], [12], [6, 8]] = true := rfl
  have hr1_10 : restrictCNF [[6, 8], [6, 12], [8, 11], [10, 11], [10, 12]] 10 true = [[6, 8], [6, 12], [8, 11]] := rfl
  have hn1_10 : isNormCNF [[6, 8], [6, 12], [8, 11]] = true := rfl
  have hr0_11 : restrictCNF [[6, 8], [6, 12], [8, 11], [10, 11], [10, 12]] 11 false = [[8], [10], [6, 12]] := rfl
  have hn0_11 : isNormCNF [[8], [10], [6, 12]] = true := rfl
  have hr1_11 : restrictCNF [[6, 8], [6, 12], [8, 11], [10, 11], [10, 12]] 11 true = [[6, 8], [6, 12], [10, 12]] := rfl
  have hn1_11 : isNormCNF [[6, 8], [6, 12], [10, 12]] = true := rfl
  have hr0_12 : restrictCNF [[6, 8], [6, 12], [8, 11], [10, 11], [10, 12]] 12 false = [[6], [10], [8, 11]] := rfl
  have hn0_12 : isNormCNF [[6], [10], [8, 11]] = true := rfl
  have hr1_12 : restrictCNF [[6, 8], [6, 12], [8, 11], [10, 11], [10, 12]] 12 true = [[6, 8], [8, 11], [10, 11]] := rfl
  have hn1_12 : isNormCNF [[6, 8], [8, 11], [10, 11]] = true := rfl
  cnf_first_gate (vs := [6, 8, 10, 11, 12]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_454 rfl (le_of_ble rfl) s_K5_p_455) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_456) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_455) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_455)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_454 rfl (le_of_ble rfl) s_K5_p_455) (fg_km2_d2 hn hn0_6 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_457) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_455) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_455)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_454 rfl (le_of_ble rfl) s_K5_p_455) (fg_km2_d2 hn hn0_6 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_458) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_455) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_455)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_454 rfl (le_of_ble rfl) s_K5_p_455) (fg_km2_d2 hn hn0_6 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_459) (fg_km1_d2 hn hn0_12 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_455) (fg_km1_d2 hn hn1_12 hr1_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_455)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_463 rfl (le_of_ble rfl) s_K5_p_456) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_457) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_456) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_456)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_463 rfl (le_of_ble rfl) s_K5_p_456) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_458) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_456) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_456)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_463 rfl (le_of_ble rfl) s_K5_p_456) (fg_km2_d2 hn hn0_8 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_459) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_456) (fg_km1_d2 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_456)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_465 rfl (le_of_ble rfl) s_K5_p_457) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_458) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_457) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_457)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_465 rfl (le_of_ble rfl) s_K5_p_457) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_459) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_457) (fg_km1_d2 hn hn1_12 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_457)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_469 rfl (le_of_ble rfl) s_K5_p_458) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_459) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_458) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_458)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_K5_p_471 : FcLB (evalCNF [[6, 8], [6, 12], [10, 11], [8, 11, 14], [10, 12, 14]]) 8 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_470

theorem s_K5_p_472 : FcLB (evalCNF [[6, 8], [10, 11], [10, 12], [6, 12, 13], [8, 11, 13]]) 8 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_470

theorem s_K5_p_473 : FcLB (evalCNF [[6, 12], [10, 11], [10, 12, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_474 : FcLB (evalCNF [[10, 11], [6, 12, 13], [10, 12, 14]]) 6 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_473

theorem s_K5_p_475 : FcLB (evalCNF [[6, 8], [12, 14], [6, 12, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_476 : FcLB (evalCNF [[11], [6, 8], [12, 14], [6, 12, 13]]) 6 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_475

theorem s_K5_p_477 : FcLB (evalCNF [[6, 8], [10, 11], [6, 12, 13], [10, 12, 14], [8, 11, 13, 14]]) 10 :=
  have hn : isNormCNF [[6, 8], [10, 11], [6, 12, 13], [10, 12, 14], [8, 11, 13, 14]] = true := rfl
  have hr0_6 : restrictCNF [[6, 8], [10, 11], [6, 12, 13], [10, 12, 14], [8, 11, 13, 14]] 6 false = [[8], [10, 11], [12, 13], [10, 12, 14]] := rfl
  have hn0_6 : isNormCNF [[8], [10, 11], [12, 13], [10, 12, 14]] = true := rfl
  have hr1_6 : restrictCNF [[6, 8], [10, 11], [6, 12, 13], [10, 12, 14], [8, 11, 13, 14]] 6 true = [[10, 11], [10, 12, 14], [8, 11, 13, 14]] := rfl
  have hr0_8 : restrictCNF [[6, 8], [10, 11], [6, 12, 13], [10, 12, 14], [8, 11, 13, 14]] 8 false = [[6], [10, 11], [10, 12, 14], [11, 13, 14]] := rfl
  have hn0_8 : isNormCNF [[6], [10, 11], [10, 12, 14], [11, 13, 14]] = true := rfl
  have hr1_8 : restrictCNF [[6, 8], [10, 11], [6, 12, 13], [10, 12, 14], [8, 11, 13, 14]] 8 true = [[10, 11], [6, 12, 13], [10, 12, 14]] := rfl
  have hn1_8 : isNormCNF [[10, 11], [6, 12, 13], [10, 12, 14]] = true := rfl
  have hr0_10 : restrictCNF [[6, 8], [10, 11], [6, 12, 13], [10, 12, 14], [8, 11, 13, 14]] 10 false = [[11], [6, 8], [12, 14], [6, 12, 13]] := rfl
  have hn0_10 : isNormCNF [[11], [6, 8], [12, 14], [6, 12, 13]] = true := rfl
  have hr1_10 : restrictCNF [[6, 8], [10, 11], [6, 12, 13], [10, 12, 14], [8, 11, 13, 14]] 10 true = [[6, 8], [6, 12, 13], [8, 11, 13, 14]] := rfl
  have hn1_10 : isNormCNF [[6, 8], [6, 12, 13], [8, 11, 13, 14]] = true := rfl
  have hr0_11 : restrictCNF [[6, 8], [10, 11], [6, 12, 13], [10, 12, 14], [8, 11, 13, 14]] 11 false = [[10], [6, 8], [6, 12, 13], [8, 13, 14]] := rfl
  have hn0_11 : isNormCNF [[10], [6, 8], [6, 12, 13], [8, 13, 14]] = true := rfl
  have hr1_11 : restrictCNF [[6, 8], [10, 11], [6, 12, 13], [10, 12, 14], [8, 11, 13, 14]] 11 true = [[6, 8], [6, 12, 13], [10, 12, 14]] := rfl
  have hn1_11 : isNormCNF [[6, 8], [6, 12, 13], [10, 12, 14]] = true := rfl
  have hr0_12 : restrictCNF [[6, 8], [10, 11], [6, 12, 13], [10, 12, 14], [8, 11, 13, 14]] 12 false = [[6, 8], [6, 13], [10, 11], [10, 14], [8, 11, 13, 14]] := rfl
  have hn0_12 : isNormCNF [[6, 8], [6, 13], [10, 11], [10, 14], [8, 11, 13, 14]] = true := rfl
  have hr1_12 : restrictCNF [[6, 8], [10, 11], [6, 12, 13], [10, 12, 14], [8, 11, 13, 14]] 12 true = [[6, 8], [10, 11], [8, 11, 13, 14]] := rfl
  have hn1_12 : isNormCNF [[6, 8], [10, 11], [8, 11, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[6, 8], [10, 11], [6, 12, 13], [10, 12, 14], [8, 11, 13, 14]] 13 false = [[6, 8], [6, 12], [10, 11], [8, 11, 14], [10, 12, 14]] := rfl
  have hn0_13 : isNormCNF [[6, 8], [6, 12], [10, 11], [8, 11, 14], [10, 12, 14]] = true := rfl
  have hr1_13 : restrictCNF [[6, 8], [10, 11], [6, 12, 13], [10, 12, 14], [8, 11, 13, 14]] 13 true = [[6, 8], [10, 11], [10, 12, 14]] := rfl
  have hn1_13 : isNormCNF [[6, 8], [10, 11], [10, 12, 14]] = true := rfl
  have hr0_14 : restrictCNF [[6, 8], [10, 11], [6, 12, 13], [10, 12, 14], [8, 11, 13, 14]] 14 false = [[6, 8], [10, 11], [10, 12], [6, 12, 13], [8, 11, 13]] := rfl
  have hn0_14 : isNormCNF [[6, 8], [10, 11], [10, 12], [6, 12, 13], [8, 11, 13]] = true := rfl
  have hr1_14 : restrictCNF [[6, 8], [10, 11], [6, 12, 13], [10, 12, 14], [8, 11, 13, 14]] 14 true = [[6, 8], [10, 11], [6, 12, 13]] := rfl
  have hn1_14 : isNormCNF [[6, 8], [10, 11], [6, 12, 13]] = true := rfl
  cnf_first_gate (vs := [6, 8, 10, 11, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_442) (fg_km5 hn hn1_8 hr0_6 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_444 rfl (le_of_ble rfl) s_K5_p_447) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_447) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_447)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_444 rfl (le_of_ble rfl) s_K5_p_447) (fg_km2_d2 hn hn0_6 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_450) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_447) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_447)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_452) (fg_km5 hn hn1_11 hr0_6 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_444 rfl (le_of_ble rfl) s_K5_p_447) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_447) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_447)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_97) (fg_km4 hn hn0_6 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_97) (fg_km1_d2 hn hn0_12 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_447) (fg_km1_d2 hn hn1_12 hr1_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_447)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_471) (fg_km4 hn hn0_6 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_471) (fg_km1_d2 hn hn0_13 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_447) (fg_km1_d2 hn hn1_13 hr1_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_447)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_472) (fg_km4 hn hn0_6 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_472) (fg_km1_d2 hn hn0_14 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_447) (fg_km1_d2 hn hn1_14 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_447)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_442) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_442) (fg_km5 hn hn0_10 hr1_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_474 rfl (le_of_ble rfl) s_K5_p_442) (fg_km2_d2 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_450)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_442) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_442) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_452) (fg_km5 hn hn1_11 hr1_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_474 rfl (le_of_ble rfl) s_K5_p_442)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_442) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_442) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_97) (fg_km4 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_97)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_442) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_442) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_471) (fg_km4 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_471)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_442) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_442) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_472) (fg_km4 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_472)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_452) (fg_km5 hn hn1_11 hr0_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_476 rfl (le_of_ble rfl) s_K5_p_450) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_450) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_450)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_97) (fg_km4 hn hn0_10 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_97) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_450) (fg_km1_d2 hn hn1_12 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_450)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_471) (fg_km4 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_471) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_450) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_450)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_472) (fg_km4 hn hn0_10 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_472) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_450) (fg_km1_d2 hn hn1_14 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_450)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_452) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_452) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_97) (fg_km4 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_97)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_452) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_452) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_471) (fg_km4 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_471)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_452) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_452) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_472) (fg_km4 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_472)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_97) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_97) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_471) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_97)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_97) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_97) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_472) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_97)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_471) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_471) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_472) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_471)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_478 : FcLB (evalCNF [[12, 13], [10, 12, 14], [11, 13, 14]]) 6 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_282

theorem s_K5_p_479 : FcLB (evalCNF [[5], [12, 13], [10, 12, 14], [11, 13, 14]]) 7 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_478

theorem s_K5_p_480 : FcLB (evalCNF [[12, 13], [13, 14], [10, 12, 14]]) 5 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_281

theorem s_K5_p_481 : FcLB (evalCNF [[12, 13], [8, 13, 14], [10, 12, 14]]) 6 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_480

theorem s_K5_p_482 : FcLB (evalCNF [[12, 13], [10, 12, 14], [8, 11, 13, 14]]) 7 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_481

theorem s_K5_p_483 : FcLB (evalCNF [[10], [12, 13]]) 2 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_336

theorem s_K5_p_484 : FcLB (evalCNF [[8], [10], [12, 13]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_483

theorem s_K5_p_485 : FcLB (evalCNF [[8, 13], [10, 12], [12, 13]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_486 : FcLB (evalCNF [[5, 10], [10, 12], [12, 13]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_487 : FcLB (evalCNF [[5, 8], [8, 13], [12, 13]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_488 : FcLB (evalCNF [[5, 8], [5, 10], [8, 13]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_489 : FcLB (evalCNF [[5, 8], [5, 10], [10, 12]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_490 : FcLB (evalCNF [[13], [10, 12]]) 2 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_461

theorem s_K5_p_491 : FcLB (evalCNF [[5], [13], [10, 12]]) 3 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_490

theorem s_K5_p_492 : FcLB (evalCNF [[12], [8, 13]]) 2 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_54

theorem s_K5_p_493 : FcLB (evalCNF [[5], [12], [8, 13]]) 3 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_492

theorem s_K5_p_494 : FcLB (evalCNF [[13], [5, 8]]) 2 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_319

theorem s_K5_p_495 : FcLB (evalCNF [[10], [13], [5, 8]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_494

theorem s_K5_p_496 : FcLB (evalCNF [[5, 8], [5, 10], [8, 13], [10, 12], [12, 13]]) 7 :=
  have hn : isNormCNF [[5, 8], [5, 10], [8, 13], [10, 12], [12, 13]] = true := rfl
  have hr0_5 : restrictCNF [[5, 8], [5, 10], [8, 13], [10, 12], [12, 13]] 5 false = [[8], [10], [12, 13]] := rfl
  have hn0_5 : isNormCNF [[8], [10], [12, 13]] = true := rfl
  have hr1_5 : restrictCNF [[5, 8], [5, 10], [8, 13], [10, 12], [12, 13]] 5 true = [[8, 13], [10, 12], [12, 13]] := rfl
  have hr0_8 : restrictCNF [[5, 8], [5, 10], [8, 13], [10, 12], [12, 13]] 8 false = [[5], [13], [10, 12]] := rfl
  have hn0_8 : isNormCNF [[5], [13], [10, 12]] = true := rfl
  have hr1_8 : restrictCNF [[5, 8], [5, 10], [8, 13], [10, 12], [12, 13]] 8 true = [[5, 10], [10, 12], [12, 13]] := rfl
  have hn1_8 : isNormCNF [[5, 10], [10, 12], [12, 13]] = true := rfl
  have hr0_10 : restrictCNF [[5, 8], [5, 10], [8, 13], [10, 12], [12, 13]] 10 false = [[5], [12], [8, 13]] := rfl
  have hn0_10 : isNormCNF [[5], [12], [8, 13]] = true := rfl
  have hr1_10 : restrictCNF [[5, 8], [5, 10], [8, 13], [10, 12], [12, 13]] 10 true = [[5, 8], [8, 13], [12, 13]] := rfl
  have hn1_10 : isNormCNF [[5, 8], [8, 13], [12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[5, 8], [5, 10], [8, 13], [10, 12], [12, 13]] 12 false = [[10], [13], [5, 8]] := rfl
  have hn0_12 : isNormCNF [[10], [13], [5, 8]] = true := rfl
  have hr1_12 : restrictCNF [[5, 8], [5, 10], [8, 13], [10, 12], [12, 13]] 12 true = [[5, 8], [5, 10], [8, 13]] := rfl
  have hn1_12 : isNormCNF [[5, 8], [5, 10], [8, 13]] = true := rfl
  have hr0_13 : restrictCNF [[5, 8], [5, 10], [8, 13], [10, 12], [12, 13]] 13 false = [[8], [12], [5, 10]] := rfl
  have hn0_13 : isNormCNF [[8], [12], [5, 10]] = true := rfl
  have hr1_13 : restrictCNF [[5, 8], [5, 10], [8, 13], [10, 12], [12, 13]] 13 true = [[5, 8], [5, 10], [10, 12]] := rfl
  have hn1_13 : isNormCNF [[5, 8], [5, 10], [10, 12]] = true := rfl
  cnf_first_gate (vs := [5, 8, 10, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_484 rfl (le_of_ble rfl) s_K5_p_485) (fg_km2_d2 hn hn0_5 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_486) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_485) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_485)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_484 rfl (le_of_ble rfl) s_K5_p_485) (fg_km2_d2 hn hn0_5 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_487) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_485) (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_485)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_5 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_484 rfl (le_of_ble rfl) s_K5_p_485) (fg_km2_d2 hn hn0_5 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_488) (fg_km1_d2 hn hn0_12 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_485) (fg_km1_d2 hn hn1_12 hr1_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_485)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_5 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_484 rfl (le_of_ble rfl) s_K5_p_485) (fg_km2_d2 hn hn0_5 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_489) (fg_km1_d2 hn hn0_13 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_485) (fg_km1_d2 hn hn1_13 hr1_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_485)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_491 rfl (le_of_ble rfl) s_K5_p_486) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_487) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_486) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_486)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_491 rfl (le_of_ble rfl) s_K5_p_486) (fg_km2_d2 hn hn0_8 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_488) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_486) (fg_km1_d2 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_486)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_491 rfl (le_of_ble rfl) s_K5_p_486) (fg_km2_d2 hn hn0_8 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_489) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_486) (fg_km1_d2 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_486)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_493 rfl (le_of_ble rfl) s_K5_p_487) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_488) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_487) (fg_km1_d2 hn hn1_12 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_487)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_493 rfl (le_of_ble rfl) s_K5_p_487) (fg_km2_d2 hn hn0_10 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_489) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_487) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_487)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_495 rfl (le_of_ble rfl) s_K5_p_488) (fg_km2_d2 hn hn0_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_489) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_488) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_488)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_K5_p_497 : FcLB (evalCNF [[5, 8], [5, 10], [12, 13], [8, 13, 14], [10, 12, 14]]) 8 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_496

theorem s_K5_p_498 : FcLB (evalCNF [[5, 8], [5, 10, 11], [8, 11, 13]]) 6 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_301

theorem s_K5_p_499 : FcLB (evalCNF [[5, 8], [5, 10, 11], [8, 11, 13, 14]]) 7 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_498

end FcKernel.Certs
