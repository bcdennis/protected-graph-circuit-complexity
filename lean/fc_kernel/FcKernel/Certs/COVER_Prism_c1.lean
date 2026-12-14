import FcKernel.CertHelpers
import FcKernel.Certs.COVER_Prism_c0

namespace FcKernel.Certs

theorem s_COVER_Prism_250 : FcLB (evalCNF [[1, 8], [4, 7], [5, 6], [4, 5, 8]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 6) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Prism_141 s_COVER_Prism_244 s_COVER_Prism_147 s_COVER_Prism_249 s_COVER_Prism_154

theorem s_COVER_Prism_251 : FcLB (evalCNF [[0, 6], [4, 7], [5, 6], [4, 5, 8]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Prism_252 : FcLB (evalCNF [[0, 6], [1, 8], [5, 6], [5, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Prism_253 : FcLB (evalCNF [[7], [0, 6], [1, 8], [5, 6], [5, 8]]) 6 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_252

theorem s_COVER_Prism_254 : FcLB (evalCNF [[0, 6], [1, 8], [5, 6], [0, 1, 7]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Prism_255 : FcLB (evalCNF [[1, 8], [4, 7], [4, 8], [0, 1, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Prism_256 : FcLB (evalCNF [[6], [1, 8], [4, 7], [4, 8], [0, 1, 7]]) 6 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_255

theorem s_COVER_Prism_257 : FcLB (evalCNF [[0, 6], [1, 8], [0, 1, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Prism_258 : FcLB (evalCNF [[1, 8], [4, 7], [0, 1, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Prism_259 : FcLB (evalCNF [[0], [1, 8]]) 2 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_246

theorem s_COVER_Prism_260 : FcLB (evalCNF [[0, 6], [1, 8]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_259

theorem s_COVER_Prism_261 : FcLB (evalCNF [[7], [0, 6], [1, 8]]) 4 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_260

theorem s_COVER_Prism_262 : FcLB (evalCNF [[0], [1, 8], [4, 7]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_248

theorem s_COVER_Prism_263 : FcLB (evalCNF [[7], [1, 8]]) 2 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_246

theorem s_COVER_Prism_264 : FcLB (evalCNF [[0], [7], [1, 8]]) 3 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_263

theorem s_COVER_Prism_265 : FcLB (evalCNF [[0, 6], [1, 8], [4, 7], [0, 1, 7]]) 7 :=
  cnf_f1_pair_cc (v1 := 4) (v2 := 6) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Prism_257 s_COVER_Prism_258 s_COVER_Prism_261 s_COVER_Prism_262 s_COVER_Prism_264

theorem s_COVER_Prism_266 : FcLB (evalCNF [[0, 1], [0, 6], [1, 8], [5, 6]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Prism_267 : FcLB (evalCNF [[4], [0, 1], [0, 6], [1, 8], [5, 6]]) 6 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_266

theorem s_COVER_Prism_268 : FcLB (evalCNF [[0, 6], [1, 8], [5, 6], [4, 5, 8]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Prism_269 : FcLB (evalCNF [[1, 8], [4, 7], [0, 1, 7], [4, 5, 8]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Prism_18 s_COVER_Prism_244

theorem s_COVER_Prism_270 : FcLB (evalCNF [[0, 6], [4, 5], [4, 7], [5, 6]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Prism_271 : FcLB (evalCNF [[1], [0, 6], [4, 5], [4, 7], [5, 6]]) 6 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_270

theorem s_COVER_Prism_272 : FcLB (evalCNF [[0, 6], [4, 7], [5, 6], [0, 1, 7]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Prism_273 : FcLB (evalCNF [[0, 6], [1, 8], [4, 7], [5, 6], [0, 1, 7], [4, 5, 8]]) 9 :=
  have hn : isNormCNF [[0, 6], [1, 8], [4, 7], [5, 6], [0, 1, 7], [4, 5, 8]] = true := rfl
  have hr0_0 : restrictCNF [[0, 6], [1, 8], [4, 7], [5, 6], [0, 1, 7], [4, 5, 8]] 0 false = [[6], [1, 7], [1, 8], [4, 7], [4, 5, 8]] := rfl
  have hr1_0 : restrictCNF [[0, 6], [1, 8], [4, 7], [5, 6], [0, 1, 7], [4, 5, 8]] 0 true = [[1, 8], [4, 7], [5, 6], [4, 5, 8]] := rfl
  have hr0_1 : restrictCNF [[0, 6], [1, 8], [4, 7], [5, 6], [0, 1, 7], [4, 5, 8]] 1 false = [[8], [0, 6], [0, 7], [4, 7], [5, 6]] := rfl
  have hn0_1 : isNormCNF [[8], [0, 6], [0, 7], [4, 7], [5, 6]] = true := rfl
  have hr1_1 : restrictCNF [[0, 6], [1, 8], [4, 7], [5, 6], [0, 1, 7], [4, 5, 8]] 1 true = [[0, 6], [4, 7], [5, 6], [4, 5, 8]] := rfl
  have hn1_1 : isNormCNF [[0, 6], [4, 7], [5, 6], [4, 5, 8]] = true := rfl
  have hr0_4 : restrictCNF [[0, 6], [1, 8], [4, 7], [5, 6], [0, 1, 7], [4, 5, 8]] 4 false = [[7], [0, 6], [1, 8], [5, 6], [5, 8]] := rfl
  have hn0_4 : isNormCNF [[7], [0, 6], [1, 8], [5, 6], [5, 8]] = true := rfl
  have hr1_4 : restrictCNF [[0, 6], [1, 8], [4, 7], [5, 6], [0, 1, 7], [4, 5, 8]] 4 true = [[0, 6], [1, 8], [5, 6], [0, 1, 7]] := rfl
  have hn1_4 : isNormCNF [[0, 6], [1, 8], [5, 6], [0, 1, 7]] = true := rfl
  have hr0_5 : restrictCNF [[0, 6], [1, 8], [4, 7], [5, 6], [0, 1, 7], [4, 5, 8]] 5 false = [[6], [1, 8], [4, 7], [4, 8], [0, 1, 7]] := rfl
  have hn0_5 : isNormCNF [[6], [1, 8], [4, 7], [4, 8], [0, 1, 7]] = true := rfl
  have hr1_5 : restrictCNF [[0, 6], [1, 8], [4, 7], [5, 6], [0, 1, 7], [4, 5, 8]] 5 true = [[0, 6], [1, 8], [4, 7], [0, 1, 7]] := rfl
  have hn1_5 : isNormCNF [[0, 6], [1, 8], [4, 7], [0, 1, 7]] = true := rfl
  have hr0_6 : restrictCNF [[0, 6], [1, 8], [4, 7], [5, 6], [0, 1, 7], [4, 5, 8]] 6 false = [[0], [5], [1, 8], [4, 7]] := rfl
  have hn0_6 : isNormCNF [[0], [5], [1, 8], [4, 7]] = true := rfl
  have hr1_6 : restrictCNF [[0, 6], [1, 8], [4, 7], [5, 6], [0, 1, 7], [4, 5, 8]] 6 true = [[1, 8], [4, 7], [0, 1, 7], [4, 5, 8]] := rfl
  have hn1_6 : isNormCNF [[1, 8], [4, 7], [0, 1, 7], [4, 5, 8]] = true := rfl
  have hr0_7 : restrictCNF [[0, 6], [1, 8], [4, 7], [5, 6], [0, 1, 7], [4, 5, 8]] 7 false = [[4], [0, 1], [0, 6], [1, 8], [5, 6]] := rfl
  have hn0_7 : isNormCNF [[4], [0, 1], [0, 6], [1, 8], [5, 6]] = true := rfl
  have hr1_7 : restrictCNF [[0, 6], [1, 8], [4, 7], [5, 6], [0, 1, 7], [4, 5, 8]] 7 true = [[0, 6], [1, 8], [5, 6], [4, 5, 8]] := rfl
  have hn1_7 : isNormCNF [[0, 6], [1, 8], [5, 6], [4, 5, 8]] = true := rfl
  have hr0_8 : restrictCNF [[0, 6], [1, 8], [4, 7], [5, 6], [0, 1, 7], [4, 5, 8]] 8 false = [[1], [0, 6], [4, 5], [4, 7], [5, 6]] := rfl
  have hn0_8 : isNormCNF [[1], [0, 6], [4, 5], [4, 7], [5, 6]] = true := rfl
  have hr1_8 : restrictCNF [[0, 6], [1, 8], [4, 7], [5, 6], [0, 1, 7], [4, 5, 8]] 8 true = [[0, 6], [4, 7], [5, 6], [0, 1, 7]] := rfl
  have hn1_8 : isNormCNF [[0, 6], [4, 7], [5, 6], [0, 1, 7]] = true := rfl
  cnf_first_gate (vs := [0, 1, 4, 5, 6, 7, 8]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Prism_243) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Prism_243) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Prism_250) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Prism_250)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_243) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_243) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_250) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_250)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_243) (fg_km1_d2 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_243) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_250) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_250)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_243) (fg_km1_d2 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_243) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_250) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_250)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_243) (fg_km1_d2 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_243) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_250) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_250)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_243) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_243) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_250) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_250)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_157) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_157) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_251) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_251)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_157) (fg_km1_d2 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_157) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_251) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_251)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_157) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_157) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_251) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_251)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_157) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_157) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_251) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_251)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_157) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_157) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_251) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_251)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_253) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_253) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_254) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_254)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_253) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_253) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_254) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_254)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_253) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_253) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_254) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_254)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_253) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_253) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_254) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_254)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_256) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_256) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_265) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_265)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_256) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_256) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_265) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_265)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_256) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_256) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_265) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_265)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_267) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_268) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_269) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_269)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_271) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_272) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_269) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_269)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_267) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_267) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_268) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_268)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_Prism_274 : FcLB (evalCNF [[1, 8], [3, 7], [5, 8], [3, 5, 6]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Prism_275 : FcLB (evalCNF [[8], [0, 6], [0, 7], [3, 7], [3, 5, 6]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_134

theorem s_COVER_Prism_276 : FcLB (evalCNF [[0, 6], [5, 8], [3, 5, 6]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Prism_277 : FcLB (evalCNF [[0], [5, 8]]) 2 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_68

theorem s_COVER_Prism_278 : FcLB (evalCNF [[0, 6], [5, 8]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_277

theorem s_COVER_Prism_279 : FcLB (evalCNF [[3], [0, 6], [5, 8]]) 4 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_278

theorem s_COVER_Prism_280 : FcLB (evalCNF [[0, 6], [3, 7], [5, 8], [3, 5, 6]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 7) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Prism_65 s_COVER_Prism_276 s_COVER_Prism_71 s_COVER_Prism_279 s_COVER_Prism_76

theorem s_COVER_Prism_281 : FcLB (evalCNF [[0, 6], [1, 8], [5, 8], [0, 1, 7]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Prism_282 : FcLB (evalCNF [[0, 6], [3, 6], [3, 7], [0, 1, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Prism_283 : FcLB (evalCNF [[8], [0, 6], [3, 6], [3, 7], [0, 1, 7]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_282

theorem s_COVER_Prism_284 : FcLB (evalCNF [[1, 8], [3, 7], [0, 1, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Prism_285 : FcLB (evalCNF [[3], [1, 8]]) 2 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_246

theorem s_COVER_Prism_286 : FcLB (evalCNF [[1, 8], [3, 7]]) 3 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_285

theorem s_COVER_Prism_287 : FcLB (evalCNF [[0], [1, 8], [3, 7]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_286

theorem s_COVER_Prism_288 : FcLB (evalCNF [[0, 6], [1, 8], [3, 7], [0, 1, 7]]) 7 :=
  cnf_f1_pair_cc (v1 := 3) (v2 := 6) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Prism_257 s_COVER_Prism_284 s_COVER_Prism_261 s_COVER_Prism_287 s_COVER_Prism_264

theorem s_COVER_Prism_289 : FcLB (evalCNF [[1, 8], [3, 5], [3, 7], [5, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Prism_290 : FcLB (evalCNF [[0], [1, 8], [3, 5], [3, 7], [5, 8]]) 6 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_289

theorem s_COVER_Prism_291 : FcLB (evalCNF [[1, 8], [3, 7], [5, 8], [0, 1, 7]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Prism_292 : FcLB (evalCNF [[0, 1], [0, 6], [1, 8], [5, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Prism_293 : FcLB (evalCNF [[3], [0, 1], [0, 6], [1, 8], [5, 8]]) 6 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_292

theorem s_COVER_Prism_294 : FcLB (evalCNF [[0, 6], [1, 8], [5, 8], [3, 5, 6]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Prism_295 : FcLB (evalCNF [[0, 6], [1, 8], [3, 7], [5, 8], [0, 1, 7], [3, 5, 6]]) 9 :=
  have hn : isNormCNF [[0, 6], [1, 8], [3, 7], [5, 8], [0, 1, 7], [3, 5, 6]] = true := rfl
  have hr0_0 : restrictCNF [[0, 6], [1, 8], [3, 7], [5, 8], [0, 1, 7], [3, 5, 6]] 0 false = [[6], [1, 7], [1, 8], [3, 7], [5, 8]] := rfl
  have hr1_0 : restrictCNF [[0, 6], [1, 8], [3, 7], [5, 8], [0, 1, 7], [3, 5, 6]] 0 true = [[1, 8], [3, 7], [5, 8], [3, 5, 6]] := rfl
  have hr0_1 : restrictCNF [[0, 6], [1, 8], [3, 7], [5, 8], [0, 1, 7], [3, 5, 6]] 1 false = [[8], [0, 6], [0, 7], [3, 7], [3, 5, 6]] := rfl
  have hn0_1 : isNormCNF [[8], [0, 6], [0, 7], [3, 7], [3, 5, 6]] = true := rfl
  have hr1_1 : restrictCNF [[0, 6], [1, 8], [3, 7], [5, 8], [0, 1, 7], [3, 5, 6]] 1 true = [[0, 6], [3, 7], [5, 8], [3, 5, 6]] := rfl
  have hn1_1 : isNormCNF [[0, 6], [3, 7], [5, 8], [3, 5, 6]] = true := rfl
  have hr0_3 : restrictCNF [[0, 6], [1, 8], [3, 7], [5, 8], [0, 1, 7], [3, 5, 6]] 3 false = [[7], [0, 6], [1, 8], [5, 6], [5, 8]] := rfl
  have hn0_3 : isNormCNF [[7], [0, 6], [1, 8], [5, 6], [5, 8]] = true := rfl
  have hr1_3 : restrictCNF [[0, 6], [1, 8], [3, 7], [5, 8], [0, 1, 7], [3, 5, 6]] 3 true = [[0, 6], [1, 8], [5, 8], [0, 1, 7]] := rfl
  have hn1_3 : isNormCNF [[0, 6], [1, 8], [5, 8], [0, 1, 7]] = true := rfl
  have hr0_5 : restrictCNF [[0, 6], [1, 8], [3, 7], [5, 8], [0, 1, 7], [3, 5, 6]] 5 false = [[8], [0, 6], [3, 6], [3, 7], [0, 1, 7]] := rfl
  have hn0_5 : isNormCNF [[8], [0, 6], [3, 6], [3, 7], [0, 1, 7]] = true := rfl
  have hr1_5 : restrictCNF [[0, 6], [1, 8], [3, 7], [5, 8], [0, 1, 7], [3, 5, 6]] 5 true = [[0, 6], [1, 8], [3, 7], [0, 1, 7]] := rfl
  have hn1_5 : isNormCNF [[0, 6], [1, 8], [3, 7], [0, 1, 7]] = true := rfl
  have hr0_6 : restrictCNF [[0, 6], [1, 8], [3, 7], [5, 8], [0, 1, 7], [3, 5, 6]] 6 false = [[0], [1, 8], [3, 5], [3, 7], [5, 8]] := rfl
  have hn0_6 : isNormCNF [[0], [1, 8], [3, 5], [3, 7], [5, 8]] = true := rfl
  have hr1_6 : restrictCNF [[0, 6], [1, 8], [3, 7], [5, 8], [0, 1, 7], [3, 5, 6]] 6 true = [[1, 8], [3, 7], [5, 8], [0, 1, 7]] := rfl
  have hn1_6 : isNormCNF [[1, 8], [3, 7], [5, 8], [0, 1, 7]] = true := rfl
  have hr0_7 : restrictCNF [[0, 6], [1, 8], [3, 7], [5, 8], [0, 1, 7], [3, 5, 6]] 7 false = [[3], [0, 1], [0, 6], [1, 8], [5, 8]] := rfl
  have hn0_7 : isNormCNF [[3], [0, 1], [0, 6], [1, 8], [5, 8]] = true := rfl
  have hr1_7 : restrictCNF [[0, 6], [1, 8], [3, 7], [5, 8], [0, 1, 7], [3, 5, 6]] 7 true = [[0, 6], [1, 8], [5, 8], [3, 5, 6]] := rfl
  have hn1_7 : isNormCNF [[0, 6], [1, 8], [5, 8], [3, 5, 6]] = true := rfl
  have hr0_8 : restrictCNF [[0, 6], [1, 8], [3, 7], [5, 8], [0, 1, 7], [3, 5, 6]] 8 false = [[1], [5], [0, 6], [3, 7]] := rfl
  have hn0_8 : isNormCNF [[1], [5], [0, 6], [3, 7]] = true := rfl
  have hr1_8 : restrictCNF [[0, 6], [1, 8], [3, 7], [5, 8], [0, 1, 7], [3, 5, 6]] 8 true = [[0, 6], [3, 7], [0, 1, 7], [3, 5, 6]] := rfl
  have hn1_8 : isNormCNF [[0, 6], [3, 7], [0, 1, 7], [3, 5, 6]] = true := rfl
  cnf_first_gate (vs := [0, 1, 3, 5, 6, 7, 8]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Prism_79) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Prism_79) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Prism_274) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Prism_274)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_79) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_79) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_274) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_274)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_79) (fg_km1_d2 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_79) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_274) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_274)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_79) (fg_km1_d2 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_79) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_274) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_274)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_79) (fg_km1_d2 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_79) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_274) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_274)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_79) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_79) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_274) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_274)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_275) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_275) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_280) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_280)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_275) (fg_km1_d2 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_275) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_280) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_280)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_275) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_275) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_280) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_280)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_275) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_275) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_280) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_280)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_275) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_275) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_280) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_280)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_253) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_253) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_281) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_281)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_253) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_253) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_281) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_281)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_253) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_253) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_281) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_281)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_253) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_253) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_281) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_281)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_283) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_283) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_288) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_288)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_283) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_283) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_288) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_288)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_283) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_283) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_288) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_288)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_290) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_290) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_291) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_291)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_290) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_290) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_291) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_291)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_293) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_293) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_294) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_294)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_Prism_296 : FcLB (evalCNF [[3, 4], [4, 8]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Prism_297 : FcLB (evalCNF [[6], [3, 4], [4, 8]]) 3 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_296

theorem s_COVER_Prism_298 : FcLB (evalCNF [[1], [6], [3, 4], [4, 8]]) 4 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_297

theorem s_COVER_Prism_299 : FcLB (evalCNF [[1, 8], [3, 4], [3, 6], [4, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Prism_300 : FcLB (evalCNF [[0, 6], [3, 4], [3, 6], [4, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Prism_301 : FcLB (evalCNF [[0, 1], [0, 6], [1, 8], [4, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Prism_302 : FcLB (evalCNF [[0, 1], [0, 6], [1, 8], [3, 6]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Prism_303 : FcLB (evalCNF [[0, 1], [1, 8], [3, 4], [4, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Prism_304 : FcLB (evalCNF [[0, 1], [0, 6], [3, 4], [3, 6]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Prism_305 : FcLB (evalCNF [[3, 4], [3, 6]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Prism_306 : FcLB (evalCNF [[8], [3, 4], [3, 6]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_305

theorem s_COVER_Prism_307 : FcLB (evalCNF [[0], [8], [3, 4], [3, 6]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_306

theorem s_COVER_Prism_308 : FcLB (evalCNF [[0, 1], [1, 8]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Prism_309 : FcLB (evalCNF [[6], [0, 1], [1, 8]]) 3 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_308

theorem s_COVER_Prism_310 : FcLB (evalCNF [[4], [6], [0, 1], [1, 8]]) 4 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_309

theorem s_COVER_Prism_311 : FcLB (evalCNF [[0, 1], [0, 6]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Prism_312 : FcLB (evalCNF [[8], [0, 1], [0, 6]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_311

theorem s_COVER_Prism_313 : FcLB (evalCNF [[3], [8], [0, 1], [0, 6]]) 4 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_312

theorem s_COVER_Prism_314 : FcLB (evalCNF [[1, 8], [4, 8]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Prism_315 : FcLB (evalCNF [[3], [1, 8], [4, 8]]) 3 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_314

theorem s_COVER_Prism_316 : FcLB (evalCNF [[0], [3], [1, 8], [4, 8]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_315

theorem s_COVER_Prism_317 : FcLB (evalCNF [[0, 1], [0, 6], [1, 8], [3, 4], [3, 6], [4, 8]]) 8 :=
  have hn : isNormCNF [[0, 1], [0, 6], [1, 8], [3, 4], [3, 6], [4, 8]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [0, 6], [1, 8], [3, 4], [3, 6], [4, 8]] 0 false = [[1], [6], [3, 4], [4, 8]] := rfl
  have hn0_0 : isNormCNF [[1], [6], [3, 4], [4, 8]] = true := rfl
  have hr1_0 : restrictCNF [[0, 1], [0, 6], [1, 8], [3, 4], [3, 6], [4, 8]] 0 true = [[1, 8], [3, 4], [3, 6], [4, 8]] := rfl
  have hr0_1 : restrictCNF [[0, 1], [0, 6], [1, 8], [3, 4], [3, 6], [4, 8]] 1 false = [[0], [8], [3, 4], [3, 6]] := rfl
  have hn0_1 : isNormCNF [[0], [8], [3, 4], [3, 6]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [0, 6], [1, 8], [3, 4], [3, 6], [4, 8]] 1 true = [[0, 6], [3, 4], [3, 6], [4, 8]] := rfl
  have hn1_1 : isNormCNF [[0, 6], [3, 4], [3, 6], [4, 8]] = true := rfl
  have hr0_3 : restrictCNF [[0, 1], [0, 6], [1, 8], [3, 4], [3, 6], [4, 8]] 3 false = [[4], [6], [0, 1], [1, 8]] := rfl
  have hn0_3 : isNormCNF [[4], [6], [0, 1], [1, 8]] = true := rfl
  have hr1_3 : restrictCNF [[0, 1], [0, 6], [1, 8], [3, 4], [3, 6], [4, 8]] 3 true = [[0, 1], [0, 6], [1, 8], [4, 8]] := rfl
  have hn1_3 : isNormCNF [[0, 1], [0, 6], [1, 8], [4, 8]] = true := rfl
  have hr0_4 : restrictCNF [[0, 1], [0, 6], [1, 8], [3, 4], [3, 6], [4, 8]] 4 false = [[3], [8], [0, 1], [0, 6]] := rfl
  have hn0_4 : isNormCNF [[3], [8], [0, 1], [0, 6]] = true := rfl
  have hr1_4 : restrictCNF [[0, 1], [0, 6], [1, 8], [3, 4], [3, 6], [4, 8]] 4 true = [[0, 1], [0, 6], [1, 8], [3, 6]] := rfl
  have hn1_4 : isNormCNF [[0, 1], [0, 6], [1, 8], [3, 6]] = true := rfl
  have hr0_6 : restrictCNF [[0, 1], [0, 6], [1, 8], [3, 4], [3, 6], [4, 8]] 6 false = [[0], [3], [1, 8], [4, 8]] := rfl
  have hn0_6 : isNormCNF [[0], [3], [1, 8], [4, 8]] = true := rfl
  have hr1_6 : restrictCNF [[0, 1], [0, 6], [1, 8], [3, 4], [3, 6], [4, 8]] 6 true = [[0, 1], [1, 8], [3, 4], [4, 8]] := rfl
  have hn1_6 : isNormCNF [[0, 1], [1, 8], [3, 4], [4, 8]] = true := rfl
  have hr0_8 : restrictCNF [[0, 1], [0, 6], [1, 8], [3, 4], [3, 6], [4, 8]] 8 false = [[1], [4], [0, 6], [3, 6]] := rfl
  have hn0_8 : isNormCNF [[1], [4], [0, 6], [3, 6]] = true := rfl
  have hr1_8 : restrictCNF [[0, 1], [0, 6], [1, 8], [3, 4], [3, 6], [4, 8]] 8 true = [[0, 1], [0, 6], [3, 4], [3, 6]] := rfl
  have hn1_8 : isNormCNF [[0, 1], [0, 6], [3, 4], [3, 6]] = true := rfl
  cnf_first_gate (vs := [0, 1, 3, 4, 6, 8]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_1 hr0_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Prism_298 rfl (le_of_ble rfl) s_COVER_Prism_299) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Prism_300) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Prism_299) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Prism_299)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_298 rfl (le_of_ble rfl) s_COVER_Prism_299) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_301) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_299) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_299)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_298 rfl (le_of_ble rfl) s_COVER_Prism_299) (fg_km2_d2 hn hn0_0 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_302) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_299) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_299)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_298 rfl (le_of_ble rfl) s_COVER_Prism_299) (fg_km2_d2 hn hn0_0 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_303) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_299) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_299)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_298 rfl (le_of_ble rfl) s_COVER_Prism_299) (fg_km2_d2 hn hn0_0 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_304) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_299) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_299)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_307 rfl (le_of_ble rfl) s_COVER_Prism_300) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_301) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_300) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_300)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_307 rfl (le_of_ble rfl) s_COVER_Prism_300) (fg_km2_d2 hn hn0_1 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_302) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_300) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_300)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_307 rfl (le_of_ble rfl) s_COVER_Prism_300) (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_303) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_300) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_300)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_307 rfl (le_of_ble rfl) s_COVER_Prism_300) (fg_km2_d2 hn hn0_1 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_304) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_300) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_300)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_310 rfl (le_of_ble rfl) s_COVER_Prism_301) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_302) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_301) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_301)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_310 rfl (le_of_ble rfl) s_COVER_Prism_301) (fg_km2_d2 hn hn0_3 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_303) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_301) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_301)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_310 rfl (le_of_ble rfl) s_COVER_Prism_301) (fg_km2_d2 hn hn0_3 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_304) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_301) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_301)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_313 rfl (le_of_ble rfl) s_COVER_Prism_302) (fg_km2_d2 hn hn0_4 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_303) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_302) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_302)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_313 rfl (le_of_ble rfl) s_COVER_Prism_302) (fg_km2_d2 hn hn0_4 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_304) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_302) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_302)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_316 rfl (le_of_ble rfl) s_COVER_Prism_303) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_304) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_303) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_303)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_COVER_Prism_318 : FcLB (evalCNF [[0, 6], [1, 8], [3, 6], [4, 8], [0, 1, 7], [3, 4, 7]]) 9 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_317

theorem s_COVER_Prism_319 : FcLB (evalCNF [[0, 6], [1, 8], [0, 1, 7], [3, 4, 7]]) 8 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_288

theorem s_COVER_Prism_320 : FcLB (evalCNF [[1, 8], [3, 5], [3, 4, 7], [4, 5, 8]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_15

theorem s_COVER_Prism_321 : FcLB (evalCNF [[0], [1, 8], [3, 5], [3, 4, 7], [4, 5, 8]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_320

theorem s_COVER_Prism_322 : FcLB (evalCNF [[1, 8], [0, 1, 7], [3, 4, 7], [4, 5, 8]]) 8 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_21

theorem s_COVER_Prism_323 : FcLB (evalCNF [[0, 1], [0, 6], [1, 8], [3, 4], [3, 5, 6], [4, 5, 8]]) 9 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_317

theorem s_COVER_Prism_324 : FcLB (evalCNF [[0, 6], [4, 5], [3, 4, 7], [3, 5, 6]]) 7 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_236

theorem s_COVER_Prism_325 : FcLB (evalCNF [[1], [0, 6], [4, 5], [3, 4, 7], [3, 5, 6]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_324

theorem s_COVER_Prism_326 : FcLB (evalCNF [[0, 6], [0, 1, 7], [3, 4, 7], [3, 5, 6]]) 8 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_137

theorem s_COVER_Prism_327 : FcLB (evalCNF [[0, 6], [1, 8], [0, 1, 7], [3, 4, 7], [3, 5, 6], [4, 5, 8]]) 11 :=
  have hn : isNormCNF [[0, 6], [1, 8], [0, 1, 7], [3, 4, 7], [3, 5, 6], [4, 5, 8]] = true := rfl
  have hr0_0 : restrictCNF [[0, 6], [1, 8], [0, 1, 7], [3, 4, 7], [3, 5, 6], [4, 5, 8]] 0 false = [[6], [1, 7], [1, 8], [3, 4, 7], [4, 5, 8]] := rfl
  have hr1_0 : restrictCNF [[0, 6], [1, 8], [0, 1, 7], [3, 4, 7], [3, 5, 6], [4, 5, 8]] 0 true = [[1, 8], [3, 4, 7], [3, 5, 6], [4, 5, 8]] := rfl
  have hr0_1 : restrictCNF [[0, 6], [1, 8], [0, 1, 7], [3, 4, 7], [3, 5, 6], [4, 5, 8]] 1 false = [[8], [0, 6], [0, 7], [3, 4, 7], [3, 5, 6]] := rfl
  have hn0_1 : isNormCNF [[8], [0, 6], [0, 7], [3, 4, 7], [3, 5, 6]] = true := rfl
  have hr1_1 : restrictCNF [[0, 6], [1, 8], [0, 1, 7], [3, 4, 7], [3, 5, 6], [4, 5, 8]] 1 true = [[0, 6], [3, 4, 7], [3, 5, 6], [4, 5, 8]] := rfl
  have hn1_1 : isNormCNF [[0, 6], [3, 4, 7], [3, 5, 6], [4, 5, 8]] = true := rfl
  have hr0_3 : restrictCNF [[0, 6], [1, 8], [0, 1, 7], [3, 4, 7], [3, 5, 6], [4, 5, 8]] 3 false = [[0, 6], [1, 8], [4, 7], [5, 6], [0, 1, 7], [4, 5, 8]] := rfl
  have hn0_3 : isNormCNF [[0, 6], [1, 8], [4, 7], [5, 6], [0, 1, 7], [4, 5, 8]] = true := rfl
  have hr1_3 : restrictCNF [[0, 6], [1, 8], [0, 1, 7], [3, 4, 7], [3, 5, 6], [4, 5, 8]] 3 true = [[0, 6], [1, 8], [0, 1, 7], [4, 5, 8]] := rfl
  have hn1_3 : isNormCNF [[0, 6], [1, 8], [0, 1, 7], [4, 5, 8]] = true := rfl
  have hr0_4 : restrictCNF [[0, 6], [1, 8], [0, 1, 7], [3, 4, 7], [3, 5, 6], [4, 5, 8]] 4 false = [[0, 6], [1, 8], [3, 7], [5, 8], [0, 1, 7], [3, 5, 6]] := rfl
  have hn0_4 : isNormCNF [[0, 6], [1, 8], [3, 7], [5, 8], [0, 1, 7], [3, 5, 6]] = true := rfl
  have hr1_4 : restrictCNF [[0, 6], [1, 8], [0, 1, 7], [3, 4, 7], [3, 5, 6], [4, 5, 8]] 4 true = [[0, 6], [1, 8], [0, 1, 7], [3, 5, 6]] := rfl
  have hn1_4 : isNormCNF [[0, 6], [1, 8], [0, 1, 7], [3, 5, 6]] = true := rfl
  have hr0_5 : restrictCNF [[0, 6], [1, 8], [0, 1, 7], [3, 4, 7], [3, 5, 6], [4, 5, 8]] 5 false = [[0, 6], [1, 8], [3, 6], [4, 8], [0, 1, 7], [3, 4, 7]] := rfl
  have hn0_5 : isNormCNF [[0, 6], [1, 8], [3, 6], [4, 8], [0, 1, 7], [3, 4, 7]] = true := rfl
  have hr1_5 : restrictCNF [[0, 6], [1, 8], [0, 1, 7], [3, 4, 7], [3, 5, 6], [4, 5, 8]] 5 true = [[0, 6], [1, 8], [0, 1, 7], [3, 4, 7]] := rfl
  have hn1_5 : isNormCNF [[0, 6], [1, 8], [0, 1, 7], [3, 4, 7]] = true := rfl
  have hr0_6 : restrictCNF [[0, 6], [1, 8], [0, 1, 7], [3, 4, 7], [3, 5, 6], [4, 5, 8]] 6 false = [[0], [1, 8], [3, 5], [3, 4, 7], [4, 5, 8]] := rfl
  have hn0_6 : isNormCNF [[0], [1, 8], [3, 5], [3, 4, 7], [4, 5, 8]] = true := rfl
  have hr1_6 : restrictCNF [[0, 6], [1, 8], [0, 1, 7], [3, 4, 7], [3, 5, 6], [4, 5, 8]] 6 true = [[1, 8], [0, 1, 7], [3, 4, 7], [4, 5, 8]] := rfl
  have hn1_6 : isNormCNF [[1, 8], [0, 1, 7], [3, 4, 7], [4, 5, 8]] = true := rfl
  have hr0_7 : restrictCNF [[0, 6], [1, 8], [0, 1, 7], [3, 4, 7], [3, 5, 6], [4, 5, 8]] 7 false = [[0, 1], [0, 6], [1, 8], [3, 4], [3, 5, 6], [4, 5, 8]] := rfl
  have hn0_7 : isNormCNF [[0, 1], [0, 6], [1, 8], [3, 4], [3, 5, 6], [4, 5, 8]] = true := rfl
  have hr1_7 : restrictCNF [[0, 6], [1, 8], [0, 1, 7], [3, 4, 7], [3, 5, 6], [4, 5, 8]] 7 true = [[0, 6], [1, 8], [3, 5, 6], [4, 5, 8]] := rfl
  have hn1_7 : isNormCNF [[0, 6], [1, 8], [3, 5, 6], [4, 5, 8]] = true := rfl
  have hr0_8 : restrictCNF [[0, 6], [1, 8], [0, 1, 7], [3, 4, 7], [3, 5, 6], [4, 5, 8]] 8 false = [[1], [0, 6], [4, 5], [3, 4, 7], [3, 5, 6]] := rfl
  have hn0_8 : isNormCNF [[1], [0, 6], [4, 5], [3, 4, 7], [3, 5, 6]] = true := rfl
  have hr1_8 : restrictCNF [[0, 6], [1, 8], [0, 1, 7], [3, 4, 7], [3, 5, 6], [4, 5, 8]] 8 true = [[0, 6], [0, 1, 7], [3, 4, 7], [3, 5, 6]] := rfl
  have hn1_8 : isNormCNF [[0, 6], [0, 1, 7], [3, 4, 7], [3, 5, 6]] = true := rfl
  cnf_first_gate (vs := [0, 1, 3, 4, 5, 6, 7, 8]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Prism_22) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Prism_22) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Prism_241) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Prism_241)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_22) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_22) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_241) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_241)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_22) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_22) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_241) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_241)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_22) (fg_km1_d2 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_22) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_241) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_241)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_22) (fg_km1_d2 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_22) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_241) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_241)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_22) (fg_km1_d2 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_22) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_241) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_241)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_22) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_22) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_241) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_241)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_138) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_138) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_242) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_242)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_138) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_138) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_242) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_242)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_138) (fg_km1_d2 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_138) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_242) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_242)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_138) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_138) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_242) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_242)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_138) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_138) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_242) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_242)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_138) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_138) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_242) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_242)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_273) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_273) (fg_km2_d2 hn hn1_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_295) (fg_km3 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_273)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_273) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_273) (fg_km2_d2 hn hn1_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_318) (fg_km2_d2 hn hn1_3 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_319)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_273) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_273) (fg_km2_d2 hn hn1_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_321) (fg_km2_d2 hn hn1_3 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_322)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_273) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_273) (fg_km2_d2 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_323) (fg_km3 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_273)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_273) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_273) (fg_km2_d2 hn hn1_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_325) (fg_km2_d2 hn hn1_3 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_326)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_295) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_295) (fg_km2_d2 hn hn1_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_318) (fg_km2_d2 hn hn1_4 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_319)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_295) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_295) (fg_km2_d2 hn hn1_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_321) (fg_km2_d2 hn hn1_4 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_322)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_295) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_295) (fg_km2_d2 hn hn1_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_323) (fg_km3 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_295)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_295) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_295) (fg_km2_d2 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_325) (fg_km2_d2 hn hn1_4 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_326)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_318) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_318) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_319) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_319)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_318) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_318) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_319) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_319)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_318) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_318) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_319) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_319)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_321) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_321) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_322) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_322)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_321) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_321) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_322) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_322)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_323) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_323) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_325) (fg_km2_d2 hn hn1_7 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_326)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_Prism_328 : FcLB (evalCNF [[4, 7], [5, 6], [1, 2, 8], [4, 5, 8]]) 8 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_250

theorem s_COVER_Prism_329 : FcLB (evalCNF [[1, 8], [5, 6], [5, 8]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Prism_330 : FcLB (evalCNF [[5, 6], [5, 8], [1, 2, 8]]) 5 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_329

theorem s_COVER_Prism_331 : FcLB (evalCNF [[5, 6], [5, 8], [0, 2, 6], [1, 2, 8]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Prism_81 s_COVER_Prism_330

theorem s_COVER_Prism_332 : FcLB (evalCNF [[7], [5, 6], [5, 8], [0, 2, 6], [1, 2, 8]]) 8 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_331

theorem s_COVER_Prism_333 : FcLB (evalCNF [[5, 6], [0, 1, 7], [0, 2, 6], [1, 2, 8]]) 8 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_171

theorem s_COVER_Prism_334 : FcLB (evalCNF [[1, 8], [4, 7], [4, 8]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Prism_335 : FcLB (evalCNF [[4, 7], [4, 8], [1, 2, 8]]) 5 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_334

theorem s_COVER_Prism_336 : FcLB (evalCNF [[4, 7], [4, 8], [0, 1, 7], [1, 2, 8]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Prism_113 s_COVER_Prism_335

theorem s_COVER_Prism_337 : FcLB (evalCNF [[6], [4, 7], [4, 8], [0, 1, 7], [1, 2, 8]]) 8 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_336

theorem s_COVER_Prism_338 : FcLB (evalCNF [[4, 7], [0, 1, 7], [0, 2, 6], [1, 2, 8]]) 8 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_265

theorem s_COVER_Prism_339 : FcLB (evalCNF [[2]]) 0 :=
  cnf_triv [[2]]

theorem s_COVER_Prism_340 : FcLB (evalCNF [[1], [2]]) 1 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_339

theorem s_COVER_Prism_341 : FcLB (evalCNF [[1]]) 0 :=
  cnf_triv [[1]]

theorem s_COVER_Prism_342 : FcLB (evalCNF [[1, 2]]) 1 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_341

theorem s_COVER_Prism_343 : FcLB (evalCNF [[2]]) 0 :=
  cnf_triv [[2]]

theorem s_COVER_Prism_344 : FcLB (evalCNF [[0], [2]]) 1 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_343

theorem s_COVER_Prism_345 : FcLB (evalCNF [[0]]) 0 :=
  cnf_triv [[0]]

theorem s_COVER_Prism_346 : FcLB (evalCNF [[0, 2]]) 1 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_345

theorem s_COVER_Prism_347 : FcLB (evalCNF [[0, 1], [0, 2], [1, 2]]) 4 :=
  have hn : isNormCNF [[0, 1], [0, 2], [1, 2]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [0, 2], [1, 2]] 0 false = [[1], [2]] := rfl
  have hr1_0 : restrictCNF [[0, 1], [0, 2], [1, 2]] 0 true = [[1, 2]] := rfl
  have hr0_1 : restrictCNF [[0, 1], [0, 2], [1, 2]] 1 false = [[0], [2]] := rfl
  have hn0_1 : isNormCNF [[0], [2]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [0, 2], [1, 2]] 1 true = [[0, 2]] := rfl
  have hn1_1 : isNormCNF [[0, 2]] = true := rfl
  have hr0_2 : restrictCNF [[0, 1], [0, 2], [1, 2]] 2 false = [[0], [1]] := rfl
  have hn0_2 : isNormCNF [[0], [1]] = true := rfl
  have hr1_2 : restrictCNF [[0, 1], [0, 2], [1, 2]] 2 true = [[0, 1]] := rfl
  have hn1_2 : isNormCNF [[0, 1]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Prism_340) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Prism_340) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Prism_342) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Prism_342)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Prism_340) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Prism_340) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Prism_342) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Prism_342)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Prism_344) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Prism_344) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Prism_346) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Prism_346)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩

theorem s_COVER_Prism_348 : FcLB (evalCNF [[0, 1], [0, 2], [1, 2, 8]]) 5 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_347

theorem s_COVER_Prism_349 : FcLB (evalCNF [[0, 2], [0, 1, 7], [1, 2, 8]]) 6 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_348

theorem s_COVER_Prism_350 : FcLB (evalCNF [[0, 2], [4, 7], [0, 1, 7], [1, 2, 8]]) 7 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_349

theorem s_COVER_Prism_351 : FcLB (evalCNF [[5], [0, 2], [4, 7], [0, 1, 7], [1, 2, 8]]) 8 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_350

theorem s_COVER_Prism_352 : FcLB (evalCNF [[1, 7], [4, 5], [4, 7]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Prism_353 : FcLB (evalCNF [[1, 7], [4, 7], [4, 5, 8]]) 5 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_352

theorem s_COVER_Prism_354 : FcLB (evalCNF [[1, 7], [4, 7], [1, 2, 8], [4, 5, 8]]) 7 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Prism_18 s_COVER_Prism_353

theorem s_COVER_Prism_355 : FcLB (evalCNF [[4, 7], [0, 1, 7], [1, 2, 8], [4, 5, 8]]) 8 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_354

theorem s_COVER_Prism_356 : FcLB (evalCNF [[0, 1], [0, 2, 6], [1, 2, 8]]) 6 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_348

theorem s_COVER_Prism_357 : FcLB (evalCNF [[0, 1], [5, 6], [0, 2, 6], [1, 2, 8]]) 7 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_356

theorem s_COVER_Prism_358 : FcLB (evalCNF [[4], [0, 1], [5, 6], [0, 2, 6], [1, 2, 8]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_357

theorem s_COVER_Prism_359 : FcLB (evalCNF [[2, 6], [4, 5], [5, 6]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Prism_360 : FcLB (evalCNF [[2, 6], [5, 6], [4, 5, 8]]) 5 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_359

theorem s_COVER_Prism_361 : FcLB (evalCNF [[2, 6], [5, 6], [1, 2, 8], [4, 5, 8]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Prism_0 s_COVER_Prism_360

theorem s_COVER_Prism_362 : FcLB (evalCNF [[5, 6], [0, 2, 6], [1, 2, 8], [4, 5, 8]]) 8 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_361

theorem s_COVER_Prism_363 : FcLB (evalCNF [[1, 2], [4, 5], [4, 7], [5, 6], [0, 1, 7], [0, 2, 6]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_45

theorem s_COVER_Prism_364 : FcLB (evalCNF [[4, 7], [5, 6], [0, 1, 7], [0, 2, 6], [1, 2, 8], [4, 5, 8]]) 11 :=
  have hn : isNormCNF [[4, 7], [5, 6], [0, 1, 7], [0, 2, 6], [1, 2, 8], [4, 5, 8]] = true := rfl
  have hr0_0 : restrictCNF [[4, 7], [5, 6], [0, 1, 7], [0, 2, 6], [1, 2, 8], [4, 5, 8]] 0 false = [[1, 7], [2, 6], [4, 7], [5, 6], [1, 2, 8], [4, 5, 8]] := rfl
  have hr1_0 : restrictCNF [[4, 7], [5, 6], [0, 1, 7], [0, 2, 6], [1, 2, 8], [4, 5, 8]] 0 true = [[4, 7], [5, 6], [1, 2, 8], [4, 5, 8]] := rfl
  have hr0_1 : restrictCNF [[4, 7], [5, 6], [0, 1, 7], [0, 2, 6], [1, 2, 8], [4, 5, 8]] 1 false = [[0, 7], [2, 8], [4, 7], [5, 6], [0, 2, 6], [4, 5, 8]] := rfl
  have hn0_1 : isNormCNF [[0, 7], [2, 8], [4, 7], [5, 6], [0, 2, 6], [4, 5, 8]] = true := rfl
  have hr1_1 : restrictCNF [[4, 7], [5, 6], [0, 1, 7], [0, 2, 6], [1, 2, 8], [4, 5, 8]] 1 true = [[4, 7], [5, 6], [0, 2, 6], [4, 5, 8]] := rfl
  have hn1_1 : isNormCNF [[4, 7], [5, 6], [0, 2, 6], [4, 5, 8]] = true := rfl
  have hr0_2 : restrictCNF [[4, 7], [5, 6], [0, 1, 7], [0, 2, 6], [1, 2, 8], [4, 5, 8]] 2 false = [[0, 6], [1, 8], [4, 7], [5, 6], [0, 1, 7], [4, 5, 8]] := rfl
  have hn0_2 : isNormCNF [[0, 6], [1, 8], [4, 7], [5, 6], [0, 1, 7], [4, 5, 8]] = true := rfl
  have hr1_2 : restrictCNF [[4, 7], [5, 6], [0, 1, 7], [0, 2, 6], [1, 2, 8], [4, 5, 8]] 2 true = [[4, 7], [5, 6], [0, 1, 7], [4, 5, 8]] := rfl
  have hn1_2 : isNormCNF [[4, 7], [5, 6], [0, 1, 7], [4, 5, 8]] = true := rfl
  have hr0_4 : restrictCNF [[4, 7], [5, 6], [0, 1, 7], [0, 2, 6], [1, 2, 8], [4, 5, 8]] 4 false = [[7], [5, 6], [5, 8], [0, 2, 6], [1, 2, 8]] := rfl
  have hn0_4 : isNormCNF [[7], [5, 6], [5, 8], [0, 2, 6], [1, 2, 8]] = true := rfl
  have hr1_4 : restrictCNF [[4, 7], [5, 6], [0, 1, 7], [0, 2, 6], [1, 2, 8], [4, 5, 8]] 4 true = [[5, 6], [0, 1, 7], [0, 2, 6], [1, 2, 8]] := rfl
  have hn1_4 : isNormCNF [[5, 6], [0, 1, 7], [0, 2, 6], [1, 2, 8]] = true := rfl
  have hr0_5 : restrictCNF [[4, 7], [5, 6], [0, 1, 7], [0, 2, 6], [1, 2, 8], [4, 5, 8]] 5 false = [[6], [4, 7], [4, 8], [0, 1, 7], [1, 2, 8]] := rfl
  have hn0_5 : isNormCNF [[6], [4, 7], [4, 8], [0, 1, 7], [1, 2, 8]] = true := rfl
  have hr1_5 : restrictCNF [[4, 7], [5, 6], [0, 1, 7], [0, 2, 6], [1, 2, 8], [4, 5, 8]] 5 true = [[4, 7], [0, 1, 7], [0, 2, 6], [1, 2, 8]] := rfl
  have hn1_5 : isNormCNF [[4, 7], [0, 1, 7], [0, 2, 6], [1, 2, 8]] = true := rfl
  have hr0_6 : restrictCNF [[4, 7], [5, 6], [0, 1, 7], [0, 2, 6], [1, 2, 8], [4, 5, 8]] 6 false = [[5], [0, 2], [4, 7], [0, 1, 7], [1, 2, 8]] := rfl
  have hn0_6 : isNormCNF [[5], [0, 2], [4, 7], [0, 1, 7], [1, 2, 8]] = true := rfl
  have hr1_6 : restrictCNF [[4, 7], [5, 6], [0, 1, 7], [0, 2, 6], [1, 2, 8], [4, 5, 8]] 6 true = [[4, 7], [0, 1, 7], [1, 2, 8], [4, 5, 8]] := rfl
  have hn1_6 : isNormCNF [[4, 7], [0, 1, 7], [1, 2, 8], [4, 5, 8]] = true := rfl
  have hr0_7 : restrictCNF [[4, 7], [5, 6], [0, 1, 7], [0, 2, 6], [1, 2, 8], [4, 5, 8]] 7 false = [[4], [0, 1], [5, 6], [0, 2, 6], [1, 2, 8]] := rfl
  have hn0_7 : isNormCNF [[4], [0, 1], [5, 6], [0, 2, 6], [1, 2, 8]] = true := rfl
  have hr1_7 : restrictCNF [[4, 7], [5, 6], [0, 1, 7], [0, 2, 6], [1, 2, 8], [4, 5, 8]] 7 true = [[5, 6], [0, 2, 6], [1, 2, 8], [4, 5, 8]] := rfl
  have hn1_7 : isNormCNF [[5, 6], [0, 2, 6], [1, 2, 8], [4, 5, 8]] = true := rfl
  have hr0_8 : restrictCNF [[4, 7], [5, 6], [0, 1, 7], [0, 2, 6], [1, 2, 8], [4, 5, 8]] 8 false = [[1, 2], [4, 5], [4, 7], [5, 6], [0, 1, 7], [0, 2, 6]] := rfl
  have hn0_8 : isNormCNF [[1, 2], [4, 5], [4, 7], [5, 6], [0, 1, 7], [0, 2, 6]] = true := rfl
  have hr1_8 : restrictCNF [[4, 7], [5, 6], [0, 1, 7], [0, 2, 6], [1, 2, 8], [4, 5, 8]] 8 true = [[4, 7], [5, 6], [0, 1, 7], [0, 2, 6]] := rfl
  have hn1_8 : isNormCNF [[4, 7], [5, 6], [0, 1, 7], [0, 2, 6]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 4, 5, 6, 7, 8]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Prism_46) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Prism_46) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Prism_328) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Prism_328)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Prism_46) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Prism_46) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Prism_328) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Prism_328)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_46) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_46) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_328) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_328)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_46) (fg_km1_d2 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_46) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_328) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_328)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_46) (fg_km1_d2 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_46) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_328) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_328)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_46) (fg_km1_d2 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_46) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_328) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_328)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_46) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_46) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_328) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_328)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Prism_183) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Prism_183) (fg_km2_d2 hn hn1_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Prism_273) (fg_km3 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Prism_183)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_183) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_183) (fg_km2_d2 hn hn1_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_332) (fg_km2_d2 hn hn1_1 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_333)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_183) (fg_km1_d2 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_183) (fg_km2_d2 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_337) (fg_km2_d2 hn hn1_1 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_338)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_183) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_183) (fg_km2_d2 hn hn1_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_351) (fg_km2_d2 hn hn1_1 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_355)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_183) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_183) (fg_km2_d2 hn hn1_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_358) (fg_km2_d2 hn hn1_1 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_362)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_183) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_183) (fg_km2_d2 hn hn1_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_363) (fg_km3 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_183)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_273) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_273) (fg_km2_d2 hn hn1_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_332) (fg_km2_d2 hn hn1_2 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_333)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_273) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_273) (fg_km2_d2 hn hn1_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_337) (fg_km2_d2 hn hn1_2 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_338)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_273) (fg_km1_d2 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_273) (fg_km2_d2 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_351) (fg_km2_d2 hn hn1_2 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_355)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_273) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_273) (fg_km2_d2 hn hn1_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_358) (fg_km2_d2 hn hn1_2 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_362)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_273) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_273) (fg_km2_d2 hn hn1_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_363) (fg_km3 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_273)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_332) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_332) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_333) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_333)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_332) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_332) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_333) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_333)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_332) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_332) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_333) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_333)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_332) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_332) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_333) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_333)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_337) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_337) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_338) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_338)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_337) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_337) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_338) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_338)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_337) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_337) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_338) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_338)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_351) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_351) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_355) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_355)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_351) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_351) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_355) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_355)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_358) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_358) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_362) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_362)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_Prism_365 : FcLB (evalCNF [[3, 7], [5, 8], [0, 2, 6], [3, 5, 6]]) 8 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_280

theorem s_COVER_Prism_366 : FcLB (evalCNF [[5, 8], [0, 1, 7], [0, 2, 6], [1, 2, 8]]) 8 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_87

theorem s_COVER_Prism_367 : FcLB (evalCNF [[0, 6], [3, 6], [3, 7]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Prism_368 : FcLB (evalCNF [[3, 6], [3, 7], [0, 2, 6]]) 5 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_367

theorem s_COVER_Prism_369 : FcLB (evalCNF [[3, 6], [3, 7], [0, 1, 7], [0, 2, 6]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Prism_222 s_COVER_Prism_368

theorem s_COVER_Prism_370 : FcLB (evalCNF [[8], [3, 6], [3, 7], [0, 1, 7], [0, 2, 6]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_369

theorem s_COVER_Prism_371 : FcLB (evalCNF [[3, 7], [0, 1, 7], [0, 2, 6], [1, 2, 8]]) 8 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_288

theorem s_COVER_Prism_372 : FcLB (evalCNF [[0, 2], [3, 5], [3, 7], [5, 8], [0, 1, 7], [1, 2, 8]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_205

theorem s_COVER_Prism_373 : FcLB (evalCNF [[0, 1], [5, 8], [0, 2, 6], [1, 2, 8]]) 7 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_356

theorem s_COVER_Prism_374 : FcLB (evalCNF [[3], [0, 1], [5, 8], [0, 2, 6], [1, 2, 8]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_373

theorem s_COVER_Prism_375 : FcLB (evalCNF [[5, 8], [0, 2, 6], [1, 2, 8], [3, 5, 6]]) 8 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_97

theorem s_COVER_Prism_376 : FcLB (evalCNF [[0, 2], [1, 2], [0, 1, 7]]) 5 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_347

theorem s_COVER_Prism_377 : FcLB (evalCNF [[1, 2], [0, 1, 7], [0, 2, 6]]) 6 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_376

theorem s_COVER_Prism_378 : FcLB (evalCNF [[1, 2], [3, 7], [0, 1, 7], [0, 2, 6]]) 7 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_377

theorem s_COVER_Prism_379 : FcLB (evalCNF [[5], [1, 2], [3, 7], [0, 1, 7], [0, 2, 6]]) 8 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_378

theorem s_COVER_Prism_380 : FcLB (evalCNF [[0, 7], [3, 5], [3, 7]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Prism_381 : FcLB (evalCNF [[0, 7], [3, 7], [3, 5, 6]]) 5 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_380

theorem s_COVER_Prism_382 : FcLB (evalCNF [[0, 7], [3, 7], [0, 2, 6], [3, 5, 6]]) 7 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Prism_134 s_COVER_Prism_381

theorem s_COVER_Prism_383 : FcLB (evalCNF [[3, 7], [0, 1, 7], [0, 2, 6], [3, 5, 6]]) 8 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_382

theorem s_COVER_Prism_384 : FcLB (evalCNF [[3, 7], [5, 8], [0, 1, 7], [0, 2, 6], [1, 2, 8], [3, 5, 6]]) 11 :=
  have hn : isNormCNF [[3, 7], [5, 8], [0, 1, 7], [0, 2, 6], [1, 2, 8], [3, 5, 6]] = true := rfl
  have hr0_0 : restrictCNF [[3, 7], [5, 8], [0, 1, 7], [0, 2, 6], [1, 2, 8], [3, 5, 6]] 0 false = [[1, 7], [2, 6], [3, 7], [5, 8], [1, 2, 8], [3, 5, 6]] := rfl
  have hr1_0 : restrictCNF [[3, 7], [5, 8], [0, 1, 7], [0, 2, 6], [1, 2, 8], [3, 5, 6]] 0 true = [[3, 7], [5, 8], [1, 2, 8], [3, 5, 6]] := rfl
  have hn1_0 : isNormCNF [[3, 7], [5, 8], [1, 2, 8], [3, 5, 6]] = true := rfl
  have hr0_1 : restrictCNF [[3, 7], [5, 8], [0, 1, 7], [0, 2, 6], [1, 2, 8], [3, 5, 6]] 1 false = [[0, 7], [2, 8], [3, 7], [5, 8], [0, 2, 6], [3, 5, 6]] := rfl
  have hn0_1 : isNormCNF [[0, 7], [2, 8], [3, 7], [5, 8], [0, 2, 6], [3, 5, 6]] = true := rfl
  have hr1_1 : restrictCNF [[3, 7], [5, 8], [0, 1, 7], [0, 2, 6], [1, 2, 8], [3, 5, 6]] 1 true = [[3, 7], [5, 8], [0, 2, 6], [3, 5, 6]] := rfl
  have hn1_1 : isNormCNF [[3, 7], [5, 8], [0, 2, 6], [3, 5, 6]] = true := rfl
  have hr0_2 : restrictCNF [[3, 7], [5, 8], [0, 1, 7], [0, 2, 6], [1, 2, 8], [3, 5, 6]] 2 false = [[0, 6], [1, 8], [3, 7], [5, 8], [0, 1, 7], [3, 5, 6]] := rfl
  have hn0_2 : isNormCNF [[0, 6], [1, 8], [3, 7], [5, 8], [0, 1, 7], [3, 5, 6]] = true := rfl
  have hr1_2 : restrictCNF [[3, 7], [5, 8], [0, 1, 7], [0, 2, 6], [1, 2, 8], [3, 5, 6]] 2 true = [[3, 7], [5, 8], [0, 1, 7], [3, 5, 6]] := rfl
  have hn1_2 : isNormCNF [[3, 7], [5, 8], [0, 1, 7], [3, 5, 6]] = true := rfl
  have hr0_3 : restrictCNF [[3, 7], [5, 8], [0, 1, 7], [0, 2, 6], [1, 2, 8], [3, 5, 6]] 3 false = [[7], [5, 6], [5, 8], [0, 2, 6], [1, 2, 8]] := rfl
  have hn0_3 : isNormCNF [[7], [5, 6], [5, 8], [0, 2, 6], [1, 2, 8]] = true := rfl
  have hr1_3 : restrictCNF [[3, 7], [5, 8], [0, 1, 7], [0, 2, 6], [1, 2, 8], [3, 5, 6]] 3 true = [[5, 8], [0, 1, 7], [0, 2, 6], [1, 2, 8]] := rfl
  have hn1_3 : isNormCNF [[5, 8], [0, 1, 7], [0, 2, 6], [1, 2, 8]] = true := rfl
  have hr0_5 : restrictCNF [[3, 7], [5, 8], [0, 1, 7], [0, 2, 6], [1, 2, 8], [3, 5, 6]] 5 false = [[8], [3, 6], [3, 7], [0, 1, 7], [0, 2, 6]] := rfl
  have hn0_5 : isNormCNF [[8], [3, 6], [3, 7], [0, 1, 7], [0, 2, 6]] = true := rfl
  have hr1_5 : restrictCNF [[3, 7], [5, 8], [0, 1, 7], [0, 2, 6], [1, 2, 8], [3, 5, 6]] 5 true = [[3, 7], [0, 1, 7], [0, 2, 6], [1, 2, 8]] := rfl
  have hn1_5 : isNormCNF [[3, 7], [0, 1, 7], [0, 2, 6], [1, 2, 8]] = true := rfl
  have hr0_6 : restrictCNF [[3, 7], [5, 8], [0, 1, 7], [0, 2, 6], [1, 2, 8], [3, 5, 6]] 6 false = [[0, 2], [3, 5], [3, 7], [5, 8], [0, 1, 7], [1, 2, 8]] := rfl
  have hn0_6 : isNormCNF [[0, 2], [3, 5], [3, 7], [5, 8], [0, 1, 7], [1, 2, 8]] = true := rfl
  have hr1_6 : restrictCNF [[3, 7], [5, 8], [0, 1, 7], [0, 2, 6], [1, 2, 8], [3, 5, 6]] 6 true = [[3, 7], [5, 8], [0, 1, 7], [1, 2, 8]] := rfl
  have hn1_6 : isNormCNF [[3, 7], [5, 8], [0, 1, 7], [1, 2, 8]] = true := rfl
  have hr0_7 : restrictCNF [[3, 7], [5, 8], [0, 1, 7], [0, 2, 6], [1, 2, 8], [3, 5, 6]] 7 false = [[3], [0, 1], [5, 8], [0, 2, 6], [1, 2, 8]] := rfl
  have hn0_7 : isNormCNF [[3], [0, 1], [5, 8], [0, 2, 6], [1, 2, 8]] = true := rfl
  have hr1_7 : restrictCNF [[3, 7], [5, 8], [0, 1, 7], [0, 2, 6], [1, 2, 8], [3, 5, 6]] 7 true = [[5, 8], [0, 2, 6], [1, 2, 8], [3, 5, 6]] := rfl
  have hn1_7 : isNormCNF [[5, 8], [0, 2, 6], [1, 2, 8], [3, 5, 6]] = true := rfl
  have hr0_8 : restrictCNF [[3, 7], [5, 8], [0, 1, 7], [0, 2, 6], [1, 2, 8], [3, 5, 6]] 8 false = [[5], [1, 2], [3, 7], [0, 1, 7], [0, 2, 6]] := rfl
  have hn0_8 : isNormCNF [[5], [1, 2], [3, 7], [0, 1, 7], [0, 2, 6]] = true := rfl
  have hr1_8 : restrictCNF [[3, 7], [5, 8], [0, 1, 7], [0, 2, 6], [1, 2, 8], [3, 5, 6]] 8 true = [[3, 7], [0, 1, 7], [0, 2, 6], [3, 5, 6]] := rfl
  have hn1_8 : isNormCNF [[3, 7], [0, 1, 7], [0, 2, 6], [3, 5, 6]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 5, 6, 7, 8]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Prism_98) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Prism_98) (fg_km2_d2 hn hn1_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Prism_206) (fg_km2_d2 hn hn1_0 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Prism_365)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Prism_98) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Prism_98) (fg_km2_d2 hn hn1_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Prism_295) (fg_km3 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Prism_98)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_98) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_98) (fg_km2_d2 hn hn1_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_332) (fg_km2_d2 hn hn1_0 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_366)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_98) (fg_km1_d2 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_98) (fg_km2_d2 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_370) (fg_km2_d2 hn hn1_0 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_371)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_98) (fg_km1_d2 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_98) (fg_km2_d2 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_372) (fg_km3 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_98)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_98) (fg_km1_d2 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_98) (fg_km2_d2 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_374) (fg_km2_d2 hn hn1_0 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_375)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_98) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_98) (fg_km2_d2 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_379) (fg_km2_d2 hn hn1_0 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_383)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Prism_206) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Prism_206) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Prism_365) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Prism_365)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_206) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_206) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_365) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_365)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_206) (fg_km1_d2 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_206) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_365) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_365)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_206) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_206) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_365) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_365)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_206) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_206) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_365) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_365)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_206) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_206) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_365) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_365)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_295) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_295) (fg_km2_d2 hn hn1_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_332) (fg_km2_d2 hn hn1_2 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_366)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_295) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_295) (fg_km2_d2 hn hn1_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_370) (fg_km2_d2 hn hn1_2 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_371)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_295) (fg_km1_d2 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_295) (fg_km2_d2 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_372) (fg_km3 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_295)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_295) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_295) (fg_km2_d2 hn hn1_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_374) (fg_km2_d2 hn hn1_2 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_375)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_295) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_295) (fg_km2_d2 hn hn1_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_379) (fg_km2_d2 hn hn1_2 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_383)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_332) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_332) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_366) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_366)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_332) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_332) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_366) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_366)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_332) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_332) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_366) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_366)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_332) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_332) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_366) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_366)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_370) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_370) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_371) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_371)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_370) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_370) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_371) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_371)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_370) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_370) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_371) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_371)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_372) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_372) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_374) (fg_km2_d2 hn hn1_6 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_375)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_372) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_372) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_379) (fg_km2_d2 hn hn1_6 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_383)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_374) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_374) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_375) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_375)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_Prism_385 : FcLB (evalCNF [[3, 6], [4, 8], [0, 1, 7], [3, 4, 7]]) 8 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_220

theorem s_COVER_Prism_386 : FcLB (evalCNF [[4, 8], [0, 1, 7], [0, 2, 6], [1, 2, 8]]) 8 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_61

theorem s_COVER_Prism_387 : FcLB (evalCNF [[3, 6], [0, 1, 7], [0, 2, 6], [1, 2, 8]]) 8 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_211

theorem s_COVER_Prism_388 : FcLB (evalCNF [[0, 2], [4, 8], [0, 1, 7], [1, 2, 8]]) 7 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_349

theorem s_COVER_Prism_389 : FcLB (evalCNF [[3], [0, 2], [4, 8], [0, 1, 7], [1, 2, 8]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_388

theorem s_COVER_Prism_390 : FcLB (evalCNF [[4, 8], [0, 1, 7], [1, 2, 8], [3, 4, 7]]) 8 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_119

theorem s_COVER_Prism_391 : FcLB (evalCNF [[0, 1], [3, 4], [3, 6], [4, 8], [0, 2, 6], [1, 2, 8]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_317

theorem s_COVER_Prism_392 : FcLB (evalCNF [[1, 2], [3, 6], [0, 1, 7], [0, 2, 6]]) 7 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_377

theorem s_COVER_Prism_393 : FcLB (evalCNF [[4], [1, 2], [3, 6], [0, 1, 7], [0, 2, 6]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_392

theorem s_COVER_Prism_394 : FcLB (evalCNF [[0, 7], [3, 6], [3, 4, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Prism_395 : FcLB (evalCNF [[0, 7], [3, 6], [0, 2, 6], [3, 4, 7]]) 7 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Prism_214 s_COVER_Prism_394

theorem s_COVER_Prism_396 : FcLB (evalCNF [[3, 6], [0, 1, 7], [0, 2, 6], [3, 4, 7]]) 8 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_395

theorem s_COVER_Prism_397 : FcLB (evalCNF [[3, 6], [4, 8], [0, 1, 7], [0, 2, 6], [1, 2, 8], [3, 4, 7]]) 11 :=
  have hn : isNormCNF [[3, 6], [4, 8], [0, 1, 7], [0, 2, 6], [1, 2, 8], [3, 4, 7]] = true := rfl
  have hr0_0 : restrictCNF [[3, 6], [4, 8], [0, 1, 7], [0, 2, 6], [1, 2, 8], [3, 4, 7]] 0 false = [[1, 7], [2, 6], [3, 6], [4, 8], [1, 2, 8], [3, 4, 7]] := rfl
  have hr1_0 : restrictCNF [[3, 6], [4, 8], [0, 1, 7], [0, 2, 6], [1, 2, 8], [3, 4, 7]] 0 true = [[3, 6], [4, 8], [1, 2, 8], [3, 4, 7]] := rfl
  have hn1_0 : isNormCNF [[3, 6], [4, 8], [1, 2, 8], [3, 4, 7]] = true := rfl
  have hr0_1 : restrictCNF [[3, 6], [4, 8], [0, 1, 7], [0, 2, 6], [1, 2, 8], [3, 4, 7]] 1 false = [[0, 7], [2, 8], [3, 6], [4, 8], [0, 2, 6], [3, 4, 7]] := rfl
  have hn0_1 : isNormCNF [[0, 7], [2, 8], [3, 6], [4, 8], [0, 2, 6], [3, 4, 7]] = true := rfl
  have hr1_1 : restrictCNF [[3, 6], [4, 8], [0, 1, 7], [0, 2, 6], [1, 2, 8], [3, 4, 7]] 1 true = [[3, 6], [4, 8], [0, 2, 6], [3, 4, 7]] := rfl
  have hn1_1 : isNormCNF [[3, 6], [4, 8], [0, 2, 6], [3, 4, 7]] = true := rfl
  have hr0_2 : restrictCNF [[3, 6], [4, 8], [0, 1, 7], [0, 2, 6], [1, 2, 8], [3, 4, 7]] 2 false = [[0, 6], [1, 8], [3, 6], [4, 8], [0, 1, 7], [3, 4, 7]] := rfl
  have hn0_2 : isNormCNF [[0, 6], [1, 8], [3, 6], [4, 8], [0, 1, 7], [3, 4, 7]] = true := rfl
  have hr1_2 : restrictCNF [[3, 6], [4, 8], [0, 1, 7], [0, 2, 6], [1, 2, 8], [3, 4, 7]] 2 true = [[3, 6], [4, 8], [0, 1, 7], [3, 4, 7]] := rfl
  have hn1_2 : isNormCNF [[3, 6], [4, 8], [0, 1, 7], [3, 4, 7]] = true := rfl
  have hr0_3 : restrictCNF [[3, 6], [4, 8], [0, 1, 7], [0, 2, 6], [1, 2, 8], [3, 4, 7]] 3 false = [[6], [4, 7], [4, 8], [0, 1, 7], [1, 2, 8]] := rfl
  have hn0_3 : isNormCNF [[6], [4, 7], [4, 8], [0, 1, 7], [1, 2, 8]] = true := rfl
  have hr1_3 : restrictCNF [[3, 6], [4, 8], [0, 1, 7], [0, 2, 6], [1, 2, 8], [3, 4, 7]] 3 true = [[4, 8], [0, 1, 7], [0, 2, 6], [1, 2, 8]] := rfl
  have hn1_3 : isNormCNF [[4, 8], [0, 1, 7], [0, 2, 6], [1, 2, 8]] = true := rfl
  have hr0_4 : restrictCNF [[3, 6], [4, 8], [0, 1, 7], [0, 2, 6], [1, 2, 8], [3, 4, 7]] 4 false = [[8], [3, 6], [3, 7], [0, 1, 7], [0, 2, 6]] := rfl
  have hn0_4 : isNormCNF [[8], [3, 6], [3, 7], [0, 1, 7], [0, 2, 6]] = true := rfl
  have hr1_4 : restrictCNF [[3, 6], [4, 8], [0, 1, 7], [0, 2, 6], [1, 2, 8], [3, 4, 7]] 4 true = [[3, 6], [0, 1, 7], [0, 2, 6], [1, 2, 8]] := rfl
  have hn1_4 : isNormCNF [[3, 6], [0, 1, 7], [0, 2, 6], [1, 2, 8]] = true := rfl
  have hr0_6 : restrictCNF [[3, 6], [4, 8], [0, 1, 7], [0, 2, 6], [1, 2, 8], [3, 4, 7]] 6 false = [[3], [0, 2], [4, 8], [0, 1, 7], [1, 2, 8]] := rfl
  have hn0_6 : isNormCNF [[3], [0, 2], [4, 8], [0, 1, 7], [1, 2, 8]] = true := rfl
  have hr1_6 : restrictCNF [[3, 6], [4, 8], [0, 1, 7], [0, 2, 6], [1, 2, 8], [3, 4, 7]] 6 true = [[4, 8], [0, 1, 7], [1, 2, 8], [3, 4, 7]] := rfl
  have hn1_6 : isNormCNF [[4, 8], [0, 1, 7], [1, 2, 8], [3, 4, 7]] = true := rfl
  have hr0_7 : restrictCNF [[3, 6], [4, 8], [0, 1, 7], [0, 2, 6], [1, 2, 8], [3, 4, 7]] 7 false = [[0, 1], [3, 4], [3, 6], [4, 8], [0, 2, 6], [1, 2, 8]] := rfl
  have hn0_7 : isNormCNF [[0, 1], [3, 4], [3, 6], [4, 8], [0, 2, 6], [1, 2, 8]] = true := rfl
  have hr1_7 : restrictCNF [[3, 6], [4, 8], [0, 1, 7], [0, 2, 6], [1, 2, 8], [3, 4, 7]] 7 true = [[3, 6], [4, 8], [0, 2, 6], [1, 2, 8]] := rfl
  have hn1_7 : isNormCNF [[3, 6], [4, 8], [0, 2, 6], [1, 2, 8]] = true := rfl
  have hr0_8 : restrictCNF [[3, 6], [4, 8], [0, 1, 7], [0, 2, 6], [1, 2, 8], [3, 4, 7]] 8 false = [[4], [1, 2], [3, 6], [0, 1, 7], [0, 2, 6]] := rfl
  have hn0_8 : isNormCNF [[4], [1, 2], [3, 6], [0, 1, 7], [0, 2, 6]] = true := rfl
  have hr1_8 : restrictCNF [[3, 6], [4, 8], [0, 1, 7], [0, 2, 6], [1, 2, 8], [3, 4, 7]] 8 true = [[3, 6], [0, 1, 7], [0, 2, 6], [3, 4, 7]] := rfl
  have hn1_8 : isNormCNF [[3, 6], [0, 1, 7], [0, 2, 6], [3, 4, 7]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 4, 6, 7, 8]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Prism_123) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Prism_123) (fg_km2_d2 hn hn1_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Prism_230) (fg_km3 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Prism_123)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Prism_123) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Prism_123) (fg_km2_d2 hn hn1_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Prism_318) (fg_km2_d2 hn hn1_0 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Prism_385)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_123) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_123) (fg_km2_d2 hn hn1_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_337) (fg_km2_d2 hn hn1_0 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_386)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_123) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_123) (fg_km2_d2 hn hn1_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_370) (fg_km2_d2 hn hn1_0 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_387)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_123) (fg_km1_d2 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_123) (fg_km2_d2 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_389) (fg_km2_d2 hn hn1_0 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_390)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_123) (fg_km1_d2 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_123) (fg_km2_d2 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_391) (fg_km3 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_123)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_123) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_123) (fg_km2_d2 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_393) (fg_km2_d2 hn hn1_0 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_396)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Prism_230) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Prism_230) (fg_km2_d2 hn hn1_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Prism_318) (fg_km2_d2 hn hn1_1 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Prism_385)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_230) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_230) (fg_km2_d2 hn hn1_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_337) (fg_km2_d2 hn hn1_1 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_386)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_230) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_230) (fg_km2_d2 hn hn1_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_370) (fg_km2_d2 hn hn1_1 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_387)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_230) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_230) (fg_km2_d2 hn hn1_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_389) (fg_km2_d2 hn hn1_1 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_390)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_230) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_230) (fg_km2_d2 hn hn1_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_391) (fg_km3 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_230)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_230) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_230) (fg_km2_d2 hn hn1_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_393) (fg_km2_d2 hn hn1_1 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_396)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_318) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_318) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_385) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_385)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_318) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_318) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_385) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_385)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_318) (fg_km1_d2 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_318) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_385) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_385)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_318) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_318) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_385) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_385)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_318) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_318) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_385) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_385)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_337) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_337) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_386) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_386)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_337) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_337) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_386) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_386)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_337) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_337) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_386) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_386)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_337) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_337) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_386) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_386)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_370) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_370) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_387) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_387)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_370) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_370) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_387) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_387)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_370) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_370) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_387) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_387)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_389) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_389) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_390) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_390)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_389) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_389) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_390) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_390)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_391) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_391) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_393) (fg_km2_d2 hn hn1_7 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_396)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_Prism_398 : FcLB (evalCNF [[2], [3, 4], [3, 5], [4, 5]]) 5 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_13

theorem s_COVER_Prism_399 : FcLB (evalCNF [[1], [2], [3, 4], [3, 5], [4, 5]]) 6 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_398

theorem s_COVER_Prism_400 : FcLB (evalCNF [[1], [3, 4], [3, 5], [4, 5]]) 5 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_13

theorem s_COVER_Prism_401 : FcLB (evalCNF [[1, 2], [3, 4], [3, 5], [4, 5]]) 6 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_400

theorem s_COVER_Prism_402 : FcLB (evalCNF [[0], [2], [3, 4], [3, 5], [4, 5]]) 6 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_398

theorem s_COVER_Prism_403 : FcLB (evalCNF [[0], [3, 4], [3, 5], [4, 5]]) 5 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_13

theorem s_COVER_Prism_404 : FcLB (evalCNF [[0, 2], [3, 4], [3, 5], [4, 5]]) 6 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_403

theorem s_COVER_Prism_405 : FcLB (evalCNF [[0], [1], [3, 4], [3, 5], [4, 5]]) 6 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_400

theorem s_COVER_Prism_406 : FcLB (evalCNF [[0, 1], [3, 4], [3, 5], [4, 5]]) 6 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_403

theorem s_COVER_Prism_407 : FcLB (evalCNF [[5], [0, 1], [0, 2], [1, 2]]) 5 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_347

theorem s_COVER_Prism_408 : FcLB (evalCNF [[4], [5], [0, 1], [0, 2], [1, 2]]) 6 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_407

theorem s_COVER_Prism_409 : FcLB (evalCNF [[4], [0, 1], [0, 2], [1, 2]]) 5 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_347

theorem s_COVER_Prism_410 : FcLB (evalCNF [[0, 1], [0, 2], [1, 2], [4, 5]]) 6 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_409

theorem s_COVER_Prism_411 : FcLB (evalCNF [[3], [5], [0, 1], [0, 2], [1, 2]]) 6 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_407

theorem s_COVER_Prism_412 : FcLB (evalCNF [[3], [0, 1], [0, 2], [1, 2]]) 5 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_347

theorem s_COVER_Prism_413 : FcLB (evalCNF [[0, 1], [0, 2], [1, 2], [3, 5]]) 6 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_412

theorem s_COVER_Prism_414 : FcLB (evalCNF [[0, 1], [0, 2], [1, 2], [3, 4], [3, 5], [4, 5]]) 9 :=
  have hn : isNormCNF [[0, 1], [0, 2], [1, 2], [3, 4], [3, 5], [4, 5]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [0, 2], [1, 2], [3, 4], [3, 5], [4, 5]] 0 false = [[1], [2], [3, 4], [3, 5], [4, 5]] := rfl
  have hr1_0 : restrictCNF [[0, 1], [0, 2], [1, 2], [3, 4], [3, 5], [4, 5]] 0 true = [[1, 2], [3, 4], [3, 5], [4, 5]] := rfl
  have hr0_1 : restrictCNF [[0, 1], [0, 2], [1, 2], [3, 4], [3, 5], [4, 5]] 1 false = [[0], [2], [3, 4], [3, 5], [4, 5]] := rfl
  have hn0_1 : isNormCNF [[0], [2], [3, 4], [3, 5], [4, 5]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [0, 2], [1, 2], [3, 4], [3, 5], [4, 5]] 1 true = [[0, 2], [3, 4], [3, 5], [4, 5]] := rfl
  have hn1_1 : isNormCNF [[0, 2], [3, 4], [3, 5], [4, 5]] = true := rfl
  have hr0_2 : restrictCNF [[0, 1], [0, 2], [1, 2], [3, 4], [3, 5], [4, 5]] 2 false = [[0], [1], [3, 4], [3, 5], [4, 5]] := rfl
  have hn0_2 : isNormCNF [[0], [1], [3, 4], [3, 5], [4, 5]] = true := rfl
  have hr1_2 : restrictCNF [[0, 1], [0, 2], [1, 2], [3, 4], [3, 5], [4, 5]] 2 true = [[0, 1], [3, 4], [3, 5], [4, 5]] := rfl
  have hn1_2 : isNormCNF [[0, 1], [3, 4], [3, 5], [4, 5]] = true := rfl
  have hr0_3 : restrictCNF [[0, 1], [0, 2], [1, 2], [3, 4], [3, 5], [4, 5]] 3 false = [[4], [5], [0, 1], [0, 2], [1, 2]] := rfl
  have hn0_3 : isNormCNF [[4], [5], [0, 1], [0, 2], [1, 2]] = true := rfl
  have hr1_3 : restrictCNF [[0, 1], [0, 2], [1, 2], [3, 4], [3, 5], [4, 5]] 3 true = [[0, 1], [0, 2], [1, 2], [4, 5]] := rfl
  have hn1_3 : isNormCNF [[0, 1], [0, 2], [1, 2], [4, 5]] = true := rfl
  have hr0_4 : restrictCNF [[0, 1], [0, 2], [1, 2], [3, 4], [3, 5], [4, 5]] 4 false = [[3], [5], [0, 1], [0, 2], [1, 2]] := rfl
  have hn0_4 : isNormCNF [[3], [5], [0, 1], [0, 2], [1, 2]] = true := rfl
  have hr1_4 : restrictCNF [[0, 1], [0, 2], [1, 2], [3, 4], [3, 5], [4, 5]] 4 true = [[0, 1], [0, 2], [1, 2], [3, 5]] := rfl
  have hn1_4 : isNormCNF [[0, 1], [0, 2], [1, 2], [3, 5]] = true := rfl
  have hr0_5 : restrictCNF [[0, 1], [0, 2], [1, 2], [3, 4], [3, 5], [4, 5]] 5 false = [[3], [4], [0, 1], [0, 2], [1, 2]] := rfl
  have hn0_5 : isNormCNF [[3], [4], [0, 1], [0, 2], [1, 2]] = true := rfl
  have hr1_5 : restrictCNF [[0, 1], [0, 2], [1, 2], [3, 4], [3, 5], [4, 5]] 5 true = [[0, 1], [0, 2], [1, 2], [3, 4]] := rfl
  have hn1_5 : isNormCNF [[0, 1], [0, 2], [1, 2], [3, 4]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 4, 5]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Prism_399) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Prism_399) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Prism_401) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Prism_401)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Prism_399) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Prism_399) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Prism_401) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Prism_401)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_399) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_399) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_401) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_401)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_399) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_399) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_401) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_401)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_399) (fg_km1_d2 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_399) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_401) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_401)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Prism_402) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Prism_402) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Prism_404) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Prism_404)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_402) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_402) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_404) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_404)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_402) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_402) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_404) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_404)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_402) (fg_km1_d2 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_402) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_404) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_404)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_405) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_405) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_406) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_406)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_405) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_405) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_406) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_406)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_405) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_405) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_406) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_406)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_408) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_408) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_410) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_410)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_408) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_408) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_410) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_410)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_411) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_411) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_413) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_413)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_COVER_Prism_415 : FcLB (evalCNF [[0, 1], [0, 2], [3, 4], [3, 5], [1, 2, 8], [4, 5, 8]]) 10 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_414

theorem s_COVER_Prism_416 : FcLB (evalCNF [[0, 2], [3, 5], [0, 1, 7], [1, 2, 8], [3, 4, 7], [4, 5, 8]]) 11 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_415

theorem s_COVER_Prism_417 : FcLB (evalCNF [[0, 1], [3, 4], [0, 2, 6], [1, 2, 8], [3, 5, 6], [4, 5, 8]]) 11 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_415

theorem s_COVER_Prism_418 : FcLB (evalCNF [[0, 2], [1, 2], [3, 5], [4, 5], [0, 1, 7], [3, 4, 7]]) 10 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_414

theorem s_COVER_Prism_419 : FcLB (evalCNF [[1, 2], [4, 5], [0, 1, 7], [0, 2, 6], [3, 4, 7], [3, 5, 6]]) 11 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Prism_418

theorem s_COVER_Prism_420 : FcLB (evalCNF [[0, 1, 7], [0, 2, 6], [1, 2, 8], [3, 4, 7], [3, 5, 6], [4, 5, 8]]) 13 :=
  have hn : isNormCNF [[0, 1, 7], [0, 2, 6], [1, 2, 8], [3, 4, 7], [3, 5, 6], [4, 5, 8]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1, 7], [0, 2, 6], [1, 2, 8], [3, 4, 7], [3, 5, 6], [4, 5, 8]] 0 false = [[1, 7], [2, 6], [1, 2, 8], [3, 4, 7], [3, 5, 6], [4, 5, 8]] := rfl
  have hr1_0 : restrictCNF [[0, 1, 7], [0, 2, 6], [1, 2, 8], [3, 4, 7], [3, 5, 6], [4, 5, 8]] 0 true = [[1, 2, 8], [3, 4, 7], [3, 5, 6], [4, 5, 8]] := rfl
  have hn1_0 : isNormCNF [[1, 2, 8], [3, 4, 7], [3, 5, 6], [4, 5, 8]] = true := rfl
  have hr0_1 : restrictCNF [[0, 1, 7], [0, 2, 6], [1, 2, 8], [3, 4, 7], [3, 5, 6], [4, 5, 8]] 1 false = [[0, 7], [2, 8], [0, 2, 6], [3, 4, 7], [3, 5, 6], [4, 5, 8]] := rfl
  have hn0_1 : isNormCNF [[0, 7], [2, 8], [0, 2, 6], [3, 4, 7], [3, 5, 6], [4, 5, 8]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1, 7], [0, 2, 6], [1, 2, 8], [3, 4, 7], [3, 5, 6], [4, 5, 8]] 1 true = [[0, 2, 6], [3, 4, 7], [3, 5, 6], [4, 5, 8]] := rfl
  have hn1_1 : isNormCNF [[0, 2, 6], [3, 4, 7], [3, 5, 6], [4, 5, 8]] = true := rfl
  have hr0_2 : restrictCNF [[0, 1, 7], [0, 2, 6], [1, 2, 8], [3, 4, 7], [3, 5, 6], [4, 5, 8]] 2 false = [[0, 6], [1, 8], [0, 1, 7], [3, 4, 7], [3, 5, 6], [4, 5, 8]] := rfl
  have hn0_2 : isNormCNF [[0, 6], [1, 8], [0, 1, 7], [3, 4, 7], [3, 5, 6], [4, 5, 8]] = true := rfl
  have hr1_2 : restrictCNF [[0, 1, 7], [0, 2, 6], [1, 2, 8], [3, 4, 7], [3, 5, 6], [4, 5, 8]] 2 true = [[0, 1, 7], [3, 4, 7], [3, 5, 6], [4, 5, 8]] := rfl
  have hn1_2 : isNormCNF [[0, 1, 7], [3, 4, 7], [3, 5, 6], [4, 5, 8]] = true := rfl
  have hr0_3 : restrictCNF [[0, 1, 7], [0, 2, 6], [1, 2, 8], [3, 4, 7], [3, 5, 6], [4, 5, 8]] 3 false = [[4, 7], [5, 6], [0, 1, 7], [0, 2, 6], [1, 2, 8], [4, 5, 8]] := rfl
  have hn0_3 : isNormCNF [[4, 7], [5, 6], [0, 1, 7], [0, 2, 6], [1, 2, 8], [4, 5, 8]] = true := rfl
  have hr1_3 : restrictCNF [[0, 1, 7], [0, 2, 6], [1, 2, 8], [3, 4, 7], [3, 5, 6], [4, 5, 8]] 3 true = [[0, 1, 7], [0, 2, 6], [1, 2, 8], [4, 5, 8]] := rfl
  have hn1_3 : isNormCNF [[0, 1, 7], [0, 2, 6], [1, 2, 8], [4, 5, 8]] = true := rfl
  have hr0_4 : restrictCNF [[0, 1, 7], [0, 2, 6], [1, 2, 8], [3, 4, 7], [3, 5, 6], [4, 5, 8]] 4 false = [[3, 7], [5, 8], [0, 1, 7], [0, 2, 6], [1, 2, 8], [3, 5, 6]] := rfl
  have hn0_4 : isNormCNF [[3, 7], [5, 8], [0, 1, 7], [0, 2, 6], [1, 2, 8], [3, 5, 6]] = true := rfl
  have hr1_4 : restrictCNF [[0, 1, 7], [0, 2, 6], [1, 2, 8], [3, 4, 7], [3, 5, 6], [4, 5, 8]] 4 true = [[0, 1, 7], [0, 2, 6], [1, 2, 8], [3, 5, 6]] := rfl
  have hn1_4 : isNormCNF [[0, 1, 7], [0, 2, 6], [1, 2, 8], [3, 5, 6]] = true := rfl
  have hr0_5 : restrictCNF [[0, 1, 7], [0, 2, 6], [1, 2, 8], [3, 4, 7], [3, 5, 6], [4, 5, 8]] 5 false = [[3, 6], [4, 8], [0, 1, 7], [0, 2, 6], [1, 2, 8], [3, 4, 7]] := rfl
  have hn0_5 : isNormCNF [[3, 6], [4, 8], [0, 1, 7], [0, 2, 6], [1, 2, 8], [3, 4, 7]] = true := rfl
  have hr1_5 : restrictCNF [[0, 1, 7], [0, 2, 6], [1, 2, 8], [3, 4, 7], [3, 5, 6], [4, 5, 8]] 5 true = [[0, 1, 7], [0, 2, 6], [1, 2, 8], [3, 4, 7]] := rfl
  have hn1_5 : isNormCNF [[0, 1, 7], [0, 2, 6], [1, 2, 8], [3, 4, 7]] = true := rfl
  have hr0_6 : restrictCNF [[0, 1, 7], [0, 2, 6], [1, 2, 8], [3, 4, 7], [3, 5, 6], [4, 5, 8]] 6 false = [[0, 2], [3, 5], [0, 1, 7], [1, 2, 8], [3, 4, 7], [4, 5, 8]] := rfl
  have hn0_6 : isNormCNF [[0, 2], [3, 5], [0, 1, 7], [1, 2, 8], [3, 4, 7], [4, 5, 8]] = true := rfl
  have hr1_6 : restrictCNF [[0, 1, 7], [0, 2, 6], [1, 2, 8], [3, 4, 7], [3, 5, 6], [4, 5, 8]] 6 true = [[0, 1, 7], [1, 2, 8], [3, 4, 7], [4, 5, 8]] := rfl
  have hn1_6 : isNormCNF [[0, 1, 7], [1, 2, 8], [3, 4, 7], [4, 5, 8]] = true := rfl
  have hr0_7 : restrictCNF [[0, 1, 7], [0, 2, 6], [1, 2, 8], [3, 4, 7], [3, 5, 6], [4, 5, 8]] 7 false = [[0, 1], [3, 4], [0, 2, 6], [1, 2, 8], [3, 5, 6], [4, 5, 8]] := rfl
  have hn0_7 : isNormCNF [[0, 1], [3, 4], [0, 2, 6], [1, 2, 8], [3, 5, 6], [4, 5, 8]] = true := rfl
  have hr1_7 : restrictCNF [[0, 1, 7], [0, 2, 6], [1, 2, 8], [3, 4, 7], [3, 5, 6], [4, 5, 8]] 7 true = [[0, 2, 6], [1, 2, 8], [3, 5, 6], [4, 5, 8]] := rfl
  have hn1_7 : isNormCNF [[0, 2, 6], [1, 2, 8], [3, 5, 6], [4, 5, 8]] = true := rfl
  have hr0_8 : restrictCNF [[0, 1, 7], [0, 2, 6], [1, 2, 8], [3, 4, 7], [3, 5, 6], [4, 5, 8]] 8 false = [[1, 2], [4, 5], [0, 1, 7], [0, 2, 6], [3, 4, 7], [3, 5, 6]] := rfl
  have hn0_8 : isNormCNF [[1, 2], [4, 5], [0, 1, 7], [0, 2, 6], [3, 4, 7], [3, 5, 6]] = true := rfl
  have hr1_8 : restrictCNF [[0, 1, 7], [0, 2, 6], [1, 2, 8], [3, 4, 7], [3, 5, 6], [4, 5, 8]] 8 true = [[0, 1, 7], [0, 2, 6], [3, 4, 7], [3, 5, 6]] := rfl
  have hn1_8 : isNormCNF [[0, 1, 7], [0, 2, 6], [3, 4, 7], [3, 5, 6]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 4, 5, 6, 7, 8]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Prism_132) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Prism_132) (fg_km2_d2 hn hn1_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Prism_240) (fg_km3 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Prism_132)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Prism_132) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Prism_132) (fg_km2_d2 hn hn1_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Prism_327) (fg_km3 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Prism_132)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_132) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_132) (fg_km2_d2 hn hn1_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_364) (fg_km3 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_132)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_132) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_132) (fg_km2_d2 hn hn1_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_384) (fg_km3 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_132)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_132) (fg_km1_d2 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_132) (fg_km2_d2 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_397) (fg_km3 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_132)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_132) (fg_km1_d2 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_132) (fg_km2_d2 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_416) (fg_km3 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_132)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_132) (fg_km1_d2 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_132) (fg_km2_d2 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_417) (fg_km3 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_132)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_132) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_132) (fg_km2_d2 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_419) (fg_km3 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_132)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Prism_240) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Prism_240) (fg_km2_d2 hn hn1_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Prism_327) (fg_km3 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Prism_240)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_240) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_240) (fg_km2_d2 hn hn1_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_364) (fg_km3 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_240)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_240) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_240) (fg_km2_d2 hn hn1_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_384) (fg_km3 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_240)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_240) (fg_km1_d2 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_240) (fg_km2_d2 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_397) (fg_km3 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_240)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_240) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_240) (fg_km2_d2 hn hn1_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_416) (fg_km3 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_240)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_240) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_240) (fg_km2_d2 hn hn1_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_417) (fg_km3 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_240)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_240) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_240) (fg_km2_d2 hn hn1_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_419) (fg_km3 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_240)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_327) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_327) (fg_km2_d2 hn hn1_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_364) (fg_km3 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Prism_327)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_327) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_327) (fg_km2_d2 hn hn1_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_384) (fg_km3 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_327)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_327) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_327) (fg_km2_d2 hn hn1_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_397) (fg_km3 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_327)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_327) (fg_km1_d2 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_327) (fg_km2_d2 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_416) (fg_km3 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_327)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_327) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_327) (fg_km2_d2 hn hn1_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_417) (fg_km3 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_327)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_327) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_327) (fg_km2_d2 hn hn1_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_419) (fg_km3 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_327)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_364) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_364) (fg_km2_d2 hn hn1_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_384) (fg_km3 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Prism_364)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_364) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_364) (fg_km2_d2 hn hn1_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_397) (fg_km3 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_364)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_364) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_364) (fg_km2_d2 hn hn1_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_416) (fg_km3 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_364)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_364) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_364) (fg_km2_d2 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_417) (fg_km3 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_364)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_364) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_364) (fg_km2_d2 hn hn1_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_419) (fg_km3 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_364)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_384) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_384) (fg_km2_d2 hn hn1_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_397) (fg_km3 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Prism_384)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_384) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_384) (fg_km2_d2 hn hn1_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_416) (fg_km3 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_384)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_384) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_384) (fg_km2_d2 hn hn1_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_417) (fg_km3 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_384)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_384) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_384) (fg_km2_d2 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_419) (fg_km3 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_384)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_397) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_397) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_416) (fg_km3 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Prism_397)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_397) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_397) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_417) (fg_km3 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_397)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_397) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_397) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_419) (fg_km3 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_397)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_416) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_416) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_417) (fg_km3 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Prism_416)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_416) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_416) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_419) (fg_km3 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_416)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_417) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_417) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_419) (fg_km3 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Prism_417)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

end FcKernel.Certs
