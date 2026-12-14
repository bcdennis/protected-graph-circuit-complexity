import FcKernel.CertHelpers
import FcKernel.Certs.Q3_anti_p_c0

namespace FcKernel.Certs

theorem s_Q3_anti_p_250 : FcLB (evalCNF [[7, 14], [12, 13], [10, 12, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_anti_p_251 : FcLB (evalCNF [[12]]) 0 :=
  cnf_triv [[12]]

theorem s_Q3_anti_p_252 : FcLB (evalCNF [[12, 13]]) 1 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_251

theorem s_Q3_anti_p_253 : FcLB (evalCNF [[10], [12, 13]]) 2 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_252

theorem s_Q3_anti_p_254 : FcLB (evalCNF [[10, 11], [12, 13]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_253

theorem s_Q3_anti_p_255 : FcLB (evalCNF [[14], [10, 11], [12, 13]]) 4 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_254

theorem s_Q3_anti_p_256 : FcLB (evalCNF [[7]]) 0 :=
  cnf_triv [[7]]

theorem s_Q3_anti_p_257 : FcLB (evalCNF [[7, 14]]) 1 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_256

theorem s_Q3_anti_p_258 : FcLB (evalCNF [[12], [7, 14]]) 2 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_257

theorem s_Q3_anti_p_259 : FcLB (evalCNF [[7, 14], [12, 13]]) 3 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_258

theorem s_Q3_anti_p_260 : FcLB (evalCNF [[10], [7, 14], [12, 13]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_259

theorem s_Q3_anti_p_261 : FcLB (evalCNF [[14], [12, 13]]) 2 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_252

theorem s_Q3_anti_p_262 : FcLB (evalCNF [[10], [14], [12, 13]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_261

theorem s_Q3_anti_p_263 : FcLB (evalCNF [[7, 14], [10, 11], [12, 13], [10, 12, 14]]) 7 :=
  cnf_f1_pair_cc (v1 := 7) (v2 := 11) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Q3_anti_p_249 s_Q3_anti_p_250 s_Q3_anti_p_255 s_Q3_anti_p_260 s_Q3_anti_p_262

theorem s_Q3_anti_p_264 : FcLB (evalCNF [[15], [7, 14], [10, 11], [12, 13], [10, 12, 14]]) 8 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_263

theorem s_Q3_anti_p_265 : FcLB (evalCNF [[7, 14], [10, 11], [11, 15], [12, 13], [10, 12, 14]]) 8 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_263

theorem s_Q3_anti_p_266 : FcLB (evalCNF [[7, 14], [10, 11], [11, 15], [12, 13], [15, 16], [10, 12, 14]]) 10 :=
  cnf_split2 (v := 16) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_anti_p_264 s_Q3_anti_p_265

theorem s_Q3_anti_p_267 : FcLB (evalCNF [[7, 14], [11, 15], [12, 13], [15, 16], [1, 10, 11], [10, 12, 14]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_266

theorem s_Q3_anti_p_268 : FcLB (evalCNF [[10, 11], [10, 14], [15, 16], [7, 14, 17], [11, 15, 17]]) 8 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_22

theorem s_Q3_anti_p_269 : FcLB (evalCNF [[10, 14], [15, 16], [1, 10, 11], [7, 14, 17], [11, 15, 17]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_268

theorem s_Q3_anti_p_270 : FcLB (evalCNF [[13], [10, 14], [15, 16], [1, 10, 11], [7, 14, 17], [11, 15, 17]]) 10 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_269

theorem s_Q3_anti_p_271 : FcLB (evalCNF [[1, 11], [7, 17], [15, 16], [11, 15, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 7) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Q3_anti_p_238 s_Q3_anti_p_212 s_Q3_anti_p_243 s_Q3_anti_p_215 s_Q3_anti_p_34

theorem s_Q3_anti_p_272 : FcLB (evalCNF [[1, 11], [15, 16], [7, 14, 17], [11, 15, 17]]) 8 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_271

theorem s_Q3_anti_p_273 : FcLB (evalCNF [[15, 16], [1, 10, 11], [7, 14, 17], [11, 15, 17]]) 9 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_272

theorem s_Q3_anti_p_274 : FcLB (evalCNF [[12], [15, 16], [1, 10, 11], [7, 14, 17], [11, 15, 17]]) 10 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_273

theorem s_Q3_anti_p_275 : FcLB (evalCNF [[10, 11], [15, 16], [7, 14, 17], [10, 12, 14], [11, 15, 17]]) 10 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_36

theorem s_Q3_anti_p_276 : FcLB (evalCNF [[15, 16], [1, 10, 11], [7, 14, 17], [10, 12, 14], [11, 15, 17]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_275

theorem s_Q3_anti_p_277 : FcLB (evalCNF [[10, 11], [11, 17], [12, 13], [7, 14, 17], [10, 12, 14]]) 8 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_3

theorem s_Q3_anti_p_278 : FcLB (evalCNF [[11, 17], [12, 13], [1, 10, 11], [7, 14, 17], [10, 12, 14]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_277

theorem s_Q3_anti_p_279 : FcLB (evalCNF [[16], [11, 17], [12, 13], [1, 10, 11], [7, 14, 17], [10, 12, 14]]) 10 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_278

theorem s_Q3_anti_p_280 : FcLB (evalCNF [[1, 10], [12, 13], [10, 12, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_anti_p_281 : FcLB (evalCNF [[1], [12, 13]]) 2 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_252

theorem s_Q3_anti_p_282 : FcLB (evalCNF [[1, 10], [12, 13]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_281

theorem s_Q3_anti_p_283 : FcLB (evalCNF [[14], [1, 10], [12, 13]]) 4 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_282

theorem s_Q3_anti_p_284 : FcLB (evalCNF [[1, 10], [7, 14], [12, 13], [10, 12, 14]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 7) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Q3_anti_p_250 s_Q3_anti_p_280 s_Q3_anti_p_260 s_Q3_anti_p_283 s_Q3_anti_p_262

theorem s_Q3_anti_p_285 : FcLB (evalCNF [[1, 10], [12, 13], [7, 14, 17], [10, 12, 14]]) 8 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_284

theorem s_Q3_anti_p_286 : FcLB (evalCNF [[12, 13], [1, 10, 11], [7, 14, 17], [10, 12, 14]]) 9 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_285

theorem s_Q3_anti_p_287 : FcLB (evalCNF [[15], [12, 13], [1, 10, 11], [7, 14, 17], [10, 12, 14]]) 10 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_286

theorem s_Q3_anti_p_288 : FcLB (evalCNF [[10, 11], [12, 13], [7, 14, 17], [10, 12, 14], [11, 15, 17]]) 10 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_16

theorem s_Q3_anti_p_289 : FcLB (evalCNF [[12, 13], [1, 10, 11], [7, 14, 17], [10, 12, 14], [11, 15, 17]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_288

theorem s_Q3_anti_p_290 : FcLB (evalCNF [[12, 13], [15, 16], [1, 10, 11], [7, 14, 17], [10, 12, 14], [11, 15, 17]]) 13 :=
  have hn : isNormCNF [[12, 13], [15, 16], [1, 10, 11], [7, 14, 17], [10, 12, 14], [11, 15, 17]] = true := rfl
  have hr0_1 : restrictCNF [[12, 13], [15, 16], [1, 10, 11], [7, 14, 17], [10, 12, 14], [11, 15, 17]] 1 false = [[10, 11], [12, 13], [15, 16], [7, 14, 17], [10, 12, 14], [11, 15, 17]] := rfl
  have hr1_1 : restrictCNF [[12, 13], [15, 16], [1, 10, 11], [7, 14, 17], [10, 12, 14], [11, 15, 17]] 1 true = [[12, 13], [15, 16], [7, 14, 17], [10, 12, 14], [11, 15, 17]] := rfl
  have hn1_1 : isNormCNF [[12, 13], [15, 16], [7, 14, 17], [10, 12, 14], [11, 15, 17]] = true := rfl
  have hr0_7 : restrictCNF [[12, 13], [15, 16], [1, 10, 11], [7, 14, 17], [10, 12, 14], [11, 15, 17]] 7 false = [[12, 13], [14, 17], [15, 16], [1, 10, 11], [10, 12, 14], [11, 15, 17]] := rfl
  have hn0_7 : isNormCNF [[12, 13], [14, 17], [15, 16], [1, 10, 11], [10, 12, 14], [11, 15, 17]] = true := rfl
  have hr1_7 : restrictCNF [[12, 13], [15, 16], [1, 10, 11], [7, 14, 17], [10, 12, 14], [11, 15, 17]] 7 true = [[12, 13], [15, 16], [1, 10, 11], [10, 12, 14], [11, 15, 17]] := rfl
  have hn1_7 : isNormCNF [[12, 13], [15, 16], [1, 10, 11], [10, 12, 14], [11, 15, 17]] = true := rfl
  have hr0_10 : restrictCNF [[12, 13], [15, 16], [1, 10, 11], [7, 14, 17], [10, 12, 14], [11, 15, 17]] 10 false = [[1, 11], [12, 13], [12, 14], [15, 16], [7, 14, 17], [11, 15, 17]] := rfl
  have hn0_10 : isNormCNF [[1, 11], [12, 13], [12, 14], [15, 16], [7, 14, 17], [11, 15, 17]] = true := rfl
  have hr1_10 : restrictCNF [[12, 13], [15, 16], [1, 10, 11], [7, 14, 17], [10, 12, 14], [11, 15, 17]] 10 true = [[12, 13], [15, 16], [7, 14, 17], [11, 15, 17]] := rfl
  have hn1_10 : isNormCNF [[12, 13], [15, 16], [7, 14, 17], [11, 15, 17]] = true := rfl
  have hr0_11 : restrictCNF [[12, 13], [15, 16], [1, 10, 11], [7, 14, 17], [10, 12, 14], [11, 15, 17]] 11 false = [[1, 10], [12, 13], [15, 16], [15, 17], [7, 14, 17], [10, 12, 14]] := rfl
  have hn0_11 : isNormCNF [[1, 10], [12, 13], [15, 16], [15, 17], [7, 14, 17], [10, 12, 14]] = true := rfl
  have hr1_11 : restrictCNF [[12, 13], [15, 16], [1, 10, 11], [7, 14, 17], [10, 12, 14], [11, 15, 17]] 11 true = [[12, 13], [15, 16], [7, 14, 17], [10, 12, 14]] := rfl
  have hn1_11 : isNormCNF [[12, 13], [15, 16], [7, 14, 17], [10, 12, 14]] = true := rfl
  have hr0_12 : restrictCNF [[12, 13], [15, 16], [1, 10, 11], [7, 14, 17], [10, 12, 14], [11, 15, 17]] 12 false = [[13], [10, 14], [15, 16], [1, 10, 11], [7, 14, 17], [11, 15, 17]] := rfl
  have hn0_12 : isNormCNF [[13], [10, 14], [15, 16], [1, 10, 11], [7, 14, 17], [11, 15, 17]] = true := rfl
  have hr1_12 : restrictCNF [[12, 13], [15, 16], [1, 10, 11], [7, 14, 17], [10, 12, 14], [11, 15, 17]] 12 true = [[15, 16], [1, 10, 11], [7, 14, 17], [11, 15, 17]] := rfl
  have hn1_12 : isNormCNF [[15, 16], [1, 10, 11], [7, 14, 17], [11, 15, 17]] = true := rfl
  have hr0_13 : restrictCNF [[12, 13], [15, 16], [1, 10, 11], [7, 14, 17], [10, 12, 14], [11, 15, 17]] 13 false = [[12], [15, 16], [1, 10, 11], [7, 14, 17], [11, 15, 17]] := rfl
  have hn0_13 : isNormCNF [[12], [15, 16], [1, 10, 11], [7, 14, 17], [11, 15, 17]] = true := rfl
  have hr1_13 : restrictCNF [[12, 13], [15, 16], [1, 10, 11], [7, 14, 17], [10, 12, 14], [11, 15, 17]] 13 true = [[15, 16], [1, 10, 11], [7, 14, 17], [10, 12, 14], [11, 15, 17]] := rfl
  have hn1_13 : isNormCNF [[15, 16], [1, 10, 11], [7, 14, 17], [10, 12, 14], [11, 15, 17]] = true := rfl
  have hr0_14 : restrictCNF [[12, 13], [15, 16], [1, 10, 11], [7, 14, 17], [10, 12, 14], [11, 15, 17]] 14 false = [[7, 17], [10, 12], [12, 13], [15, 16], [1, 10, 11], [11, 15, 17]] := rfl
  have hn0_14 : isNormCNF [[7, 17], [10, 12], [12, 13], [15, 16], [1, 10, 11], [11, 15, 17]] = true := rfl
  have hr1_14 : restrictCNF [[12, 13], [15, 16], [1, 10, 11], [7, 14, 17], [10, 12, 14], [11, 15, 17]] 14 true = [[12, 13], [15, 16], [1, 10, 11], [11, 15, 17]] := rfl
  have hn1_14 : isNormCNF [[12, 13], [15, 16], [1, 10, 11], [11, 15, 17]] = true := rfl
  have hr0_15 : restrictCNF [[12, 13], [15, 16], [1, 10, 11], [7, 14, 17], [10, 12, 14], [11, 15, 17]] 15 false = [[16], [11, 17], [12, 13], [1, 10, 11], [7, 14, 17], [10, 12, 14]] := rfl
  have hn0_15 : isNormCNF [[16], [11, 17], [12, 13], [1, 10, 11], [7, 14, 17], [10, 12, 14]] = true := rfl
  have hr1_15 : restrictCNF [[12, 13], [15, 16], [1, 10, 11], [7, 14, 17], [10, 12, 14], [11, 15, 17]] 15 true = [[12, 13], [1, 10, 11], [7, 14, 17], [10, 12, 14]] := rfl
  have hn1_15 : isNormCNF [[12, 13], [1, 10, 11], [7, 14, 17], [10, 12, 14]] = true := rfl
  have hr0_16 : restrictCNF [[12, 13], [15, 16], [1, 10, 11], [7, 14, 17], [10, 12, 14], [11, 15, 17]] 16 false = [[15], [12, 13], [1, 10, 11], [7, 14, 17], [10, 12, 14]] := rfl
  have hn0_16 : isNormCNF [[15], [12, 13], [1, 10, 11], [7, 14, 17], [10, 12, 14]] = true := rfl
  have hr1_16 : restrictCNF [[12, 13], [15, 16], [1, 10, 11], [7, 14, 17], [10, 12, 14], [11, 15, 17]] 16 true = [[12, 13], [1, 10, 11], [7, 14, 17], [10, 12, 14], [11, 15, 17]] := rfl
  have hn1_16 : isNormCNF [[12, 13], [1, 10, 11], [7, 14, 17], [10, 12, 14], [11, 15, 17]] = true := rfl
  have hr0_17 : restrictCNF [[12, 13], [15, 16], [1, 10, 11], [7, 14, 17], [10, 12, 14], [11, 15, 17]] 17 false = [[7, 14], [11, 15], [12, 13], [15, 16], [1, 10, 11], [10, 12, 14]] := rfl
  have hn0_17 : isNormCNF [[7, 14], [11, 15], [12, 13], [15, 16], [1, 10, 11], [10, 12, 14]] = true := rfl
  have hr1_17 : restrictCNF [[12, 13], [15, 16], [1, 10, 11], [7, 14, 17], [10, 12, 14], [11, 15, 17]] 17 true = [[12, 13], [15, 16], [1, 10, 11], [10, 12, 14]] := rfl
  have hn1_17 : isNormCNF [[12, 13], [15, 16], [1, 10, 11], [10, 12, 14]] = true := rfl
  cnf_first_gate (vs := [1, 7, 10, 11, 12, 13, 14, 15, 16, 17]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_Q3_anti_p_205) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_Q3_anti_p_205) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_Q3_anti_p_211) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_Q3_anti_p_211)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_anti_p_205) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_Q3_anti_p_205) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_anti_p_211) (fg_km4 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_anti_p_220)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_anti_p_205) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_Q3_anti_p_205) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_anti_p_211) (fg_km4 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_anti_p_229)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_anti_p_205) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_anti_p_205) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_anti_p_211) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_anti_p_211)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_anti_p_205) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_anti_p_205) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_anti_p_211) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_anti_p_211)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_anti_p_205) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_anti_p_205) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_anti_p_211) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_anti_p_211)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_1 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_anti_p_205) (fg_km1_d2 hn hn1_15 hr0_1 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_anti_p_205) (fg_km1_d2 hn hn0_15 hr1_1 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_anti_p_211) (fg_km1_d2 hn hn1_15 hr1_1 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_anti_p_211)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_1 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_anti_p_205) (fg_km1_d2 hn hn1_16 hr0_1 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_anti_p_205) (fg_km1_d2 hn hn0_16 hr1_1 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_anti_p_211) (fg_km1_d2 hn hn1_16 hr1_1 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_anti_p_211)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_1 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_anti_p_205) (fg_km1_d2 hn hn1_17 hr0_1 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_anti_p_205) (fg_km1_d2 hn hn0_17 hr1_1 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_anti_p_211) (fg_km1_d2 hn hn1_17 hr1_1 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_anti_p_211)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_anti_p_230) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_anti_p_230) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_anti_p_237) (fg_km1_d2 hn hn1_10 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_anti_p_237)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_anti_p_230) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_anti_p_230) (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_anti_p_237) (fg_km1_d2 hn hn1_11 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_anti_p_237)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_anti_p_230) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_anti_p_230) (fg_km1_d2 hn hn0_12 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_anti_p_237) (fg_km1_d2 hn hn1_12 hr1_7 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_anti_p_237)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_anti_p_230) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_anti_p_230) (fg_km1_d2 hn hn0_13 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_anti_p_237) (fg_km1_d2 hn hn1_13 hr1_7 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_anti_p_237)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_anti_p_230) (fg_km1_d1 hn hr0_7 rfl (le_of_ble rfl) s_Q3_anti_p_230) (fg_km1_d2 hn hn0_14 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_anti_p_237) (fg_km4 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_anti_p_248)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_7 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_anti_p_230) (fg_km1_d2 hn hn1_15 hr0_7 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_anti_p_230) (fg_km1_d2 hn hn0_15 hr1_7 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_anti_p_237) (fg_km1_d2 hn hn1_15 hr1_7 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_anti_p_237)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_7 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_anti_p_230) (fg_km1_d2 hn hn1_16 hr0_7 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_anti_p_230) (fg_km1_d2 hn hn0_16 hr1_7 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_anti_p_237) (fg_km1_d2 hn hn1_16 hr1_7 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_anti_p_237)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_7 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_anti_p_230) (fg_km1_d1 hn hr0_7 rfl (le_of_ble rfl) s_Q3_anti_p_230) (fg_km1_d2 hn hn0_17 hr1_7 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_anti_p_237) (fg_km4 hn hn1_7 hr1_7 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_anti_p_267)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_anti_p_220) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_anti_p_220) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_anti_p_229) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_anti_p_220)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_anti_p_220) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_anti_p_220) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_anti_p_270) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_anti_p_220)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_anti_p_220) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_anti_p_220) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_anti_p_274) (fg_km2_d2 hn hn1_10 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_anti_p_276)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_anti_p_220) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_anti_p_220) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_anti_p_248) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_anti_p_220)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_10 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_anti_p_220) (fg_km1_d2 hn hn1_15 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_anti_p_220) (fg_km2_d2 hn hn1_10 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_anti_p_279) (fg_km3 hn hn1_15 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_anti_p_220)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_anti_p_220) (fg_km1_d2 hn hn1_16 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_anti_p_220) (fg_km2_d2 hn hn1_10 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_anti_p_287) (fg_km2_d2 hn hn1_10 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_anti_p_289)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_10 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_anti_p_220) (fg_km1_d2 hn hn1_17 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_anti_p_220) (fg_km2_d2 hn hn1_10 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_anti_p_267) (fg_km3 hn hn1_17 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_anti_p_220)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_anti_p_229) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_anti_p_229) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_anti_p_270) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_anti_p_229)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_anti_p_229) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_anti_p_229) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_anti_p_274) (fg_km2_d2 hn hn1_11 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_anti_p_276)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_anti_p_229) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_anti_p_229) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_anti_p_248) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_anti_p_229)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_11 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_anti_p_229) (fg_km1_d2 hn hn1_15 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_anti_p_229) (fg_km2_d2 hn hn1_11 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_anti_p_279) (fg_km3 hn hn1_15 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_anti_p_229)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_11 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_anti_p_229) (fg_km1_d2 hn hn1_16 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_anti_p_229) (fg_km2_d2 hn hn1_11 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_anti_p_287) (fg_km2_d2 hn hn1_11 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_anti_p_289)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_11 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_anti_p_229) (fg_km1_d2 hn hn1_17 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_anti_p_229) (fg_km2_d2 hn hn1_11 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_anti_p_267) (fg_km3 hn hn1_17 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_anti_p_229)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_anti_p_270) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_anti_p_270) (fg_km5 hn hn0_13 hr1_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_anti_p_273 rfl (le_of_ble rfl) s_Q3_anti_p_270) (fg_km2_d1 hn hr1_13 rfl (le_of_ble rfl) s_Q3_anti_p_276)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_anti_p_270) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_anti_p_270) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_anti_p_248) (fg_km4 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_anti_p_248)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_12 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_anti_p_270) (fg_km1_d2 hn hn1_15 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_anti_p_270) (fg_km2_d2 hn hn1_12 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_anti_p_279) (fg_km5 hn hn1_15 hr1_12 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_anti_p_273 rfl (le_of_ble rfl) s_Q3_anti_p_270)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_12 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_anti_p_270) (fg_km1_d2 hn hn1_16 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_anti_p_270) (fg_km2_d2 hn hn1_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_anti_p_287) (fg_km2_d2 hn hn1_12 hr1_12 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_anti_p_289)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_12 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_anti_p_270) (fg_km1_d2 hn hn1_17 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_anti_p_270) (fg_km2_d2 hn hn1_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_anti_p_267) (fg_km4 hn hn1_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_anti_p_267)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_anti_p_274) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_anti_p_274) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_anti_p_276) (fg_km1_d2 hn hn1_14 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_anti_p_276)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_13 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_anti_p_274) (fg_km1_d2 hn hn1_15 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_anti_p_274) (fg_km1_d2 hn hn0_15 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_anti_p_276) (fg_km1_d2 hn hn1_15 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_anti_p_276)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_13 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_anti_p_274) (fg_km1_d2 hn hn1_16 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_anti_p_274) (fg_km1_d2 hn hn0_16 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_anti_p_276) (fg_km1_d2 hn hn1_16 hr1_13 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_anti_p_276)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_anti_p_274) (fg_km1_d2 hn hn1_17 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_anti_p_274) (fg_km1_d2 hn hn0_17 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_anti_p_276) (fg_km1_d2 hn hn1_17 hr1_13 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_anti_p_276)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_14 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_anti_p_248) (fg_km1_d2 hn hn1_15 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_anti_p_248) (fg_km2_d2 hn hn1_14 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_anti_p_279) (fg_km3 hn hn1_15 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_anti_p_248)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_anti_p_248) (fg_km1_d2 hn hn1_16 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_anti_p_248) (fg_km2_d2 hn hn1_14 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_anti_p_287) (fg_km2_d2 hn hn1_14 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_anti_p_289)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_anti_p_248) (fg_km1_d2 hn hn1_17 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_anti_p_248) (fg_km2_d2 hn hn1_14 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_anti_p_267) (fg_km3 hn hn1_17 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_anti_p_248)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_anti_p_279) (fg_km1_d2 hn hn1_16 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_anti_p_279) (fg_km5 hn hn0_16 hr1_15 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_anti_p_286 rfl (le_of_ble rfl) s_Q3_anti_p_279) (fg_km2_d1 hn hr1_16 rfl (le_of_ble rfl) s_Q3_anti_p_289)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_15 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_anti_p_279) (fg_km1_d2 hn hn1_17 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_anti_p_279) (fg_km2_d2 hn hn1_15 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_anti_p_267) (fg_km4 hn hn1_15 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_anti_p_267)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_anti_p_287) (fg_km1_d2 hn hn1_17 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_anti_p_287) (fg_km1_d2 hn hn0_17 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_anti_p_289) (fg_km1_d2 hn hn1_17 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_anti_p_289)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_Q3_anti_p_291 : FcLB (evalCNF [[12, 13], [15, 16], [1, 10, 11], [6, 13, 16], [7, 14, 17], [10, 12, 14], [11, 15, 17]]) 15 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_anti_p_203 s_Q3_anti_p_290

theorem s_Q3_anti_p_292 : FcLB (evalCNF [[12, 13], [1, 10, 11], [6, 13, 16], [7, 14, 17], [9, 15, 16], [10, 12, 14], [11, 15, 17]]) 16 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_291

theorem s_Q3_anti_p_293 : FcLB (evalCNF [[1, 10, 11], [6, 13, 16], [7, 14, 17], [8, 12, 13], [9, 15, 16], [10, 12, 14], [11, 15, 17]]) 17 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_292

theorem s_Q3_anti_p_294 : FcLB (evalCNF [[0, 8, 9], [1, 10, 11], [6, 13, 16], [7, 14, 17], [8, 12, 13], [9, 15, 16], [10, 12, 14], [11, 15, 17]]) 19 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_anti_p_175 s_Q3_anti_p_293

theorem s_Q3_anti_p_295 : FcLB (evalCNF [[0, 8, 9], [1, 10, 11], [6, 13, 16], [7, 14, 17], [8, 12, 13], [9, 15, 16], [10, 12, 14], [5, 11, 15, 17]]) 20 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_294

theorem s_Q3_anti_p_296 : FcLB (evalCNF [[0, 8, 9], [1, 10, 11], [6, 13, 16], [7, 14, 17], [8, 12, 13], [10, 12, 14], [4, 9, 15, 16], [5, 11, 15, 17]]) 21 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_295

theorem s_Q3_anti_p_297 : FcLB (evalCNF [[0, 8, 9], [1, 10, 11], [6, 13, 16], [7, 14, 17], [8, 12, 13], [3, 10, 12, 14], [4, 9, 15, 16], [5, 11, 15, 17]]) 22 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_296

theorem s_Q3_anti_p_298 : FcLB (evalCNF [[0, 8, 9], [1, 10, 11], [6, 13, 16], [7, 14, 17], [2, 8, 12, 13], [3, 10, 12, 14], [4, 9, 15, 16], [5, 11, 15, 17]]) 23 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_297

end FcKernel.Certs
