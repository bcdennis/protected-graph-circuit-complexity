import FcKernel.CertHelpers
import FcKernel.Certs.Grid3x3_spk_p_c0

namespace FcKernel.Certs

theorem s_Grid3x3_spk_p_250 : FcLB (evalCNF [[13], [15, 17], [17, 19]]) 3 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_249

theorem s_Grid3x3_spk_p_251 : FcLB (evalCNF [[13], [18], [15, 17], [17, 19]]) 4 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_250

theorem s_Grid3x3_spk_p_252 : FcLB (evalCNF [[13, 15], [15, 17]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Grid3x3_spk_p_253 : FcLB (evalCNF [[19], [13, 15], [15, 17]]) 3 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_252

theorem s_Grid3x3_spk_p_254 : FcLB (evalCNF [[14], [19], [13, 15], [15, 17]]) 4 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_253

theorem s_Grid3x3_spk_p_255 : FcLB (evalCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]]) 8 :=
  have hn : isNormCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] = true := rfl
  have hr0_13 : restrictCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 13 false = [[14], [15], [17, 19], [18, 19]] := rfl
  have hn0_13 : isNormCNF [[14], [15], [17, 19], [18, 19]] = true := rfl
  have hr1_13 : restrictCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 13 true = [[14, 18], [15, 17], [17, 19], [18, 19]] := rfl
  have hr0_14 : restrictCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 14 false = [[13], [18], [15, 17], [17, 19]] := rfl
  have hn0_14 : isNormCNF [[13], [18], [15, 17], [17, 19]] = true := rfl
  have hr1_14 : restrictCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 14 true = [[13, 15], [15, 17], [17, 19], [18, 19]] := rfl
  have hn1_14 : isNormCNF [[13, 15], [15, 17], [17, 19], [18, 19]] = true := rfl
  have hr0_15 : restrictCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 15 false = [[13], [17], [14, 18], [18, 19]] := rfl
  have hn0_15 : isNormCNF [[13], [17], [14, 18], [18, 19]] = true := rfl
  have hr1_15 : restrictCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 15 true = [[13, 14], [14, 18], [17, 19], [18, 19]] := rfl
  have hn1_15 : isNormCNF [[13, 14], [14, 18], [17, 19], [18, 19]] = true := rfl
  have hr0_17 : restrictCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 17 false = [[15], [19], [13, 14], [14, 18]] := rfl
  have hn0_17 : isNormCNF [[15], [19], [13, 14], [14, 18]] = true := rfl
  have hr1_17 : restrictCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 17 true = [[13, 14], [13, 15], [14, 18], [18, 19]] := rfl
  have hn1_17 : isNormCNF [[13, 14], [13, 15], [14, 18], [18, 19]] = true := rfl
  have hr0_18 : restrictCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 18 false = [[14], [19], [13, 15], [15, 17]] := rfl
  have hn0_18 : isNormCNF [[14], [19], [13, 15], [15, 17]] = true := rfl
  have hr1_18 : restrictCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 18 true = [[13, 14], [13, 15], [15, 17], [17, 19]] := rfl
  have hn1_18 : isNormCNF [[13, 14], [13, 15], [15, 17], [17, 19]] = true := rfl
  have hr0_19 : restrictCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 19 false = [[17], [18], [13, 14], [13, 15]] := rfl
  have hn0_19 : isNormCNF [[17], [18], [13, 14], [13, 15]] = true := rfl
  have hr1_19 : restrictCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 19 true = [[13, 14], [13, 15], [14, 18], [15, 17]] := rfl
  have hn1_19 : isNormCNF [[13, 14], [13, 15], [14, 18], [15, 17]] = true := rfl
  cnf_first_gate (vs := [13, 14, 15, 17, 18, 19]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_245 rfl (le_of_ble rfl) s_Grid3x3_spk_p_234) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_238) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_234) (fg_km1_d2 hn hn1_14 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_234)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_13 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_245 rfl (le_of_ble rfl) s_Grid3x3_spk_p_234) (fg_km2_d2 hn hn0_13 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_239) (fg_km1_d2 hn hn0_15 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_234) (fg_km1_d2 hn hn1_15 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_234)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_13 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_245 rfl (le_of_ble rfl) s_Grid3x3_spk_p_234) (fg_km2_d2 hn hn0_13 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_236) (fg_km1_d2 hn hn0_17 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_234) (fg_km1_d2 hn hn1_17 hr1_13 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_234)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_13 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_245 rfl (le_of_ble rfl) s_Grid3x3_spk_p_234) (fg_km2_d2 hn hn0_13 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_237) (fg_km1_d2 hn hn0_18 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_234) (fg_km1_d2 hn hn1_18 hr1_13 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_234)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_19 hr0_13 hr1_13 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_245 rfl (le_of_ble rfl) s_Grid3x3_spk_p_234) (fg_km2_d2 hn hn0_13 hr0_13 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_235) (fg_km1_d2 hn hn0_19 hr1_13 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_234) (fg_km1_d2 hn hn1_19 hr1_13 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_234)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_14 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_251 rfl (le_of_ble rfl) s_Grid3x3_spk_p_238) (fg_km2_d2 hn hn0_14 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_239) (fg_km1_d2 hn hn0_15 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_238) (fg_km1_d2 hn hn1_15 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_238)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_14 hr0_14 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_242 rfl (le_of_ble rfl) s_Grid3x3_spk_p_236) (fg_km2_d2 hn hn0_14 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_236) (fg_km1_d2 hn hn0_17 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_238) (fg_km2_d2 hn hn1_14 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_236)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_14 hr0_14 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_254 rfl (le_of_ble rfl) s_Grid3x3_spk_p_237) (fg_km2_d2 hn hn0_14 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_237) (fg_km1_d2 hn hn0_18 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_238) (fg_km2_d2 hn hn1_14 hr1_14 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_237)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_14 hr0_14 hr0_19 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_248 rfl (le_of_ble rfl) s_Grid3x3_spk_p_235) (fg_km2_d2 hn hn0_14 hr0_14 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_235) (fg_km1_d2 hn hn0_19 hr1_14 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_238) (fg_km2_d2 hn hn1_14 hr1_14 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_235)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_15 hr0_15 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_242 rfl (le_of_ble rfl) s_Grid3x3_spk_p_236) (fg_km2_d2 hn hn0_15 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_236) (fg_km1_d2 hn hn0_17 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_239) (fg_km2_d2 hn hn1_15 hr1_15 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_236)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_15 hr0_15 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_254 rfl (le_of_ble rfl) s_Grid3x3_spk_p_237) (fg_km2_d2 hn hn0_15 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_237) (fg_km1_d2 hn hn0_18 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_239) (fg_km2_d2 hn hn1_15 hr1_15 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_237)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_15 hr0_15 hr0_19 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_248 rfl (le_of_ble rfl) s_Grid3x3_spk_p_235) (fg_km2_d2 hn hn0_15 hr0_15 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_235) (fg_km1_d2 hn hn0_19 hr1_15 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_239) (fg_km2_d2 hn hn1_15 hr1_15 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_235)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_17 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_242 rfl (le_of_ble rfl) s_Grid3x3_spk_p_236) (fg_km2_d2 hn hn0_17 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_237) (fg_km1_d2 hn hn0_18 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_236) (fg_km1_d2 hn hn1_18 hr1_17 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_236)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_17 hr0_17 hr0_19 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_248 rfl (le_of_ble rfl) s_Grid3x3_spk_p_235) (fg_km2_d2 hn hn0_17 hr0_17 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_235) (fg_km1_d2 hn hn0_19 hr1_17 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_236) (fg_km2_d2 hn hn1_17 hr1_17 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_235)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_18 hr0_18 hr0_19 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_248 rfl (le_of_ble rfl) s_Grid3x3_spk_p_235) (fg_km2_d2 hn hn0_18 hr0_18 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_235) (fg_km1_d2 hn hn0_19 hr1_18 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_237) (fg_km2_d2 hn hn1_18 hr1_18 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_235)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_Grid3x3_spk_p_256 : FcLB (evalCNF [[13, 14], [14, 18], [15, 17], [17, 19], [13, 15, 16], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_255

theorem s_Grid3x3_spk_p_257 : FcLB (evalCNF [[14, 18], [15, 17], [17, 19], [10, 13, 14], [13, 15, 16], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_256

theorem s_Grid3x3_spk_p_258 : FcLB (evalCNF [[14, 18], [17, 19], [10, 13, 14], [13, 15, 16], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_67

theorem s_Grid3x3_spk_p_259 : FcLB (evalCNF [[14, 18], [17, 19], [10, 13, 14], [12, 15, 17], [13, 15, 16], [16, 18, 19]]) 12 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_257 s_Grid3x3_spk_p_258

theorem s_Grid3x3_spk_p_260 : FcLB (evalCNF [[9, 10], [14, 18], [17, 19], [10, 13, 14], [12, 15, 17], [13, 15, 16], [16, 18, 19]]) 13 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_259

theorem s_Grid3x3_spk_p_261 : FcLB (evalCNF [[9, 10], [9, 11], [11, 12], [13, 15], [17, 19], [18, 19], [12, 15, 17]]) 11 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_149

theorem s_Grid3x3_spk_p_262 : FcLB (evalCNF [[14, 18], [17, 19], [18, 19]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_263 : FcLB (evalCNF [[10], [14, 18], [17, 19], [18, 19]]) 5 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_262

theorem s_Grid3x3_spk_p_264 : FcLB (evalCNF [[10, 14], [14, 18], [17, 19], [18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_265 : FcLB (evalCNF [[9, 10], [10, 14], [14, 18], [17, 19], [18, 19]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_263 s_Grid3x3_spk_p_264

theorem s_Grid3x3_spk_p_266 : FcLB (evalCNF [[11], [9, 10], [10, 14], [14, 18], [17, 19], [18, 19]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_265

theorem s_Grid3x3_spk_p_267 : FcLB (evalCNF [[9, 10], [9, 11], [10, 14]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_268 : FcLB (evalCNF [[18], [9, 10], [9, 11], [10, 14]]) 5 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_267

theorem s_Grid3x3_spk_p_269 : FcLB (evalCNF [[9, 10], [9, 11], [10, 14], [14, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_270 : FcLB (evalCNF [[9, 10], [9, 11], [10, 14], [14, 18], [18, 19]]) 7 :=
  cnf_split2 (v := 19) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_268 s_Grid3x3_spk_p_269

theorem s_Grid3x3_spk_p_271 : FcLB (evalCNF [[9, 10], [9, 11], [10, 14], [14, 18], [17, 19], [18, 19]]) 8 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_270

theorem s_Grid3x3_spk_p_272 : FcLB (evalCNF [[9, 10], [9, 11], [10, 14], [11, 12], [14, 18], [17, 19], [18, 19]]) 10 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_266 s_Grid3x3_spk_p_271

theorem s_Grid3x3_spk_p_273 : FcLB (evalCNF [[9, 10], [9, 11], [11, 12], [14, 18], [17, 19], [18, 19], [10, 13, 14]]) 11 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_272

theorem s_Grid3x3_spk_p_274 : FcLB (evalCNF [[13], [14, 18]]) 2 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_58

theorem s_Grid3x3_spk_p_275 : FcLB (evalCNF [[13, 15], [14, 18]]) 3 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_274

theorem s_Grid3x3_spk_p_276 : FcLB (evalCNF [[10], [13, 15], [14, 18]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_275

theorem s_Grid3x3_spk_p_277 : FcLB (evalCNF [[9]]) 0 :=
  cnf_triv [[9]]

theorem s_Grid3x3_spk_p_278 : FcLB (evalCNF [[9, 10]]) 1 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_277

theorem s_Grid3x3_spk_p_279 : FcLB (evalCNF [[13], [9, 10]]) 2 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_278

theorem s_Grid3x3_spk_p_280 : FcLB (evalCNF [[9, 10], [13, 15]]) 3 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_279

theorem s_Grid3x3_spk_p_281 : FcLB (evalCNF [[14], [9, 10], [13, 15]]) 4 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_280

theorem s_Grid3x3_spk_p_282 : FcLB (evalCNF [[14], [13, 15]]) 2 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_37

theorem s_Grid3x3_spk_p_283 : FcLB (evalCNF [[10], [14], [13, 15]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_282

theorem s_Grid3x3_spk_p_284 : FcLB (evalCNF [[9, 10], [13, 15], [14, 18], [10, 13, 14]]) 7 :=
  cnf_f1_pair_cc (v1 := 9) (v2 := 18) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_spk_p_25 s_Grid3x3_spk_p_24 s_Grid3x3_spk_p_276 s_Grid3x3_spk_p_281 s_Grid3x3_spk_p_283

theorem s_Grid3x3_spk_p_285 : FcLB (evalCNF [[19], [9, 10], [13, 15], [14, 18], [10, 13, 14]]) 8 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_284

theorem s_Grid3x3_spk_p_286 : FcLB (evalCNF [[9, 10], [13, 15], [14, 18], [18, 19], [10, 13, 14]]) 8 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_284

theorem s_Grid3x3_spk_p_287 : FcLB (evalCNF [[9, 10], [13, 15], [14, 18], [17, 19], [18, 19], [10, 13, 14]]) 10 :=
  cnf_split2 (v := 17) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_285 s_Grid3x3_spk_p_286

theorem s_Grid3x3_spk_p_288 : FcLB (evalCNF [[9, 10], [9, 11], [13, 15], [14, 18], [17, 19], [18, 19], [10, 13, 14]]) 11 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_287

theorem s_Grid3x3_spk_p_289 : FcLB (evalCNF [[13, 15], [14, 18], [15, 17], [17, 19], [18, 19], [10, 13, 14]]) 9 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_173

theorem s_Grid3x3_spk_p_290 : FcLB (evalCNF [[9, 10], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19], [10, 13, 14]]) 10 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_289

theorem s_Grid3x3_spk_p_291 : FcLB (evalCNF [[9, 10], [13, 15], [14, 18], [17, 19], [18, 19], [10, 13, 14], [12, 15, 17]]) 12 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_290 s_Grid3x3_spk_p_287

theorem s_Grid3x3_spk_p_292 : FcLB (evalCNF [[9, 10], [9, 11], [11, 12], [13, 15], [14, 18], [18, 19], [10, 13, 14]]) 11 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_43

theorem s_Grid3x3_spk_p_293 : FcLB (evalCNF [[13, 14], [13, 15], [14, 18], [17, 19], [18, 19], [12, 15, 17]]) 9 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_255

theorem s_Grid3x3_spk_p_294 : FcLB (evalCNF [[11, 12], [13, 14], [13, 15], [14, 18], [17, 19], [18, 19], [12, 15, 17]]) 10 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_293

theorem s_Grid3x3_spk_p_295 : FcLB (evalCNF [[15], [17, 19]]) 2 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_186

theorem s_Grid3x3_spk_p_296 : FcLB (evalCNF [[13, 15], [17, 19]]) 3 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_295

theorem s_Grid3x3_spk_p_297 : FcLB (evalCNF [[12], [13, 15], [17, 19]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_296

theorem s_Grid3x3_spk_p_298 : FcLB (evalCNF [[11]]) 0 :=
  cnf_triv [[11]]

theorem s_Grid3x3_spk_p_299 : FcLB (evalCNF [[11, 12]]) 1 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_298

theorem s_Grid3x3_spk_p_300 : FcLB (evalCNF [[15], [11, 12]]) 2 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_299

theorem s_Grid3x3_spk_p_301 : FcLB (evalCNF [[11, 12], [13, 15]]) 3 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_300

theorem s_Grid3x3_spk_p_302 : FcLB (evalCNF [[17], [11, 12], [13, 15]]) 4 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_301

theorem s_Grid3x3_spk_p_303 : FcLB (evalCNF [[17], [13, 15]]) 2 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_143

theorem s_Grid3x3_spk_p_304 : FcLB (evalCNF [[12], [17], [13, 15]]) 3 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_303

theorem s_Grid3x3_spk_p_305 : FcLB (evalCNF [[11, 12], [13, 15], [17, 19], [12, 15, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 11) (v2 := 19) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_spk_p_138 s_Grid3x3_spk_p_137 s_Grid3x3_spk_p_297 s_Grid3x3_spk_p_302 s_Grid3x3_spk_p_304

theorem s_Grid3x3_spk_p_306 : FcLB (evalCNF [[18], [11, 12], [13, 15], [17, 19], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_305

theorem s_Grid3x3_spk_p_307 : FcLB (evalCNF [[11, 12], [13, 15], [17, 19], [18, 19], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_305

theorem s_Grid3x3_spk_p_308 : FcLB (evalCNF [[11, 12], [13, 15], [14, 18], [17, 19], [18, 19], [12, 15, 17]]) 10 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_306 s_Grid3x3_spk_p_307

theorem s_Grid3x3_spk_p_309 : FcLB (evalCNF [[11, 12], [13, 15], [14, 18], [17, 19], [18, 19], [10, 13, 14], [12, 15, 17]]) 12 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_294 s_Grid3x3_spk_p_308

theorem s_Grid3x3_spk_p_310 : FcLB (evalCNF [[9, 11], [11, 12], [13, 15], [14, 18], [17, 19], [18, 19], [12, 15, 17]]) 11 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_308

theorem s_Grid3x3_spk_p_311 : FcLB (evalCNF [[14, 18], [17, 19], [18, 19]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_312 : FcLB (evalCNF [[12], [14, 18], [17, 19], [18, 19]]) 5 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_311

theorem s_Grid3x3_spk_p_313 : FcLB (evalCNF [[12, 17], [14, 18], [17, 19], [18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_314 : FcLB (evalCNF [[11, 12], [12, 17], [14, 18], [17, 19], [18, 19]]) 7 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_312 s_Grid3x3_spk_p_313

theorem s_Grid3x3_spk_p_315 : FcLB (evalCNF [[9], [11, 12], [12, 17], [14, 18], [17, 19], [18, 19]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_314

theorem s_Grid3x3_spk_p_316 : FcLB (evalCNF [[9, 11], [11, 12], [12, 17]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_317 : FcLB (evalCNF [[19], [9, 11], [11, 12], [12, 17]]) 5 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_316

theorem s_Grid3x3_spk_p_318 : FcLB (evalCNF [[9, 11], [11, 12], [12, 17], [17, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_319 : FcLB (evalCNF [[9, 11], [11, 12], [12, 17], [17, 19], [18, 19]]) 7 :=
  cnf_split2 (v := 18) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_317 s_Grid3x3_spk_p_318

theorem s_Grid3x3_spk_p_320 : FcLB (evalCNF [[9, 11], [11, 12], [12, 17], [14, 18], [17, 19], [18, 19]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_319

theorem s_Grid3x3_spk_p_321 : FcLB (evalCNF [[9, 10], [9, 11], [11, 12], [12, 17], [14, 18], [17, 19], [18, 19]]) 10 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_315 s_Grid3x3_spk_p_320

theorem s_Grid3x3_spk_p_322 : FcLB (evalCNF [[9, 10], [9, 11], [11, 12], [14, 18], [17, 19], [18, 19], [12, 15, 17]]) 11 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_321

theorem s_Grid3x3_spk_p_323 : FcLB (evalCNF [[9, 10], [9, 11]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Grid3x3_spk_p_324 : FcLB (evalCNF [[13], [9, 10], [9, 11]]) 3 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_323

theorem s_Grid3x3_spk_p_325 : FcLB (evalCNF [[12], [13], [9, 10], [9, 11]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_324

theorem s_Grid3x3_spk_p_326 : FcLB (evalCNF [[9, 11], [11, 12]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Grid3x3_spk_p_327 : FcLB (evalCNF [[15], [9, 11], [11, 12]]) 3 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_326

theorem s_Grid3x3_spk_p_328 : FcLB (evalCNF [[10], [15], [9, 11], [11, 12]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_327

theorem s_Grid3x3_spk_p_329 : FcLB (evalCNF [[9, 10], [9, 11], [10, 13], [11, 12], [12, 15], [13, 15]]) 8 :=
  have hn : isNormCNF [[9, 10], [9, 11], [10, 13], [11, 12], [12, 15], [13, 15]] = true := rfl
  have hr0_9 : restrictCNF [[9, 10], [9, 11], [10, 13], [11, 12], [12, 15], [13, 15]] 9 false = [[10], [11], [12, 15], [13, 15]] := rfl
  have hn0_9 : isNormCNF [[10], [11], [12, 15], [13, 15]] = true := rfl
  have hr1_9 : restrictCNF [[9, 10], [9, 11], [10, 13], [11, 12], [12, 15], [13, 15]] 9 true = [[10, 13], [11, 12], [12, 15], [13, 15]] := rfl
  have hn1_9 : isNormCNF [[10, 13], [11, 12], [12, 15], [13, 15]] = true := rfl
  have hr0_10 : restrictCNF [[9, 10], [9, 11], [10, 13], [11, 12], [12, 15], [13, 15]] 10 false = [[9], [13], [11, 12], [12, 15]] := rfl
  have hn0_10 : isNormCNF [[9], [13], [11, 12], [12, 15]] = true := rfl
  have hr1_10 : restrictCNF [[9, 10], [9, 11], [10, 13], [11, 12], [12, 15], [13, 15]] 10 true = [[9, 11], [11, 12], [12, 15], [13, 15]] := rfl
  have hn1_10 : isNormCNF [[9, 11], [11, 12], [12, 15], [13, 15]] = true := rfl
  have hr0_11 : restrictCNF [[9, 10], [9, 11], [10, 13], [11, 12], [12, 15], [13, 15]] 11 false = [[9], [12], [10, 13], [13, 15]] := rfl
  have hn0_11 : isNormCNF [[9], [12], [10, 13], [13, 15]] = true := rfl
  have hr1_11 : restrictCNF [[9, 10], [9, 11], [10, 13], [11, 12], [12, 15], [13, 15]] 11 true = [[9, 10], [10, 13], [12, 15], [13, 15]] := rfl
  have hr0_12 : restrictCNF [[9, 10], [9, 11], [10, 13], [11, 12], [12, 15], [13, 15]] 12 false = [[11], [15], [9, 10], [10, 13]] := rfl
  have hn0_12 : isNormCNF [[11], [15], [9, 10], [10, 13]] = true := rfl
  have hr1_12 : restrictCNF [[9, 10], [9, 11], [10, 13], [11, 12], [12, 15], [13, 15]] 12 true = [[9, 10], [9, 11], [10, 13], [13, 15]] := rfl
  have hn1_12 : isNormCNF [[9, 10], [9, 11], [10, 13], [13, 15]] = true := rfl
  have hr0_13 : restrictCNF [[9, 10], [9, 11], [10, 13], [11, 12], [12, 15], [13, 15]] 13 false = [[10], [15], [9, 11], [11, 12]] := rfl
  have hn0_13 : isNormCNF [[10], [15], [9, 11], [11, 12]] = true := rfl
  have hr1_13 : restrictCNF [[9, 10], [9, 11], [10, 13], [11, 12], [12, 15], [13, 15]] 13 true = [[9, 10], [9, 11], [11, 12], [12, 15]] := rfl
  have hn1_13 : isNormCNF [[9, 10], [9, 11], [11, 12], [12, 15]] = true := rfl
  have hr0_15 : restrictCNF [[9, 10], [9, 11], [10, 13], [11, 12], [12, 15], [13, 15]] 15 false = [[12], [13], [9, 10], [9, 11]] := rfl
  have hn0_15 : isNormCNF [[12], [13], [9, 10], [9, 11]] = true := rfl
  have hr1_15 : restrictCNF [[9, 10], [9, 11], [10, 13], [11, 12], [12, 15], [13, 15]] 15 true = [[9, 10], [9, 11], [10, 13], [11, 12]] := rfl
  have hn1_15 : isNormCNF [[9, 10], [9, 11], [10, 13], [11, 12]] = true := rfl
  cnf_first_gate (vs := [9, 10, 11, 12, 13, 15]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_130 rfl (le_of_ble rfl) s_Grid3x3_spk_p_117) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_117) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_116) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_117)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_20 rfl (le_of_ble rfl) s_Grid3x3_spk_p_3) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_3) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_116) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_3)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_133 rfl (le_of_ble rfl) s_Grid3x3_spk_p_116) (fg_km2_d2 hn hn0_9 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_115) (fg_km1_d2 hn hn0_12 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_116) (fg_km1_d2 hn hn1_12 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_116)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_328 rfl (le_of_ble rfl) s_Grid3x3_spk_p_5) (fg_km2_d2 hn hn0_9 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_5) (fg_km1_d2 hn hn0_13 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_116) (fg_km2_d2 hn hn1_9 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_5)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_325 rfl (le_of_ble rfl) s_Grid3x3_spk_p_118) (fg_km2_d2 hn hn0_9 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_118) (fg_km1_d2 hn hn0_15 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_116) (fg_km2_d2 hn hn1_9 hr1_9 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_118)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_20 rfl (le_of_ble rfl) s_Grid3x3_spk_p_3) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_3) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_117) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_3)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_130 rfl (le_of_ble rfl) s_Grid3x3_spk_p_117) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_115) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_117) (fg_km1_d2 hn hn1_12 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_117)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_328 rfl (le_of_ble rfl) s_Grid3x3_spk_p_5) (fg_km2_d2 hn hn0_10 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_5) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_117) (fg_km2_d2 hn hn1_10 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_5)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_325 rfl (le_of_ble rfl) s_Grid3x3_spk_p_118) (fg_km2_d2 hn hn0_10 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_118) (fg_km1_d2 hn hn0_15 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_117) (fg_km2_d2 hn hn1_10 hr1_10 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_118)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_20 rfl (le_of_ble rfl) s_Grid3x3_spk_p_3) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_115) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_3) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_3)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_20 rfl (le_of_ble rfl) s_Grid3x3_spk_p_3) (fg_km2_d2 hn hn0_11 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_5) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_3) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_3)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_11 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_20 rfl (le_of_ble rfl) s_Grid3x3_spk_p_3) (fg_km2_d2 hn hn0_11 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_118) (fg_km1_d2 hn hn0_15 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_3) (fg_km1_d2 hn hn1_15 hr1_11 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_3)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_328 rfl (le_of_ble rfl) s_Grid3x3_spk_p_5) (fg_km2_d2 hn hn0_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_5) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_115) (fg_km2_d2 hn hn1_12 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_5)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_325 rfl (le_of_ble rfl) s_Grid3x3_spk_p_118) (fg_km2_d2 hn hn0_12 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_118) (fg_km1_d2 hn hn0_15 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_115) (fg_km2_d2 hn hn1_12 hr1_12 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_118)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_13 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_328 rfl (le_of_ble rfl) s_Grid3x3_spk_p_5) (fg_km2_d2 hn hn0_13 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_118) (fg_km1_d2 hn hn0_15 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_5) (fg_km1_d2 hn hn1_15 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_5)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_Grid3x3_spk_p_330 : FcLB (evalCNF [[9, 10], [9, 11], [10, 13], [11, 12], [13, 15], [12, 15, 17]]) 9 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_329

theorem s_Grid3x3_spk_p_331 : FcLB (evalCNF [[9, 10], [9, 11], [10, 13], [11, 12], [13, 15], [17, 19], [12, 15, 17]]) 10 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_330

theorem s_Grid3x3_spk_p_332 : FcLB (evalCNF [[18], [9, 10], [9, 11], [10, 13], [11, 12], [13, 15], [17, 19], [12, 15, 17]]) 11 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_331

theorem s_Grid3x3_spk_p_333 : FcLB (evalCNF [[11], [9, 10], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19], [10, 13, 14]]) 11 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_290

theorem s_Grid3x3_spk_p_334 : FcLB (evalCNF [[15], [9, 10], [9, 11], [10, 14], [11, 12], [14, 18], [17, 19], [18, 19]]) 11 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_272

theorem s_Grid3x3_spk_p_335 : FcLB (evalCNF [[9], [11, 12], [13, 14], [13, 15], [14, 18], [17, 19], [18, 19], [12, 15, 17]]) 11 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_294

theorem s_Grid3x3_spk_p_336 : FcLB (evalCNF [[19], [9, 10], [9, 11], [11, 12], [12, 15], [13, 15], [14, 18], [10, 13, 14]]) 11 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_23

theorem s_Grid3x3_spk_p_337 : FcLB (evalCNF [[13], [9, 10], [9, 11], [11, 12], [12, 17], [14, 18], [17, 19], [18, 19]]) 11 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_321

set_option maxHeartbeats 4000000 in
theorem s_Grid3x3_spk_p_338 : FcLB (evalCNF [[9, 10], [9, 11], [11, 12], [13, 15], [14, 18], [17, 19], [18, 19], [10, 13, 14], [12, 15, 17]]) 14 :=
  have hn : isNormCNF [[9, 10], [9, 11], [11, 12], [13, 15], [14, 18], [17, 19], [18, 19], [10, 13, 14], [12, 15, 17]] = true := rfl
  have hr0_9 : restrictCNF [[9, 10], [9, 11], [11, 12], [13, 15], [14, 18], [17, 19], [18, 19], [10, 13, 14], [12, 15, 17]] 9 false = [[10], [11], [13, 15], [14, 18], [17, 19], [18, 19], [12, 15, 17]] := rfl
  have hn0_9 : isNormCNF [[10], [11], [13, 15], [14, 18], [17, 19], [18, 19], [12, 15, 17]] = true := rfl
  have hr1_9 : restrictCNF [[9, 10], [9, 11], [11, 12], [13, 15], [14, 18], [17, 19], [18, 19], [10, 13, 14], [12, 15, 17]] 9 true = [[11, 12], [13, 15], [14, 18], [17, 19], [18, 19], [10, 13, 14], [12, 15, 17]] := rfl
  have hn1_9 : isNormCNF [[11, 12], [13, 15], [14, 18], [17, 19], [18, 19], [10, 13, 14], [12, 15, 17]] = true := rfl
  have hr0_10 : restrictCNF [[9, 10], [9, 11], [11, 12], [13, 15], [14, 18], [17, 19], [18, 19], [10, 13, 14], [12, 15, 17]] 10 false = [[9], [11, 12], [13, 14], [13, 15], [14, 18], [17, 19], [18, 19], [12, 15, 17]] := rfl
  have hn0_10 : isNormCNF [[9], [11, 12], [13, 14], [13, 15], [14, 18], [17, 19], [18, 19], [12, 15, 17]] = true := rfl
  have hr1_10 : restrictCNF [[9, 10], [9, 11], [11, 12], [13, 15], [14, 18], [17, 19], [18, 19], [10, 13, 14], [12, 15, 17]] 10 true = [[9, 11], [11, 12], [13, 15], [14, 18], [17, 19], [18, 19], [12, 15, 17]] := rfl
  have hn1_10 : isNormCNF [[9, 11], [11, 12], [13, 15], [14, 18], [17, 19], [18, 19], [12, 15, 17]] = true := rfl
  have hr0_11 : restrictCNF [[9, 10], [9, 11], [11, 12], [13, 15], [14, 18], [17, 19], [18, 19], [10, 13, 14], [12, 15, 17]] 11 false = [[9], [12], [13, 15], [14, 18], [17, 19], [18, 19], [10, 13, 14]] := rfl
  have hn0_11 : isNormCNF [[9], [12], [13, 15], [14, 18], [17, 19], [18, 19], [10, 13, 14]] = true := rfl
  have hr1_11 : restrictCNF [[9, 10], [9, 11], [11, 12], [13, 15], [14, 18], [17, 19], [18, 19], [10, 13, 14], [12, 15, 17]] 11 true = [[9, 10], [13, 15], [14, 18], [17, 19], [18, 19], [10, 13, 14], [12, 15, 17]] := rfl
  have hn1_11 : isNormCNF [[9, 10], [13, 15], [14, 18], [17, 19], [18, 19], [10, 13, 14], [12, 15, 17]] = true := rfl
  have hr0_12 : restrictCNF [[9, 10], [9, 11], [11, 12], [13, 15], [14, 18], [17, 19], [18, 19], [10, 13, 14], [12, 15, 17]] 12 false = [[11], [9, 10], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19], [10, 13, 14]] := rfl
  have hn0_12 : isNormCNF [[11], [9, 10], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19], [10, 13, 14]] = true := rfl
  have hr1_12 : restrictCNF [[9, 10], [9, 11], [11, 12], [13, 15], [14, 18], [17, 19], [18, 19], [10, 13, 14], [12, 15, 17]] 12 true = [[9, 10], [9, 11], [13, 15], [14, 18], [17, 19], [18, 19], [10, 13, 14]] := rfl
  have hn1_12 : isNormCNF [[9, 10], [9, 11], [13, 15], [14, 18], [17, 19], [18, 19], [10, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[9, 10], [9, 11], [11, 12], [13, 15], [14, 18], [17, 19], [18, 19], [10, 13, 14], [12, 15, 17]] 13 false = [[15], [9, 10], [9, 11], [10, 14], [11, 12], [14, 18], [17, 19], [18, 19]] := rfl
  have hn0_13 : isNormCNF [[15], [9, 10], [9, 11], [10, 14], [11, 12], [14, 18], [17, 19], [18, 19]] = true := rfl
  have hr1_13 : restrictCNF [[9, 10], [9, 11], [11, 12], [13, 15], [14, 18], [17, 19], [18, 19], [10, 13, 14], [12, 15, 17]] 13 true = [[9, 10], [9, 11], [11, 12], [14, 18], [17, 19], [18, 19], [12, 15, 17]] := rfl
  have hn1_13 : isNormCNF [[9, 10], [9, 11], [11, 12], [14, 18], [17, 19], [18, 19], [12, 15, 17]] = true := rfl
  have hr0_14 : restrictCNF [[9, 10], [9, 11], [11, 12], [13, 15], [14, 18], [17, 19], [18, 19], [10, 13, 14], [12, 15, 17]] 14 false = [[18], [9, 10], [9, 11], [10, 13], [11, 12], [13, 15], [17, 19], [12, 15, 17]] := rfl
  have hn0_14 : isNormCNF [[18], [9, 10], [9, 11], [10, 13], [11, 12], [13, 15], [17, 19], [12, 15, 17]] = true := rfl
  have hr1_14 : restrictCNF [[9, 10], [9, 11], [11, 12], [13, 15], [14, 18], [17, 19], [18, 19], [10, 13, 14], [12, 15, 17]] 14 true = [[9, 10], [9, 11], [11, 12], [13, 15], [17, 19], [18, 19], [12, 15, 17]] := rfl
  have hn1_14 : isNormCNF [[9, 10], [9, 11], [11, 12], [13, 15], [17, 19], [18, 19], [12, 15, 17]] = true := rfl
  have hr0_15 : restrictCNF [[9, 10], [9, 11], [11, 12], [13, 15], [14, 18], [17, 19], [18, 19], [10, 13, 14], [12, 15, 17]] 15 false = [[13], [9, 10], [9, 11], [11, 12], [12, 17], [14, 18], [17, 19], [18, 19]] := rfl
  have hr1_15 : restrictCNF [[9, 10], [9, 11], [11, 12], [13, 15], [14, 18], [17, 19], [18, 19], [10, 13, 14], [12, 15, 17]] 15 true = [[9, 10], [9, 11], [11, 12], [14, 18], [17, 19], [18, 19], [10, 13, 14]] := rfl
  have hr0_17 : restrictCNF [[9, 10], [9, 11], [11, 12], [13, 15], [14, 18], [17, 19], [18, 19], [10, 13, 14], [12, 15, 17]] 17 false = [[19], [9, 10], [9, 11], [11, 12], [12, 15], [13, 15], [14, 18], [10, 13, 14]] := rfl
  have hn0_17 : isNormCNF [[19], [9, 10], [9, 11], [11, 12], [12, 15], [13, 15], [14, 18], [10, 13, 14]] = true := rfl
  have hr1_17 : restrictCNF [[9, 10], [9, 11], [11, 12], [13, 15], [14, 18], [17, 19], [18, 19], [10, 13, 14], [12, 15, 17]] 17 true = [[9, 10], [9, 11], [11, 12], [13, 15], [14, 18], [18, 19], [10, 13, 14]] := rfl
  have hn1_17 : isNormCNF [[9, 10], [9, 11], [11, 12], [13, 15], [14, 18], [18, 19], [10, 13, 14]] = true := rfl
  have hr0_18 : restrictCNF [[9, 10], [9, 11], [11, 12], [13, 15], [14, 18], [17, 19], [18, 19], [10, 13, 14], [12, 15, 17]] 18 false = [[14], [19], [9, 10], [9, 11], [11, 12], [13, 15], [12, 15, 17]] := rfl
  have hn0_18 : isNormCNF [[14], [19], [9, 10], [9, 11], [11, 12], [13, 15], [12, 15, 17]] = true := rfl
  have hr1_18 : restrictCNF [[9, 10], [9, 11], [11, 12], [13, 15], [14, 18], [17, 19], [18, 19], [10, 13, 14], [12, 15, 17]] 18 true = [[9, 10], [9, 11], [11, 12], [13, 15], [17, 19], [10, 13, 14], [12, 15, 17]] := rfl
  have hn1_18 : isNormCNF [[9, 10], [9, 11], [11, 12], [13, 15], [17, 19], [10, 13, 14], [12, 15, 17]] = true := rfl
  have hr0_19 : restrictCNF [[9, 10], [9, 11], [11, 12], [13, 15], [14, 18], [17, 19], [18, 19], [10, 13, 14], [12, 15, 17]] 19 false = [[17], [18], [9, 10], [9, 11], [11, 12], [13, 15], [10, 13, 14]] := rfl
  have hn0_19 : isNormCNF [[17], [18], [9, 10], [9, 11], [11, 12], [13, 15], [10, 13, 14]] = true := rfl
  have hr1_19 : restrictCNF [[9, 10], [9, 11], [11, 12], [13, 15], [14, 18], [17, 19], [18, 19], [10, 13, 14], [12, 15, 17]] 19 true = [[9, 10], [9, 11], [11, 12], [13, 15], [14, 18], [10, 13, 14], [12, 15, 17]] := rfl
  have hn1_19 : isNormCNF [[9, 10], [9, 11], [11, 12], [13, 15], [14, 18], [10, 13, 14], [12, 15, 17]] = true := rfl
  cnf_first_gate (vs := [9, 10, 11, 12, 13, 14, 15, 17, 18, 19]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_335) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_310) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_309) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_309)) (forall_mem_cons (forall_bool2 (fg_km4 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_291) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_291) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_309) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_291)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_333) (fg_km2_d2 hn hn0_9 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_288) (fg_km1_d2 hn hn0_12 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_309) (fg_km1_d2 hn hn1_12 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_309)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_334) (fg_km2_d2 hn hn0_9 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_322) (fg_km1_d2 hn hn0_13 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_309) (fg_km1_d2 hn hn1_13 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_309)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_332) (fg_km2_d2 hn hn0_9 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_261) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_309) (fg_km1_d2 hn hn1_14 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_309)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_337) (fg_km2_d2 hn hn0_9 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_273) (fg_km2_d2 hn hn1_9 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_337) (fg_km2_d2 hn hn1_9 hr1_9 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_273)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_336) (fg_km2_d2 hn hn0_9 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_292) (fg_km1_d2 hn hn0_17 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_309) (fg_km1_d2 hn hn1_17 hr1_9 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_309)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_18 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_309) (fg_km2_d2 hn hn0_9 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_150) (fg_km1_d2 hn hn0_18 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_309) (fg_km1_d2 hn hn1_18 hr1_9 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_309)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_19 hr1_9 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_309) (fg_km2_d2 hn hn0_9 hr0_9 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_44) (fg_km1_d2 hn hn0_19 hr1_9 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_309) (fg_km1_d2 hn hn1_19 hr1_9 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_309)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_335) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_291) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_310) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_291)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_333) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_288) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_333) (fg_km2_d2 hn hn1_10 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_288)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_334) (fg_km2_d2 hn hn0_10 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_322) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_334) (fg_km2_d2 hn hn1_10 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_322)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_332) (fg_km2_d2 hn hn0_10 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_261) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_332) (fg_km2_d2 hn hn1_10 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_261)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_337) (fg_km2_d2 hn hn0_10 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_273) (fg_km2_d2 hn hn1_10 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_337) (fg_km2_d2 hn hn1_10 hr1_10 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_273)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_336) (fg_km2_d2 hn hn0_10 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_292) (fg_km2_d2 hn hn1_10 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_336) (fg_km2_d2 hn hn1_10 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_292)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_10 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_335) (fg_km2_d2 hn hn0_10 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_150) (fg_km1_d2 hn hn0_18 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_310) (fg_km2_d2 hn hn1_10 hr1_10 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_150)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_10 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_335) (fg_km1_d2 hn hn1_19 hr0_10 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_335) (fg_km1_d2 hn hn0_19 hr1_10 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_310) (fg_km1_d2 hn hn1_19 hr1_10 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_310)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_333) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_288) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_291) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_291)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_334) (fg_km2_d2 hn hn0_11 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_322) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_291) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_291)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_332) (fg_km2_d2 hn hn0_11 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_261) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_291) (fg_km1_d2 hn hn1_14 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_291)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_337) (fg_km2_d2 hn hn0_11 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_273) (fg_km2_d2 hn hn1_11 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_337) (fg_km2_d2 hn hn1_11 hr1_11 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_273)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_336) (fg_km2_d2 hn hn0_11 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_292) (fg_km1_d2 hn hn0_17 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_291) (fg_km1_d2 hn hn1_17 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_291)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_18 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_291) (fg_km2_d2 hn hn0_11 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_150) (fg_km1_d2 hn hn0_18 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_291) (fg_km1_d2 hn hn1_18 hr1_11 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_291)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_19 hr1_11 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_291) (fg_km2_d2 hn hn0_11 hr0_11 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_44) (fg_km1_d2 hn hn0_19 hr1_11 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_291) (fg_km1_d2 hn hn1_19 hr1_11 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_291)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_333) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_333) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_288) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_288)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_332) (fg_km2_d2 hn hn0_12 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_261) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_332) (fg_km2_d2 hn hn1_12 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_261)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_337) (fg_km2_d2 hn hn0_12 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_273) (fg_km2_d2 hn hn1_12 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_337) (fg_km2_d2 hn hn1_12 hr1_12 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_273)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_336) (fg_km2_d2 hn hn0_12 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_292) (fg_km2_d2 hn hn1_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_336) (fg_km2_d2 hn hn1_12 hr1_12 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_292)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_12 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_333) (fg_km1_d2 hn hn1_18 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_333) (fg_km1_d2 hn hn0_18 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_288) (fg_km1_d2 hn hn1_18 hr1_12 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_288)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_12 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_333) (fg_km1_d2 hn hn1_19 hr0_12 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_333) (fg_km1_d2 hn hn0_19 hr1_12 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_288) (fg_km1_d2 hn hn1_19 hr1_12 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_288)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_332) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_261) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_332) (fg_km2_d2 hn hn1_13 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_261)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_337) (fg_km2_d2 hn hn0_13 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_273) (fg_km2_d2 hn hn1_13 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_337) (fg_km2_d2 hn hn1_13 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_273)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_336) (fg_km2_d2 hn hn0_13 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_292) (fg_km2_d2 hn hn1_13 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_336) (fg_km2_d2 hn hn1_13 hr1_13 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_292)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_13 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_334) (fg_km2_d2 hn hn0_13 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_150) (fg_km1_d2 hn hn0_18 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_322) (fg_km2_d2 hn hn1_13 hr1_13 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_150)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_13 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_334) (fg_km1_d2 hn hn1_19 hr0_13 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_334) (fg_km1_d2 hn hn0_19 hr1_13 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_322) (fg_km1_d2 hn hn1_19 hr1_13 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_322)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_337) (fg_km2_d2 hn hn0_14 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_273) (fg_km2_d2 hn hn1_14 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_337) (fg_km2_d2 hn hn1_14 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_273)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_332) (fg_km1_d2 hn hn1_17 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_332) (fg_km1_d2 hn hn0_17 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_261) (fg_km1_d2 hn hn1_17 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_261)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_14 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_332) (fg_km1_d2 hn hn1_18 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_332) (fg_km1_d2 hn hn0_18 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_261) (fg_km1_d2 hn hn1_18 hr1_14 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_261)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_14 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_332) (fg_km1_d2 hn hn1_19 hr0_14 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_332) (fg_km1_d2 hn hn0_19 hr1_14 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_261) (fg_km1_d2 hn hn1_19 hr1_14 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_261)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_15 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_337) (fg_km1_d2 hn hn1_17 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_337) (fg_km1_d2 hn hn0_17 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_273) (fg_km1_d2 hn hn1_17 hr1_15 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_273)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_15 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_337) (fg_km1_d2 hn hn1_18 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_337) (fg_km1_d2 hn hn0_18 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_273) (fg_km1_d2 hn hn1_18 hr1_15 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_273)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_15 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_337) (fg_km1_d2 hn hn1_19 hr0_15 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_337) (fg_km1_d2 hn hn0_19 hr1_15 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_273) (fg_km1_d2 hn hn1_19 hr1_15 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_273)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_17 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_336) (fg_km1_d2 hn hn1_18 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_336) (fg_km1_d2 hn hn0_18 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_292) (fg_km1_d2 hn hn1_18 hr1_17 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_292)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_17 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_336) (fg_km1_d2 hn hn1_19 hr0_17 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_336) (fg_km1_d2 hn hn0_19 hr1_17 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_292) (fg_km1_d2 hn hn1_19 hr1_17 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_292)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km3 hn hn0_19 hr1_18 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_150) (fg_km2_d2 hn hn0_18 hr0_18 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_44) (fg_km1_d2 hn hn0_19 hr1_18 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_150) (fg_km1_d2 hn hn1_19 hr1_18 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_150)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_Grid3x3_spk_p_339 : FcLB (evalCNF [[13, 16], [14, 18], [16, 18]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_340 : FcLB (evalCNF [[10], [13, 16], [14, 18], [16, 18]]) 5 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_339

theorem s_Grid3x3_spk_p_341 : FcLB (evalCNF [[13, 16], [14, 18], [16, 18], [10, 13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_342 : FcLB (evalCNF [[9, 10], [13, 16], [14, 18], [16, 18], [10, 13, 14]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_340 s_Grid3x3_spk_p_341

theorem s_Grid3x3_spk_p_343 : FcLB (evalCNF [[9, 10], [14, 18], [10, 13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_344 : FcLB (evalCNF [[13, 16], [14, 18], [10, 13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_345 : FcLB (evalCNF [[14], [9, 10]]) 2 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_27

theorem s_Grid3x3_spk_p_346 : FcLB (evalCNF [[9, 10], [14, 18]]) 3 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_345

theorem s_Grid3x3_spk_p_347 : FcLB (evalCNF [[13], [9, 10], [14, 18]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_346

theorem s_Grid3x3_spk_p_348 : FcLB (evalCNF [[14], [13, 16]]) 2 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_63

theorem s_Grid3x3_spk_p_349 : FcLB (evalCNF [[13, 16], [14, 18]]) 3 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_348

theorem s_Grid3x3_spk_p_350 : FcLB (evalCNF [[10], [13, 16], [14, 18]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_349

theorem s_Grid3x3_spk_p_351 : FcLB (evalCNF [[10], [14, 18]]) 2 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_58

theorem s_Grid3x3_spk_p_352 : FcLB (evalCNF [[10], [13], [14, 18]]) 3 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_351

theorem s_Grid3x3_spk_p_353 : FcLB (evalCNF [[9, 10], [13, 16], [14, 18], [10, 13, 14]]) 7 :=
  cnf_f1_pair_cc (v1 := 16) (v2 := 9) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_spk_p_343 s_Grid3x3_spk_p_344 s_Grid3x3_spk_p_347 s_Grid3x3_spk_p_350 s_Grid3x3_spk_p_352

theorem s_Grid3x3_spk_p_354 : FcLB (evalCNF [[9, 10], [13, 16], [14, 18], [10, 13, 14], [16, 18, 19]]) 9 :=
  cnf_split2 (v := 19) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_342 s_Grid3x3_spk_p_353

theorem s_Grid3x3_spk_p_355 : FcLB (evalCNF [[11], [9, 10], [13, 16], [14, 18], [10, 13, 14], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_354

theorem s_Grid3x3_spk_p_356 : FcLB (evalCNF [[9, 10], [9, 11], [13, 16], [14, 18], [10, 13, 14], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_354

theorem s_Grid3x3_spk_p_357 : FcLB (evalCNF [[9, 10], [9, 11], [11, 12], [13, 16], [14, 18], [10, 13, 14], [16, 18, 19]]) 12 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_355 s_Grid3x3_spk_p_356

theorem s_Grid3x3_spk_p_358 : FcLB (evalCNF [[11], [9, 10], [13, 16], [14, 18], [10, 13, 14]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_353

theorem s_Grid3x3_spk_p_359 : FcLB (evalCNF [[9, 10], [9, 11], [13, 16], [14, 18], [10, 13, 14]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_353

theorem s_Grid3x3_spk_p_360 : FcLB (evalCNF [[9, 10], [9, 11], [11, 12], [13, 16], [14, 18], [10, 13, 14]]) 10 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_358 s_Grid3x3_spk_p_359

theorem s_Grid3x3_spk_p_361 : FcLB (evalCNF [[9, 10], [9, 11], [11, 12], [12, 17], [13, 16], [14, 18], [10, 13, 14]]) 11 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_360

theorem s_Grid3x3_spk_p_362 : FcLB (evalCNF [[12], [13, 16], [14, 18], [17, 19], [10, 13, 14], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_85

theorem s_Grid3x3_spk_p_363 : FcLB (evalCNF [[12, 17], [13, 16], [14, 18], [17, 19], [10, 13, 14], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_85

theorem s_Grid3x3_spk_p_364 : FcLB (evalCNF [[11, 12], [12, 17], [13, 16], [14, 18], [17, 19], [10, 13, 14], [16, 18, 19]]) 12 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_362 s_Grid3x3_spk_p_363

theorem s_Grid3x3_spk_p_365 : FcLB (evalCNF [[17], [9, 10], [13, 16], [14, 18], [10, 13, 14], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_211

theorem s_Grid3x3_spk_p_366 : FcLB (evalCNF [[9, 10], [13, 16], [14, 18], [17, 19], [10, 13, 14], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_354

theorem s_Grid3x3_spk_p_367 : FcLB (evalCNF [[9, 10], [12, 17], [13, 16], [14, 18], [17, 19], [10, 13, 14], [16, 18, 19]]) 12 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_365 s_Grid3x3_spk_p_366

theorem s_Grid3x3_spk_p_368 : FcLB (evalCNF [[12], [13, 16], [14, 18], [17, 19], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_84

theorem s_Grid3x3_spk_p_369 : FcLB (evalCNF [[12, 17], [13, 16], [14, 18], [17, 19], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_84

theorem s_Grid3x3_spk_p_370 : FcLB (evalCNF [[11, 12], [12, 17], [13, 16], [14, 18], [17, 19], [16, 18, 19]]) 10 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_368 s_Grid3x3_spk_p_369

theorem s_Grid3x3_spk_p_371 : FcLB (evalCNF [[9, 11], [11, 12], [12, 17], [13, 16], [14, 18], [17, 19], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_370

theorem s_Grid3x3_spk_p_372 : FcLB (evalCNF [[9, 10], [9, 11], [11, 12], [12, 17], [14, 18], [17, 19], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_321

theorem s_Grid3x3_spk_p_373 : FcLB (evalCNF [[9, 10], [10, 13], [13, 16]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_374 : FcLB (evalCNF [[11], [9, 10], [10, 13], [13, 16]]) 5 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_373

theorem s_Grid3x3_spk_p_375 : FcLB (evalCNF [[9, 10], [9, 11], [10, 13], [13, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_376 : FcLB (evalCNF [[9, 10], [9, 11], [10, 13], [11, 12], [13, 16]]) 7 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_374 s_Grid3x3_spk_p_375

theorem s_Grid3x3_spk_p_377 : FcLB (evalCNF [[17], [9, 10], [9, 11], [10, 13], [11, 12], [13, 16]]) 8 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_376

theorem s_Grid3x3_spk_p_378 : FcLB (evalCNF [[9, 11], [11, 12], [12, 17]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_379 : FcLB (evalCNF [[10], [9, 11], [11, 12], [12, 17]]) 5 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_378

theorem s_Grid3x3_spk_p_380 : FcLB (evalCNF [[9, 10], [9, 11], [11, 12], [12, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_381 : FcLB (evalCNF [[9, 10], [9, 11], [10, 13], [11, 12], [12, 17]]) 7 :=
  cnf_split2 (v := 13) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_379 s_Grid3x3_spk_p_380

theorem s_Grid3x3_spk_p_382 : FcLB (evalCNF [[9, 10], [9, 11], [10, 13], [11, 12], [12, 17], [13, 16]]) 8 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_381

theorem s_Grid3x3_spk_p_383 : FcLB (evalCNF [[9, 10], [9, 11], [10, 13], [11, 12], [12, 17], [13, 16], [17, 19]]) 10 :=
  cnf_split2 (v := 19) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_377 s_Grid3x3_spk_p_382

theorem s_Grid3x3_spk_p_384 : FcLB (evalCNF [[9, 10], [9, 11], [11, 12], [12, 17], [13, 16], [17, 19], [10, 13, 14]]) 11 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_383

theorem s_Grid3x3_spk_p_385 : FcLB (evalCNF [[9, 10], [10, 14], [14, 18]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_386 : FcLB (evalCNF [[11], [9, 10], [10, 14], [14, 18]]) 5 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_385

theorem s_Grid3x3_spk_p_387 : FcLB (evalCNF [[9, 10], [9, 11], [10, 14], [14, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_388 : FcLB (evalCNF [[9, 10], [9, 11], [10, 14], [11, 12], [14, 18]]) 7 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_386 s_Grid3x3_spk_p_387

theorem s_Grid3x3_spk_p_389 : FcLB (evalCNF [[17], [9, 10], [9, 11], [10, 14], [11, 12], [14, 18]]) 8 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_388

theorem s_Grid3x3_spk_p_390 : FcLB (evalCNF [[9, 10], [9, 11], [10, 14], [11, 12], [12, 17]]) 7 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_379 s_Grid3x3_spk_p_380

theorem s_Grid3x3_spk_p_391 : FcLB (evalCNF [[9, 10], [9, 11], [10, 14], [11, 12], [12, 17], [14, 18]]) 8 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_390

theorem s_Grid3x3_spk_p_392 : FcLB (evalCNF [[9, 10], [9, 11], [10, 14], [11, 12], [12, 17], [14, 18], [17, 19]]) 10 :=
  cnf_split2 (v := 19) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_389 s_Grid3x3_spk_p_391

theorem s_Grid3x3_spk_p_393 : FcLB (evalCNF [[9, 10], [9, 11], [11, 12], [12, 17], [14, 18], [17, 19], [10, 13, 14]]) 11 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_392

theorem s_Grid3x3_spk_p_394 : FcLB (evalCNF [[9, 10], [9, 11], [11, 12]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_395 : FcLB (evalCNF [[17], [9, 10], [9, 11], [11, 12]]) 5 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_394

theorem s_Grid3x3_spk_p_396 : FcLB (evalCNF [[9, 10], [9, 11], [11, 12], [12, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_397 : FcLB (evalCNF [[9, 10], [9, 11], [11, 12], [12, 17], [17, 19]]) 7 :=
  cnf_split2 (v := 19) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_395 s_Grid3x3_spk_p_396

theorem s_Grid3x3_spk_p_398 : FcLB (evalCNF [[18], [9, 10], [9, 11], [11, 12], [12, 17], [17, 19]]) 8 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_397

theorem s_Grid3x3_spk_p_399 : FcLB (evalCNF [[12, 17], [17, 19], [18, 19]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_400 : FcLB (evalCNF [[11], [12, 17], [17, 19], [18, 19]]) 5 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_399

theorem s_Grid3x3_spk_p_401 : FcLB (evalCNF [[11, 12], [12, 17], [17, 19], [18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_402 : FcLB (evalCNF [[9, 11], [11, 12], [12, 17], [17, 19], [18, 19]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_400 s_Grid3x3_spk_p_401

theorem s_Grid3x3_spk_p_403 : FcLB (evalCNF [[9, 10], [9, 11], [11, 12], [12, 17], [17, 19], [18, 19]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_402

theorem s_Grid3x3_spk_p_404 : FcLB (evalCNF [[9, 10], [9, 11], [11, 12], [12, 17], [14, 18], [17, 19], [18, 19]]) 10 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_398 s_Grid3x3_spk_p_403

theorem s_Grid3x3_spk_p_405 : FcLB (evalCNF [[13], [9, 10], [9, 11], [11, 12], [12, 17], [14, 18], [17, 19], [18, 19]]) 11 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_404

theorem s_Grid3x3_spk_p_406 : FcLB (evalCNF [[13, 16], [16, 19], [17, 19]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_407 : FcLB (evalCNF [[12], [13, 16], [16, 19], [17, 19]]) 5 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_406

theorem s_Grid3x3_spk_p_408 : FcLB (evalCNF [[12, 17], [13, 16], [16, 19], [17, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_409 : FcLB (evalCNF [[11, 12], [12, 17], [13, 16], [16, 19], [17, 19]]) 7 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_407 s_Grid3x3_spk_p_408

theorem s_Grid3x3_spk_p_410 : FcLB (evalCNF [[9], [11, 12], [12, 17], [13, 16], [16, 19], [17, 19]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_409

theorem s_Grid3x3_spk_p_411 : FcLB (evalCNF [[9, 11], [11, 12], [12, 17], [16, 19], [17, 19]]) 7 :=
  cnf_split2 (v := 16) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_317 s_Grid3x3_spk_p_318

theorem s_Grid3x3_spk_p_412 : FcLB (evalCNF [[9, 11], [11, 12], [12, 17], [13, 16], [16, 19], [17, 19]]) 8 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_411

theorem s_Grid3x3_spk_p_413 : FcLB (evalCNF [[9, 10], [9, 11], [11, 12], [12, 17], [13, 16], [16, 19], [17, 19]]) 10 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_410 s_Grid3x3_spk_p_412

theorem s_Grid3x3_spk_p_414 : FcLB (evalCNF [[9, 10], [9, 11], [11, 12], [12, 17], [13, 16], [17, 19], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_413

theorem s_Grid3x3_spk_p_415 : FcLB (evalCNF [[14], [9, 10], [9, 11], [11, 12], [12, 17], [13, 16], [16, 19], [17, 19]]) 11 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_413

theorem s_Grid3x3_spk_p_416 : FcLB (evalCNF [[11, 12], [12, 17], [17, 19]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_417 : FcLB (evalCNF [[9], [11, 12], [12, 17], [17, 19]]) 5 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_416

theorem s_Grid3x3_spk_p_418 : FcLB (evalCNF [[9, 11], [11, 12], [12, 17], [17, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_419 : FcLB (evalCNF [[9, 10], [9, 11], [11, 12], [12, 17], [17, 19]]) 7 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_417 s_Grid3x3_spk_p_418

theorem s_Grid3x3_spk_p_420 : FcLB (evalCNF [[14], [9, 10], [9, 11], [11, 12], [12, 17], [17, 19]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_419

theorem s_Grid3x3_spk_p_421 : FcLB (evalCNF [[9, 10], [9, 11], [10, 14]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_422 : FcLB (evalCNF [[12], [9, 10], [9, 11], [10, 14]]) 5 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_421

theorem s_Grid3x3_spk_p_423 : FcLB (evalCNF [[9, 10], [9, 11], [10, 14], [11, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_424 : FcLB (evalCNF [[9, 10], [9, 11], [10, 14], [11, 12], [12, 17]]) 7 :=
  cnf_split2 (v := 17) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_422 s_Grid3x3_spk_p_423

theorem s_Grid3x3_spk_p_425 : FcLB (evalCNF [[9, 10], [9, 11], [10, 14], [11, 12], [12, 17], [17, 19]]) 8 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_424

theorem s_Grid3x3_spk_p_426 : FcLB (evalCNF [[9, 10], [9, 11], [10, 14], [11, 12], [12, 17], [14, 18], [17, 19]]) 10 :=
  cnf_split2 (v := 18) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_420 s_Grid3x3_spk_p_425

theorem s_Grid3x3_spk_p_427 : FcLB (evalCNF [[16], [9, 10], [9, 11], [10, 14], [11, 12], [12, 17], [14, 18], [17, 19]]) 11 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_426

theorem s_Grid3x3_spk_p_428 : FcLB (evalCNF [[12], [13, 14], [13, 16], [14, 18], [17, 19], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_49

theorem s_Grid3x3_spk_p_429 : FcLB (evalCNF [[12, 17], [13, 14], [13, 16], [14, 18], [17, 19], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_49

theorem s_Grid3x3_spk_p_430 : FcLB (evalCNF [[11, 12], [12, 17], [13, 14], [13, 16], [14, 18], [17, 19], [16, 18, 19]]) 10 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_428 s_Grid3x3_spk_p_429

theorem s_Grid3x3_spk_p_431 : FcLB (evalCNF [[9], [11, 12], [12, 17], [13, 14], [13, 16], [14, 18], [17, 19], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_430

theorem s_Grid3x3_spk_p_432 : FcLB (evalCNF [[17], [9, 10], [13, 16], [14, 18], [10, 13, 14], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_354

theorem s_Grid3x3_spk_p_433 : FcLB (evalCNF [[11], [17], [9, 10], [13, 16], [14, 18], [10, 13, 14], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_432

theorem s_Grid3x3_spk_p_434 : FcLB (evalCNF [[11], [9, 10], [13, 16], [14, 18], [16, 18], [10, 13, 14]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_201

theorem s_Grid3x3_spk_p_435 : FcLB (evalCNF [[9, 10], [9, 11], [13, 16], [14, 18], [16, 18], [10, 13, 14]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_201

theorem s_Grid3x3_spk_p_436 : FcLB (evalCNF [[9, 10], [9, 11], [11, 12], [13, 16], [14, 18], [16, 18], [10, 13, 14]]) 10 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_434 s_Grid3x3_spk_p_435

theorem s_Grid3x3_spk_p_437 : FcLB (evalCNF [[17], [9, 10], [9, 11], [11, 12], [13, 16], [14, 18], [16, 18], [10, 13, 14]]) 11 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_436

theorem s_Grid3x3_spk_p_438 : FcLB (evalCNF [[9], [12], [13, 16], [14, 18], [17, 19], [10, 13, 14], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_362

theorem s_Grid3x3_spk_p_439 : FcLB (evalCNF [[13], [9, 10], [9, 11], [11, 12], [12, 17], [17, 19]]) 8 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_419

theorem s_Grid3x3_spk_p_440 : FcLB (evalCNF [[9, 10], [9, 11], [10, 13]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_441 : FcLB (evalCNF [[12], [9, 10], [9, 11], [10, 13]]) 5 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_440

theorem s_Grid3x3_spk_p_442 : FcLB (evalCNF [[9, 10], [9, 11], [10, 13], [11, 12], [12, 17]]) 7 :=
  cnf_split2 (v := 17) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_441 s_Grid3x3_spk_p_118

theorem s_Grid3x3_spk_p_443 : FcLB (evalCNF [[9, 10], [9, 11], [10, 13], [11, 12], [12, 17], [17, 19]]) 8 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_442

theorem s_Grid3x3_spk_p_444 : FcLB (evalCNF [[9, 10], [9, 11], [10, 13], [11, 12], [12, 17], [13, 16], [17, 19]]) 10 :=
  cnf_split2 (v := 16) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_439 s_Grid3x3_spk_p_443

theorem s_Grid3x3_spk_p_445 : FcLB (evalCNF [[18], [9, 10], [9, 11], [10, 13], [11, 12], [12, 17], [13, 16], [17, 19]]) 11 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_444

set_option maxHeartbeats 4000000 in
theorem s_Grid3x3_spk_p_446 : FcLB (evalCNF [[9, 10], [9, 11], [11, 12], [12, 17], [13, 16], [14, 18], [17, 19], [10, 13, 14], [16, 18, 19]]) 14 :=
  have hn : isNormCNF [[9, 10], [9, 11], [11, 12], [12, 17], [13, 16], [14, 18], [17, 19], [10, 13, 14], [16, 18, 19]] = true := rfl
  have hr0_9 : restrictCNF [[9, 10], [9, 11], [11, 12], [12, 17], [13, 16], [14, 18], [17, 19], [10, 13, 14], [16, 18, 19]] 9 false = [[10], [11], [12, 17], [13, 16], [14, 18], [17, 19], [16, 18, 19]] := rfl
  have hn0_9 : isNormCNF [[10], [11], [12, 17], [13, 16], [14, 18], [17, 19], [16, 18, 19]] = true := rfl
  have hr1_9 : restrictCNF [[9, 10], [9, 11], [11, 12], [12, 17], [13, 16], [14, 18], [17, 19], [10, 13, 14], [16, 18, 19]] 9 true = [[11, 12], [12, 17], [13, 16], [14, 18], [17, 19], [10, 13, 14], [16, 18, 19]] := rfl
  have hn1_9 : isNormCNF [[11, 12], [12, 17], [13, 16], [14, 18], [17, 19], [10, 13, 14], [16, 18, 19]] = true := rfl
  have hr0_10 : restrictCNF [[9, 10], [9, 11], [11, 12], [12, 17], [13, 16], [14, 18], [17, 19], [10, 13, 14], [16, 18, 19]] 10 false = [[9], [11, 12], [12, 17], [13, 14], [13, 16], [14, 18], [17, 19], [16, 18, 19]] := rfl
  have hn0_10 : isNormCNF [[9], [11, 12], [12, 17], [13, 14], [13, 16], [14, 18], [17, 19], [16, 18, 19]] = true := rfl
  have hr1_10 : restrictCNF [[9, 10], [9, 11], [11, 12], [12, 17], [13, 16], [14, 18], [17, 19], [10, 13, 14], [16, 18, 19]] 10 true = [[9, 11], [11, 12], [12, 17], [13, 16], [14, 18], [17, 19], [16, 18, 19]] := rfl
  have hn1_10 : isNormCNF [[9, 11], [11, 12], [12, 17], [13, 16], [14, 18], [17, 19], [16, 18, 19]] = true := rfl
  have hr0_11 : restrictCNF [[9, 10], [9, 11], [11, 12], [12, 17], [13, 16], [14, 18], [17, 19], [10, 13, 14], [16, 18, 19]] 11 false = [[9], [12], [13, 16], [14, 18], [17, 19], [10, 13, 14], [16, 18, 19]] := rfl
  have hn0_11 : isNormCNF [[9], [12], [13, 16], [14, 18], [17, 19], [10, 13, 14], [16, 18, 19]] = true := rfl
  have hr1_11 : restrictCNF [[9, 10], [9, 11], [11, 12], [12, 17], [13, 16], [14, 18], [17, 19], [10, 13, 14], [16, 18, 19]] 11 true = [[9, 10], [12, 17], [13, 16], [14, 18], [17, 19], [10, 13, 14], [16, 18, 19]] := rfl
  have hn1_11 : isNormCNF [[9, 10], [12, 17], [13, 16], [14, 18], [17, 19], [10, 13, 14], [16, 18, 19]] = true := rfl
  have hr0_12 : restrictCNF [[9, 10], [9, 11], [11, 12], [12, 17], [13, 16], [14, 18], [17, 19], [10, 13, 14], [16, 18, 19]] 12 false = [[11], [17], [9, 10], [13, 16], [14, 18], [10, 13, 14], [16, 18, 19]] := rfl
  have hn0_12 : isNormCNF [[11], [17], [9, 10], [13, 16], [14, 18], [10, 13, 14], [16, 18, 19]] = true := rfl
  have hr1_12 : restrictCNF [[9, 10], [9, 11], [11, 12], [12, 17], [13, 16], [14, 18], [17, 19], [10, 13, 14], [16, 18, 19]] 12 true = [[9, 10], [9, 11], [13, 16], [14, 18], [17, 19], [10, 13, 14], [16, 18, 19]] := rfl
  have hn1_12 : isNormCNF [[9, 10], [9, 11], [13, 16], [14, 18], [17, 19], [10, 13, 14], [16, 18, 19]] = true := rfl
  have hr0_13 : restrictCNF [[9, 10], [9, 11], [11, 12], [12, 17], [13, 16], [14, 18], [17, 19], [10, 13, 14], [16, 18, 19]] 13 false = [[16], [9, 10], [9, 11], [10, 14], [11, 12], [12, 17], [14, 18], [17, 19]] := rfl
  have hn0_13 : isNormCNF [[16], [9, 10], [9, 11], [10, 14], [11, 12], [12, 17], [14, 18], [17, 19]] = true := rfl
  have hr1_13 : restrictCNF [[9, 10], [9, 11], [11, 12], [12, 17], [13, 16], [14, 18], [17, 19], [10, 13, 14], [16, 18, 19]] 13 true = [[9, 10], [9, 11], [11, 12], [12, 17], [14, 18], [17, 19], [16, 18, 19]] := rfl
  have hn1_13 : isNormCNF [[9, 10], [9, 11], [11, 12], [12, 17], [14, 18], [17, 19], [16, 18, 19]] = true := rfl
  have hr0_14 : restrictCNF [[9, 10], [9, 11], [11, 12], [12, 17], [13, 16], [14, 18], [17, 19], [10, 13, 14], [16, 18, 19]] 14 false = [[18], [9, 10], [9, 11], [10, 13], [11, 12], [12, 17], [13, 16], [17, 19]] := rfl
  have hn0_14 : isNormCNF [[18], [9, 10], [9, 11], [10, 13], [11, 12], [12, 17], [13, 16], [17, 19]] = true := rfl
  have hr1_14 : restrictCNF [[9, 10], [9, 11], [11, 12], [12, 17], [13, 16], [14, 18], [17, 19], [10, 13, 14], [16, 18, 19]] 14 true = [[9, 10], [9, 11], [11, 12], [12, 17], [13, 16], [17, 19], [16, 18, 19]] := rfl
  have hn1_14 : isNormCNF [[9, 10], [9, 11], [11, 12], [12, 17], [13, 16], [17, 19], [16, 18, 19]] = true := rfl
  have hr0_16 : restrictCNF [[9, 10], [9, 11], [11, 12], [12, 17], [13, 16], [14, 18], [17, 19], [10, 13, 14], [16, 18, 19]] 16 false = [[13], [9, 10], [9, 11], [11, 12], [12, 17], [14, 18], [17, 19], [18, 19]] := rfl
  have hn0_16 : isNormCNF [[13], [9, 10], [9, 11], [11, 12], [12, 17], [14, 18], [17, 19], [18, 19]] = true := rfl
  have hr1_16 : restrictCNF [[9, 10], [9, 11], [11, 12], [12, 17], [13, 16], [14, 18], [17, 19], [10, 13, 14], [16, 18, 19]] 16 true = [[9, 10], [9, 11], [11, 12], [12, 17], [14, 18], [17, 19], [10, 13, 14]] := rfl
  have hn1_16 : isNormCNF [[9, 10], [9, 11], [11, 12], [12, 17], [14, 18], [17, 19], [10, 13, 14]] = true := rfl
  have hr0_17 : restrictCNF [[9, 10], [9, 11], [11, 12], [12, 17], [13, 16], [14, 18], [17, 19], [10, 13, 14], [16, 18, 19]] 17 false = [[12], [19], [9, 10], [9, 11], [13, 16], [14, 18], [10, 13, 14]] := rfl
  have hn0_17 : isNormCNF [[12], [19], [9, 10], [9, 11], [13, 16], [14, 18], [10, 13, 14]] = true := rfl
  have hr1_17 : restrictCNF [[9, 10], [9, 11], [11, 12], [12, 17], [13, 16], [14, 18], [17, 19], [10, 13, 14], [16, 18, 19]] 17 true = [[9, 10], [9, 11], [11, 12], [13, 16], [14, 18], [10, 13, 14], [16, 18, 19]] := rfl
  have hn1_17 : isNormCNF [[9, 10], [9, 11], [11, 12], [13, 16], [14, 18], [10, 13, 14], [16, 18, 19]] = true := rfl
  have hr0_18 : restrictCNF [[9, 10], [9, 11], [11, 12], [12, 17], [13, 16], [14, 18], [17, 19], [10, 13, 14], [16, 18, 19]] 18 false = [[14], [9, 10], [9, 11], [11, 12], [12, 17], [13, 16], [16, 19], [17, 19]] := rfl
  have hn0_18 : isNormCNF [[14], [9, 10], [9, 11], [11, 12], [12, 17], [13, 16], [16, 19], [17, 19]] = true := rfl
  have hr1_18 : restrictCNF [[9, 10], [9, 11], [11, 12], [12, 17], [13, 16], [14, 18], [17, 19], [10, 13, 14], [16, 18, 19]] 18 true = [[9, 10], [9, 11], [11, 12], [12, 17], [13, 16], [17, 19], [10, 13, 14]] := rfl
  have hn1_18 : isNormCNF [[9, 10], [9, 11], [11, 12], [12, 17], [13, 16], [17, 19], [10, 13, 14]] = true := rfl
  have hr0_19 : restrictCNF [[9, 10], [9, 11], [11, 12], [12, 17], [13, 16], [14, 18], [17, 19], [10, 13, 14], [16, 18, 19]] 19 false = [[17], [9, 10], [9, 11], [11, 12], [13, 16], [14, 18], [16, 18], [10, 13, 14]] := rfl
  have hr1_19 : restrictCNF [[9, 10], [9, 11], [11, 12], [12, 17], [13, 16], [14, 18], [17, 19], [10, 13, 14], [16, 18, 19]] 19 true = [[9, 10], [9, 11], [11, 12], [12, 17], [13, 16], [14, 18], [10, 13, 14]] := rfl
  cnf_first_gate (vs := [9, 10, 11, 12, 13, 14, 16, 17, 18, 19]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_431) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_371) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_431) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_371)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_438) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_367) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_438) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_367)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_433) (fg_km2_d2 hn hn0_9 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_87) (fg_km1_d2 hn hn0_12 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_364) (fg_km1_d2 hn hn1_12 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_364)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_427) (fg_km2_d2 hn hn0_9 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_372) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_427) (fg_km2_d2 hn hn1_9 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_372)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_445) (fg_km2_d2 hn hn0_9 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_414) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_364) (fg_km1_d2 hn hn1_14 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_364)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_405) (fg_km2_d2 hn hn0_9 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_393) (fg_km1_d2 hn hn0_16 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_364) (fg_km1_d2 hn hn1_16 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_364)) (forall_mem_cons (forall_bool2 (fg_km4 hn hn0_9 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_357) (fg_km2_d2 hn hn0_9 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_357) (fg_km1_d2 hn hn0_17 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_364) (fg_km2_d2 hn hn1_9 hr1_9 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_357)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_415) (fg_km2_d2 hn hn0_9 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_384) (fg_km1_d2 hn hn0_18 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_364) (fg_km1_d2 hn hn1_18 hr1_9 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_364)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_437) (fg_km2_d2 hn hn0_9 hr0_9 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_361) (fg_km2_d2 hn hn1_9 hr1_9 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_437) (fg_km2_d2 hn hn1_9 hr1_9 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_361)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_438) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_367) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_438) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_367)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_431) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_431) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_371) (fg_km1_d2 hn hn1_12 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_371)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_427) (fg_km2_d2 hn hn0_10 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_372) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_427) (fg_km2_d2 hn hn1_10 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_372)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_431) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_431) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_371) (fg_km1_d2 hn hn1_14 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_371)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_431) (fg_km1_d2 hn hn1_16 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_431) (fg_km1_d2 hn hn0_16 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_371) (fg_km1_d2 hn hn1_16 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_371)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_10 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_431) (fg_km2_d2 hn hn0_10 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_357) (fg_km1_d2 hn hn0_17 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_371) (fg_km2_d2 hn hn1_10 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_357)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_10 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_431) (fg_km1_d2 hn hn1_18 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_431) (fg_km1_d2 hn hn0_18 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_371) (fg_km1_d2 hn hn1_18 hr1_10 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_371)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_437) (fg_km2_d2 hn hn0_10 hr0_10 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_361) (fg_km2_d2 hn hn1_10 hr1_10 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_437) (fg_km2_d2 hn hn1_10 hr1_10 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_361)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_438) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_438) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_367) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_367)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_438) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_438) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_367) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_367)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_438) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_438) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_367) (fg_km1_d2 hn hn1_14 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_367)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_11 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_438) (fg_km1_d2 hn hn1_16 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_438) (fg_km1_d2 hn hn0_16 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_367) (fg_km1_d2 hn hn1_16 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_367)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_11 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_438) (fg_km1_d2 hn hn1_17 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_438) (fg_km1_d2 hn hn0_17 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_367) (fg_km1_d2 hn hn1_17 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_367)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_11 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_438) (fg_km1_d2 hn hn1_18 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_438) (fg_km1_d2 hn hn0_18 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_367) (fg_km1_d2 hn hn1_18 hr1_11 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_367)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_437) (fg_km2_d2 hn hn0_11 hr0_11 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_361) (fg_km2_d2 hn hn1_11 hr1_11 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_437) (fg_km2_d2 hn hn1_11 hr1_11 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_361)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_427) (fg_km2_d2 hn hn0_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_372) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_427) (fg_km2_d2 hn hn1_12 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_372)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_433) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_433) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_87) (fg_km1_d2 hn hn1_14 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_87)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_12 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_433) (fg_km1_d2 hn hn1_16 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_433) (fg_km1_d2 hn hn0_16 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_87) (fg_km1_d2 hn hn1_16 hr1_12 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_87)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_12 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_433) (fg_km2_d2 hn hn0_12 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_357) (fg_km1_d2 hn hn0_17 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_87) (fg_km2_d2 hn hn1_12 hr1_12 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_357)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_12 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_433) (fg_km1_d2 hn hn1_18 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_433) (fg_km1_d2 hn hn0_18 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_87) (fg_km1_d2 hn hn1_18 hr1_12 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_87)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_437) (fg_km2_d2 hn hn0_12 hr0_12 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_361) (fg_km2_d2 hn hn1_12 hr1_12 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_437) (fg_km2_d2 hn hn1_12 hr1_12 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_361)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_427) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_427) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_372) (fg_km1_d2 hn hn1_14 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_372)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_13 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_427) (fg_km1_d2 hn hn1_16 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_427) (fg_km1_d2 hn hn0_16 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_372) (fg_km1_d2 hn hn1_16 hr1_13 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_372)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_427) (fg_km1_d2 hn hn1_17 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_427) (fg_km1_d2 hn hn0_17 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_372) (fg_km1_d2 hn hn1_17 hr1_13 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_372)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_13 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_427) (fg_km1_d2 hn hn1_18 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_427) (fg_km1_d2 hn hn0_18 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_372) (fg_km1_d2 hn hn1_18 hr1_13 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_372)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_437) (fg_km2_d2 hn hn0_13 hr0_13 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_361) (fg_km2_d2 hn hn1_13 hr1_13 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_437) (fg_km2_d2 hn hn1_13 hr1_13 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_361)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_405) (fg_km2_d2 hn hn0_14 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_393) (fg_km2_d2 hn hn1_14 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_405) (fg_km2_d2 hn hn1_14 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_393)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_445) (fg_km2_d2 hn hn0_14 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_357) (fg_km1_d2 hn hn0_17 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_414) (fg_km2_d2 hn hn1_14 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_357)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_415) (fg_km2_d2 hn hn0_14 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_384) (fg_km2_d2 hn hn1_14 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_415) (fg_km2_d2 hn hn1_14 hr1_14 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_384)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_437) (fg_km2_d2 hn hn0_14 hr0_14 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_361) (fg_km2_d2 hn hn1_14 hr1_14 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_437) (fg_km2_d2 hn hn1_14 hr1_14 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_361)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_405) (fg_km2_d2 hn hn0_16 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_357) (fg_km1_d2 hn hn0_17 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_393) (fg_km2_d2 hn hn1_16 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_357)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_16 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_405) (fg_km1_d2 hn hn1_18 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_405) (fg_km1_d2 hn hn0_18 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_393) (fg_km1_d2 hn hn1_18 hr1_16 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_393)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_16 hr0_16 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_437) (fg_km2_d2 hn hn0_16 hr0_16 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_361) (fg_km2_d2 hn hn1_16 hr1_16 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_437) (fg_km2_d2 hn hn1_16 hr1_16 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_361)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_17 hr0_17 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_415) (fg_km2_d2 hn hn0_17 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_384) (fg_km1_d2 hn hn0_18 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_357) (fg_km1_d2 hn hn1_18 hr1_17 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_357)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_17 hr0_17 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_437) (fg_km2_d2 hn hn0_17 hr0_17 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_361) (fg_km2_d2 hn hn1_17 hr1_17 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_437) (fg_km2_d2 hn hn1_17 hr1_17 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_361)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_18 hr0_18 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_437) (fg_km2_d2 hn hn0_18 hr0_18 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_361) (fg_km2_d2 hn hn1_18 hr1_18 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_437) (fg_km2_d2 hn hn1_18 hr1_18 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_361)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_Grid3x3_spk_p_447 : FcLB (evalCNF [[10], [14, 18], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_230

theorem s_Grid3x3_spk_p_448 : FcLB (evalCNF [[10, 14], [14, 18], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_230

theorem s_Grid3x3_spk_p_449 : FcLB (evalCNF [[9, 10], [10, 14], [14, 18], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]]) 12 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_447 s_Grid3x3_spk_p_448

theorem s_Grid3x3_spk_p_450 : FcLB (evalCNF [[10], [14, 18], [15, 16], [17, 19], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_229

theorem s_Grid3x3_spk_p_451 : FcLB (evalCNF [[10, 14], [14, 18], [15, 16], [17, 19], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_229

theorem s_Grid3x3_spk_p_452 : FcLB (evalCNF [[9, 10], [10, 14], [14, 18], [15, 16], [17, 19], [16, 18, 19]]) 10 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_450 s_Grid3x3_spk_p_451

theorem s_Grid3x3_spk_p_453 : FcLB (evalCNF [[9, 10], [9, 11], [10, 14], [14, 18], [15, 16], [17, 19], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_452

theorem s_Grid3x3_spk_p_454 : FcLB (evalCNF [[15, 16], [16, 19], [17, 19]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_455 : FcLB (evalCNF [[12], [15, 16], [16, 19], [17, 19]]) 5 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_454

theorem s_Grid3x3_spk_p_456 : FcLB (evalCNF [[15, 16], [16, 19], [17, 19], [12, 15, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_457 : FcLB (evalCNF [[11, 12], [15, 16], [16, 19], [17, 19], [12, 15, 17]]) 7 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_455 s_Grid3x3_spk_p_456

theorem s_Grid3x3_spk_p_458 : FcLB (evalCNF [[11, 12], [17, 19], [12, 15, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_459 : FcLB (evalCNF [[15, 16], [17, 19], [12, 15, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_460 : FcLB (evalCNF [[17], [11, 12]]) 2 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_96

theorem s_Grid3x3_spk_p_461 : FcLB (evalCNF [[11, 12], [17, 19]]) 3 :=
  cnf_pin1 (v := 19) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_460

theorem s_Grid3x3_spk_p_462 : FcLB (evalCNF [[15], [11, 12], [17, 19]]) 4 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_461

theorem s_Grid3x3_spk_p_463 : FcLB (evalCNF [[17], [15, 16]]) 2 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_190

theorem s_Grid3x3_spk_p_464 : FcLB (evalCNF [[15, 16], [17, 19]]) 3 :=
  cnf_pin1 (v := 19) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_463

theorem s_Grid3x3_spk_p_465 : FcLB (evalCNF [[12], [15, 16], [17, 19]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_464

theorem s_Grid3x3_spk_p_466 : FcLB (evalCNF [[12], [17, 19]]) 2 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_186

theorem s_Grid3x3_spk_p_467 : FcLB (evalCNF [[12], [15], [17, 19]]) 3 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_466

theorem s_Grid3x3_spk_p_468 : FcLB (evalCNF [[11, 12], [15, 16], [17, 19], [12, 15, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 16) (v2 := 11) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_spk_p_458 s_Grid3x3_spk_p_459 s_Grid3x3_spk_p_462 s_Grid3x3_spk_p_465 s_Grid3x3_spk_p_467

theorem s_Grid3x3_spk_p_469 : FcLB (evalCNF [[11, 12], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]]) 9 :=
  cnf_split2 (v := 18) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_457 s_Grid3x3_spk_p_468

theorem s_Grid3x3_spk_p_470 : FcLB (evalCNF [[9], [11, 12], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_469

theorem s_Grid3x3_spk_p_471 : FcLB (evalCNF [[9, 11], [11, 12], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_469

theorem s_Grid3x3_spk_p_472 : FcLB (evalCNF [[9, 10], [9, 11], [11, 12], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]]) 12 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_470 s_Grid3x3_spk_p_471

theorem s_Grid3x3_spk_p_473 : FcLB (evalCNF [[9], [11, 12], [15, 16], [17, 19], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_468

theorem s_Grid3x3_spk_p_474 : FcLB (evalCNF [[9, 11], [11, 12], [15, 16], [17, 19], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_468

theorem s_Grid3x3_spk_p_475 : FcLB (evalCNF [[9, 10], [9, 11], [11, 12], [15, 16], [17, 19], [12, 15, 17]]) 10 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_473 s_Grid3x3_spk_p_474

theorem s_Grid3x3_spk_p_476 : FcLB (evalCNF [[9, 10], [9, 11], [10, 14], [11, 12], [15, 16], [17, 19], [12, 15, 17]]) 11 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_475

theorem s_Grid3x3_spk_p_477 : FcLB (evalCNF [[9, 10], [9, 11], [10, 14], [11, 12], [14, 18], [17, 19], [12, 15, 17]]) 11 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_426

theorem s_Grid3x3_spk_p_478 : FcLB (evalCNF [[14, 18], [15, 16], [16, 18]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_479 : FcLB (evalCNF [[10], [14, 18], [15, 16], [16, 18]]) 5 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_478

theorem s_Grid3x3_spk_p_480 : FcLB (evalCNF [[10, 14], [14, 18], [15, 16], [16, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_481 : FcLB (evalCNF [[9, 10], [10, 14], [14, 18], [15, 16], [16, 18]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_479 s_Grid3x3_spk_p_480

theorem s_Grid3x3_spk_p_482 : FcLB (evalCNF [[11], [9, 10], [10, 14], [14, 18], [15, 16], [16, 18]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_481

theorem s_Grid3x3_spk_p_483 : FcLB (evalCNF [[9, 10], [9, 11], [10, 14], [14, 18], [16, 18]]) 7 :=
  cnf_split2 (v := 16) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_268 s_Grid3x3_spk_p_269

theorem s_Grid3x3_spk_p_484 : FcLB (evalCNF [[9, 10], [9, 11], [10, 14], [14, 18], [15, 16], [16, 18]]) 8 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_483

theorem s_Grid3x3_spk_p_485 : FcLB (evalCNF [[9, 10], [9, 11], [10, 14], [11, 12], [14, 18], [15, 16], [16, 18]]) 10 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_482 s_Grid3x3_spk_p_484

theorem s_Grid3x3_spk_p_486 : FcLB (evalCNF [[9, 10], [9, 11], [10, 14], [11, 12], [14, 18], [15, 16], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 19) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_485

theorem s_Grid3x3_spk_p_487 : FcLB (evalCNF [[9, 10], [9, 11], [10, 14], [11, 12], [14, 18], [17, 19], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_272

theorem s_Grid3x3_spk_p_488 : FcLB (evalCNF [[14], [11, 12], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_108

theorem s_Grid3x3_spk_p_489 : FcLB (evalCNF [[11, 12], [14, 18], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_469

theorem s_Grid3x3_spk_p_490 : FcLB (evalCNF [[10, 14], [11, 12], [14, 18], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]]) 12 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_488 s_Grid3x3_spk_p_489

theorem s_Grid3x3_spk_p_491 : FcLB (evalCNF [[16], [9, 10], [9, 11], [10, 14], [11, 12], [12, 17], [14, 18], [17, 19]]) 11 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_392

theorem s_Grid3x3_spk_p_492 : FcLB (evalCNF [[11, 12], [12, 15], [15, 16]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_493 : FcLB (evalCNF [[9], [11, 12], [12, 15], [15, 16]]) 5 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_492

theorem s_Grid3x3_spk_p_494 : FcLB (evalCNF [[9, 11], [11, 12], [12, 15], [15, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_495 : FcLB (evalCNF [[9, 10], [9, 11], [11, 12], [12, 15], [15, 16]]) 7 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_493 s_Grid3x3_spk_p_494

theorem s_Grid3x3_spk_p_496 : FcLB (evalCNF [[14], [9, 10], [9, 11], [11, 12], [12, 15], [15, 16]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_495

theorem s_Grid3x3_spk_p_497 : FcLB (evalCNF [[9, 10], [9, 11], [10, 14], [11, 12], [12, 15]]) 7 :=
  cnf_split2 (v := 15) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_422 s_Grid3x3_spk_p_423

theorem s_Grid3x3_spk_p_498 : FcLB (evalCNF [[9, 10], [9, 11], [10, 14], [11, 12], [12, 15], [15, 16]]) 8 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_497

theorem s_Grid3x3_spk_p_499 : FcLB (evalCNF [[9, 10], [9, 11], [10, 14], [11, 12], [12, 15], [14, 18], [15, 16]]) 10 :=
  cnf_split2 (v := 18) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_496 s_Grid3x3_spk_p_498

end FcKernel.Certs
