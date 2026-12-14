import FcKernel.CertHelpers
import FcKernel.Certs.Grid3x3_x4_0_c0

namespace FcKernel.Certs

theorem s_Grid3x3_x4_0_250 : FcLB (evalCNF [[16], [10, 11], [10, 12]]) 3 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_249

theorem s_Grid3x3_x4_0_251 : FcLB (evalCNF [[16], [17], [10, 11], [10, 12]]) 4 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_250

theorem s_Grid3x3_x4_0_252 : FcLB (evalCNF [[10, 11], [11, 16]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Grid3x3_x4_0_253 : FcLB (evalCNF [[12], [10, 11], [11, 16]]) 3 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_252

theorem s_Grid3x3_x4_0_254 : FcLB (evalCNF [[12], [19], [10, 11], [11, 16]]) 4 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_253

theorem s_Grid3x3_x4_0_255 : FcLB (evalCNF [[10, 11], [10, 12], [11, 16], [12, 17], [16, 19], [17, 19]]) 8 :=
  have hn : isNormCNF [[10, 11], [10, 12], [11, 16], [12, 17], [16, 19], [17, 19]] = true := rfl
  have hr0_10 : restrictCNF [[10, 11], [10, 12], [11, 16], [12, 17], [16, 19], [17, 19]] 10 false = [[11], [12], [16, 19], [17, 19]] := rfl
  have hn0_10 : isNormCNF [[11], [12], [16, 19], [17, 19]] = true := rfl
  have hr1_10 : restrictCNF [[10, 11], [10, 12], [11, 16], [12, 17], [16, 19], [17, 19]] 10 true = [[11, 16], [12, 17], [16, 19], [17, 19]] := rfl
  have hn1_10 : isNormCNF [[11, 16], [12, 17], [16, 19], [17, 19]] = true := rfl
  have hr0_11 : restrictCNF [[10, 11], [10, 12], [11, 16], [12, 17], [16, 19], [17, 19]] 11 false = [[10], [16], [12, 17], [17, 19]] := rfl
  have hn0_11 : isNormCNF [[10], [16], [12, 17], [17, 19]] = true := rfl
  have hr1_11 : restrictCNF [[10, 11], [10, 12], [11, 16], [12, 17], [16, 19], [17, 19]] 11 true = [[10, 12], [12, 17], [16, 19], [17, 19]] := rfl
  have hn1_11 : isNormCNF [[10, 12], [12, 17], [16, 19], [17, 19]] = true := rfl
  have hr0_12 : restrictCNF [[10, 11], [10, 12], [11, 16], [12, 17], [16, 19], [17, 19]] 12 false = [[10], [17], [11, 16], [16, 19]] := rfl
  have hn0_12 : isNormCNF [[10], [17], [11, 16], [16, 19]] = true := rfl
  have hr1_12 : restrictCNF [[10, 11], [10, 12], [11, 16], [12, 17], [16, 19], [17, 19]] 12 true = [[10, 11], [11, 16], [16, 19], [17, 19]] := rfl
  have hn1_12 : isNormCNF [[10, 11], [11, 16], [16, 19], [17, 19]] = true := rfl
  have hr0_16 : restrictCNF [[10, 11], [10, 12], [11, 16], [12, 17], [16, 19], [17, 19]] 16 false = [[11], [19], [10, 12], [12, 17]] := rfl
  have hn0_16 : isNormCNF [[11], [19], [10, 12], [12, 17]] = true := rfl
  have hr1_16 : restrictCNF [[10, 11], [10, 12], [11, 16], [12, 17], [16, 19], [17, 19]] 16 true = [[10, 11], [10, 12], [12, 17], [17, 19]] := rfl
  have hr0_17 : restrictCNF [[10, 11], [10, 12], [11, 16], [12, 17], [16, 19], [17, 19]] 17 false = [[12], [19], [10, 11], [11, 16]] := rfl
  have hn0_17 : isNormCNF [[12], [19], [10, 11], [11, 16]] = true := rfl
  have hr1_17 : restrictCNF [[10, 11], [10, 12], [11, 16], [12, 17], [16, 19], [17, 19]] 17 true = [[10, 11], [10, 12], [11, 16], [16, 19]] := rfl
  have hn1_17 : isNormCNF [[10, 11], [10, 12], [11, 16], [16, 19]] = true := rfl
  have hr0_19 : restrictCNF [[10, 11], [10, 12], [11, 16], [12, 17], [16, 19], [17, 19]] 19 false = [[16], [17], [10, 11], [10, 12]] := rfl
  have hn0_19 : isNormCNF [[16], [17], [10, 11], [10, 12]] = true := rfl
  have hr1_19 : restrictCNF [[10, 11], [10, 12], [11, 16], [12, 17], [16, 19], [17, 19]] 19 true = [[10, 11], [10, 12], [11, 16], [12, 17]] := rfl
  have hn1_19 : isNormCNF [[10, 11], [10, 12], [11, 16], [12, 17]] = true := rfl
  cnf_first_gate (vs := [10, 11, 12, 16, 17, 19]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_242 rfl (le_of_ble rfl) s_Grid3x3_x4_0_236) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_239) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_236) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_236)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_248 rfl (le_of_ble rfl) s_Grid3x3_x4_0_235) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_235) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_236) (fg_km2_d2 hn hn1_10 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_235)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_245 rfl (le_of_ble rfl) s_Grid3x3_x4_0_234) (fg_km2_d2 hn hn0_10 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_234) (fg_km1_d2 hn hn0_16 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_236) (fg_km2_d2 hn hn1_10 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_234)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_10 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_242 rfl (le_of_ble rfl) s_Grid3x3_x4_0_236) (fg_km2_d2 hn hn0_10 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_237) (fg_km1_d2 hn hn0_17 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_236) (fg_km1_d2 hn hn1_17 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_236)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_19 hr0_10 hr1_10 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_242 rfl (le_of_ble rfl) s_Grid3x3_x4_0_236) (fg_km2_d2 hn hn0_10 hr0_10 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_238) (fg_km1_d2 hn hn0_19 hr1_10 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_236) (fg_km1_d2 hn hn1_19 hr1_10 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_236)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_248 rfl (le_of_ble rfl) s_Grid3x3_x4_0_235) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_235) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_239) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_235)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_245 rfl (le_of_ble rfl) s_Grid3x3_x4_0_234) (fg_km2_d2 hn hn0_11 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_234) (fg_km1_d2 hn hn0_16 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_239) (fg_km2_d2 hn hn1_11 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_234)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_254 rfl (le_of_ble rfl) s_Grid3x3_x4_0_237) (fg_km2_d2 hn hn0_11 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_237) (fg_km1_d2 hn hn0_17 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_239) (fg_km2_d2 hn hn1_11 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_237)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_19 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_251 rfl (le_of_ble rfl) s_Grid3x3_x4_0_238) (fg_km2_d2 hn hn0_11 hr0_11 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_238) (fg_km1_d2 hn hn0_19 hr1_11 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_239) (fg_km2_d2 hn hn1_11 hr1_11 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_238)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_245 rfl (le_of_ble rfl) s_Grid3x3_x4_0_234) (fg_km2_d2 hn hn0_12 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_234) (fg_km1_d2 hn hn0_16 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_235) (fg_km2_d2 hn hn1_12 hr1_12 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_234)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_248 rfl (le_of_ble rfl) s_Grid3x3_x4_0_235) (fg_km2_d2 hn hn0_12 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_237) (fg_km1_d2 hn hn0_17 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_235) (fg_km1_d2 hn hn1_17 hr1_12 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_235)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_19 hr0_12 hr1_12 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_248 rfl (le_of_ble rfl) s_Grid3x3_x4_0_235) (fg_km2_d2 hn hn0_12 hr0_12 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_238) (fg_km1_d2 hn hn0_19 hr1_12 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_235) (fg_km1_d2 hn hn1_19 hr1_12 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_235)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_16 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_245 rfl (le_of_ble rfl) s_Grid3x3_x4_0_234) (fg_km2_d2 hn hn0_16 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_237) (fg_km1_d2 hn hn0_17 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_234) (fg_km1_d2 hn hn1_17 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_234)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_19 hr0_16 hr1_16 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_245 rfl (le_of_ble rfl) s_Grid3x3_x4_0_234) (fg_km2_d2 hn hn0_16 hr0_16 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_238) (fg_km1_d2 hn hn0_19 hr1_16 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_234) (fg_km1_d2 hn hn1_19 hr1_16 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_234)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_19 hr0_17 hr1_17 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_254 rfl (le_of_ble rfl) s_Grid3x3_x4_0_237) (fg_km2_d2 hn hn0_17 hr0_17 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_238) (fg_km1_d2 hn hn0_19 hr1_17 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_237) (fg_km1_d2 hn hn1_19 hr1_17 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_237)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_Grid3x3_x4_0_256 : FcLB (evalCNF [[10, 11], [10, 12], [16, 19], [17, 19], [11, 15, 16], [12, 15, 17]]) 9 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_255

theorem s_Grid3x3_x4_0_257 : FcLB (evalCNF [[10, 11], [10, 12], [17, 19], [11, 15, 16], [12, 15, 17], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_256

theorem s_Grid3x3_x4_0_258 : FcLB (evalCNF [[10, 12], [17, 19], [11, 15, 16], [12, 15, 17], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_67

theorem s_Grid3x3_x4_0_259 : FcLB (evalCNF [[10, 12], [17, 19], [8, 10, 11], [11, 15, 16], [12, 15, 17], [16, 18, 19]]) 12 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_257 s_Grid3x3_x4_0_258

theorem s_Grid3x3_x4_0_260 : FcLB (evalCNF [[10, 12], [14, 18], [17, 19], [8, 10, 11], [11, 15, 16], [12, 15, 17], [16, 18, 19]]) 13 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_259

theorem s_Grid3x3_x4_0_261 : FcLB (evalCNF [[8, 9], [9, 14], [10, 12], [11, 16], [12, 17], [14, 18], [8, 10, 11]]) 11 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_149

theorem s_Grid3x3_x4_0_262 : FcLB (evalCNF [[10, 12], [12, 17], [17, 19]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_263 : FcLB (evalCNF [[18], [10, 12], [12, 17], [17, 19]]) 5 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_262

theorem s_Grid3x3_x4_0_264 : FcLB (evalCNF [[10, 12], [12, 17], [17, 19], [18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_265 : FcLB (evalCNF [[10, 12], [12, 17], [14, 18], [17, 19], [18, 19]]) 7 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_263 s_Grid3x3_x4_0_264

theorem s_Grid3x3_x4_0_266 : FcLB (evalCNF [[9], [10, 12], [12, 17], [14, 18], [17, 19], [18, 19]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_265

theorem s_Grid3x3_x4_0_267 : FcLB (evalCNF [[9, 14], [14, 18], [18, 19]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_268 : FcLB (evalCNF [[17], [9, 14], [14, 18], [18, 19]]) 5 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_267

theorem s_Grid3x3_x4_0_269 : FcLB (evalCNF [[9, 14], [14, 18], [17, 19], [18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_270 : FcLB (evalCNF [[9, 14], [12, 17], [14, 18], [17, 19], [18, 19]]) 7 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_268 s_Grid3x3_x4_0_269

theorem s_Grid3x3_x4_0_271 : FcLB (evalCNF [[9, 14], [10, 12], [12, 17], [14, 18], [17, 19], [18, 19]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_270

theorem s_Grid3x3_x4_0_272 : FcLB (evalCNF [[8, 9], [9, 14], [10, 12], [12, 17], [14, 18], [17, 19], [18, 19]]) 10 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_266 s_Grid3x3_x4_0_271

theorem s_Grid3x3_x4_0_273 : FcLB (evalCNF [[8, 9], [9, 14], [10, 12], [12, 17], [14, 18], [17, 19], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_272

theorem s_Grid3x3_x4_0_274 : FcLB (evalCNF [[16], [17, 19]]) 2 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_58

theorem s_Grid3x3_x4_0_275 : FcLB (evalCNF [[11, 16], [17, 19]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_274

theorem s_Grid3x3_x4_0_276 : FcLB (evalCNF [[18], [11, 16], [17, 19]]) 4 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_275

theorem s_Grid3x3_x4_0_277 : FcLB (evalCNF [[14]]) 0 :=
  cnf_triv [[14]]

theorem s_Grid3x3_x4_0_278 : FcLB (evalCNF [[14, 18]]) 1 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_277

theorem s_Grid3x3_x4_0_279 : FcLB (evalCNF [[16], [14, 18]]) 2 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_278

theorem s_Grid3x3_x4_0_280 : FcLB (evalCNF [[11, 16], [14, 18]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_279

theorem s_Grid3x3_x4_0_281 : FcLB (evalCNF [[19], [11, 16], [14, 18]]) 4 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_280

theorem s_Grid3x3_x4_0_282 : FcLB (evalCNF [[19], [11, 16]]) 2 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_37

theorem s_Grid3x3_x4_0_283 : FcLB (evalCNF [[18], [19], [11, 16]]) 3 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_282

theorem s_Grid3x3_x4_0_284 : FcLB (evalCNF [[11, 16], [14, 18], [17, 19], [16, 18, 19]]) 7 :=
  cnf_f1_pair_cc (v1 := 14) (v2 := 17) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_x4_0_25 s_Grid3x3_x4_0_24 s_Grid3x3_x4_0_276 s_Grid3x3_x4_0_281 s_Grid3x3_x4_0_283

theorem s_Grid3x3_x4_0_285 : FcLB (evalCNF [[12], [11, 16], [14, 18], [17, 19], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_284

theorem s_Grid3x3_x4_0_286 : FcLB (evalCNF [[11, 16], [12, 17], [14, 18], [17, 19], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_284

theorem s_Grid3x3_x4_0_287 : FcLB (evalCNF [[10, 12], [11, 16], [12, 17], [14, 18], [17, 19], [16, 18, 19]]) 10 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_285 s_Grid3x3_x4_0_286

theorem s_Grid3x3_x4_0_288 : FcLB (evalCNF [[9, 14], [10, 12], [11, 16], [12, 17], [14, 18], [17, 19], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_287

theorem s_Grid3x3_x4_0_289 : FcLB (evalCNF [[10, 11], [10, 12], [11, 16], [12, 17], [17, 19], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_173

theorem s_Grid3x3_x4_0_290 : FcLB (evalCNF [[10, 11], [10, 12], [11, 16], [12, 17], [14, 18], [17, 19], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_289

theorem s_Grid3x3_x4_0_291 : FcLB (evalCNF [[10, 12], [11, 16], [12, 17], [14, 18], [17, 19], [8, 10, 11], [16, 18, 19]]) 12 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_290 s_Grid3x3_x4_0_287

theorem s_Grid3x3_x4_0_292 : FcLB (evalCNF [[8, 9], [9, 14], [11, 16], [12, 17], [14, 18], [17, 19], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_43

theorem s_Grid3x3_x4_0_293 : FcLB (evalCNF [[10, 12], [11, 16], [12, 17], [16, 19], [17, 19], [8, 10, 11]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_255

theorem s_Grid3x3_x4_0_294 : FcLB (evalCNF [[8, 9], [10, 12], [11, 16], [12, 17], [16, 19], [17, 19], [8, 10, 11]]) 10 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_293

theorem s_Grid3x3_x4_0_295 : FcLB (evalCNF [[11], [10, 12]]) 2 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_186

theorem s_Grid3x3_x4_0_296 : FcLB (evalCNF [[10, 12], [11, 16]]) 3 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_295

theorem s_Grid3x3_x4_0_297 : FcLB (evalCNF [[8], [10, 12], [11, 16]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_296

theorem s_Grid3x3_x4_0_298 : FcLB (evalCNF [[9]]) 0 :=
  cnf_triv [[9]]

theorem s_Grid3x3_x4_0_299 : FcLB (evalCNF [[8, 9]]) 1 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_298

theorem s_Grid3x3_x4_0_300 : FcLB (evalCNF [[11], [8, 9]]) 2 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_299

theorem s_Grid3x3_x4_0_301 : FcLB (evalCNF [[8, 9], [11, 16]]) 3 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_300

theorem s_Grid3x3_x4_0_302 : FcLB (evalCNF [[10], [8, 9], [11, 16]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_301

theorem s_Grid3x3_x4_0_303 : FcLB (evalCNF [[10], [11, 16]]) 2 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_143

theorem s_Grid3x3_x4_0_304 : FcLB (evalCNF [[8], [10], [11, 16]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_303

theorem s_Grid3x3_x4_0_305 : FcLB (evalCNF [[8, 9], [10, 12], [11, 16], [8, 10, 11]]) 7 :=
  cnf_f1_pair_cc (v1 := 9) (v2 := 12) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_x4_0_138 s_Grid3x3_x4_0_137 s_Grid3x3_x4_0_297 s_Grid3x3_x4_0_302 s_Grid3x3_x4_0_304

theorem s_Grid3x3_x4_0_306 : FcLB (evalCNF [[17], [8, 9], [10, 12], [11, 16], [8, 10, 11]]) 8 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_305

theorem s_Grid3x3_x4_0_307 : FcLB (evalCNF [[8, 9], [10, 12], [11, 16], [12, 17], [8, 10, 11]]) 8 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_305

theorem s_Grid3x3_x4_0_308 : FcLB (evalCNF [[8, 9], [10, 12], [11, 16], [12, 17], [17, 19], [8, 10, 11]]) 10 :=
  cnf_split2 (v := 19) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_306 s_Grid3x3_x4_0_307

theorem s_Grid3x3_x4_0_309 : FcLB (evalCNF [[8, 9], [10, 12], [11, 16], [12, 17], [17, 19], [8, 10, 11], [16, 18, 19]]) 12 :=
  cnf_split2 (v := 18) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_294 s_Grid3x3_x4_0_308

theorem s_Grid3x3_x4_0_310 : FcLB (evalCNF [[8, 9], [9, 14], [10, 12], [11, 16], [12, 17], [17, 19], [8, 10, 11]]) 11 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_308

theorem s_Grid3x3_x4_0_311 : FcLB (evalCNF [[10, 12], [12, 17], [17, 19]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_312 : FcLB (evalCNF [[8], [10, 12], [12, 17], [17, 19]]) 5 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_311

theorem s_Grid3x3_x4_0_313 : FcLB (evalCNF [[8, 10], [10, 12], [12, 17], [17, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_314 : FcLB (evalCNF [[8, 9], [8, 10], [10, 12], [12, 17], [17, 19]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_312 s_Grid3x3_x4_0_313

theorem s_Grid3x3_x4_0_315 : FcLB (evalCNF [[14], [8, 9], [8, 10], [10, 12], [12, 17], [17, 19]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_314

theorem s_Grid3x3_x4_0_316 : FcLB (evalCNF [[8, 9], [8, 10], [9, 14]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_317 : FcLB (evalCNF [[12], [8, 9], [8, 10], [9, 14]]) 5 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_316

theorem s_Grid3x3_x4_0_318 : FcLB (evalCNF [[8, 9], [8, 10], [9, 14], [10, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_319 : FcLB (evalCNF [[8, 9], [8, 10], [9, 14], [10, 12], [12, 17]]) 7 :=
  cnf_split2 (v := 17) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_317 s_Grid3x3_x4_0_318

theorem s_Grid3x3_x4_0_320 : FcLB (evalCNF [[8, 9], [8, 10], [9, 14], [10, 12], [12, 17], [17, 19]]) 8 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_319

theorem s_Grid3x3_x4_0_321 : FcLB (evalCNF [[8, 9], [8, 10], [9, 14], [10, 12], [12, 17], [14, 18], [17, 19]]) 10 :=
  cnf_split2 (v := 18) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_315 s_Grid3x3_x4_0_320

theorem s_Grid3x3_x4_0_322 : FcLB (evalCNF [[8, 9], [9, 14], [10, 12], [12, 17], [14, 18], [17, 19], [8, 10, 11]]) 11 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_321

theorem s_Grid3x3_x4_0_323 : FcLB (evalCNF [[9, 14], [14, 18]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Grid3x3_x4_0_324 : FcLB (evalCNF [[16], [9, 14], [14, 18]]) 3 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_323

theorem s_Grid3x3_x4_0_325 : FcLB (evalCNF [[8], [16], [9, 14], [14, 18]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_324

theorem s_Grid3x3_x4_0_326 : FcLB (evalCNF [[8, 9], [9, 14]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Grid3x3_x4_0_327 : FcLB (evalCNF [[11], [8, 9], [9, 14]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_326

theorem s_Grid3x3_x4_0_328 : FcLB (evalCNF [[11], [18], [8, 9], [9, 14]]) 4 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_327

theorem s_Grid3x3_x4_0_329 : FcLB (evalCNF [[8, 9], [8, 11], [9, 14], [11, 16], [14, 18], [16, 18]]) 8 :=
  have hn : isNormCNF [[8, 9], [8, 11], [9, 14], [11, 16], [14, 18], [16, 18]] = true := rfl
  have hr0_8 : restrictCNF [[8, 9], [8, 11], [9, 14], [11, 16], [14, 18], [16, 18]] 8 false = [[9], [11], [14, 18], [16, 18]] := rfl
  have hn0_8 : isNormCNF [[9], [11], [14, 18], [16, 18]] = true := rfl
  have hr1_8 : restrictCNF [[8, 9], [8, 11], [9, 14], [11, 16], [14, 18], [16, 18]] 8 true = [[9, 14], [11, 16], [14, 18], [16, 18]] := rfl
  have hn1_8 : isNormCNF [[9, 14], [11, 16], [14, 18], [16, 18]] = true := rfl
  have hr0_9 : restrictCNF [[8, 9], [8, 11], [9, 14], [11, 16], [14, 18], [16, 18]] 9 false = [[8], [14], [11, 16], [16, 18]] := rfl
  have hn0_9 : isNormCNF [[8], [14], [11, 16], [16, 18]] = true := rfl
  have hr1_9 : restrictCNF [[8, 9], [8, 11], [9, 14], [11, 16], [14, 18], [16, 18]] 9 true = [[8, 11], [11, 16], [14, 18], [16, 18]] := rfl
  have hr0_11 : restrictCNF [[8, 9], [8, 11], [9, 14], [11, 16], [14, 18], [16, 18]] 11 false = [[8], [16], [9, 14], [14, 18]] := rfl
  have hn0_11 : isNormCNF [[8], [16], [9, 14], [14, 18]] = true := rfl
  have hr1_11 : restrictCNF [[8, 9], [8, 11], [9, 14], [11, 16], [14, 18], [16, 18]] 11 true = [[8, 9], [9, 14], [14, 18], [16, 18]] := rfl
  have hn1_11 : isNormCNF [[8, 9], [9, 14], [14, 18], [16, 18]] = true := rfl
  have hr0_14 : restrictCNF [[8, 9], [8, 11], [9, 14], [11, 16], [14, 18], [16, 18]] 14 false = [[9], [18], [8, 11], [11, 16]] := rfl
  have hn0_14 : isNormCNF [[9], [18], [8, 11], [11, 16]] = true := rfl
  have hr1_14 : restrictCNF [[8, 9], [8, 11], [9, 14], [11, 16], [14, 18], [16, 18]] 14 true = [[8, 9], [8, 11], [11, 16], [16, 18]] := rfl
  have hn1_14 : isNormCNF [[8, 9], [8, 11], [11, 16], [16, 18]] = true := rfl
  have hr0_16 : restrictCNF [[8, 9], [8, 11], [9, 14], [11, 16], [14, 18], [16, 18]] 16 false = [[11], [18], [8, 9], [9, 14]] := rfl
  have hn0_16 : isNormCNF [[11], [18], [8, 9], [9, 14]] = true := rfl
  have hr1_16 : restrictCNF [[8, 9], [8, 11], [9, 14], [11, 16], [14, 18], [16, 18]] 16 true = [[8, 9], [8, 11], [9, 14], [14, 18]] := rfl
  have hn1_16 : isNormCNF [[8, 9], [8, 11], [9, 14], [14, 18]] = true := rfl
  have hr0_18 : restrictCNF [[8, 9], [8, 11], [9, 14], [11, 16], [14, 18], [16, 18]] 18 false = [[14], [16], [8, 9], [8, 11]] := rfl
  have hn0_18 : isNormCNF [[14], [16], [8, 9], [8, 11]] = true := rfl
  have hr1_18 : restrictCNF [[8, 9], [8, 11], [9, 14], [11, 16], [14, 18], [16, 18]] 18 true = [[8, 9], [8, 11], [9, 14], [11, 16]] := rfl
  have hn1_18 : isNormCNF [[8, 9], [8, 11], [9, 14], [11, 16]] = true := rfl
  cnf_first_gate (vs := [8, 9, 11, 14, 16, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_20 rfl (le_of_ble rfl) s_Grid3x3_x4_0_3) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_3) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_115) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_3)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_325 rfl (le_of_ble rfl) s_Grid3x3_x4_0_118) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_118) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_115) (fg_km2_d2 hn hn1_8 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_118)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_133 rfl (le_of_ble rfl) s_Grid3x3_x4_0_116) (fg_km2_d2 hn hn0_8 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_116) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_115) (fg_km2_d2 hn hn1_8 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_116)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_328 rfl (le_of_ble rfl) s_Grid3x3_x4_0_5) (fg_km2_d2 hn hn0_8 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_5) (fg_km1_d2 hn hn0_16 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_115) (fg_km2_d2 hn hn1_8 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_5)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_130 rfl (le_of_ble rfl) s_Grid3x3_x4_0_117) (fg_km2_d2 hn hn0_8 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_117) (fg_km1_d2 hn hn0_18 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_115) (fg_km2_d2 hn hn1_8 hr1_8 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_117)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_20 rfl (le_of_ble rfl) s_Grid3x3_x4_0_3) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_118) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_3) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_3)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_20 rfl (le_of_ble rfl) s_Grid3x3_x4_0_3) (fg_km2_d2 hn hn0_9 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_116) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_3) (fg_km1_d2 hn hn1_14 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_3)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_20 rfl (le_of_ble rfl) s_Grid3x3_x4_0_3) (fg_km2_d2 hn hn0_9 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_5) (fg_km1_d2 hn hn0_16 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_3) (fg_km1_d2 hn hn1_16 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_3)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_9 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_20 rfl (le_of_ble rfl) s_Grid3x3_x4_0_3) (fg_km2_d2 hn hn0_9 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_117) (fg_km1_d2 hn hn0_18 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_3) (fg_km1_d2 hn hn1_18 hr1_9 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_3)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_325 rfl (le_of_ble rfl) s_Grid3x3_x4_0_118) (fg_km2_d2 hn hn0_11 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_116) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_118) (fg_km1_d2 hn hn1_14 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_118)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_328 rfl (le_of_ble rfl) s_Grid3x3_x4_0_5) (fg_km2_d2 hn hn0_11 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_5) (fg_km1_d2 hn hn0_16 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_118) (fg_km2_d2 hn hn1_11 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_5)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_11 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_325 rfl (le_of_ble rfl) s_Grid3x3_x4_0_118) (fg_km2_d2 hn hn0_11 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_117) (fg_km1_d2 hn hn0_18 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_118) (fg_km1_d2 hn hn1_18 hr1_11 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_118)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_14 hr0_14 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_328 rfl (le_of_ble rfl) s_Grid3x3_x4_0_5) (fg_km2_d2 hn hn0_14 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_5) (fg_km1_d2 hn hn0_16 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_116) (fg_km2_d2 hn hn1_14 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_5)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_14 hr0_14 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_130 rfl (le_of_ble rfl) s_Grid3x3_x4_0_117) (fg_km2_d2 hn hn0_14 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_117) (fg_km1_d2 hn hn0_18 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_116) (fg_km2_d2 hn hn1_14 hr1_14 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_117)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_16 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_328 rfl (le_of_ble rfl) s_Grid3x3_x4_0_5) (fg_km2_d2 hn hn0_16 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_117) (fg_km1_d2 hn hn0_18 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_5) (fg_km1_d2 hn hn1_18 hr1_16 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_5)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_Grid3x3_x4_0_330 : FcLB (evalCNF [[8, 9], [9, 14], [11, 16], [14, 18], [16, 18], [8, 10, 11]]) 9 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_329

theorem s_Grid3x3_x4_0_331 : FcLB (evalCNF [[8, 9], [9, 14], [10, 12], [11, 16], [14, 18], [16, 18], [8, 10, 11]]) 10 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_330

theorem s_Grid3x3_x4_0_332 : FcLB (evalCNF [[17], [8, 9], [9, 14], [10, 12], [11, 16], [14, 18], [16, 18], [8, 10, 11]]) 11 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_331

theorem s_Grid3x3_x4_0_333 : FcLB (evalCNF [[9], [10, 11], [10, 12], [11, 16], [12, 17], [14, 18], [17, 19], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_290

theorem s_Grid3x3_x4_0_334 : FcLB (evalCNF [[11], [8, 9], [9, 14], [10, 12], [12, 17], [14, 18], [17, 19], [18, 19]]) 11 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_272

theorem s_Grid3x3_x4_0_335 : FcLB (evalCNF [[14], [8, 9], [10, 12], [11, 16], [12, 17], [16, 19], [17, 19], [8, 10, 11]]) 11 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_294

theorem s_Grid3x3_x4_0_336 : FcLB (evalCNF [[12], [8, 9], [8, 11], [9, 14], [11, 16], [14, 18], [17, 19], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_23

theorem s_Grid3x3_x4_0_337 : FcLB (evalCNF [[16], [8, 9], [8, 10], [9, 14], [10, 12], [12, 17], [14, 18], [17, 19]]) 11 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_321

set_option maxHeartbeats 4000000 in
theorem s_Grid3x3_x4_0_338 : FcLB (evalCNF [[8, 9], [9, 14], [10, 12], [11, 16], [12, 17], [14, 18], [17, 19], [8, 10, 11], [16, 18, 19]]) 14 :=
  have hn : isNormCNF [[8, 9], [9, 14], [10, 12], [11, 16], [12, 17], [14, 18], [17, 19], [8, 10, 11], [16, 18, 19]] = true := rfl
  have hr0_8 : restrictCNF [[8, 9], [9, 14], [10, 12], [11, 16], [12, 17], [14, 18], [17, 19], [8, 10, 11], [16, 18, 19]] 8 false = [[9], [10, 11], [10, 12], [11, 16], [12, 17], [14, 18], [17, 19], [16, 18, 19]] := rfl
  have hn0_8 : isNormCNF [[9], [10, 11], [10, 12], [11, 16], [12, 17], [14, 18], [17, 19], [16, 18, 19]] = true := rfl
  have hr1_8 : restrictCNF [[8, 9], [9, 14], [10, 12], [11, 16], [12, 17], [14, 18], [17, 19], [8, 10, 11], [16, 18, 19]] 8 true = [[9, 14], [10, 12], [11, 16], [12, 17], [14, 18], [17, 19], [16, 18, 19]] := rfl
  have hn1_8 : isNormCNF [[9, 14], [10, 12], [11, 16], [12, 17], [14, 18], [17, 19], [16, 18, 19]] = true := rfl
  have hr0_9 : restrictCNF [[8, 9], [9, 14], [10, 12], [11, 16], [12, 17], [14, 18], [17, 19], [8, 10, 11], [16, 18, 19]] 9 false = [[8], [14], [10, 12], [11, 16], [12, 17], [17, 19], [16, 18, 19]] := rfl
  have hn0_9 : isNormCNF [[8], [14], [10, 12], [11, 16], [12, 17], [17, 19], [16, 18, 19]] = true := rfl
  have hr1_9 : restrictCNF [[8, 9], [9, 14], [10, 12], [11, 16], [12, 17], [14, 18], [17, 19], [8, 10, 11], [16, 18, 19]] 9 true = [[10, 12], [11, 16], [12, 17], [14, 18], [17, 19], [8, 10, 11], [16, 18, 19]] := rfl
  have hn1_9 : isNormCNF [[10, 12], [11, 16], [12, 17], [14, 18], [17, 19], [8, 10, 11], [16, 18, 19]] = true := rfl
  have hr0_10 : restrictCNF [[8, 9], [9, 14], [10, 12], [11, 16], [12, 17], [14, 18], [17, 19], [8, 10, 11], [16, 18, 19]] 10 false = [[12], [8, 9], [8, 11], [9, 14], [11, 16], [14, 18], [17, 19], [16, 18, 19]] := rfl
  have hn0_10 : isNormCNF [[12], [8, 9], [8, 11], [9, 14], [11, 16], [14, 18], [17, 19], [16, 18, 19]] = true := rfl
  have hr1_10 : restrictCNF [[8, 9], [9, 14], [10, 12], [11, 16], [12, 17], [14, 18], [17, 19], [8, 10, 11], [16, 18, 19]] 10 true = [[8, 9], [9, 14], [11, 16], [12, 17], [14, 18], [17, 19], [16, 18, 19]] := rfl
  have hn1_10 : isNormCNF [[8, 9], [9, 14], [11, 16], [12, 17], [14, 18], [17, 19], [16, 18, 19]] = true := rfl
  have hr0_11 : restrictCNF [[8, 9], [9, 14], [10, 12], [11, 16], [12, 17], [14, 18], [17, 19], [8, 10, 11], [16, 18, 19]] 11 false = [[16], [8, 9], [8, 10], [9, 14], [10, 12], [12, 17], [14, 18], [17, 19]] := rfl
  have hr1_11 : restrictCNF [[8, 9], [9, 14], [10, 12], [11, 16], [12, 17], [14, 18], [17, 19], [8, 10, 11], [16, 18, 19]] 11 true = [[8, 9], [9, 14], [10, 12], [12, 17], [14, 18], [17, 19], [16, 18, 19]] := rfl
  have hr0_12 : restrictCNF [[8, 9], [9, 14], [10, 12], [11, 16], [12, 17], [14, 18], [17, 19], [8, 10, 11], [16, 18, 19]] 12 false = [[10], [17], [8, 9], [9, 14], [11, 16], [14, 18], [16, 18, 19]] := rfl
  have hn0_12 : isNormCNF [[10], [17], [8, 9], [9, 14], [11, 16], [14, 18], [16, 18, 19]] = true := rfl
  have hr1_12 : restrictCNF [[8, 9], [9, 14], [10, 12], [11, 16], [12, 17], [14, 18], [17, 19], [8, 10, 11], [16, 18, 19]] 12 true = [[8, 9], [9, 14], [11, 16], [14, 18], [17, 19], [8, 10, 11], [16, 18, 19]] := rfl
  have hn1_12 : isNormCNF [[8, 9], [9, 14], [11, 16], [14, 18], [17, 19], [8, 10, 11], [16, 18, 19]] = true := rfl
  have hr0_14 : restrictCNF [[8, 9], [9, 14], [10, 12], [11, 16], [12, 17], [14, 18], [17, 19], [8, 10, 11], [16, 18, 19]] 14 false = [[9], [18], [10, 12], [11, 16], [12, 17], [17, 19], [8, 10, 11]] := rfl
  have hn0_14 : isNormCNF [[9], [18], [10, 12], [11, 16], [12, 17], [17, 19], [8, 10, 11]] = true := rfl
  have hr1_14 : restrictCNF [[8, 9], [9, 14], [10, 12], [11, 16], [12, 17], [14, 18], [17, 19], [8, 10, 11], [16, 18, 19]] 14 true = [[8, 9], [10, 12], [11, 16], [12, 17], [17, 19], [8, 10, 11], [16, 18, 19]] := rfl
  have hn1_14 : isNormCNF [[8, 9], [10, 12], [11, 16], [12, 17], [17, 19], [8, 10, 11], [16, 18, 19]] = true := rfl
  have hr0_16 : restrictCNF [[8, 9], [9, 14], [10, 12], [11, 16], [12, 17], [14, 18], [17, 19], [8, 10, 11], [16, 18, 19]] 16 false = [[11], [8, 9], [9, 14], [10, 12], [12, 17], [14, 18], [17, 19], [18, 19]] := rfl
  have hn0_16 : isNormCNF [[11], [8, 9], [9, 14], [10, 12], [12, 17], [14, 18], [17, 19], [18, 19]] = true := rfl
  have hr1_16 : restrictCNF [[8, 9], [9, 14], [10, 12], [11, 16], [12, 17], [14, 18], [17, 19], [8, 10, 11], [16, 18, 19]] 16 true = [[8, 9], [9, 14], [10, 12], [12, 17], [14, 18], [17, 19], [8, 10, 11]] := rfl
  have hn1_16 : isNormCNF [[8, 9], [9, 14], [10, 12], [12, 17], [14, 18], [17, 19], [8, 10, 11]] = true := rfl
  have hr0_17 : restrictCNF [[8, 9], [9, 14], [10, 12], [11, 16], [12, 17], [14, 18], [17, 19], [8, 10, 11], [16, 18, 19]] 17 false = [[12], [19], [8, 9], [9, 14], [11, 16], [14, 18], [8, 10, 11]] := rfl
  have hn0_17 : isNormCNF [[12], [19], [8, 9], [9, 14], [11, 16], [14, 18], [8, 10, 11]] = true := rfl
  have hr1_17 : restrictCNF [[8, 9], [9, 14], [10, 12], [11, 16], [12, 17], [14, 18], [17, 19], [8, 10, 11], [16, 18, 19]] 17 true = [[8, 9], [9, 14], [10, 12], [11, 16], [14, 18], [8, 10, 11], [16, 18, 19]] := rfl
  have hn1_17 : isNormCNF [[8, 9], [9, 14], [10, 12], [11, 16], [14, 18], [8, 10, 11], [16, 18, 19]] = true := rfl
  have hr0_18 : restrictCNF [[8, 9], [9, 14], [10, 12], [11, 16], [12, 17], [14, 18], [17, 19], [8, 10, 11], [16, 18, 19]] 18 false = [[14], [8, 9], [10, 12], [11, 16], [12, 17], [16, 19], [17, 19], [8, 10, 11]] := rfl
  have hn0_18 : isNormCNF [[14], [8, 9], [10, 12], [11, 16], [12, 17], [16, 19], [17, 19], [8, 10, 11]] = true := rfl
  have hr1_18 : restrictCNF [[8, 9], [9, 14], [10, 12], [11, 16], [12, 17], [14, 18], [17, 19], [8, 10, 11], [16, 18, 19]] 18 true = [[8, 9], [9, 14], [10, 12], [11, 16], [12, 17], [17, 19], [8, 10, 11]] := rfl
  have hn1_18 : isNormCNF [[8, 9], [9, 14], [10, 12], [11, 16], [12, 17], [17, 19], [8, 10, 11]] = true := rfl
  have hr0_19 : restrictCNF [[8, 9], [9, 14], [10, 12], [11, 16], [12, 17], [14, 18], [17, 19], [8, 10, 11], [16, 18, 19]] 19 false = [[17], [8, 9], [9, 14], [10, 12], [11, 16], [14, 18], [16, 18], [8, 10, 11]] := rfl
  have hn0_19 : isNormCNF [[17], [8, 9], [9, 14], [10, 12], [11, 16], [14, 18], [16, 18], [8, 10, 11]] = true := rfl
  have hr1_19 : restrictCNF [[8, 9], [9, 14], [10, 12], [11, 16], [12, 17], [14, 18], [17, 19], [8, 10, 11], [16, 18, 19]] 19 true = [[8, 9], [9, 14], [10, 12], [11, 16], [12, 17], [14, 18], [8, 10, 11]] := rfl
  have hn1_19 : isNormCNF [[8, 9], [9, 14], [10, 12], [11, 16], [12, 17], [14, 18], [8, 10, 11]] = true := rfl
  cnf_first_gate (vs := [8, 9, 10, 11, 12, 14, 16, 17, 18, 19]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_333) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_291) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_288) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_291)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_336) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_292) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_336) (fg_km2_d2 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_292)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_337) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_273) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_337) (fg_km2_d2 hn hn1_8 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_273)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_333) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_333) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_288) (fg_km1_d2 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_288)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_333) (fg_km2_d2 hn hn0_8 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_309) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_288) (fg_km2_d2 hn hn1_8 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_309)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_8 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_333) (fg_km1_d2 hn hn1_16 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_333) (fg_km1_d2 hn hn0_16 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_288) (fg_km1_d2 hn hn1_16 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_288)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_8 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_333) (fg_km1_d2 hn hn1_17 hr0_8 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_333) (fg_km1_d2 hn hn0_17 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_288) (fg_km1_d2 hn hn1_17 hr1_8 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_288)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_8 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_333) (fg_km1_d2 hn hn1_18 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_333) (fg_km1_d2 hn hn0_18 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_288) (fg_km1_d2 hn hn1_18 hr1_8 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_288)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_332) (fg_km2_d2 hn hn0_8 hr0_8 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_261) (fg_km2_d2 hn hn1_8 hr1_8 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_332) (fg_km2_d2 hn hn1_8 hr1_8 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_261)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_336) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_292) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_291) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_291)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_337) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_273) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_337) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_273)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_12 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_291) (fg_km2_d2 hn hn0_9 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_44) (fg_km1_d2 hn hn0_12 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_291) (fg_km1_d2 hn hn1_12 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_291)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_291) (fg_km2_d2 hn hn0_9 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_309) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_291) (fg_km1_d2 hn hn1_14 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_291)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_334) (fg_km2_d2 hn hn0_9 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_322) (fg_km1_d2 hn hn0_16 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_291) (fg_km1_d2 hn hn1_16 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_291)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_17 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_291) (fg_km2_d2 hn hn0_9 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_150) (fg_km1_d2 hn hn0_17 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_291) (fg_km1_d2 hn hn1_17 hr1_9 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_291)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_335) (fg_km2_d2 hn hn0_9 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_310) (fg_km1_d2 hn hn0_18 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_291) (fg_km1_d2 hn hn1_18 hr1_9 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_291)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_332) (fg_km2_d2 hn hn0_9 hr0_9 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_261) (fg_km1_d2 hn hn0_19 hr1_9 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_291) (fg_km1_d2 hn hn1_19 hr1_9 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_291)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_337) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_273) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_337) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_273)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_336) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_336) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_292) (fg_km1_d2 hn hn1_12 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_292)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_336) (fg_km2_d2 hn hn0_10 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_309) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_292) (fg_km2_d2 hn hn1_10 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_309)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_336) (fg_km1_d2 hn hn1_16 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_336) (fg_km1_d2 hn hn0_16 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_292) (fg_km1_d2 hn hn1_16 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_292)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_10 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_336) (fg_km1_d2 hn hn1_17 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_336) (fg_km1_d2 hn hn0_17 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_292) (fg_km1_d2 hn hn1_17 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_292)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_10 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_336) (fg_km1_d2 hn hn1_18 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_336) (fg_km1_d2 hn hn0_18 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_292) (fg_km1_d2 hn hn1_18 hr1_10 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_292)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_332) (fg_km2_d2 hn hn0_10 hr0_10 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_261) (fg_km2_d2 hn hn1_10 hr1_10 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_332) (fg_km2_d2 hn hn1_10 hr1_10 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_261)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_337) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_337) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_273) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_273)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_337) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_337) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_273) (fg_km1_d2 hn hn1_14 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_273)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_11 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_337) (fg_km1_d2 hn hn1_16 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_337) (fg_km1_d2 hn hn0_16 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_273) (fg_km1_d2 hn hn1_16 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_273)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_11 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_337) (fg_km1_d2 hn hn1_17 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_337) (fg_km1_d2 hn hn0_17 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_273) (fg_km1_d2 hn hn1_17 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_273)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_11 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_337) (fg_km1_d2 hn hn1_18 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_337) (fg_km1_d2 hn hn0_18 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_273) (fg_km1_d2 hn hn1_18 hr1_11 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_273)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_11 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_337) (fg_km1_d2 hn hn1_19 hr0_11 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_337) (fg_km1_d2 hn hn0_19 hr1_11 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_273) (fg_km1_d2 hn hn1_19 hr1_11 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_273)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km4 hn hn0_12 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_309) (fg_km2_d2 hn hn0_12 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_309) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_44) (fg_km2_d2 hn hn1_12 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_309)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_334) (fg_km2_d2 hn hn0_12 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_322) (fg_km2_d2 hn hn1_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_334) (fg_km2_d2 hn hn1_12 hr1_12 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_322)) (forall_mem_cons (forall_bool2 (fg_km4 hn hn0_12 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_150) (fg_km2_d2 hn hn0_12 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_150) (fg_km1_d2 hn hn0_17 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_44) (fg_km2_d2 hn hn1_12 hr1_12 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_150)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_335) (fg_km2_d2 hn hn0_12 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_310) (fg_km2_d2 hn hn1_12 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_335) (fg_km2_d2 hn hn1_12 hr1_12 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_310)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_332) (fg_km2_d2 hn hn0_12 hr0_12 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_261) (fg_km2_d2 hn hn1_12 hr1_12 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_332) (fg_km2_d2 hn hn1_12 hr1_12 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_261)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_334) (fg_km2_d2 hn hn0_14 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_322) (fg_km1_d2 hn hn0_16 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_309) (fg_km1_d2 hn hn1_16 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_309)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_17 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_309) (fg_km2_d2 hn hn0_14 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_150) (fg_km1_d2 hn hn0_17 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_309) (fg_km1_d2 hn hn1_17 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_309)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_335) (fg_km2_d2 hn hn0_14 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_310) (fg_km1_d2 hn hn0_18 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_309) (fg_km1_d2 hn hn1_18 hr1_14 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_309)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_332) (fg_km2_d2 hn hn0_14 hr0_14 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_261) (fg_km1_d2 hn hn0_19 hr1_14 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_309) (fg_km1_d2 hn hn1_19 hr1_14 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_309)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_334) (fg_km2_d2 hn hn0_16 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_150) (fg_km1_d2 hn hn0_17 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_322) (fg_km2_d2 hn hn1_16 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_150)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_16 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_334) (fg_km1_d2 hn hn1_18 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_334) (fg_km1_d2 hn hn0_18 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_322) (fg_km1_d2 hn hn1_18 hr1_16 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_322)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_16 hr0_16 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_332) (fg_km2_d2 hn hn0_16 hr0_16 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_261) (fg_km2_d2 hn hn1_16 hr1_16 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_332) (fg_km2_d2 hn hn1_16 hr1_16 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_261)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_17 hr0_17 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_335) (fg_km2_d2 hn hn0_17 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_310) (fg_km1_d2 hn hn0_18 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_150) (fg_km1_d2 hn hn1_18 hr1_17 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_150)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_17 hr0_17 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_332) (fg_km2_d2 hn hn0_17 hr0_17 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_261) (fg_km2_d2 hn hn1_17 hr1_17 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_332) (fg_km2_d2 hn hn1_17 hr1_17 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_261)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_18 hr0_18 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_332) (fg_km2_d2 hn hn0_18 hr0_18 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_261) (fg_km2_d2 hn hn1_18 hr1_18 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_332) (fg_km2_d2 hn hn1_18 hr1_18 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_261)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_Grid3x3_x4_0_339 : FcLB (evalCNF [[15, 16], [15, 17], [17, 19]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_340 : FcLB (evalCNF [[18], [15, 16], [15, 17], [17, 19]]) 5 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_339

theorem s_Grid3x3_x4_0_341 : FcLB (evalCNF [[15, 16], [15, 17], [17, 19], [16, 18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_342 : FcLB (evalCNF [[14, 18], [15, 16], [15, 17], [17, 19], [16, 18, 19]]) 7 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_340 s_Grid3x3_x4_0_341

theorem s_Grid3x3_x4_0_343 : FcLB (evalCNF [[14, 18], [17, 19], [16, 18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_344 : FcLB (evalCNF [[15, 16], [17, 19], [16, 18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_345 : FcLB (evalCNF [[19], [14, 18]]) 2 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_27

theorem s_Grid3x3_x4_0_346 : FcLB (evalCNF [[14, 18], [17, 19]]) 3 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_345

theorem s_Grid3x3_x4_0_347 : FcLB (evalCNF [[16], [14, 18], [17, 19]]) 4 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_346

theorem s_Grid3x3_x4_0_348 : FcLB (evalCNF [[19], [15, 16]]) 2 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_63

theorem s_Grid3x3_x4_0_349 : FcLB (evalCNF [[15, 16], [17, 19]]) 3 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_348

theorem s_Grid3x3_x4_0_350 : FcLB (evalCNF [[18], [15, 16], [17, 19]]) 4 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_349

theorem s_Grid3x3_x4_0_351 : FcLB (evalCNF [[18], [17, 19]]) 2 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_58

theorem s_Grid3x3_x4_0_352 : FcLB (evalCNF [[16], [18], [17, 19]]) 3 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_351

theorem s_Grid3x3_x4_0_353 : FcLB (evalCNF [[14, 18], [15, 16], [17, 19], [16, 18, 19]]) 7 :=
  cnf_f1_pair_cc (v1 := 15) (v2 := 14) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_x4_0_343 s_Grid3x3_x4_0_344 s_Grid3x3_x4_0_347 s_Grid3x3_x4_0_350 s_Grid3x3_x4_0_352

theorem s_Grid3x3_x4_0_354 : FcLB (evalCNF [[14, 18], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]]) 9 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_342 s_Grid3x3_x4_0_353

theorem s_Grid3x3_x4_0_355 : FcLB (evalCNF [[9], [14, 18], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_354

theorem s_Grid3x3_x4_0_356 : FcLB (evalCNF [[9, 14], [14, 18], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_354

theorem s_Grid3x3_x4_0_357 : FcLB (evalCNF [[8, 9], [9, 14], [14, 18], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]]) 12 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_355 s_Grid3x3_x4_0_356

theorem s_Grid3x3_x4_0_358 : FcLB (evalCNF [[9], [14, 18], [15, 16], [17, 19], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_353

theorem s_Grid3x3_x4_0_359 : FcLB (evalCNF [[9, 14], [14, 18], [15, 16], [17, 19], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_353

theorem s_Grid3x3_x4_0_360 : FcLB (evalCNF [[8, 9], [9, 14], [14, 18], [15, 16], [17, 19], [16, 18, 19]]) 10 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_358 s_Grid3x3_x4_0_359

theorem s_Grid3x3_x4_0_361 : FcLB (evalCNF [[8, 9], [8, 10], [9, 14], [14, 18], [15, 16], [17, 19], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_360

theorem s_Grid3x3_x4_0_362 : FcLB (evalCNF [[8], [10, 12], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_85

theorem s_Grid3x3_x4_0_363 : FcLB (evalCNF [[8, 10], [10, 12], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_85

theorem s_Grid3x3_x4_0_364 : FcLB (evalCNF [[8, 9], [8, 10], [10, 12], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]]) 12 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_362 s_Grid3x3_x4_0_363

theorem s_Grid3x3_x4_0_365 : FcLB (evalCNF [[10], [14, 18], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_211

theorem s_Grid3x3_x4_0_366 : FcLB (evalCNF [[10, 12], [14, 18], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_354

theorem s_Grid3x3_x4_0_367 : FcLB (evalCNF [[8, 10], [10, 12], [14, 18], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]]) 12 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_365 s_Grid3x3_x4_0_366

theorem s_Grid3x3_x4_0_368 : FcLB (evalCNF [[8], [10, 12], [15, 16], [17, 19], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_84

theorem s_Grid3x3_x4_0_369 : FcLB (evalCNF [[8, 10], [10, 12], [15, 16], [17, 19], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_84

theorem s_Grid3x3_x4_0_370 : FcLB (evalCNF [[8, 9], [8, 10], [10, 12], [15, 16], [17, 19], [12, 15, 17]]) 10 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_368 s_Grid3x3_x4_0_369

theorem s_Grid3x3_x4_0_371 : FcLB (evalCNF [[8, 9], [8, 10], [9, 14], [10, 12], [15, 16], [17, 19], [12, 15, 17]]) 11 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_370

theorem s_Grid3x3_x4_0_372 : FcLB (evalCNF [[8, 9], [8, 10], [9, 14], [10, 12], [14, 18], [17, 19], [12, 15, 17]]) 11 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_321

theorem s_Grid3x3_x4_0_373 : FcLB (evalCNF [[14, 18], [15, 16], [16, 18]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_374 : FcLB (evalCNF [[9], [14, 18], [15, 16], [16, 18]]) 5 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_373

theorem s_Grid3x3_x4_0_375 : FcLB (evalCNF [[9, 14], [14, 18], [15, 16], [16, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_376 : FcLB (evalCNF [[8, 9], [9, 14], [14, 18], [15, 16], [16, 18]]) 7 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_374 s_Grid3x3_x4_0_375

theorem s_Grid3x3_x4_0_377 : FcLB (evalCNF [[10], [8, 9], [9, 14], [14, 18], [15, 16], [16, 18]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_376

theorem s_Grid3x3_x4_0_378 : FcLB (evalCNF [[8, 9], [8, 10], [9, 14]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_379 : FcLB (evalCNF [[18], [8, 9], [8, 10], [9, 14]]) 5 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_378

theorem s_Grid3x3_x4_0_380 : FcLB (evalCNF [[8, 9], [8, 10], [9, 14], [14, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_381 : FcLB (evalCNF [[8, 9], [8, 10], [9, 14], [14, 18], [16, 18]]) 7 :=
  cnf_split2 (v := 16) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_379 s_Grid3x3_x4_0_380

theorem s_Grid3x3_x4_0_382 : FcLB (evalCNF [[8, 9], [8, 10], [9, 14], [14, 18], [15, 16], [16, 18]]) 8 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_381

theorem s_Grid3x3_x4_0_383 : FcLB (evalCNF [[8, 9], [8, 10], [9, 14], [10, 12], [14, 18], [15, 16], [16, 18]]) 10 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_377 s_Grid3x3_x4_0_382

theorem s_Grid3x3_x4_0_384 : FcLB (evalCNF [[8, 9], [8, 10], [9, 14], [10, 12], [14, 18], [15, 16], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 19) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_383

theorem s_Grid3x3_x4_0_385 : FcLB (evalCNF [[14, 18], [17, 19], [18, 19]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_386 : FcLB (evalCNF [[9], [14, 18], [17, 19], [18, 19]]) 5 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_385

theorem s_Grid3x3_x4_0_387 : FcLB (evalCNF [[9, 14], [14, 18], [17, 19], [18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_388 : FcLB (evalCNF [[8, 9], [9, 14], [14, 18], [17, 19], [18, 19]]) 7 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_386 s_Grid3x3_x4_0_387

theorem s_Grid3x3_x4_0_389 : FcLB (evalCNF [[10], [8, 9], [9, 14], [14, 18], [17, 19], [18, 19]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_388

theorem s_Grid3x3_x4_0_390 : FcLB (evalCNF [[8, 9], [8, 10], [9, 14], [14, 18], [18, 19]]) 7 :=
  cnf_split2 (v := 19) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_379 s_Grid3x3_x4_0_380

theorem s_Grid3x3_x4_0_391 : FcLB (evalCNF [[8, 9], [8, 10], [9, 14], [14, 18], [17, 19], [18, 19]]) 8 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_390

theorem s_Grid3x3_x4_0_392 : FcLB (evalCNF [[8, 9], [8, 10], [9, 14], [10, 12], [14, 18], [17, 19], [18, 19]]) 10 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_389 s_Grid3x3_x4_0_391

theorem s_Grid3x3_x4_0_393 : FcLB (evalCNF [[8, 9], [8, 10], [9, 14], [10, 12], [14, 18], [17, 19], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_392

theorem s_Grid3x3_x4_0_394 : FcLB (evalCNF [[8, 9], [9, 14], [14, 18]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_395 : FcLB (evalCNF [[10], [8, 9], [9, 14], [14, 18]]) 5 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_394

theorem s_Grid3x3_x4_0_396 : FcLB (evalCNF [[8, 9], [8, 10], [9, 14], [14, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_397 : FcLB (evalCNF [[8, 9], [8, 10], [9, 14], [10, 12], [14, 18]]) 7 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_395 s_Grid3x3_x4_0_396

theorem s_Grid3x3_x4_0_398 : FcLB (evalCNF [[17], [8, 9], [8, 10], [9, 14], [10, 12], [14, 18]]) 8 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_397

theorem s_Grid3x3_x4_0_399 : FcLB (evalCNF [[8, 10], [10, 12], [12, 17]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_400 : FcLB (evalCNF [[9], [8, 10], [10, 12], [12, 17]]) 5 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_399

theorem s_Grid3x3_x4_0_401 : FcLB (evalCNF [[8, 9], [8, 10], [10, 12], [12, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_402 : FcLB (evalCNF [[8, 9], [8, 10], [9, 14], [10, 12], [12, 17]]) 7 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_400 s_Grid3x3_x4_0_401

theorem s_Grid3x3_x4_0_403 : FcLB (evalCNF [[8, 9], [8, 10], [9, 14], [10, 12], [12, 17], [14, 18]]) 8 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_402

theorem s_Grid3x3_x4_0_404 : FcLB (evalCNF [[8, 9], [8, 10], [9, 14], [10, 12], [12, 17], [14, 18], [17, 19]]) 10 :=
  cnf_split2 (v := 19) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_398 s_Grid3x3_x4_0_403

theorem s_Grid3x3_x4_0_405 : FcLB (evalCNF [[16], [8, 9], [8, 10], [9, 14], [10, 12], [12, 17], [14, 18], [17, 19]]) 11 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_404

theorem s_Grid3x3_x4_0_406 : FcLB (evalCNF [[10, 12], [12, 15], [15, 16]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_407 : FcLB (evalCNF [[8], [10, 12], [12, 15], [15, 16]]) 5 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_406

theorem s_Grid3x3_x4_0_408 : FcLB (evalCNF [[8, 10], [10, 12], [12, 15], [15, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_409 : FcLB (evalCNF [[8, 9], [8, 10], [10, 12], [12, 15], [15, 16]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_407 s_Grid3x3_x4_0_408

theorem s_Grid3x3_x4_0_410 : FcLB (evalCNF [[14], [8, 9], [8, 10], [10, 12], [12, 15], [15, 16]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_409

theorem s_Grid3x3_x4_0_411 : FcLB (evalCNF [[8, 9], [8, 10], [9, 14], [10, 12], [12, 15]]) 7 :=
  cnf_split2 (v := 15) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_317 s_Grid3x3_x4_0_318

theorem s_Grid3x3_x4_0_412 : FcLB (evalCNF [[8, 9], [8, 10], [9, 14], [10, 12], [12, 15], [15, 16]]) 8 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_411

theorem s_Grid3x3_x4_0_413 : FcLB (evalCNF [[8, 9], [8, 10], [9, 14], [10, 12], [12, 15], [14, 18], [15, 16]]) 10 :=
  cnf_split2 (v := 18) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_410 s_Grid3x3_x4_0_412

theorem s_Grid3x3_x4_0_414 : FcLB (evalCNF [[8, 9], [8, 10], [9, 14], [10, 12], [14, 18], [15, 16], [12, 15, 17]]) 11 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_413

theorem s_Grid3x3_x4_0_415 : FcLB (evalCNF [[19], [8, 9], [8, 10], [9, 14], [10, 12], [12, 15], [14, 18], [15, 16]]) 11 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_413

theorem s_Grid3x3_x4_0_416 : FcLB (evalCNF [[8, 9], [8, 10], [10, 12]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_417 : FcLB (evalCNF [[14], [8, 9], [8, 10], [10, 12]]) 5 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_416

theorem s_Grid3x3_x4_0_418 : FcLB (evalCNF [[8, 9], [8, 10], [9, 14], [10, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_419 : FcLB (evalCNF [[8, 9], [8, 10], [9, 14], [10, 12], [14, 18]]) 7 :=
  cnf_split2 (v := 18) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_417 s_Grid3x3_x4_0_418

theorem s_Grid3x3_x4_0_420 : FcLB (evalCNF [[19], [8, 9], [8, 10], [9, 14], [10, 12], [14, 18]]) 8 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_419

theorem s_Grid3x3_x4_0_421 : FcLB (evalCNF [[9, 14], [14, 18], [18, 19]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_422 : FcLB (evalCNF [[8], [9, 14], [14, 18], [18, 19]]) 5 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_421

theorem s_Grid3x3_x4_0_423 : FcLB (evalCNF [[8, 9], [9, 14], [14, 18], [18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_424 : FcLB (evalCNF [[8, 9], [8, 10], [9, 14], [14, 18], [18, 19]]) 7 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_422 s_Grid3x3_x4_0_423

theorem s_Grid3x3_x4_0_425 : FcLB (evalCNF [[8, 9], [8, 10], [9, 14], [10, 12], [14, 18], [18, 19]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_424

theorem s_Grid3x3_x4_0_426 : FcLB (evalCNF [[8, 9], [8, 10], [9, 14], [10, 12], [14, 18], [17, 19], [18, 19]]) 10 :=
  cnf_split2 (v := 17) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_420 s_Grid3x3_x4_0_425

theorem s_Grid3x3_x4_0_427 : FcLB (evalCNF [[15], [8, 9], [8, 10], [9, 14], [10, 12], [14, 18], [17, 19], [18, 19]]) 11 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_426

theorem s_Grid3x3_x4_0_428 : FcLB (evalCNF [[8], [10, 12], [15, 16], [16, 19], [17, 19], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_49

theorem s_Grid3x3_x4_0_429 : FcLB (evalCNF [[8, 10], [10, 12], [15, 16], [16, 19], [17, 19], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_49

theorem s_Grid3x3_x4_0_430 : FcLB (evalCNF [[8, 9], [8, 10], [10, 12], [15, 16], [16, 19], [17, 19], [12, 15, 17]]) 10 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_428 s_Grid3x3_x4_0_429

theorem s_Grid3x3_x4_0_431 : FcLB (evalCNF [[14], [8, 9], [8, 10], [10, 12], [15, 16], [16, 19], [17, 19], [12, 15, 17]]) 11 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_430

theorem s_Grid3x3_x4_0_432 : FcLB (evalCNF [[10], [14, 18], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_354

theorem s_Grid3x3_x4_0_433 : FcLB (evalCNF [[9], [10], [14, 18], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_432

theorem s_Grid3x3_x4_0_434 : FcLB (evalCNF [[9], [14, 18], [15, 16], [15, 17], [17, 19], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_201

theorem s_Grid3x3_x4_0_435 : FcLB (evalCNF [[9, 14], [14, 18], [15, 16], [15, 17], [17, 19], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_201

theorem s_Grid3x3_x4_0_436 : FcLB (evalCNF [[8, 9], [9, 14], [14, 18], [15, 16], [15, 17], [17, 19], [16, 18, 19]]) 10 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_434 s_Grid3x3_x4_0_435

theorem s_Grid3x3_x4_0_437 : FcLB (evalCNF [[10], [8, 9], [9, 14], [14, 18], [15, 16], [15, 17], [17, 19], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_436

theorem s_Grid3x3_x4_0_438 : FcLB (evalCNF [[8], [14], [10, 12], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_362

theorem s_Grid3x3_x4_0_439 : FcLB (evalCNF [[16], [8, 9], [8, 10], [9, 14], [10, 12], [14, 18]]) 8 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_419

theorem s_Grid3x3_x4_0_440 : FcLB (evalCNF [[9, 14], [14, 18], [16, 18]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_441 : FcLB (evalCNF [[8], [9, 14], [14, 18], [16, 18]]) 5 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_440

theorem s_Grid3x3_x4_0_442 : FcLB (evalCNF [[8, 9], [8, 10], [9, 14], [14, 18], [16, 18]]) 7 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_441 s_Grid3x3_x4_0_118

theorem s_Grid3x3_x4_0_443 : FcLB (evalCNF [[8, 9], [8, 10], [9, 14], [10, 12], [14, 18], [16, 18]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_442

theorem s_Grid3x3_x4_0_444 : FcLB (evalCNF [[8, 9], [8, 10], [9, 14], [10, 12], [14, 18], [15, 16], [16, 18]]) 10 :=
  cnf_split2 (v := 15) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_439 s_Grid3x3_x4_0_443

theorem s_Grid3x3_x4_0_445 : FcLB (evalCNF [[17], [8, 9], [8, 10], [9, 14], [10, 12], [14, 18], [15, 16], [16, 18]]) 11 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_444

set_option maxHeartbeats 4000000 in
theorem s_Grid3x3_x4_0_446 : FcLB (evalCNF [[8, 9], [8, 10], [9, 14], [10, 12], [14, 18], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]]) 14 :=
  have hn : isNormCNF [[8, 9], [8, 10], [9, 14], [10, 12], [14, 18], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]] = true := rfl
  have hr0_8 : restrictCNF [[8, 9], [8, 10], [9, 14], [10, 12], [14, 18], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]] 8 false = [[9], [10], [14, 18], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]] := rfl
  have hn0_8 : isNormCNF [[9], [10], [14, 18], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]] = true := rfl
  have hr1_8 : restrictCNF [[8, 9], [8, 10], [9, 14], [10, 12], [14, 18], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]] 8 true = [[9, 14], [10, 12], [14, 18], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]] := rfl
  have hn1_8 : isNormCNF [[9, 14], [10, 12], [14, 18], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]] = true := rfl
  have hr0_9 : restrictCNF [[8, 9], [8, 10], [9, 14], [10, 12], [14, 18], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]] 9 false = [[8], [14], [10, 12], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]] := rfl
  have hn0_9 : isNormCNF [[8], [14], [10, 12], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]] = true := rfl
  have hr1_9 : restrictCNF [[8, 9], [8, 10], [9, 14], [10, 12], [14, 18], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]] 9 true = [[8, 10], [10, 12], [14, 18], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]] := rfl
  have hn1_9 : isNormCNF [[8, 10], [10, 12], [14, 18], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]] = true := rfl
  have hr0_10 : restrictCNF [[8, 9], [8, 10], [9, 14], [10, 12], [14, 18], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]] 10 false = [[8], [12], [9, 14], [14, 18], [15, 16], [17, 19], [16, 18, 19]] := rfl
  have hn0_10 : isNormCNF [[8], [12], [9, 14], [14, 18], [15, 16], [17, 19], [16, 18, 19]] = true := rfl
  have hr1_10 : restrictCNF [[8, 9], [8, 10], [9, 14], [10, 12], [14, 18], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]] 10 true = [[8, 9], [9, 14], [14, 18], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]] := rfl
  have hn1_10 : isNormCNF [[8, 9], [9, 14], [14, 18], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]] = true := rfl
  have hr0_12 : restrictCNF [[8, 9], [8, 10], [9, 14], [10, 12], [14, 18], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]] 12 false = [[10], [8, 9], [9, 14], [14, 18], [15, 16], [15, 17], [17, 19], [16, 18, 19]] := rfl
  have hr1_12 : restrictCNF [[8, 9], [8, 10], [9, 14], [10, 12], [14, 18], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]] 12 true = [[8, 9], [8, 10], [9, 14], [14, 18], [15, 16], [17, 19], [16, 18, 19]] := rfl
  have hr0_14 : restrictCNF [[8, 9], [8, 10], [9, 14], [10, 12], [14, 18], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]] 14 false = [[9], [18], [8, 10], [10, 12], [15, 16], [17, 19], [12, 15, 17]] := rfl
  have hn0_14 : isNormCNF [[9], [18], [8, 10], [10, 12], [15, 16], [17, 19], [12, 15, 17]] = true := rfl
  have hr1_14 : restrictCNF [[8, 9], [8, 10], [9, 14], [10, 12], [14, 18], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]] 14 true = [[8, 9], [8, 10], [10, 12], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]] := rfl
  have hn1_14 : isNormCNF [[8, 9], [8, 10], [10, 12], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]] = true := rfl
  have hr0_15 : restrictCNF [[8, 9], [8, 10], [9, 14], [10, 12], [14, 18], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]] 15 false = [[16], [8, 9], [8, 10], [9, 14], [10, 12], [12, 17], [14, 18], [17, 19]] := rfl
  have hn0_15 : isNormCNF [[16], [8, 9], [8, 10], [9, 14], [10, 12], [12, 17], [14, 18], [17, 19]] = true := rfl
  have hr1_15 : restrictCNF [[8, 9], [8, 10], [9, 14], [10, 12], [14, 18], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]] 15 true = [[8, 9], [8, 10], [9, 14], [10, 12], [14, 18], [17, 19], [16, 18, 19]] := rfl
  have hn1_15 : isNormCNF [[8, 9], [8, 10], [9, 14], [10, 12], [14, 18], [17, 19], [16, 18, 19]] = true := rfl
  have hr0_16 : restrictCNF [[8, 9], [8, 10], [9, 14], [10, 12], [14, 18], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]] 16 false = [[15], [8, 9], [8, 10], [9, 14], [10, 12], [14, 18], [17, 19], [18, 19]] := rfl
  have hn0_16 : isNormCNF [[15], [8, 9], [8, 10], [9, 14], [10, 12], [14, 18], [17, 19], [18, 19]] = true := rfl
  have hr1_16 : restrictCNF [[8, 9], [8, 10], [9, 14], [10, 12], [14, 18], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]] 16 true = [[8, 9], [8, 10], [9, 14], [10, 12], [14, 18], [17, 19], [12, 15, 17]] := rfl
  have hn1_16 : isNormCNF [[8, 9], [8, 10], [9, 14], [10, 12], [14, 18], [17, 19], [12, 15, 17]] = true := rfl
  have hr0_17 : restrictCNF [[8, 9], [8, 10], [9, 14], [10, 12], [14, 18], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]] 17 false = [[19], [8, 9], [8, 10], [9, 14], [10, 12], [12, 15], [14, 18], [15, 16]] := rfl
  have hn0_17 : isNormCNF [[19], [8, 9], [8, 10], [9, 14], [10, 12], [12, 15], [14, 18], [15, 16]] = true := rfl
  have hr1_17 : restrictCNF [[8, 9], [8, 10], [9, 14], [10, 12], [14, 18], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]] 17 true = [[8, 9], [8, 10], [9, 14], [10, 12], [14, 18], [15, 16], [16, 18, 19]] := rfl
  have hn1_17 : isNormCNF [[8, 9], [8, 10], [9, 14], [10, 12], [14, 18], [15, 16], [16, 18, 19]] = true := rfl
  have hr0_18 : restrictCNF [[8, 9], [8, 10], [9, 14], [10, 12], [14, 18], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]] 18 false = [[14], [8, 9], [8, 10], [10, 12], [15, 16], [16, 19], [17, 19], [12, 15, 17]] := rfl
  have hn0_18 : isNormCNF [[14], [8, 9], [8, 10], [10, 12], [15, 16], [16, 19], [17, 19], [12, 15, 17]] = true := rfl
  have hr1_18 : restrictCNF [[8, 9], [8, 10], [9, 14], [10, 12], [14, 18], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]] 18 true = [[8, 9], [8, 10], [9, 14], [10, 12], [15, 16], [17, 19], [12, 15, 17]] := rfl
  have hn1_18 : isNormCNF [[8, 9], [8, 10], [9, 14], [10, 12], [15, 16], [17, 19], [12, 15, 17]] = true := rfl
  have hr0_19 : restrictCNF [[8, 9], [8, 10], [9, 14], [10, 12], [14, 18], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]] 19 false = [[17], [8, 9], [8, 10], [9, 14], [10, 12], [14, 18], [15, 16], [16, 18]] := rfl
  have hn0_19 : isNormCNF [[17], [8, 9], [8, 10], [9, 14], [10, 12], [14, 18], [15, 16], [16, 18]] = true := rfl
  have hr1_19 : restrictCNF [[8, 9], [8, 10], [9, 14], [10, 12], [14, 18], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]] 19 true = [[8, 9], [8, 10], [9, 14], [10, 12], [14, 18], [15, 16], [12, 15, 17]] := rfl
  have hn1_19 : isNormCNF [[8, 9], [8, 10], [9, 14], [10, 12], [14, 18], [15, 16], [12, 15, 17]] = true := rfl
  cnf_first_gate (vs := [8, 9, 10, 12, 14, 15, 16, 17, 18, 19]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_438) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_367) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_438) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_367)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_433) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_357) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_87) (fg_km2_d2 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_357)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_437) (fg_km2_d2 hn hn0_8 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_361) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_437) (fg_km2_d2 hn hn1_8 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_361)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_433) (fg_km2_d2 hn hn0_8 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_364) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_87) (fg_km2_d2 hn hn1_8 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_364)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_8 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_433) (fg_km1_d2 hn hn1_15 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_433) (fg_km1_d2 hn hn0_15 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_87) (fg_km1_d2 hn hn1_15 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_87)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_427) (fg_km2_d2 hn hn0_8 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_372) (fg_km2_d2 hn hn1_8 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_427) (fg_km2_d2 hn hn1_8 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_372)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_8 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_433) (fg_km1_d2 hn hn1_17 hr0_8 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_433) (fg_km1_d2 hn hn0_17 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_87) (fg_km1_d2 hn hn1_17 hr1_8 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_87)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_431) (fg_km2_d2 hn hn0_8 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_371) (fg_km2_d2 hn hn1_8 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_431) (fg_km2_d2 hn hn1_8 hr1_8 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_371)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_8 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_433) (fg_km1_d2 hn hn1_19 hr0_8 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_433) (fg_km1_d2 hn hn0_19 hr1_8 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_87) (fg_km1_d2 hn hn1_19 hr1_8 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_87)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_438) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_438) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_367) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_367)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_437) (fg_km2_d2 hn hn0_9 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_361) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_437) (fg_km2_d2 hn hn1_9 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_361)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_438) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_438) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_367) (fg_km1_d2 hn hn1_14 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_367)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_9 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_438) (fg_km1_d2 hn hn1_15 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_438) (fg_km1_d2 hn hn0_15 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_367) (fg_km1_d2 hn hn1_15 hr1_9 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_367)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_438) (fg_km1_d2 hn hn1_16 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_438) (fg_km1_d2 hn hn0_16 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_367) (fg_km1_d2 hn hn1_16 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_367)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_438) (fg_km1_d2 hn hn1_17 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_438) (fg_km1_d2 hn hn0_17 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_367) (fg_km1_d2 hn hn1_17 hr1_9 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_367)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_9 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_438) (fg_km1_d2 hn hn1_18 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_438) (fg_km1_d2 hn hn0_18 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_367) (fg_km1_d2 hn hn1_18 hr1_9 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_367)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_9 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_438) (fg_km1_d2 hn hn1_19 hr0_9 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_438) (fg_km1_d2 hn hn0_19 hr1_9 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_367) (fg_km1_d2 hn hn1_19 hr1_9 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_367)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_437) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_361) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_437) (fg_km2_d2 hn hn1_10 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_361)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_357) (fg_km2_d2 hn hn0_10 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_364) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_357) (fg_km1_d2 hn hn1_14 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_357)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_405) (fg_km2_d2 hn hn0_10 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_393) (fg_km1_d2 hn hn0_15 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_357) (fg_km1_d2 hn hn1_15 hr1_10 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_357)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_427) (fg_km2_d2 hn hn0_10 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_372) (fg_km2_d2 hn hn1_10 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_427) (fg_km2_d2 hn hn1_10 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_372)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_415) (fg_km2_d2 hn hn0_10 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_384) (fg_km1_d2 hn hn0_17 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_357) (fg_km1_d2 hn hn1_17 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_357)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_431) (fg_km2_d2 hn hn0_10 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_371) (fg_km1_d2 hn hn0_18 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_357) (fg_km1_d2 hn hn1_18 hr1_10 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_357)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_445) (fg_km2_d2 hn hn0_10 hr0_10 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_414) (fg_km1_d2 hn hn0_19 hr1_10 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_357) (fg_km1_d2 hn hn1_19 hr1_10 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_357)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_437) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_437) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_361) (fg_km1_d2 hn hn1_14 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_361)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_12 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_437) (fg_km1_d2 hn hn1_15 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_437) (fg_km1_d2 hn hn0_15 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_361) (fg_km1_d2 hn hn1_15 hr1_12 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_361)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_12 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_437) (fg_km1_d2 hn hn1_16 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_437) (fg_km1_d2 hn hn0_16 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_361) (fg_km1_d2 hn hn1_16 hr1_12 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_361)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_12 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_437) (fg_km1_d2 hn hn1_17 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_437) (fg_km1_d2 hn hn0_17 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_361) (fg_km1_d2 hn hn1_17 hr1_12 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_361)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_12 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_437) (fg_km1_d2 hn hn1_18 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_437) (fg_km1_d2 hn hn0_18 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_361) (fg_km1_d2 hn hn1_18 hr1_12 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_361)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_12 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_437) (fg_km1_d2 hn hn1_19 hr0_12 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_437) (fg_km1_d2 hn hn0_19 hr1_12 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_361) (fg_km1_d2 hn hn1_19 hr1_12 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_361)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_405) (fg_km2_d2 hn hn0_14 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_393) (fg_km1_d2 hn hn0_15 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_364) (fg_km1_d2 hn hn1_15 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_364)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_427) (fg_km2_d2 hn hn0_14 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_372) (fg_km2_d2 hn hn1_14 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_427) (fg_km2_d2 hn hn1_14 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_372)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_415) (fg_km2_d2 hn hn0_14 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_384) (fg_km1_d2 hn hn0_17 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_364) (fg_km1_d2 hn hn1_17 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_364)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_431) (fg_km2_d2 hn hn0_14 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_371) (fg_km2_d2 hn hn1_14 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_431) (fg_km2_d2 hn hn1_14 hr1_14 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_371)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_445) (fg_km2_d2 hn hn0_14 hr0_14 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_414) (fg_km1_d2 hn hn0_19 hr1_14 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_364) (fg_km1_d2 hn hn1_19 hr1_14 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_364)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_427) (fg_km2_d2 hn hn0_15 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_372) (fg_km2_d2 hn hn1_15 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_427) (fg_km2_d2 hn hn1_15 hr1_15 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_372)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_15 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_405) (fg_km1_d2 hn hn1_17 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_405) (fg_km1_d2 hn hn0_17 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_393) (fg_km1_d2 hn hn1_17 hr1_15 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_393)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_431) (fg_km2_d2 hn hn0_15 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_371) (fg_km2_d2 hn hn1_15 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_431) (fg_km2_d2 hn hn1_15 hr1_15 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_371)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_15 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_405) (fg_km1_d2 hn hn1_19 hr0_15 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_405) (fg_km1_d2 hn hn0_19 hr1_15 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_393) (fg_km1_d2 hn hn1_19 hr1_15 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_393)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_427) (fg_km1_d2 hn hn1_17 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_427) (fg_km1_d2 hn hn0_17 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_372) (fg_km1_d2 hn hn1_17 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_372)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_16 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_427) (fg_km1_d2 hn hn1_18 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_427) (fg_km1_d2 hn hn0_18 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_372) (fg_km1_d2 hn hn1_18 hr1_16 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_372)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_16 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_427) (fg_km1_d2 hn hn1_19 hr0_16 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_427) (fg_km1_d2 hn hn0_19 hr1_16 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_372) (fg_km1_d2 hn hn1_19 hr1_16 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_372)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_17 hr0_17 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_431) (fg_km2_d2 hn hn0_17 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_371) (fg_km2_d2 hn hn1_17 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_431) (fg_km2_d2 hn hn1_17 hr1_17 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_371)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_17 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_415) (fg_km1_d2 hn hn1_19 hr0_17 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_415) (fg_km1_d2 hn hn0_19 hr1_17 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_384) (fg_km1_d2 hn hn1_19 hr1_17 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_384)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_18 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_431) (fg_km1_d2 hn hn1_19 hr0_18 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_431) (fg_km1_d2 hn hn0_19 hr1_18 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_371) (fg_km1_d2 hn hn1_19 hr1_18 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_371)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_Grid3x3_x4_0_447 : FcLB (evalCNF [[18], [10, 12], [11, 15], [17, 19], [8, 10, 11], [12, 15, 17]]) 10 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_230

theorem s_Grid3x3_x4_0_448 : FcLB (evalCNF [[10, 12], [11, 15], [17, 19], [18, 19], [8, 10, 11], [12, 15, 17]]) 10 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_230

theorem s_Grid3x3_x4_0_449 : FcLB (evalCNF [[10, 12], [11, 15], [14, 18], [17, 19], [18, 19], [8, 10, 11], [12, 15, 17]]) 12 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_447 s_Grid3x3_x4_0_448

theorem s_Grid3x3_x4_0_450 : FcLB (evalCNF [[18], [10, 12], [11, 15], [17, 19], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_229

theorem s_Grid3x3_x4_0_451 : FcLB (evalCNF [[10, 12], [11, 15], [17, 19], [18, 19], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_229

theorem s_Grid3x3_x4_0_452 : FcLB (evalCNF [[10, 12], [11, 15], [14, 18], [17, 19], [18, 19], [12, 15, 17]]) 10 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_450 s_Grid3x3_x4_0_451

theorem s_Grid3x3_x4_0_453 : FcLB (evalCNF [[9, 14], [10, 12], [11, 15], [14, 18], [17, 19], [18, 19], [12, 15, 17]]) 11 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_452

theorem s_Grid3x3_x4_0_454 : FcLB (evalCNF [[10, 12], [11, 15], [12, 15]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_455 : FcLB (evalCNF [[8], [10, 12], [11, 15], [12, 15]]) 5 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_454

theorem s_Grid3x3_x4_0_456 : FcLB (evalCNF [[10, 12], [11, 15], [12, 15], [8, 10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_457 : FcLB (evalCNF [[8, 9], [10, 12], [11, 15], [12, 15], [8, 10, 11]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_455 s_Grid3x3_x4_0_456

theorem s_Grid3x3_x4_0_458 : FcLB (evalCNF [[8, 9], [10, 12], [8, 10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_459 : FcLB (evalCNF [[10, 12], [11, 15], [8, 10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_460 : FcLB (evalCNF [[10], [8, 9]]) 2 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_96

theorem s_Grid3x3_x4_0_461 : FcLB (evalCNF [[8, 9], [10, 12]]) 3 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_460

theorem s_Grid3x3_x4_0_462 : FcLB (evalCNF [[11], [8, 9], [10, 12]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_461

theorem s_Grid3x3_x4_0_463 : FcLB (evalCNF [[10], [11, 15]]) 2 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_190

theorem s_Grid3x3_x4_0_464 : FcLB (evalCNF [[10, 12], [11, 15]]) 3 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_463

theorem s_Grid3x3_x4_0_465 : FcLB (evalCNF [[8], [10, 12], [11, 15]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_464

theorem s_Grid3x3_x4_0_466 : FcLB (evalCNF [[8], [10, 12]]) 2 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_186

theorem s_Grid3x3_x4_0_467 : FcLB (evalCNF [[8], [11], [10, 12]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_466

theorem s_Grid3x3_x4_0_468 : FcLB (evalCNF [[8, 9], [10, 12], [11, 15], [8, 10, 11]]) 7 :=
  cnf_f1_pair_cc (v1 := 15) (v2 := 9) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_x4_0_458 s_Grid3x3_x4_0_459 s_Grid3x3_x4_0_462 s_Grid3x3_x4_0_465 s_Grid3x3_x4_0_467

theorem s_Grid3x3_x4_0_469 : FcLB (evalCNF [[8, 9], [10, 12], [11, 15], [8, 10, 11], [12, 15, 17]]) 9 :=
  cnf_split2 (v := 17) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_457 s_Grid3x3_x4_0_468

theorem s_Grid3x3_x4_0_470 : FcLB (evalCNF [[14], [8, 9], [10, 12], [11, 15], [8, 10, 11], [12, 15, 17]]) 10 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_469

theorem s_Grid3x3_x4_0_471 : FcLB (evalCNF [[8, 9], [9, 14], [10, 12], [11, 15], [8, 10, 11], [12, 15, 17]]) 10 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_469

theorem s_Grid3x3_x4_0_472 : FcLB (evalCNF [[8, 9], [9, 14], [10, 12], [11, 15], [14, 18], [8, 10, 11], [12, 15, 17]]) 12 :=
  cnf_split2 (v := 18) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_470 s_Grid3x3_x4_0_471

theorem s_Grid3x3_x4_0_473 : FcLB (evalCNF [[14], [8, 9], [10, 12], [11, 15], [8, 10, 11]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_468

theorem s_Grid3x3_x4_0_474 : FcLB (evalCNF [[8, 9], [9, 14], [10, 12], [11, 15], [8, 10, 11]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_468

theorem s_Grid3x3_x4_0_475 : FcLB (evalCNF [[8, 9], [9, 14], [10, 12], [11, 15], [14, 18], [8, 10, 11]]) 10 :=
  cnf_split2 (v := 18) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_473 s_Grid3x3_x4_0_474

theorem s_Grid3x3_x4_0_476 : FcLB (evalCNF [[8, 9], [9, 14], [10, 12], [11, 15], [14, 18], [18, 19], [8, 10, 11]]) 11 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_475

theorem s_Grid3x3_x4_0_477 : FcLB (evalCNF [[8, 9], [9, 14], [10, 12], [14, 18], [17, 19], [18, 19], [8, 10, 11]]) 11 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_426

theorem s_Grid3x3_x4_0_478 : FcLB (evalCNF [[11, 15], [15, 17], [17, 19]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_479 : FcLB (evalCNF [[18], [11, 15], [15, 17], [17, 19]]) 5 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_478

theorem s_Grid3x3_x4_0_480 : FcLB (evalCNF [[11, 15], [15, 17], [17, 19], [18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_481 : FcLB (evalCNF [[11, 15], [14, 18], [15, 17], [17, 19], [18, 19]]) 7 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_479 s_Grid3x3_x4_0_480

theorem s_Grid3x3_x4_0_482 : FcLB (evalCNF [[9], [11, 15], [14, 18], [15, 17], [17, 19], [18, 19]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_481

theorem s_Grid3x3_x4_0_483 : FcLB (evalCNF [[9, 14], [14, 18], [15, 17], [17, 19], [18, 19]]) 7 :=
  cnf_split2 (v := 15) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_268 s_Grid3x3_x4_0_269

theorem s_Grid3x3_x4_0_484 : FcLB (evalCNF [[9, 14], [11, 15], [14, 18], [15, 17], [17, 19], [18, 19]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_483

theorem s_Grid3x3_x4_0_485 : FcLB (evalCNF [[8, 9], [9, 14], [11, 15], [14, 18], [15, 17], [17, 19], [18, 19]]) 10 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_482 s_Grid3x3_x4_0_484

theorem s_Grid3x3_x4_0_486 : FcLB (evalCNF [[8, 9], [9, 14], [11, 15], [14, 18], [17, 19], [18, 19], [12, 15, 17]]) 11 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_485

theorem s_Grid3x3_x4_0_487 : FcLB (evalCNF [[8, 9], [9, 14], [10, 12], [14, 18], [17, 19], [18, 19], [12, 15, 17]]) 11 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_272

theorem s_Grid3x3_x4_0_488 : FcLB (evalCNF [[19], [8, 9], [10, 12], [11, 15], [8, 10, 11], [12, 15, 17]]) 10 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_108

theorem s_Grid3x3_x4_0_489 : FcLB (evalCNF [[8, 9], [10, 12], [11, 15], [17, 19], [8, 10, 11], [12, 15, 17]]) 10 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_469

theorem s_Grid3x3_x4_0_490 : FcLB (evalCNF [[8, 9], [10, 12], [11, 15], [17, 19], [18, 19], [8, 10, 11], [12, 15, 17]]) 12 :=
  cnf_split2 (v := 18) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_488 s_Grid3x3_x4_0_489

theorem s_Grid3x3_x4_0_491 : FcLB (evalCNF [[15], [8, 9], [8, 10], [9, 14], [10, 12], [14, 18], [17, 19], [18, 19]]) 11 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_392

theorem s_Grid3x3_x4_0_492 : FcLB (evalCNF [[8, 9], [8, 11], [11, 15]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_493 : FcLB (evalCNF [[14], [8, 9], [8, 11], [11, 15]]) 5 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_492

theorem s_Grid3x3_x4_0_494 : FcLB (evalCNF [[8, 9], [8, 11], [9, 14], [11, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_495 : FcLB (evalCNF [[8, 9], [8, 11], [9, 14], [11, 15], [14, 18]]) 7 :=
  cnf_split2 (v := 18) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_493 s_Grid3x3_x4_0_494

theorem s_Grid3x3_x4_0_496 : FcLB (evalCNF [[19], [8, 9], [8, 11], [9, 14], [11, 15], [14, 18]]) 8 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_495

theorem s_Grid3x3_x4_0_497 : FcLB (evalCNF [[8, 9], [8, 11], [9, 14], [14, 18], [18, 19]]) 7 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_422 s_Grid3x3_x4_0_423

theorem s_Grid3x3_x4_0_498 : FcLB (evalCNF [[8, 9], [8, 11], [9, 14], [11, 15], [14, 18], [18, 19]]) 8 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_497

theorem s_Grid3x3_x4_0_499 : FcLB (evalCNF [[8, 9], [8, 11], [9, 14], [11, 15], [14, 18], [17, 19], [18, 19]]) 10 :=
  cnf_split2 (v := 17) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_496 s_Grid3x3_x4_0_498

end FcKernel.Certs
