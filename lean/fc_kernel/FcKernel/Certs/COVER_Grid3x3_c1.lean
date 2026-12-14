import FcKernel.CertHelpers
import FcKernel.Certs.COVER_Grid3x3_c0

namespace FcKernel.Certs

theorem s_COVER_Grid3x3_250 : FcLB (evalCNF [[8], [0, 1], [0, 3]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_249

theorem s_COVER_Grid3x3_251 : FcLB (evalCNF [[6], [8], [0, 1], [0, 3]]) 4 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_250

theorem s_COVER_Grid3x3_252 : FcLB (evalCNF [[0, 3], [3, 8]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Grid3x3_253 : FcLB (evalCNF [[1], [0, 3], [3, 8]]) 3 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_252

theorem s_COVER_Grid3x3_254 : FcLB (evalCNF [[1], [10], [0, 3], [3, 8]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_253

theorem s_COVER_Grid3x3_255 : FcLB (evalCNF [[0, 1], [0, 3], [1, 6], [3, 8], [6, 10], [8, 10]]) 8 :=
  have hn : isNormCNF [[0, 1], [0, 3], [1, 6], [3, 8], [6, 10], [8, 10]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [0, 3], [1, 6], [3, 8], [6, 10], [8, 10]] 0 false = [[1], [3], [6, 10], [8, 10]] := rfl
  have hn0_0 : isNormCNF [[1], [3], [6, 10], [8, 10]] = true := rfl
  have hr1_0 : restrictCNF [[0, 1], [0, 3], [1, 6], [3, 8], [6, 10], [8, 10]] 0 true = [[1, 6], [3, 8], [6, 10], [8, 10]] := rfl
  have hn1_0 : isNormCNF [[1, 6], [3, 8], [6, 10], [8, 10]] = true := rfl
  have hr0_1 : restrictCNF [[0, 1], [0, 3], [1, 6], [3, 8], [6, 10], [8, 10]] 1 false = [[0], [6], [3, 8], [8, 10]] := rfl
  have hn0_1 : isNormCNF [[0], [6], [3, 8], [8, 10]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [0, 3], [1, 6], [3, 8], [6, 10], [8, 10]] 1 true = [[0, 3], [3, 8], [6, 10], [8, 10]] := rfl
  have hn1_1 : isNormCNF [[0, 3], [3, 8], [6, 10], [8, 10]] = true := rfl
  have hr0_3 : restrictCNF [[0, 1], [0, 3], [1, 6], [3, 8], [6, 10], [8, 10]] 3 false = [[0], [8], [1, 6], [6, 10]] := rfl
  have hn0_3 : isNormCNF [[0], [8], [1, 6], [6, 10]] = true := rfl
  have hr1_3 : restrictCNF [[0, 1], [0, 3], [1, 6], [3, 8], [6, 10], [8, 10]] 3 true = [[0, 1], [1, 6], [6, 10], [8, 10]] := rfl
  have hn1_3 : isNormCNF [[0, 1], [1, 6], [6, 10], [8, 10]] = true := rfl
  have hr0_6 : restrictCNF [[0, 1], [0, 3], [1, 6], [3, 8], [6, 10], [8, 10]] 6 false = [[1], [10], [0, 3], [3, 8]] := rfl
  have hn0_6 : isNormCNF [[1], [10], [0, 3], [3, 8]] = true := rfl
  have hr1_6 : restrictCNF [[0, 1], [0, 3], [1, 6], [3, 8], [6, 10], [8, 10]] 6 true = [[0, 1], [0, 3], [3, 8], [8, 10]] := rfl
  have hn1_6 : isNormCNF [[0, 1], [0, 3], [3, 8], [8, 10]] = true := rfl
  have hr0_8 : restrictCNF [[0, 1], [0, 3], [1, 6], [3, 8], [6, 10], [8, 10]] 8 false = [[3], [10], [0, 1], [1, 6]] := rfl
  have hn0_8 : isNormCNF [[3], [10], [0, 1], [1, 6]] = true := rfl
  have hr1_8 : restrictCNF [[0, 1], [0, 3], [1, 6], [3, 8], [6, 10], [8, 10]] 8 true = [[0, 1], [0, 3], [1, 6], [6, 10]] := rfl
  have hr0_10 : restrictCNF [[0, 1], [0, 3], [1, 6], [3, 8], [6, 10], [8, 10]] 10 false = [[6], [8], [0, 1], [0, 3]] := rfl
  have hn0_10 : isNormCNF [[6], [8], [0, 1], [0, 3]] = true := rfl
  have hr1_10 : restrictCNF [[0, 1], [0, 3], [1, 6], [3, 8], [6, 10], [8, 10]] 10 true = [[0, 1], [0, 3], [1, 6], [3, 8]] := rfl
  have hn1_10 : isNormCNF [[0, 1], [0, 3], [1, 6], [3, 8]] = true := rfl
  cnf_first_gate (vs := [0, 1, 3, 6, 8, 10]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_1 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_248 rfl (le_of_ble rfl) s_COVER_Grid3x3_235) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_235) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_236) (fg_km2_d2 hn hn1_0 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_235)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_242 rfl (le_of_ble rfl) s_COVER_Grid3x3_236) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_239) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_236) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_236)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_242 rfl (le_of_ble rfl) s_COVER_Grid3x3_236) (fg_km2_d2 hn hn0_0 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_237) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_236) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_236)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_245 rfl (le_of_ble rfl) s_COVER_Grid3x3_234) (fg_km2_d2 hn hn0_0 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_234) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_236) (fg_km2_d2 hn hn1_0 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_234)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_0 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_242 rfl (le_of_ble rfl) s_COVER_Grid3x3_236) (fg_km2_d2 hn hn0_0 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_238) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_236) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_236)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_248 rfl (le_of_ble rfl) s_COVER_Grid3x3_235) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_239) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_235) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_235)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_248 rfl (le_of_ble rfl) s_COVER_Grid3x3_235) (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_237) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_235) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_235)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_245 rfl (le_of_ble rfl) s_COVER_Grid3x3_234) (fg_km2_d2 hn hn0_1 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_234) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_235) (fg_km2_d2 hn hn1_1 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_234)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_248 rfl (le_of_ble rfl) s_COVER_Grid3x3_235) (fg_km2_d2 hn hn0_1 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_238) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_235) (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_235)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_254 rfl (le_of_ble rfl) s_COVER_Grid3x3_237) (fg_km2_d2 hn hn0_3 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_237) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_239) (fg_km2_d2 hn hn1_3 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_237)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_245 rfl (le_of_ble rfl) s_COVER_Grid3x3_234) (fg_km2_d2 hn hn0_3 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_234) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_239) (fg_km2_d2 hn hn1_3 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_234)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_251 rfl (le_of_ble rfl) s_COVER_Grid3x3_238) (fg_km2_d2 hn hn0_3 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_238) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_239) (fg_km2_d2 hn hn1_3 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_238)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_245 rfl (le_of_ble rfl) s_COVER_Grid3x3_234) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_234) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_237) (fg_km2_d2 hn hn1_6 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_234)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_254 rfl (le_of_ble rfl) s_COVER_Grid3x3_237) (fg_km2_d2 hn hn0_6 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_238) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_237) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_237)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_245 rfl (le_of_ble rfl) s_COVER_Grid3x3_234) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_238) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_234) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_234)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_COVER_Grid3x3_256 : FcLB (evalCNF [[0, 1], [0, 3], [6, 10], [8, 10], [1, 5, 6], [3, 5, 8]]) 9 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_255

theorem s_COVER_Grid3x3_257 : FcLB (evalCNF [[0, 1], [0, 3], [6, 10], [1, 5, 6], [3, 5, 8], [8, 10, 11]]) 10 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_256

theorem s_COVER_Grid3x3_258 : FcLB (evalCNF [[0, 1], [6, 10], [1, 5, 6], [3, 5, 8], [8, 10, 11]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_67

theorem s_COVER_Grid3x3_259 : FcLB (evalCNF [[0, 1], [6, 10], [0, 2, 3], [1, 5, 6], [3, 5, 8], [8, 10, 11]]) 12 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Grid3x3_257 s_COVER_Grid3x3_258

theorem s_COVER_Grid3x3_260 : FcLB (evalCNF [[0, 1], [6, 10], [9, 11], [0, 2, 3], [1, 5, 6], [3, 5, 8], [8, 10, 11]]) 13 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_259

theorem s_COVER_Grid3x3_261 : FcLB (evalCNF [[0, 1], [6, 10], [9, 11], [0, 2, 3], [1, 5, 6], [3, 5, 8], [8, 10, 11]]) 13 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_259

theorem s_COVER_Grid3x3_262 : FcLB (evalCNF [[0, 1], [6, 10], [9, 11], [0, 2, 3], [1, 5, 6], [3, 5, 8], [8, 10, 11]]) 13 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_259

theorem s_COVER_Grid3x3_263 : FcLB (evalCNF [[0, 1], [2, 4], [6, 10], [0, 2, 3], [1, 5, 6], [3, 5, 8], [8, 10, 11]]) 13 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_196

theorem s_COVER_Grid3x3_264 : FcLB (evalCNF [[0, 1], [6, 10], [9, 11], [0, 2, 3], [1, 5, 6], [3, 5, 8], [8, 10, 11]]) 13 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_259

theorem s_COVER_Grid3x3_265 : FcLB (evalCNF [[0, 1], [6, 10], [9, 11], [0, 2, 3], [1, 5, 6], [3, 5, 8], [8, 10, 11]]) 13 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_259

theorem s_COVER_Grid3x3_266 : FcLB (evalCNF [[0, 1], [1, 6], [2, 4], [3, 8], [4, 9], [9, 11], [0, 2, 3]]) 11 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_149

theorem s_COVER_Grid3x3_267 : FcLB (evalCNF [[0, 1], [1, 6], [6, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Grid3x3_268 : FcLB (evalCNF [[11], [0, 1], [1, 6], [6, 10]]) 5 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_267

theorem s_COVER_Grid3x3_269 : FcLB (evalCNF [[0, 1], [1, 6], [6, 10], [10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Grid3x3_270 : FcLB (evalCNF [[0, 1], [1, 6], [6, 10], [9, 11], [10, 11]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Grid3x3_268 s_COVER_Grid3x3_269

theorem s_COVER_Grid3x3_271 : FcLB (evalCNF [[4], [0, 1], [1, 6], [6, 10], [9, 11], [10, 11]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_270

theorem s_COVER_Grid3x3_272 : FcLB (evalCNF [[4, 9], [9, 11], [10, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Grid3x3_273 : FcLB (evalCNF [[6], [4, 9], [9, 11], [10, 11]]) 5 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_272

theorem s_COVER_Grid3x3_274 : FcLB (evalCNF [[4, 9], [6, 10], [9, 11], [10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Grid3x3_275 : FcLB (evalCNF [[1, 6], [4, 9], [6, 10], [9, 11], [10, 11]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Grid3x3_273 s_COVER_Grid3x3_274

theorem s_COVER_Grid3x3_276 : FcLB (evalCNF [[0, 1], [1, 6], [4, 9], [6, 10], [9, 11], [10, 11]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_275

theorem s_COVER_Grid3x3_277 : FcLB (evalCNF [[0, 1], [1, 6], [2, 4], [4, 9], [6, 10], [9, 11], [10, 11]]) 10 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Grid3x3_271 s_COVER_Grid3x3_276

theorem s_COVER_Grid3x3_278 : FcLB (evalCNF [[0, 1], [1, 6], [2, 4], [4, 9], [6, 10], [9, 11], [8, 10, 11]]) 11 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_277

theorem s_COVER_Grid3x3_279 : FcLB (evalCNF [[8], [6, 10]]) 2 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_58

theorem s_COVER_Grid3x3_280 : FcLB (evalCNF [[3, 8], [6, 10]]) 3 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_279

theorem s_COVER_Grid3x3_281 : FcLB (evalCNF [[11], [3, 8], [6, 10]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_280

theorem s_COVER_Grid3x3_282 : FcLB (evalCNF [[9]]) 0 :=
  cnf_triv [[9]]

theorem s_COVER_Grid3x3_283 : FcLB (evalCNF [[9, 11]]) 1 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_282

theorem s_COVER_Grid3x3_284 : FcLB (evalCNF [[8], [9, 11]]) 2 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_283

theorem s_COVER_Grid3x3_285 : FcLB (evalCNF [[3, 8], [9, 11]]) 3 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_284

theorem s_COVER_Grid3x3_286 : FcLB (evalCNF [[10], [3, 8], [9, 11]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_285

theorem s_COVER_Grid3x3_287 : FcLB (evalCNF [[10], [3, 8]]) 2 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_37

theorem s_COVER_Grid3x3_288 : FcLB (evalCNF [[10], [11], [3, 8]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_287

theorem s_COVER_Grid3x3_289 : FcLB (evalCNF [[3, 8], [6, 10], [9, 11], [8, 10, 11]]) 7 :=
  cnf_f1_pair_cc (v1 := 9) (v2 := 6) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Grid3x3_25 s_COVER_Grid3x3_24 s_COVER_Grid3x3_281 s_COVER_Grid3x3_286 s_COVER_Grid3x3_288

theorem s_COVER_Grid3x3_290 : FcLB (evalCNF [[1], [3, 8], [6, 10], [9, 11], [8, 10, 11]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_289

theorem s_COVER_Grid3x3_291 : FcLB (evalCNF [[1, 6], [3, 8], [6, 10], [9, 11], [8, 10, 11]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_289

theorem s_COVER_Grid3x3_292 : FcLB (evalCNF [[0, 1], [1, 6], [3, 8], [6, 10], [9, 11], [8, 10, 11]]) 10 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Grid3x3_290 s_COVER_Grid3x3_291

theorem s_COVER_Grid3x3_293 : FcLB (evalCNF [[0, 1], [1, 6], [3, 8], [4, 9], [6, 10], [9, 11], [8, 10, 11]]) 11 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_292

theorem s_COVER_Grid3x3_294 : FcLB (evalCNF [[0, 1], [0, 3], [1, 6], [3, 8], [6, 10], [8, 10, 11]]) 9 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_173

theorem s_COVER_Grid3x3_295 : FcLB (evalCNF [[0, 1], [0, 3], [1, 6], [3, 8], [6, 10], [9, 11], [8, 10, 11]]) 10 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_294

theorem s_COVER_Grid3x3_296 : FcLB (evalCNF [[0, 1], [1, 6], [3, 8], [6, 10], [9, 11], [0, 2, 3], [8, 10, 11]]) 12 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Grid3x3_295 s_COVER_Grid3x3_292

theorem s_COVER_Grid3x3_297 : FcLB (evalCNF [[1, 6], [2, 4], [3, 8], [4, 9], [6, 10], [9, 11], [8, 10, 11]]) 11 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_43

theorem s_COVER_Grid3x3_298 : FcLB (evalCNF [[0, 1], [1, 6], [3, 8], [6, 10], [8, 10], [0, 2, 3]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_255

theorem s_COVER_Grid3x3_299 : FcLB (evalCNF [[0, 1], [1, 6], [2, 4], [3, 8], [6, 10], [8, 10], [0, 2, 3]]) 10 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_298

theorem s_COVER_Grid3x3_300 : FcLB (evalCNF [[3], [0, 1]]) 2 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_186

theorem s_COVER_Grid3x3_301 : FcLB (evalCNF [[0, 1], [3, 8]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_300

theorem s_COVER_Grid3x3_302 : FcLB (evalCNF [[2], [0, 1], [3, 8]]) 4 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_301

theorem s_COVER_Grid3x3_303 : FcLB (evalCNF [[4]]) 0 :=
  cnf_triv [[4]]

theorem s_COVER_Grid3x3_304 : FcLB (evalCNF [[2, 4]]) 1 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_303

theorem s_COVER_Grid3x3_305 : FcLB (evalCNF [[3], [2, 4]]) 2 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_304

theorem s_COVER_Grid3x3_306 : FcLB (evalCNF [[2, 4], [3, 8]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_305

theorem s_COVER_Grid3x3_307 : FcLB (evalCNF [[0], [2, 4], [3, 8]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_306

theorem s_COVER_Grid3x3_308 : FcLB (evalCNF [[0], [3, 8]]) 2 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_143

theorem s_COVER_Grid3x3_309 : FcLB (evalCNF [[0], [2], [3, 8]]) 3 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_308

theorem s_COVER_Grid3x3_310 : FcLB (evalCNF [[0, 1], [2, 4], [3, 8], [0, 2, 3]]) 7 :=
  cnf_f1_pair_cc (v1 := 4) (v2 := 1) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Grid3x3_138 s_COVER_Grid3x3_137 s_COVER_Grid3x3_302 s_COVER_Grid3x3_307 s_COVER_Grid3x3_309

theorem s_COVER_Grid3x3_311 : FcLB (evalCNF [[6], [0, 1], [2, 4], [3, 8], [0, 2, 3]]) 8 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_310

theorem s_COVER_Grid3x3_312 : FcLB (evalCNF [[0, 1], [1, 6], [2, 4], [3, 8], [0, 2, 3]]) 8 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_310

theorem s_COVER_Grid3x3_313 : FcLB (evalCNF [[0, 1], [1, 6], [2, 4], [3, 8], [6, 10], [0, 2, 3]]) 10 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Grid3x3_311 s_COVER_Grid3x3_312

theorem s_COVER_Grid3x3_314 : FcLB (evalCNF [[0, 1], [1, 6], [2, 4], [3, 8], [6, 10], [0, 2, 3], [8, 10, 11]]) 12 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Grid3x3_299 s_COVER_Grid3x3_313

theorem s_COVER_Grid3x3_315 : FcLB (evalCNF [[0, 1], [1, 6], [2, 4], [3, 8], [4, 9], [6, 10], [0, 2, 3]]) 11 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_313

theorem s_COVER_Grid3x3_316 : FcLB (evalCNF [[0, 1], [1, 6], [6, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Grid3x3_317 : FcLB (evalCNF [[2], [0, 1], [1, 6], [6, 10]]) 5 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_316

theorem s_COVER_Grid3x3_318 : FcLB (evalCNF [[0, 1], [0, 2], [1, 6], [6, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Grid3x3_319 : FcLB (evalCNF [[0, 1], [0, 2], [1, 6], [2, 4], [6, 10]]) 7 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Grid3x3_317 s_COVER_Grid3x3_318

theorem s_COVER_Grid3x3_320 : FcLB (evalCNF [[9], [0, 1], [0, 2], [1, 6], [2, 4], [6, 10]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_319

theorem s_COVER_Grid3x3_321 : FcLB (evalCNF [[0, 2], [2, 4], [4, 9]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Grid3x3_322 : FcLB (evalCNF [[1], [0, 2], [2, 4], [4, 9]]) 5 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_321

theorem s_COVER_Grid3x3_323 : FcLB (evalCNF [[0, 1], [0, 2], [2, 4], [4, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Grid3x3_324 : FcLB (evalCNF [[0, 1], [0, 2], [1, 6], [2, 4], [4, 9]]) 7 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Grid3x3_322 s_COVER_Grid3x3_323

theorem s_COVER_Grid3x3_325 : FcLB (evalCNF [[0, 1], [0, 2], [1, 6], [2, 4], [4, 9], [6, 10]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_324

theorem s_COVER_Grid3x3_326 : FcLB (evalCNF [[0, 1], [0, 2], [1, 6], [2, 4], [4, 9], [6, 10], [9, 11]]) 10 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Grid3x3_320 s_COVER_Grid3x3_325

theorem s_COVER_Grid3x3_327 : FcLB (evalCNF [[0, 1], [1, 6], [2, 4], [4, 9], [6, 10], [9, 11], [0, 2, 3]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_326

theorem s_COVER_Grid3x3_328 : FcLB (evalCNF [[4, 9], [9, 11]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Grid3x3_329 : FcLB (evalCNF [[8], [4, 9], [9, 11]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_328

theorem s_COVER_Grid3x3_330 : FcLB (evalCNF [[2], [8], [4, 9], [9, 11]]) 4 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_329

theorem s_COVER_Grid3x3_331 : FcLB (evalCNF [[2, 4], [4, 9]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Grid3x3_332 : FcLB (evalCNF [[3], [2, 4], [4, 9]]) 3 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_331

theorem s_COVER_Grid3x3_333 : FcLB (evalCNF [[3], [11], [2, 4], [4, 9]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_332

theorem s_COVER_Grid3x3_334 : FcLB (evalCNF [[2, 3], [2, 4], [3, 8], [4, 9], [8, 11], [9, 11]]) 8 :=
  have hn : isNormCNF [[2, 3], [2, 4], [3, 8], [4, 9], [8, 11], [9, 11]] = true := rfl
  have hr0_2 : restrictCNF [[2, 3], [2, 4], [3, 8], [4, 9], [8, 11], [9, 11]] 2 false = [[3], [4], [8, 11], [9, 11]] := rfl
  have hn0_2 : isNormCNF [[3], [4], [8, 11], [9, 11]] = true := rfl
  have hr1_2 : restrictCNF [[2, 3], [2, 4], [3, 8], [4, 9], [8, 11], [9, 11]] 2 true = [[3, 8], [4, 9], [8, 11], [9, 11]] := rfl
  have hn1_2 : isNormCNF [[3, 8], [4, 9], [8, 11], [9, 11]] = true := rfl
  have hr0_3 : restrictCNF [[2, 3], [2, 4], [3, 8], [4, 9], [8, 11], [9, 11]] 3 false = [[2], [8], [4, 9], [9, 11]] := rfl
  have hn0_3 : isNormCNF [[2], [8], [4, 9], [9, 11]] = true := rfl
  have hr1_3 : restrictCNF [[2, 3], [2, 4], [3, 8], [4, 9], [8, 11], [9, 11]] 3 true = [[2, 4], [4, 9], [8, 11], [9, 11]] := rfl
  have hn1_3 : isNormCNF [[2, 4], [4, 9], [8, 11], [9, 11]] = true := rfl
  have hr0_4 : restrictCNF [[2, 3], [2, 4], [3, 8], [4, 9], [8, 11], [9, 11]] 4 false = [[2], [9], [3, 8], [8, 11]] := rfl
  have hn0_4 : isNormCNF [[2], [9], [3, 8], [8, 11]] = true := rfl
  have hr1_4 : restrictCNF [[2, 3], [2, 4], [3, 8], [4, 9], [8, 11], [9, 11]] 4 true = [[2, 3], [3, 8], [8, 11], [9, 11]] := rfl
  have hr0_8 : restrictCNF [[2, 3], [2, 4], [3, 8], [4, 9], [8, 11], [9, 11]] 8 false = [[3], [11], [2, 4], [4, 9]] := rfl
  have hn0_8 : isNormCNF [[3], [11], [2, 4], [4, 9]] = true := rfl
  have hr1_8 : restrictCNF [[2, 3], [2, 4], [3, 8], [4, 9], [8, 11], [9, 11]] 8 true = [[2, 3], [2, 4], [4, 9], [9, 11]] := rfl
  have hn1_8 : isNormCNF [[2, 3], [2, 4], [4, 9], [9, 11]] = true := rfl
  have hr0_9 : restrictCNF [[2, 3], [2, 4], [3, 8], [4, 9], [8, 11], [9, 11]] 9 false = [[4], [11], [2, 3], [3, 8]] := rfl
  have hn0_9 : isNormCNF [[4], [11], [2, 3], [3, 8]] = true := rfl
  have hr1_9 : restrictCNF [[2, 3], [2, 4], [3, 8], [4, 9], [8, 11], [9, 11]] 9 true = [[2, 3], [2, 4], [3, 8], [8, 11]] := rfl
  have hn1_9 : isNormCNF [[2, 3], [2, 4], [3, 8], [8, 11]] = true := rfl
  have hr0_11 : restrictCNF [[2, 3], [2, 4], [3, 8], [4, 9], [8, 11], [9, 11]] 11 false = [[8], [9], [2, 3], [2, 4]] := rfl
  have hn0_11 : isNormCNF [[8], [9], [2, 3], [2, 4]] = true := rfl
  have hr1_11 : restrictCNF [[2, 3], [2, 4], [3, 8], [4, 9], [8, 11], [9, 11]] 11 true = [[2, 3], [2, 4], [3, 8], [4, 9]] := rfl
  have hn1_11 : isNormCNF [[2, 3], [2, 4], [3, 8], [4, 9]] = true := rfl
  cnf_first_gate (vs := [2, 3, 4, 8, 9, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_3 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_330 rfl (le_of_ble rfl) s_COVER_Grid3x3_118) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_118) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_115) (fg_km2_d2 hn hn1_2 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_118)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_4 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_20 rfl (le_of_ble rfl) s_COVER_Grid3x3_3) (fg_km2_d2 hn hn0_2 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_3) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_115) (fg_km2_d2 hn hn1_2 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_3)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_333 rfl (le_of_ble rfl) s_COVER_Grid3x3_5) (fg_km2_d2 hn hn0_2 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_5) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_115) (fg_km2_d2 hn hn1_2 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_5)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_133 rfl (le_of_ble rfl) s_COVER_Grid3x3_116) (fg_km2_d2 hn hn0_2 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_116) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_115) (fg_km2_d2 hn hn1_2 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_116)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_130 rfl (le_of_ble rfl) s_COVER_Grid3x3_117) (fg_km2_d2 hn hn0_2 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_117) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_115) (fg_km2_d2 hn hn1_2 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_117)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_4 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_20 rfl (le_of_ble rfl) s_COVER_Grid3x3_3) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_3) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_118) (fg_km2_d2 hn hn1_3 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_3)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_333 rfl (le_of_ble rfl) s_COVER_Grid3x3_5) (fg_km2_d2 hn hn0_3 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_5) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_118) (fg_km2_d2 hn hn1_3 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_5)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_330 rfl (le_of_ble rfl) s_COVER_Grid3x3_118) (fg_km2_d2 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_116) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_118) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_118)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_3 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_330 rfl (le_of_ble rfl) s_COVER_Grid3x3_118) (fg_km2_d2 hn hn0_3 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_117) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_118) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_118)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_20 rfl (le_of_ble rfl) s_COVER_Grid3x3_3) (fg_km2_d2 hn hn0_4 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_5) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_3) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_3)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_20 rfl (le_of_ble rfl) s_COVER_Grid3x3_3) (fg_km2_d2 hn hn0_4 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_116) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_3) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_3)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_20 rfl (le_of_ble rfl) s_COVER_Grid3x3_3) (fg_km2_d2 hn hn0_4 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_117) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_3) (fg_km1_d2 hn hn1_11 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_3)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_333 rfl (le_of_ble rfl) s_COVER_Grid3x3_5) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_116) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_5) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_5)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_333 rfl (le_of_ble rfl) s_COVER_Grid3x3_5) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_117) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_5) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_5)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_130 rfl (le_of_ble rfl) s_COVER_Grid3x3_117) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_117) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_116) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_117)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_COVER_Grid3x3_335 : FcLB (evalCNF [[2, 4], [3, 8], [4, 9], [8, 11], [9, 11], [0, 2, 3]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_334

theorem s_COVER_Grid3x3_336 : FcLB (evalCNF [[0, 1], [2, 4], [3, 8], [4, 9], [8, 11], [9, 11], [0, 2, 3]]) 10 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_335

theorem s_COVER_Grid3x3_337 : FcLB (evalCNF [[6], [0, 1], [2, 4], [3, 8], [4, 9], [8, 11], [9, 11], [0, 2, 3]]) 11 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_336

theorem s_COVER_Grid3x3_338 : FcLB (evalCNF [[4], [0, 1], [0, 3], [1, 6], [3, 8], [6, 10], [9, 11], [8, 10, 11]]) 11 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_295

theorem s_COVER_Grid3x3_339 : FcLB (evalCNF [[3], [0, 1], [1, 6], [2, 4], [4, 9], [6, 10], [9, 11], [10, 11]]) 11 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_277

theorem s_COVER_Grid3x3_340 : FcLB (evalCNF [[9], [0, 1], [1, 6], [2, 4], [3, 8], [6, 10], [8, 10], [0, 2, 3]]) 11 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_299

theorem s_COVER_Grid3x3_341 : FcLB (evalCNF [[1], [2, 3], [2, 4], [3, 8], [4, 9], [6, 10], [9, 11], [8, 10, 11]]) 11 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_23

theorem s_COVER_Grid3x3_342 : FcLB (evalCNF [[8], [0, 1], [0, 2], [1, 6], [2, 4], [4, 9], [6, 10], [9, 11]]) 11 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_326

set_option maxHeartbeats 4000000 in
theorem s_COVER_Grid3x3_343 : FcLB (evalCNF [[0, 1], [1, 6], [2, 4], [3, 8], [4, 9], [6, 10], [9, 11], [0, 2, 3], [8, 10, 11]]) 14 :=
  have hn : isNormCNF [[0, 1], [1, 6], [2, 4], [3, 8], [4, 9], [6, 10], [9, 11], [0, 2, 3], [8, 10, 11]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [1, 6], [2, 4], [3, 8], [4, 9], [6, 10], [9, 11], [0, 2, 3], [8, 10, 11]] 0 false = [[1], [2, 3], [2, 4], [3, 8], [4, 9], [6, 10], [9, 11], [8, 10, 11]] := rfl
  have hn0_0 : isNormCNF [[1], [2, 3], [2, 4], [3, 8], [4, 9], [6, 10], [9, 11], [8, 10, 11]] = true := rfl
  have hr1_0 : restrictCNF [[0, 1], [1, 6], [2, 4], [3, 8], [4, 9], [6, 10], [9, 11], [0, 2, 3], [8, 10, 11]] 0 true = [[1, 6], [2, 4], [3, 8], [4, 9], [6, 10], [9, 11], [8, 10, 11]] := rfl
  have hn1_0 : isNormCNF [[1, 6], [2, 4], [3, 8], [4, 9], [6, 10], [9, 11], [8, 10, 11]] = true := rfl
  have hr0_1 : restrictCNF [[0, 1], [1, 6], [2, 4], [3, 8], [4, 9], [6, 10], [9, 11], [0, 2, 3], [8, 10, 11]] 1 false = [[0], [6], [2, 4], [3, 8], [4, 9], [9, 11], [8, 10, 11]] := rfl
  have hn0_1 : isNormCNF [[0], [6], [2, 4], [3, 8], [4, 9], [9, 11], [8, 10, 11]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [1, 6], [2, 4], [3, 8], [4, 9], [6, 10], [9, 11], [0, 2, 3], [8, 10, 11]] 1 true = [[2, 4], [3, 8], [4, 9], [6, 10], [9, 11], [0, 2, 3], [8, 10, 11]] := rfl
  have hn1_1 : isNormCNF [[2, 4], [3, 8], [4, 9], [6, 10], [9, 11], [0, 2, 3], [8, 10, 11]] = true := rfl
  have hr0_2 : restrictCNF [[0, 1], [1, 6], [2, 4], [3, 8], [4, 9], [6, 10], [9, 11], [0, 2, 3], [8, 10, 11]] 2 false = [[4], [0, 1], [0, 3], [1, 6], [3, 8], [6, 10], [9, 11], [8, 10, 11]] := rfl
  have hn0_2 : isNormCNF [[4], [0, 1], [0, 3], [1, 6], [3, 8], [6, 10], [9, 11], [8, 10, 11]] = true := rfl
  have hr1_2 : restrictCNF [[0, 1], [1, 6], [2, 4], [3, 8], [4, 9], [6, 10], [9, 11], [0, 2, 3], [8, 10, 11]] 2 true = [[0, 1], [1, 6], [3, 8], [4, 9], [6, 10], [9, 11], [8, 10, 11]] := rfl
  have hn1_2 : isNormCNF [[0, 1], [1, 6], [3, 8], [4, 9], [6, 10], [9, 11], [8, 10, 11]] = true := rfl
  have hr0_3 : restrictCNF [[0, 1], [1, 6], [2, 4], [3, 8], [4, 9], [6, 10], [9, 11], [0, 2, 3], [8, 10, 11]] 3 false = [[8], [0, 1], [0, 2], [1, 6], [2, 4], [4, 9], [6, 10], [9, 11]] := rfl
  have hr1_3 : restrictCNF [[0, 1], [1, 6], [2, 4], [3, 8], [4, 9], [6, 10], [9, 11], [0, 2, 3], [8, 10, 11]] 3 true = [[0, 1], [1, 6], [2, 4], [4, 9], [6, 10], [9, 11], [8, 10, 11]] := rfl
  have hr0_4 : restrictCNF [[0, 1], [1, 6], [2, 4], [3, 8], [4, 9], [6, 10], [9, 11], [0, 2, 3], [8, 10, 11]] 4 false = [[2], [9], [0, 1], [1, 6], [3, 8], [6, 10], [8, 10, 11]] := rfl
  have hn0_4 : isNormCNF [[2], [9], [0, 1], [1, 6], [3, 8], [6, 10], [8, 10, 11]] = true := rfl
  have hr1_4 : restrictCNF [[0, 1], [1, 6], [2, 4], [3, 8], [4, 9], [6, 10], [9, 11], [0, 2, 3], [8, 10, 11]] 4 true = [[0, 1], [1, 6], [3, 8], [6, 10], [9, 11], [0, 2, 3], [8, 10, 11]] := rfl
  have hn1_4 : isNormCNF [[0, 1], [1, 6], [3, 8], [6, 10], [9, 11], [0, 2, 3], [8, 10, 11]] = true := rfl
  have hr0_6 : restrictCNF [[0, 1], [1, 6], [2, 4], [3, 8], [4, 9], [6, 10], [9, 11], [0, 2, 3], [8, 10, 11]] 6 false = [[1], [10], [2, 4], [3, 8], [4, 9], [9, 11], [0, 2, 3]] := rfl
  have hn0_6 : isNormCNF [[1], [10], [2, 4], [3, 8], [4, 9], [9, 11], [0, 2, 3]] = true := rfl
  have hr1_6 : restrictCNF [[0, 1], [1, 6], [2, 4], [3, 8], [4, 9], [6, 10], [9, 11], [0, 2, 3], [8, 10, 11]] 6 true = [[0, 1], [2, 4], [3, 8], [4, 9], [9, 11], [0, 2, 3], [8, 10, 11]] := rfl
  have hn1_6 : isNormCNF [[0, 1], [2, 4], [3, 8], [4, 9], [9, 11], [0, 2, 3], [8, 10, 11]] = true := rfl
  have hr0_8 : restrictCNF [[0, 1], [1, 6], [2, 4], [3, 8], [4, 9], [6, 10], [9, 11], [0, 2, 3], [8, 10, 11]] 8 false = [[3], [0, 1], [1, 6], [2, 4], [4, 9], [6, 10], [9, 11], [10, 11]] := rfl
  have hn0_8 : isNormCNF [[3], [0, 1], [1, 6], [2, 4], [4, 9], [6, 10], [9, 11], [10, 11]] = true := rfl
  have hr1_8 : restrictCNF [[0, 1], [1, 6], [2, 4], [3, 8], [4, 9], [6, 10], [9, 11], [0, 2, 3], [8, 10, 11]] 8 true = [[0, 1], [1, 6], [2, 4], [4, 9], [6, 10], [9, 11], [0, 2, 3]] := rfl
  have hn1_8 : isNormCNF [[0, 1], [1, 6], [2, 4], [4, 9], [6, 10], [9, 11], [0, 2, 3]] = true := rfl
  have hr0_9 : restrictCNF [[0, 1], [1, 6], [2, 4], [3, 8], [4, 9], [6, 10], [9, 11], [0, 2, 3], [8, 10, 11]] 9 false = [[4], [11], [0, 1], [1, 6], [3, 8], [6, 10], [0, 2, 3]] := rfl
  have hn0_9 : isNormCNF [[4], [11], [0, 1], [1, 6], [3, 8], [6, 10], [0, 2, 3]] = true := rfl
  have hr1_9 : restrictCNF [[0, 1], [1, 6], [2, 4], [3, 8], [4, 9], [6, 10], [9, 11], [0, 2, 3], [8, 10, 11]] 9 true = [[0, 1], [1, 6], [2, 4], [3, 8], [6, 10], [0, 2, 3], [8, 10, 11]] := rfl
  have hn1_9 : isNormCNF [[0, 1], [1, 6], [2, 4], [3, 8], [6, 10], [0, 2, 3], [8, 10, 11]] = true := rfl
  have hr0_10 : restrictCNF [[0, 1], [1, 6], [2, 4], [3, 8], [4, 9], [6, 10], [9, 11], [0, 2, 3], [8, 10, 11]] 10 false = [[6], [0, 1], [2, 4], [3, 8], [4, 9], [8, 11], [9, 11], [0, 2, 3]] := rfl
  have hn0_10 : isNormCNF [[6], [0, 1], [2, 4], [3, 8], [4, 9], [8, 11], [9, 11], [0, 2, 3]] = true := rfl
  have hr1_10 : restrictCNF [[0, 1], [1, 6], [2, 4], [3, 8], [4, 9], [6, 10], [9, 11], [0, 2, 3], [8, 10, 11]] 10 true = [[0, 1], [1, 6], [2, 4], [3, 8], [4, 9], [9, 11], [0, 2, 3]] := rfl
  have hn1_10 : isNormCNF [[0, 1], [1, 6], [2, 4], [3, 8], [4, 9], [9, 11], [0, 2, 3]] = true := rfl
  have hr0_11 : restrictCNF [[0, 1], [1, 6], [2, 4], [3, 8], [4, 9], [6, 10], [9, 11], [0, 2, 3], [8, 10, 11]] 11 false = [[9], [0, 1], [1, 6], [2, 4], [3, 8], [6, 10], [8, 10], [0, 2, 3]] := rfl
  have hn0_11 : isNormCNF [[9], [0, 1], [1, 6], [2, 4], [3, 8], [6, 10], [8, 10], [0, 2, 3]] = true := rfl
  have hr1_11 : restrictCNF [[0, 1], [1, 6], [2, 4], [3, 8], [4, 9], [6, 10], [9, 11], [0, 2, 3], [8, 10, 11]] 11 true = [[0, 1], [1, 6], [2, 4], [3, 8], [4, 9], [6, 10], [0, 2, 3]] := rfl
  have hn1_11 : isNormCNF [[0, 1], [1, 6], [2, 4], [3, 8], [4, 9], [6, 10], [0, 2, 3]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 4, 6, 8, 9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_341) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_341) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_297) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_297)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_341) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_341) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_297) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_297)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_342) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_278) (fg_km2_d2 hn hn1_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_342) (fg_km2_d2 hn hn1_0 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_278)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_341) (fg_km2_d2 hn hn0_0 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_296) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_297) (fg_km2_d2 hn hn1_0 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_296)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_341) (fg_km1_d2 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_341) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_297) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_297)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_341) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_341) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_297) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_297)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_341) (fg_km2_d2 hn hn0_0 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_314) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_297) (fg_km2_d2 hn hn1_0 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_314)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_337) (fg_km2_d2 hn hn0_0 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_266) (fg_km2_d2 hn hn1_0 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_337) (fg_km2_d2 hn hn1_0 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_266)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_341) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_341) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_297) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_297)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_338) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_293) (fg_km2_d2 hn hn1_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_338) (fg_km2_d2 hn hn1_1 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_293)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_342) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_278) (fg_km2_d2 hn hn1_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_342) (fg_km2_d2 hn hn1_1 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_278)) (forall_mem_cons (forall_bool2 (fg_km4 hn hn0_1 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_296) (fg_km2_d2 hn hn0_1 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_296) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_44) (fg_km2_d2 hn hn1_1 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_296)) (forall_mem_cons (forall_bool2 (fg_km4 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_150) (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_150) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_44) (fg_km2_d2 hn hn1_1 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_150)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_339) (fg_km2_d2 hn hn0_1 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_327) (fg_km2_d2 hn hn1_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_339) (fg_km2_d2 hn hn1_1 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_327)) (forall_mem_cons (forall_bool2 (fg_km4 hn hn0_1 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_314) (fg_km2_d2 hn hn0_1 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_314) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_44) (fg_km2_d2 hn hn1_1 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_314)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_337) (fg_km2_d2 hn hn0_1 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_266) (fg_km2_d2 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_337) (fg_km2_d2 hn hn1_1 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_266)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_340) (fg_km2_d2 hn hn0_1 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_315) (fg_km2_d2 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_340) (fg_km2_d2 hn hn1_1 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_315)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_342) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_278) (fg_km2_d2 hn hn1_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_342) (fg_km2_d2 hn hn1_2 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_278)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_338) (fg_km2_d2 hn hn0_2 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_296) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_293) (fg_km2_d2 hn hn1_2 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_296)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_338) (fg_km1_d2 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_338) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_293) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_293)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_338) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_338) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_293) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_293)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_338) (fg_km2_d2 hn hn0_2 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_314) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_293) (fg_km2_d2 hn hn1_2 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_314)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_337) (fg_km2_d2 hn hn0_2 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_266) (fg_km2_d2 hn hn1_2 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_337) (fg_km2_d2 hn hn1_2 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_266)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_338) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_338) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_293) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_293)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_342) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_342) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_278) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_278)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_342) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_342) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_278) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_278)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_342) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_342) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_278) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_278)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_342) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_342) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_278) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_278)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_342) (fg_km1_d2 hn hn1_10 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_342) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_278) (fg_km1_d2 hn hn1_10 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_278)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_342) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_342) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_278) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_278)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km3 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_296) (fg_km2_d2 hn hn0_4 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_150) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_296) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_296)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_339) (fg_km2_d2 hn hn0_4 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_327) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_296) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_296)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_296) (fg_km2_d2 hn hn0_4 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_314) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_296) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_296)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_337) (fg_km2_d2 hn hn0_4 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_266) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_296) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_296)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_340) (fg_km2_d2 hn hn0_4 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_315) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_296) (fg_km1_d2 hn hn1_11 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_296)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_339) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_327) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_150) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_150)) (forall_mem_cons (forall_bool2 (fg_km4 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_314) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_314) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_150) (fg_km2_d2 hn hn1_6 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_314)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_337) (fg_km2_d2 hn hn0_6 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_266) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_337) (fg_km2_d2 hn hn1_6 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_266)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_340) (fg_km2_d2 hn hn0_6 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_315) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_150) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_150)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_339) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_314) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_327) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_314)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_337) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_266) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_337) (fg_km2_d2 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_266)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_339) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_339) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_327) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_327)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_337) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_266) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_314) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_314)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_340) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_315) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_314) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_314)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_337) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_337) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_266) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_266)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_Grid3x3_344 : FcLB (evalCNF [[5, 6], [5, 8], [6, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Grid3x3_345 : FcLB (evalCNF [[11], [5, 6], [5, 8], [6, 10]]) 5 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_344

theorem s_COVER_Grid3x3_346 : FcLB (evalCNF [[5, 6], [5, 8], [6, 10], [8, 10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Grid3x3_347 : FcLB (evalCNF [[5, 6], [5, 8], [6, 10], [9, 11], [8, 10, 11]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Grid3x3_345 s_COVER_Grid3x3_346

theorem s_COVER_Grid3x3_348 : FcLB (evalCNF [[6, 10], [9, 11], [8, 10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Grid3x3_349 : FcLB (evalCNF [[5, 8], [6, 10], [8, 10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Grid3x3_350 : FcLB (evalCNF [[10], [9, 11]]) 2 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_27

theorem s_COVER_Grid3x3_351 : FcLB (evalCNF [[6, 10], [9, 11]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_350

theorem s_COVER_Grid3x3_352 : FcLB (evalCNF [[8], [6, 10], [9, 11]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_351

theorem s_COVER_Grid3x3_353 : FcLB (evalCNF [[10], [5, 8]]) 2 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_63

theorem s_COVER_Grid3x3_354 : FcLB (evalCNF [[5, 8], [6, 10]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_353

theorem s_COVER_Grid3x3_355 : FcLB (evalCNF [[11], [5, 8], [6, 10]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_354

theorem s_COVER_Grid3x3_356 : FcLB (evalCNF [[11], [6, 10]]) 2 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_58

theorem s_COVER_Grid3x3_357 : FcLB (evalCNF [[8], [11], [6, 10]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_356

theorem s_COVER_Grid3x3_358 : FcLB (evalCNF [[5, 8], [6, 10], [9, 11], [8, 10, 11]]) 7 :=
  cnf_f1_pair_cc (v1 := 5) (v2 := 9) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Grid3x3_348 s_COVER_Grid3x3_349 s_COVER_Grid3x3_352 s_COVER_Grid3x3_355 s_COVER_Grid3x3_357

theorem s_COVER_Grid3x3_359 : FcLB (evalCNF [[5, 8], [6, 10], [9, 11], [1, 5, 6], [8, 10, 11]]) 9 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Grid3x3_347 s_COVER_Grid3x3_358

theorem s_COVER_Grid3x3_360 : FcLB (evalCNF [[4], [5, 8], [6, 10], [9, 11], [1, 5, 6], [8, 10, 11]]) 10 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_359

theorem s_COVER_Grid3x3_361 : FcLB (evalCNF [[4, 9], [5, 8], [6, 10], [9, 11], [1, 5, 6], [8, 10, 11]]) 10 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_359

theorem s_COVER_Grid3x3_362 : FcLB (evalCNF [[2, 4], [4, 9], [5, 8], [6, 10], [9, 11], [1, 5, 6], [8, 10, 11]]) 12 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Grid3x3_360 s_COVER_Grid3x3_361

theorem s_COVER_Grid3x3_363 : FcLB (evalCNF [[4], [5, 8], [6, 10], [9, 11], [8, 10, 11]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_358

theorem s_COVER_Grid3x3_364 : FcLB (evalCNF [[4, 9], [5, 8], [6, 10], [9, 11], [8, 10, 11]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_358

theorem s_COVER_Grid3x3_365 : FcLB (evalCNF [[2, 4], [4, 9], [5, 8], [6, 10], [9, 11], [8, 10, 11]]) 10 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Grid3x3_363 s_COVER_Grid3x3_364

theorem s_COVER_Grid3x3_366 : FcLB (evalCNF [[0, 2], [2, 4], [4, 9], [5, 8], [6, 10], [9, 11], [8, 10, 11]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_365

theorem s_COVER_Grid3x3_367 : FcLB (evalCNF [[2], [0, 1], [5, 8], [6, 10], [1, 5, 6], [8, 10, 11]]) 10 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_85

theorem s_COVER_Grid3x3_368 : FcLB (evalCNF [[0, 1], [0, 2], [5, 8], [6, 10], [1, 5, 6], [8, 10, 11]]) 10 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_85

theorem s_COVER_Grid3x3_369 : FcLB (evalCNF [[0, 1], [0, 2], [2, 4], [5, 8], [6, 10], [1, 5, 6], [8, 10, 11]]) 12 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Grid3x3_367 s_COVER_Grid3x3_368

theorem s_COVER_Grid3x3_370 : FcLB (evalCNF [[0], [5, 8], [6, 10], [9, 11], [1, 5, 6], [8, 10, 11]]) 10 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_211

theorem s_COVER_Grid3x3_371 : FcLB (evalCNF [[0, 1], [5, 8], [6, 10], [9, 11], [1, 5, 6], [8, 10, 11]]) 10 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_359

theorem s_COVER_Grid3x3_372 : FcLB (evalCNF [[0, 1], [0, 2], [5, 8], [6, 10], [9, 11], [1, 5, 6], [8, 10, 11]]) 12 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Grid3x3_370 s_COVER_Grid3x3_371

theorem s_COVER_Grid3x3_373 : FcLB (evalCNF [[2], [0, 1], [5, 8], [6, 10], [1, 5, 6]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_84

theorem s_COVER_Grid3x3_374 : FcLB (evalCNF [[0, 1], [0, 2], [5, 8], [6, 10], [1, 5, 6]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_84

theorem s_COVER_Grid3x3_375 : FcLB (evalCNF [[0, 1], [0, 2], [2, 4], [5, 8], [6, 10], [1, 5, 6]]) 10 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Grid3x3_373 s_COVER_Grid3x3_374

theorem s_COVER_Grid3x3_376 : FcLB (evalCNF [[0, 1], [0, 2], [2, 4], [4, 9], [5, 8], [6, 10], [1, 5, 6]]) 11 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_375

theorem s_COVER_Grid3x3_377 : FcLB (evalCNF [[0, 1], [0, 2], [2, 4], [4, 9], [6, 10], [9, 11], [1, 5, 6]]) 11 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_326

theorem s_COVER_Grid3x3_378 : FcLB (evalCNF [[5, 8], [8, 11], [9, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Grid3x3_379 : FcLB (evalCNF [[4], [5, 8], [8, 11], [9, 11]]) 5 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_378

theorem s_COVER_Grid3x3_380 : FcLB (evalCNF [[4, 9], [5, 8], [8, 11], [9, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Grid3x3_381 : FcLB (evalCNF [[2, 4], [4, 9], [5, 8], [8, 11], [9, 11]]) 7 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Grid3x3_379 s_COVER_Grid3x3_380

theorem s_COVER_Grid3x3_382 : FcLB (evalCNF [[0], [2, 4], [4, 9], [5, 8], [8, 11], [9, 11]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_381

theorem s_COVER_Grid3x3_383 : FcLB (evalCNF [[0, 2], [2, 4], [4, 9]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Grid3x3_384 : FcLB (evalCNF [[11], [0, 2], [2, 4], [4, 9]]) 5 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_383

theorem s_COVER_Grid3x3_385 : FcLB (evalCNF [[0, 2], [2, 4], [4, 9], [9, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Grid3x3_386 : FcLB (evalCNF [[0, 2], [2, 4], [4, 9], [8, 11], [9, 11]]) 7 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Grid3x3_384 s_COVER_Grid3x3_385

theorem s_COVER_Grid3x3_387 : FcLB (evalCNF [[0, 2], [2, 4], [4, 9], [5, 8], [8, 11], [9, 11]]) 8 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_386

theorem s_COVER_Grid3x3_388 : FcLB (evalCNF [[0, 1], [0, 2], [2, 4], [4, 9], [5, 8], [8, 11], [9, 11]]) 10 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Grid3x3_382 s_COVER_Grid3x3_387

theorem s_COVER_Grid3x3_389 : FcLB (evalCNF [[0, 1], [0, 2], [2, 4], [4, 9], [5, 8], [9, 11], [8, 10, 11]]) 11 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_388

theorem s_COVER_Grid3x3_390 : FcLB (evalCNF [[6, 10], [9, 11], [10, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Grid3x3_391 : FcLB (evalCNF [[4], [6, 10], [9, 11], [10, 11]]) 5 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_390

theorem s_COVER_Grid3x3_392 : FcLB (evalCNF [[4, 9], [6, 10], [9, 11], [10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Grid3x3_393 : FcLB (evalCNF [[2, 4], [4, 9], [6, 10], [9, 11], [10, 11]]) 7 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Grid3x3_391 s_COVER_Grid3x3_392

theorem s_COVER_Grid3x3_394 : FcLB (evalCNF [[0], [2, 4], [4, 9], [6, 10], [9, 11], [10, 11]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_393

theorem s_COVER_Grid3x3_395 : FcLB (evalCNF [[0, 2], [2, 4], [4, 9], [9, 11], [10, 11]]) 7 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Grid3x3_384 s_COVER_Grid3x3_385

theorem s_COVER_Grid3x3_396 : FcLB (evalCNF [[0, 2], [2, 4], [4, 9], [6, 10], [9, 11], [10, 11]]) 8 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_395

theorem s_COVER_Grid3x3_397 : FcLB (evalCNF [[0, 1], [0, 2], [2, 4], [4, 9], [6, 10], [9, 11], [10, 11]]) 10 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Grid3x3_394 s_COVER_Grid3x3_396

theorem s_COVER_Grid3x3_398 : FcLB (evalCNF [[0, 1], [0, 2], [2, 4], [4, 9], [6, 10], [9, 11], [8, 10, 11]]) 11 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_397

theorem s_COVER_Grid3x3_399 : FcLB (evalCNF [[2, 4], [4, 9], [9, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Grid3x3_400 : FcLB (evalCNF [[0], [2, 4], [4, 9], [9, 11]]) 5 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_399

theorem s_COVER_Grid3x3_401 : FcLB (evalCNF [[0, 2], [2, 4], [4, 9], [9, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Grid3x3_402 : FcLB (evalCNF [[0, 1], [0, 2], [2, 4], [4, 9], [9, 11]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Grid3x3_400 s_COVER_Grid3x3_401

theorem s_COVER_Grid3x3_403 : FcLB (evalCNF [[6], [0, 1], [0, 2], [2, 4], [4, 9], [9, 11]]) 8 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_402

theorem s_COVER_Grid3x3_404 : FcLB (evalCNF [[0, 1], [0, 2], [1, 6]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Grid3x3_405 : FcLB (evalCNF [[4], [0, 1], [0, 2], [1, 6]]) 5 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_404

theorem s_COVER_Grid3x3_406 : FcLB (evalCNF [[0, 1], [0, 2], [1, 6], [2, 4]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Grid3x3_407 : FcLB (evalCNF [[0, 1], [0, 2], [1, 6], [2, 4], [4, 9]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Grid3x3_405 s_COVER_Grid3x3_406

theorem s_COVER_Grid3x3_408 : FcLB (evalCNF [[0, 1], [0, 2], [1, 6], [2, 4], [4, 9], [9, 11]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_407

theorem s_COVER_Grid3x3_409 : FcLB (evalCNF [[0, 1], [0, 2], [1, 6], [2, 4], [4, 9], [6, 10], [9, 11]]) 10 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Grid3x3_403 s_COVER_Grid3x3_408

theorem s_COVER_Grid3x3_410 : FcLB (evalCNF [[8], [0, 1], [0, 2], [1, 6], [2, 4], [4, 9], [6, 10], [9, 11]]) 11 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_409

theorem s_COVER_Grid3x3_411 : FcLB (evalCNF [[0, 1], [1, 5], [5, 8]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Grid3x3_412 : FcLB (evalCNF [[2], [0, 1], [1, 5], [5, 8]]) 5 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_411

theorem s_COVER_Grid3x3_413 : FcLB (evalCNF [[0, 1], [0, 2], [1, 5], [5, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Grid3x3_414 : FcLB (evalCNF [[0, 1], [0, 2], [1, 5], [2, 4], [5, 8]]) 7 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Grid3x3_412 s_COVER_Grid3x3_413

theorem s_COVER_Grid3x3_415 : FcLB (evalCNF [[9], [0, 1], [0, 2], [1, 5], [2, 4], [5, 8]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_414

theorem s_COVER_Grid3x3_416 : FcLB (evalCNF [[0, 1], [0, 2], [1, 5], [2, 4], [4, 9]]) 7 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Grid3x3_322 s_COVER_Grid3x3_323

theorem s_COVER_Grid3x3_417 : FcLB (evalCNF [[0, 1], [0, 2], [1, 5], [2, 4], [4, 9], [5, 8]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_416

theorem s_COVER_Grid3x3_418 : FcLB (evalCNF [[0, 1], [0, 2], [1, 5], [2, 4], [4, 9], [5, 8], [9, 11]]) 10 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Grid3x3_415 s_COVER_Grid3x3_417

theorem s_COVER_Grid3x3_419 : FcLB (evalCNF [[0, 1], [0, 2], [2, 4], [4, 9], [5, 8], [9, 11], [1, 5, 6]]) 11 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_418

theorem s_COVER_Grid3x3_420 : FcLB (evalCNF [[10], [0, 1], [0, 2], [1, 5], [2, 4], [4, 9], [5, 8], [9, 11]]) 11 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_418

theorem s_COVER_Grid3x3_421 : FcLB (evalCNF [[0, 1], [0, 2], [2, 4]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Grid3x3_422 : FcLB (evalCNF [[9], [0, 1], [0, 2], [2, 4]]) 5 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_421

theorem s_COVER_Grid3x3_423 : FcLB (evalCNF [[0, 1], [0, 2], [2, 4], [4, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Grid3x3_424 : FcLB (evalCNF [[0, 1], [0, 2], [2, 4], [4, 9], [9, 11]]) 7 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Grid3x3_422 s_COVER_Grid3x3_423

theorem s_COVER_Grid3x3_425 : FcLB (evalCNF [[10], [0, 1], [0, 2], [2, 4], [4, 9], [9, 11]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_424

theorem s_COVER_Grid3x3_426 : FcLB (evalCNF [[4, 9], [9, 11], [10, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Grid3x3_427 : FcLB (evalCNF [[2], [4, 9], [9, 11], [10, 11]]) 5 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_426

theorem s_COVER_Grid3x3_428 : FcLB (evalCNF [[2, 4], [4, 9], [9, 11], [10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Grid3x3_429 : FcLB (evalCNF [[0, 2], [2, 4], [4, 9], [9, 11], [10, 11]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Grid3x3_427 s_COVER_Grid3x3_428

theorem s_COVER_Grid3x3_430 : FcLB (evalCNF [[0, 1], [0, 2], [2, 4], [4, 9], [9, 11], [10, 11]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_429

theorem s_COVER_Grid3x3_431 : FcLB (evalCNF [[0, 1], [0, 2], [2, 4], [4, 9], [6, 10], [9, 11], [10, 11]]) 10 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Grid3x3_425 s_COVER_Grid3x3_430

theorem s_COVER_Grid3x3_432 : FcLB (evalCNF [[5], [0, 1], [0, 2], [2, 4], [4, 9], [6, 10], [9, 11], [10, 11]]) 11 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_431

theorem s_COVER_Grid3x3_433 : FcLB (evalCNF [[2], [0, 1], [5, 8], [6, 10], [8, 10], [1, 5, 6]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_49

theorem s_COVER_Grid3x3_434 : FcLB (evalCNF [[0, 1], [0, 2], [5, 8], [6, 10], [8, 10], [1, 5, 6]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_49

theorem s_COVER_Grid3x3_435 : FcLB (evalCNF [[0, 1], [0, 2], [2, 4], [5, 8], [6, 10], [8, 10], [1, 5, 6]]) 10 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Grid3x3_433 s_COVER_Grid3x3_434

theorem s_COVER_Grid3x3_436 : FcLB (evalCNF [[9], [0, 1], [0, 2], [2, 4], [5, 8], [6, 10], [8, 10], [1, 5, 6]]) 11 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_435

theorem s_COVER_Grid3x3_437 : FcLB (evalCNF [[0], [5, 8], [6, 10], [9, 11], [1, 5, 6], [8, 10, 11]]) 10 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_359

theorem s_COVER_Grid3x3_438 : FcLB (evalCNF [[0], [4], [5, 8], [6, 10], [9, 11], [1, 5, 6], [8, 10, 11]]) 11 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_437

theorem s_COVER_Grid3x3_439 : FcLB (evalCNF [[4], [5, 6], [5, 8], [6, 10], [9, 11], [8, 10, 11]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_201

theorem s_COVER_Grid3x3_440 : FcLB (evalCNF [[4, 9], [5, 6], [5, 8], [6, 10], [9, 11], [8, 10, 11]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_201

theorem s_COVER_Grid3x3_441 : FcLB (evalCNF [[2, 4], [4, 9], [5, 6], [5, 8], [6, 10], [9, 11], [8, 10, 11]]) 10 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Grid3x3_439 s_COVER_Grid3x3_440

theorem s_COVER_Grid3x3_442 : FcLB (evalCNF [[0], [2, 4], [4, 9], [5, 6], [5, 8], [6, 10], [9, 11], [8, 10, 11]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_441

theorem s_COVER_Grid3x3_443 : FcLB (evalCNF [[2], [9], [0, 1], [5, 8], [6, 10], [1, 5, 6], [8, 10, 11]]) 11 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_367

theorem s_COVER_Grid3x3_444 : FcLB (evalCNF [[8], [0, 1], [0, 2], [2, 4], [4, 9], [9, 11]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_424

theorem s_COVER_Grid3x3_445 : FcLB (evalCNF [[4, 9], [8, 11], [9, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Grid3x3_446 : FcLB (evalCNF [[2], [4, 9], [8, 11], [9, 11]]) 5 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_445

theorem s_COVER_Grid3x3_447 : FcLB (evalCNF [[0, 2], [2, 4], [4, 9], [8, 11], [9, 11]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Grid3x3_446 s_COVER_Grid3x3_118

theorem s_COVER_Grid3x3_448 : FcLB (evalCNF [[0, 1], [0, 2], [2, 4], [4, 9], [8, 11], [9, 11]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_447

theorem s_COVER_Grid3x3_449 : FcLB (evalCNF [[0, 1], [0, 2], [2, 4], [4, 9], [5, 8], [8, 11], [9, 11]]) 10 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Grid3x3_444 s_COVER_Grid3x3_448

theorem s_COVER_Grid3x3_450 : FcLB (evalCNF [[6], [0, 1], [0, 2], [2, 4], [4, 9], [5, 8], [8, 11], [9, 11]]) 11 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_449

set_option maxHeartbeats 4000000 in
theorem s_COVER_Grid3x3_451 : FcLB (evalCNF [[0, 1], [0, 2], [2, 4], [4, 9], [5, 8], [6, 10], [9, 11], [1, 5, 6], [8, 10, 11]]) 14 :=
  have hn : isNormCNF [[0, 1], [0, 2], [2, 4], [4, 9], [5, 8], [6, 10], [9, 11], [1, 5, 6], [8, 10, 11]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [0, 2], [2, 4], [4, 9], [5, 8], [6, 10], [9, 11], [1, 5, 6], [8, 10, 11]] 0 false = [[1], [2], [4, 9], [5, 8], [6, 10], [9, 11], [8, 10, 11]] := rfl
  have hn0_0 : isNormCNF [[1], [2], [4, 9], [5, 8], [6, 10], [9, 11], [8, 10, 11]] = true := rfl
  have hr1_0 : restrictCNF [[0, 1], [0, 2], [2, 4], [4, 9], [5, 8], [6, 10], [9, 11], [1, 5, 6], [8, 10, 11]] 0 true = [[2, 4], [4, 9], [5, 8], [6, 10], [9, 11], [1, 5, 6], [8, 10, 11]] := rfl
  have hn1_0 : isNormCNF [[2, 4], [4, 9], [5, 8], [6, 10], [9, 11], [1, 5, 6], [8, 10, 11]] = true := rfl
  have hr0_1 : restrictCNF [[0, 1], [0, 2], [2, 4], [4, 9], [5, 8], [6, 10], [9, 11], [1, 5, 6], [8, 10, 11]] 1 false = [[0], [2, 4], [4, 9], [5, 6], [5, 8], [6, 10], [9, 11], [8, 10, 11]] := rfl
  have hr1_1 : restrictCNF [[0, 1], [0, 2], [2, 4], [4, 9], [5, 8], [6, 10], [9, 11], [1, 5, 6], [8, 10, 11]] 1 true = [[0, 2], [2, 4], [4, 9], [5, 8], [6, 10], [9, 11], [8, 10, 11]] := rfl
  have hr0_2 : restrictCNF [[0, 1], [0, 2], [2, 4], [4, 9], [5, 8], [6, 10], [9, 11], [1, 5, 6], [8, 10, 11]] 2 false = [[0], [4], [5, 8], [6, 10], [9, 11], [1, 5, 6], [8, 10, 11]] := rfl
  have hn0_2 : isNormCNF [[0], [4], [5, 8], [6, 10], [9, 11], [1, 5, 6], [8, 10, 11]] = true := rfl
  have hr1_2 : restrictCNF [[0, 1], [0, 2], [2, 4], [4, 9], [5, 8], [6, 10], [9, 11], [1, 5, 6], [8, 10, 11]] 2 true = [[0, 1], [4, 9], [5, 8], [6, 10], [9, 11], [1, 5, 6], [8, 10, 11]] := rfl
  have hn1_2 : isNormCNF [[0, 1], [4, 9], [5, 8], [6, 10], [9, 11], [1, 5, 6], [8, 10, 11]] = true := rfl
  have hr0_4 : restrictCNF [[0, 1], [0, 2], [2, 4], [4, 9], [5, 8], [6, 10], [9, 11], [1, 5, 6], [8, 10, 11]] 4 false = [[2], [9], [0, 1], [5, 8], [6, 10], [1, 5, 6], [8, 10, 11]] := rfl
  have hn0_4 : isNormCNF [[2], [9], [0, 1], [5, 8], [6, 10], [1, 5, 6], [8, 10, 11]] = true := rfl
  have hr1_4 : restrictCNF [[0, 1], [0, 2], [2, 4], [4, 9], [5, 8], [6, 10], [9, 11], [1, 5, 6], [8, 10, 11]] 4 true = [[0, 1], [0, 2], [5, 8], [6, 10], [9, 11], [1, 5, 6], [8, 10, 11]] := rfl
  have hn1_4 : isNormCNF [[0, 1], [0, 2], [5, 8], [6, 10], [9, 11], [1, 5, 6], [8, 10, 11]] = true := rfl
  have hr0_5 : restrictCNF [[0, 1], [0, 2], [2, 4], [4, 9], [5, 8], [6, 10], [9, 11], [1, 5, 6], [8, 10, 11]] 5 false = [[8], [0, 1], [0, 2], [1, 6], [2, 4], [4, 9], [6, 10], [9, 11]] := rfl
  have hn0_5 : isNormCNF [[8], [0, 1], [0, 2], [1, 6], [2, 4], [4, 9], [6, 10], [9, 11]] = true := rfl
  have hr1_5 : restrictCNF [[0, 1], [0, 2], [2, 4], [4, 9], [5, 8], [6, 10], [9, 11], [1, 5, 6], [8, 10, 11]] 5 true = [[0, 1], [0, 2], [2, 4], [4, 9], [6, 10], [9, 11], [8, 10, 11]] := rfl
  have hn1_5 : isNormCNF [[0, 1], [0, 2], [2, 4], [4, 9], [6, 10], [9, 11], [8, 10, 11]] = true := rfl
  have hr0_6 : restrictCNF [[0, 1], [0, 2], [2, 4], [4, 9], [5, 8], [6, 10], [9, 11], [1, 5, 6], [8, 10, 11]] 6 false = [[10], [0, 1], [0, 2], [1, 5], [2, 4], [4, 9], [5, 8], [9, 11]] := rfl
  have hn0_6 : isNormCNF [[10], [0, 1], [0, 2], [1, 5], [2, 4], [4, 9], [5, 8], [9, 11]] = true := rfl
  have hr1_6 : restrictCNF [[0, 1], [0, 2], [2, 4], [4, 9], [5, 8], [6, 10], [9, 11], [1, 5, 6], [8, 10, 11]] 6 true = [[0, 1], [0, 2], [2, 4], [4, 9], [5, 8], [9, 11], [8, 10, 11]] := rfl
  have hn1_6 : isNormCNF [[0, 1], [0, 2], [2, 4], [4, 9], [5, 8], [9, 11], [8, 10, 11]] = true := rfl
  have hr0_8 : restrictCNF [[0, 1], [0, 2], [2, 4], [4, 9], [5, 8], [6, 10], [9, 11], [1, 5, 6], [8, 10, 11]] 8 false = [[5], [0, 1], [0, 2], [2, 4], [4, 9], [6, 10], [9, 11], [10, 11]] := rfl
  have hn0_8 : isNormCNF [[5], [0, 1], [0, 2], [2, 4], [4, 9], [6, 10], [9, 11], [10, 11]] = true := rfl
  have hr1_8 : restrictCNF [[0, 1], [0, 2], [2, 4], [4, 9], [5, 8], [6, 10], [9, 11], [1, 5, 6], [8, 10, 11]] 8 true = [[0, 1], [0, 2], [2, 4], [4, 9], [6, 10], [9, 11], [1, 5, 6]] := rfl
  have hn1_8 : isNormCNF [[0, 1], [0, 2], [2, 4], [4, 9], [6, 10], [9, 11], [1, 5, 6]] = true := rfl
  have hr0_9 : restrictCNF [[0, 1], [0, 2], [2, 4], [4, 9], [5, 8], [6, 10], [9, 11], [1, 5, 6], [8, 10, 11]] 9 false = [[4], [11], [0, 1], [0, 2], [5, 8], [6, 10], [1, 5, 6]] := rfl
  have hn0_9 : isNormCNF [[4], [11], [0, 1], [0, 2], [5, 8], [6, 10], [1, 5, 6]] = true := rfl
  have hr1_9 : restrictCNF [[0, 1], [0, 2], [2, 4], [4, 9], [5, 8], [6, 10], [9, 11], [1, 5, 6], [8, 10, 11]] 9 true = [[0, 1], [0, 2], [2, 4], [5, 8], [6, 10], [1, 5, 6], [8, 10, 11]] := rfl
  have hn1_9 : isNormCNF [[0, 1], [0, 2], [2, 4], [5, 8], [6, 10], [1, 5, 6], [8, 10, 11]] = true := rfl
  have hr0_10 : restrictCNF [[0, 1], [0, 2], [2, 4], [4, 9], [5, 8], [6, 10], [9, 11], [1, 5, 6], [8, 10, 11]] 10 false = [[6], [0, 1], [0, 2], [2, 4], [4, 9], [5, 8], [8, 11], [9, 11]] := rfl
  have hn0_10 : isNormCNF [[6], [0, 1], [0, 2], [2, 4], [4, 9], [5, 8], [8, 11], [9, 11]] = true := rfl
  have hr1_10 : restrictCNF [[0, 1], [0, 2], [2, 4], [4, 9], [5, 8], [6, 10], [9, 11], [1, 5, 6], [8, 10, 11]] 10 true = [[0, 1], [0, 2], [2, 4], [4, 9], [5, 8], [9, 11], [1, 5, 6]] := rfl
  have hn1_10 : isNormCNF [[0, 1], [0, 2], [2, 4], [4, 9], [5, 8], [9, 11], [1, 5, 6]] = true := rfl
  have hr0_11 : restrictCNF [[0, 1], [0, 2], [2, 4], [4, 9], [5, 8], [6, 10], [9, 11], [1, 5, 6], [8, 10, 11]] 11 false = [[9], [0, 1], [0, 2], [2, 4], [5, 8], [6, 10], [8, 10], [1, 5, 6]] := rfl
  have hn0_11 : isNormCNF [[9], [0, 1], [0, 2], [2, 4], [5, 8], [6, 10], [8, 10], [1, 5, 6]] = true := rfl
  have hr1_11 : restrictCNF [[0, 1], [0, 2], [2, 4], [4, 9], [5, 8], [6, 10], [9, 11], [1, 5, 6], [8, 10, 11]] 11 true = [[0, 1], [0, 2], [2, 4], [4, 9], [5, 8], [6, 10], [1, 5, 6]] := rfl
  have hn1_11 : isNormCNF [[0, 1], [0, 2], [2, 4], [4, 9], [5, 8], [6, 10], [1, 5, 6]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 4, 5, 6, 8, 9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_442) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_366) (fg_km2_d2 hn hn1_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_442) (fg_km2_d2 hn hn1_0 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_366)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_438) (fg_km2_d2 hn hn0_0 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_87) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_362) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_362)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_443) (fg_km2_d2 hn hn0_0 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_372) (fg_km2_d2 hn hn1_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_443) (fg_km2_d2 hn hn1_0 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_372)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_410) (fg_km2_d2 hn hn0_0 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_398) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_362) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_362)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_420) (fg_km2_d2 hn hn0_0 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_389) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_362) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_362)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_432) (fg_km2_d2 hn hn0_0 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_377) (fg_km2_d2 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_432) (fg_km2_d2 hn hn1_0 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_377)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_362) (fg_km2_d2 hn hn0_0 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_369) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_362) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_362)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_450) (fg_km2_d2 hn hn0_0 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_419) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_362) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_362)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_436) (fg_km2_d2 hn hn0_0 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_376) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_362) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_362)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_442) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_442) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_366) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_366)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_442) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_442) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_366) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_366)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_442) (fg_km1_d2 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_442) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_366) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_366)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_442) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_442) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_366) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_366)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_442) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_442) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_366) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_366)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_442) (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_442) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_366) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_366)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_442) (fg_km1_d2 hn hn1_10 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_442) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_366) (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_366)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_442) (fg_km1_d2 hn hn1_11 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_442) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_366) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_366)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_443) (fg_km2_d2 hn hn0_2 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_372) (fg_km2_d2 hn hn1_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_443) (fg_km2_d2 hn hn1_2 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_372)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_438) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_438) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_87) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_87)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_438) (fg_km1_d2 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_438) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_87) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_87)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_432) (fg_km2_d2 hn hn0_2 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_377) (fg_km2_d2 hn hn1_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_432) (fg_km2_d2 hn hn1_2 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_377)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_438) (fg_km2_d2 hn hn0_2 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_369) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_87) (fg_km2_d2 hn hn1_2 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_369)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_438) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_438) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_87) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_87)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_436) (fg_km2_d2 hn hn0_2 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_376) (fg_km2_d2 hn hn1_2 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_436) (fg_km2_d2 hn hn1_2 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_376)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_443) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_443) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_372) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_372)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_443) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_443) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_372) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_372)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_443) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_443) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_372) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_372)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_443) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_443) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_372) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_372)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_443) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_443) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_372) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_372)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_443) (fg_km1_d2 hn hn1_11 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_443) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_372) (fg_km1_d2 hn hn1_11 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_372)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_410) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_410) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_398) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_398)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_432) (fg_km2_d2 hn hn0_5 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_377) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_432) (fg_km2_d2 hn hn1_5 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_377)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_410) (fg_km2_d2 hn hn0_5 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_369) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_398) (fg_km2_d2 hn hn1_5 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_369)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_410) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_410) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_398) (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_398)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_436) (fg_km2_d2 hn hn0_5 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_376) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_436) (fg_km2_d2 hn hn1_5 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_376)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_432) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_377) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_432) (fg_km2_d2 hn hn1_6 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_377)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_420) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_369) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_389) (fg_km2_d2 hn hn1_6 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_369)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_420) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_420) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_389) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_389)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_436) (fg_km2_d2 hn hn0_6 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_376) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_436) (fg_km2_d2 hn hn1_6 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_376)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_432) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_432) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_377) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_377)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_432) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_432) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_377) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_377)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_432) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_432) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_377) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_377)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_450) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_419) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_369) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_369)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_436) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_376) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_436) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_376)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_436) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_376) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_436) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_376)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_Grid3x3_452 : FcLB (evalCNF [[11], [0, 1], [3, 5], [6, 10], [0, 2, 3], [1, 5, 6]]) 10 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_230

theorem s_COVER_Grid3x3_453 : FcLB (evalCNF [[0, 1], [3, 5], [6, 10], [10, 11], [0, 2, 3], [1, 5, 6]]) 10 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_230

theorem s_COVER_Grid3x3_454 : FcLB (evalCNF [[0, 1], [3, 5], [6, 10], [9, 11], [10, 11], [0, 2, 3], [1, 5, 6]]) 12 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Grid3x3_452 s_COVER_Grid3x3_453

theorem s_COVER_Grid3x3_455 : FcLB (evalCNF [[11], [0, 1], [3, 5], [6, 10], [1, 5, 6]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_229

theorem s_COVER_Grid3x3_456 : FcLB (evalCNF [[0, 1], [3, 5], [6, 10], [10, 11], [1, 5, 6]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_229

theorem s_COVER_Grid3x3_457 : FcLB (evalCNF [[0, 1], [3, 5], [6, 10], [9, 11], [10, 11], [1, 5, 6]]) 10 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Grid3x3_455 s_COVER_Grid3x3_456

theorem s_COVER_Grid3x3_458 : FcLB (evalCNF [[0, 1], [3, 5], [4, 9], [6, 10], [9, 11], [10, 11], [1, 5, 6]]) 11 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_457

theorem s_COVER_Grid3x3_459 : FcLB (evalCNF [[0, 1], [1, 5], [3, 5]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Grid3x3_460 : FcLB (evalCNF [[2], [0, 1], [1, 5], [3, 5]]) 5 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_459

theorem s_COVER_Grid3x3_461 : FcLB (evalCNF [[0, 1], [1, 5], [3, 5], [0, 2, 3]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Grid3x3_462 : FcLB (evalCNF [[0, 1], [1, 5], [2, 4], [3, 5], [0, 2, 3]]) 7 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Grid3x3_460 s_COVER_Grid3x3_461

theorem s_COVER_Grid3x3_463 : FcLB (evalCNF [[0, 1], [2, 4], [0, 2, 3]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Grid3x3_464 : FcLB (evalCNF [[0, 1], [3, 5], [0, 2, 3]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Grid3x3_465 : FcLB (evalCNF [[0], [2, 4]]) 2 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_96

theorem s_COVER_Grid3x3_466 : FcLB (evalCNF [[0, 1], [2, 4]]) 3 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_465

theorem s_COVER_Grid3x3_467 : FcLB (evalCNF [[3], [0, 1], [2, 4]]) 4 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_466

theorem s_COVER_Grid3x3_468 : FcLB (evalCNF [[0], [3, 5]]) 2 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_190

theorem s_COVER_Grid3x3_469 : FcLB (evalCNF [[0, 1], [3, 5]]) 3 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_468

theorem s_COVER_Grid3x3_470 : FcLB (evalCNF [[2], [0, 1], [3, 5]]) 4 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_469

theorem s_COVER_Grid3x3_471 : FcLB (evalCNF [[2], [0, 1]]) 2 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_186

theorem s_COVER_Grid3x3_472 : FcLB (evalCNF [[2], [3], [0, 1]]) 3 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_471

theorem s_COVER_Grid3x3_473 : FcLB (evalCNF [[0, 1], [2, 4], [3, 5], [0, 2, 3]]) 7 :=
  cnf_f1_pair_cc (v1 := 5) (v2 := 4) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Grid3x3_463 s_COVER_Grid3x3_464 s_COVER_Grid3x3_467 s_COVER_Grid3x3_470 s_COVER_Grid3x3_472

theorem s_COVER_Grid3x3_474 : FcLB (evalCNF [[0, 1], [2, 4], [3, 5], [0, 2, 3], [1, 5, 6]]) 9 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Grid3x3_462 s_COVER_Grid3x3_473

theorem s_COVER_Grid3x3_475 : FcLB (evalCNF [[9], [0, 1], [2, 4], [3, 5], [0, 2, 3], [1, 5, 6]]) 10 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_474

theorem s_COVER_Grid3x3_476 : FcLB (evalCNF [[0, 1], [2, 4], [3, 5], [4, 9], [0, 2, 3], [1, 5, 6]]) 10 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_474

theorem s_COVER_Grid3x3_477 : FcLB (evalCNF [[0, 1], [2, 4], [3, 5], [4, 9], [9, 11], [0, 2, 3], [1, 5, 6]]) 12 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Grid3x3_475 s_COVER_Grid3x3_476

theorem s_COVER_Grid3x3_478 : FcLB (evalCNF [[9], [0, 1], [2, 4], [3, 5], [0, 2, 3]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_473

theorem s_COVER_Grid3x3_479 : FcLB (evalCNF [[0, 1], [2, 4], [3, 5], [4, 9], [0, 2, 3]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_473

theorem s_COVER_Grid3x3_480 : FcLB (evalCNF [[0, 1], [2, 4], [3, 5], [4, 9], [9, 11], [0, 2, 3]]) 10 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Grid3x3_478 s_COVER_Grid3x3_479

theorem s_COVER_Grid3x3_481 : FcLB (evalCNF [[0, 1], [2, 4], [3, 5], [4, 9], [9, 11], [10, 11], [0, 2, 3]]) 11 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_480

theorem s_COVER_Grid3x3_482 : FcLB (evalCNF [[0, 1], [2, 4], [4, 9], [6, 10], [9, 11], [10, 11], [0, 2, 3]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_431

theorem s_COVER_Grid3x3_483 : FcLB (evalCNF [[3, 5], [5, 6], [6, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Grid3x3_484 : FcLB (evalCNF [[11], [3, 5], [5, 6], [6, 10]]) 5 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_483

theorem s_COVER_Grid3x3_485 : FcLB (evalCNF [[3, 5], [5, 6], [6, 10], [10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Grid3x3_486 : FcLB (evalCNF [[3, 5], [5, 6], [6, 10], [9, 11], [10, 11]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Grid3x3_484 s_COVER_Grid3x3_485

theorem s_COVER_Grid3x3_487 : FcLB (evalCNF [[4], [3, 5], [5, 6], [6, 10], [9, 11], [10, 11]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_486

theorem s_COVER_Grid3x3_488 : FcLB (evalCNF [[4, 9], [5, 6], [6, 10], [9, 11], [10, 11]]) 7 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Grid3x3_273 s_COVER_Grid3x3_274

theorem s_COVER_Grid3x3_489 : FcLB (evalCNF [[3, 5], [4, 9], [5, 6], [6, 10], [9, 11], [10, 11]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_488

theorem s_COVER_Grid3x3_490 : FcLB (evalCNF [[2, 4], [3, 5], [4, 9], [5, 6], [6, 10], [9, 11], [10, 11]]) 10 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Grid3x3_487 s_COVER_Grid3x3_489

theorem s_COVER_Grid3x3_491 : FcLB (evalCNF [[2, 4], [3, 5], [4, 9], [6, 10], [9, 11], [10, 11], [1, 5, 6]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_490

theorem s_COVER_Grid3x3_492 : FcLB (evalCNF [[0, 1], [2, 4], [4, 9], [6, 10], [9, 11], [10, 11], [1, 5, 6]]) 11 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_277

theorem s_COVER_Grid3x3_493 : FcLB (evalCNF [[10], [0, 1], [2, 4], [3, 5], [0, 2, 3], [1, 5, 6]]) 10 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_108

theorem s_COVER_Grid3x3_494 : FcLB (evalCNF [[0, 1], [2, 4], [3, 5], [6, 10], [0, 2, 3], [1, 5, 6]]) 10 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_474

theorem s_COVER_Grid3x3_495 : FcLB (evalCNF [[0, 1], [2, 4], [3, 5], [6, 10], [10, 11], [0, 2, 3], [1, 5, 6]]) 12 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Grid3x3_493 s_COVER_Grid3x3_494

theorem s_COVER_Grid3x3_496 : FcLB (evalCNF [[5], [0, 1], [0, 2], [2, 4], [4, 9], [6, 10], [9, 11], [10, 11]]) 11 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_397

theorem s_COVER_Grid3x3_497 : FcLB (evalCNF [[2, 3], [2, 4], [3, 5]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Grid3x3_498 : FcLB (evalCNF [[9], [2, 3], [2, 4], [3, 5]]) 5 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_497

theorem s_COVER_Grid3x3_499 : FcLB (evalCNF [[2, 3], [2, 4], [3, 5], [4, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

end FcKernel.Certs
