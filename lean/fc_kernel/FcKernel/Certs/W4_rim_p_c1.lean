import FcKernel.CertHelpers
import FcKernel.Certs.W4_rim_p_c0

namespace FcKernel.Certs

theorem s_W4_rim_p_250 : FcLB (evalCNF [[1, 9]]) 1 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_249

theorem s_W4_rim_p_251 : FcLB (evalCNF [[6], [1, 9]]) 2 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_250

theorem s_W4_rim_p_252 : FcLB (evalCNF [[1, 9], [6, 8]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_251

theorem s_W4_rim_p_253 : FcLB (evalCNF [[10], [1, 9], [6, 8]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_252

theorem s_W4_rim_p_254 : FcLB (evalCNF [[6]]) 0 :=
  cnf_triv [[6]]

theorem s_W4_rim_p_255 : FcLB (evalCNF [[6, 8]]) 1 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_254

theorem s_W4_rim_p_256 : FcLB (evalCNF [[10], [6, 8]]) 2 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_255

theorem s_W4_rim_p_257 : FcLB (evalCNF [[9], [10], [6, 8]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_256

theorem s_W4_rim_p_258 : FcLB (evalCNF [[1, 9], [3, 10], [6, 8], [6, 9, 10]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 3) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_W4_rim_p_242 s_W4_rim_p_243 s_W4_rim_p_248 s_W4_rim_p_253 s_W4_rim_p_257

theorem s_W4_rim_p_259 : FcLB (evalCNF [[1, 9], [3, 10], [4, 8], [6, 8], [6, 9, 10]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_258

theorem s_W4_rim_p_260 : FcLB (evalCNF [[4, 8], [6, 9], [6, 7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_rim_p_261 : FcLB (evalCNF [[3, 7], [6, 9], [6, 7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_rim_p_262 : FcLB (evalCNF [[4], [6, 9]]) 2 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_37

theorem s_W4_rim_p_263 : FcLB (evalCNF [[4, 8], [6, 9]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_262

theorem s_W4_rim_p_264 : FcLB (evalCNF [[7], [4, 8], [6, 9]]) 4 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_263

theorem s_W4_rim_p_265 : FcLB (evalCNF [[3], [6, 9]]) 2 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_37

theorem s_W4_rim_p_266 : FcLB (evalCNF [[3, 7], [6, 9]]) 3 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_265

theorem s_W4_rim_p_267 : FcLB (evalCNF [[8], [3, 7], [6, 9]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_266

theorem s_W4_rim_p_268 : FcLB (evalCNF [[8], [6, 9]]) 2 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_37

theorem s_W4_rim_p_269 : FcLB (evalCNF [[7], [8], [6, 9]]) 3 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_268

theorem s_W4_rim_p_270 : FcLB (evalCNF [[3, 7], [4, 8], [6, 9], [6, 7, 8]]) 7 :=
  cnf_f1_pair_cc (v1 := 3) (v2 := 4) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_W4_rim_p_260 s_W4_rim_p_261 s_W4_rim_p_264 s_W4_rim_p_267 s_W4_rim_p_269

theorem s_W4_rim_p_271 : FcLB (evalCNF [[1, 9], [3, 7], [4, 8], [6, 9], [6, 7, 8]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_270

theorem s_W4_rim_p_272 : FcLB (evalCNF [[1, 9], [3, 10], [6, 9, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_rim_p_273 : FcLB (evalCNF [[1, 9], [3, 7, 10], [6, 9, 10]]) 6 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_272

theorem s_W4_rim_p_274 : FcLB (evalCNF [[8], [1, 9], [3, 7, 10], [6, 9, 10]]) 7 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_273

theorem s_W4_rim_p_275 : FcLB (evalCNF [[3, 7, 10], [6, 7, 8], [6, 9, 10]]) 7 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_233

theorem s_W4_rim_p_276 : FcLB (evalCNF [[1, 9], [3, 7, 10], [6, 7, 8], [6, 9, 10]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_275

theorem s_W4_rim_p_277 : FcLB (evalCNF [[4], [1, 9], [6, 7], [3, 7, 10], [6, 9, 10]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_150

theorem s_W4_rim_p_278 : FcLB (evalCNF [[4, 8], [7, 8], [7, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_rim_p_279 : FcLB (evalCNF [[9], [4, 8], [7, 8], [7, 10]]) 5 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_278

theorem s_W4_rim_p_280 : FcLB (evalCNF [[4, 8], [7, 8], [7, 10], [9, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_rim_p_281 : FcLB (evalCNF [[1, 9], [4, 8], [7, 8], [7, 10], [9, 10]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W4_rim_p_279 s_W4_rim_p_280

theorem s_W4_rim_p_282 : FcLB (evalCNF [[1, 9], [4, 8], [7, 8], [9, 10], [3, 7, 10]]) 8 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_281

theorem s_W4_rim_p_283 : FcLB (evalCNF [[1, 9], [4, 8], [3, 7, 10], [6, 7, 8], [6, 9, 10]]) 10 :=
  have hn : isNormCNF [[1, 9], [4, 8], [3, 7, 10], [6, 7, 8], [6, 9, 10]] = true := rfl
  have hr0_1 : restrictCNF [[1, 9], [4, 8], [3, 7, 10], [6, 7, 8], [6, 9, 10]] 1 false = [[9], [4, 8], [3, 7, 10], [6, 7, 8]] := rfl
  have hn0_1 : isNormCNF [[9], [4, 8], [3, 7, 10], [6, 7, 8]] = true := rfl
  have hr1_1 : restrictCNF [[1, 9], [4, 8], [3, 7, 10], [6, 7, 8], [6, 9, 10]] 1 true = [[4, 8], [3, 7, 10], [6, 7, 8], [6, 9, 10]] := rfl
  have hr0_3 : restrictCNF [[1, 9], [4, 8], [3, 7, 10], [6, 7, 8], [6, 9, 10]] 3 false = [[1, 9], [4, 8], [7, 10], [6, 7, 8], [6, 9, 10]] := rfl
  have hn0_3 : isNormCNF [[1, 9], [4, 8], [7, 10], [6, 7, 8], [6, 9, 10]] = true := rfl
  have hr1_3 : restrictCNF [[1, 9], [4, 8], [3, 7, 10], [6, 7, 8], [6, 9, 10]] 3 true = [[1, 9], [4, 8], [6, 7, 8], [6, 9, 10]] := rfl
  have hn1_3 : isNormCNF [[1, 9], [4, 8], [6, 7, 8], [6, 9, 10]] = true := rfl
  have hr0_4 : restrictCNF [[1, 9], [4, 8], [3, 7, 10], [6, 7, 8], [6, 9, 10]] 4 false = [[8], [1, 9], [3, 7, 10], [6, 9, 10]] := rfl
  have hn0_4 : isNormCNF [[8], [1, 9], [3, 7, 10], [6, 9, 10]] = true := rfl
  have hr1_4 : restrictCNF [[1, 9], [4, 8], [3, 7, 10], [6, 7, 8], [6, 9, 10]] 4 true = [[1, 9], [3, 7, 10], [6, 7, 8], [6, 9, 10]] := rfl
  have hn1_4 : isNormCNF [[1, 9], [3, 7, 10], [6, 7, 8], [6, 9, 10]] = true := rfl
  have hr0_6 : restrictCNF [[1, 9], [4, 8], [3, 7, 10], [6, 7, 8], [6, 9, 10]] 6 false = [[1, 9], [4, 8], [7, 8], [9, 10], [3, 7, 10]] := rfl
  have hn0_6 : isNormCNF [[1, 9], [4, 8], [7, 8], [9, 10], [3, 7, 10]] = true := rfl
  have hr1_6 : restrictCNF [[1, 9], [4, 8], [3, 7, 10], [6, 7, 8], [6, 9, 10]] 6 true = [[1, 9], [4, 8], [3, 7, 10]] := rfl
  have hn1_6 : isNormCNF [[1, 9], [4, 8], [3, 7, 10]] = true := rfl
  have hr0_7 : restrictCNF [[1, 9], [4, 8], [3, 7, 10], [6, 7, 8], [6, 9, 10]] 7 false = [[1, 9], [3, 10], [4, 8], [6, 8], [6, 9, 10]] := rfl
  have hn0_7 : isNormCNF [[1, 9], [3, 10], [4, 8], [6, 8], [6, 9, 10]] = true := rfl
  have hr1_7 : restrictCNF [[1, 9], [4, 8], [3, 7, 10], [6, 7, 8], [6, 9, 10]] 7 true = [[1, 9], [4, 8], [6, 9, 10]] := rfl
  have hn1_7 : isNormCNF [[1, 9], [4, 8], [6, 9, 10]] = true := rfl
  have hr0_8 : restrictCNF [[1, 9], [4, 8], [3, 7, 10], [6, 7, 8], [6, 9, 10]] 8 false = [[4], [1, 9], [6, 7], [3, 7, 10], [6, 9, 10]] := rfl
  have hn0_8 : isNormCNF [[4], [1, 9], [6, 7], [3, 7, 10], [6, 9, 10]] = true := rfl
  have hr1_8 : restrictCNF [[1, 9], [4, 8], [3, 7, 10], [6, 7, 8], [6, 9, 10]] 8 true = [[1, 9], [3, 7, 10], [6, 9, 10]] := rfl
  have hn1_8 : isNormCNF [[1, 9], [3, 7, 10], [6, 9, 10]] = true := rfl
  have hr0_9 : restrictCNF [[1, 9], [4, 8], [3, 7, 10], [6, 7, 8], [6, 9, 10]] 9 false = [[1], [4, 8], [6, 10], [3, 7, 10], [6, 7, 8]] := rfl
  have hn0_9 : isNormCNF [[1], [4, 8], [6, 10], [3, 7, 10], [6, 7, 8]] = true := rfl
  have hr1_9 : restrictCNF [[1, 9], [4, 8], [3, 7, 10], [6, 7, 8], [6, 9, 10]] 9 true = [[4, 8], [3, 7, 10], [6, 7, 8]] := rfl
  have hn1_9 : isNormCNF [[4, 8], [3, 7, 10], [6, 7, 8]] = true := rfl
  have hr0_10 : restrictCNF [[1, 9], [4, 8], [3, 7, 10], [6, 7, 8], [6, 9, 10]] 10 false = [[1, 9], [3, 7], [4, 8], [6, 9], [6, 7, 8]] := rfl
  have hn0_10 : isNormCNF [[1, 9], [3, 7], [4, 8], [6, 9], [6, 7, 8]] = true := rfl
  have hr1_10 : restrictCNF [[1, 9], [4, 8], [3, 7, 10], [6, 7, 8], [6, 9, 10]] 10 true = [[1, 9], [4, 8], [6, 7, 8]] := rfl
  have hn1_10 : isNormCNF [[1, 9], [4, 8], [6, 7, 8]] = true := rfl
  cnf_first_gate (vs := [1, 3, 4, 6, 7, 8, 9, 10]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_W4_rim_p_232) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_W4_rim_p_232) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_W4_rim_p_235) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_W4_rim_p_235)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_W4_rim_p_232) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_W4_rim_p_232) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_W4_rim_p_235) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_W4_rim_p_235)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_W4_rim_p_232) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_W4_rim_p_232) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_W4_rim_p_235) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_W4_rim_p_235)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_W4_rim_p_232) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_W4_rim_p_232) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_W4_rim_p_235) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_W4_rim_p_235)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_232) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_232) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_235) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_235)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_232) (fg_km4 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_239) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_235) (fg_km1_d1 hn hr1_1 rfl (le_of_ble rfl) s_W4_rim_p_235)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_232) (fg_km1_d2 hn hn1_10 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_232) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_235) (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_235)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_W4_rim_p_240) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_W4_rim_p_240) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_W4_rim_p_241) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_W4_rim_p_241)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_W4_rim_p_240) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_W4_rim_p_240) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_W4_rim_p_241) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_W4_rim_p_241)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_W4_rim_p_240) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_W4_rim_p_240) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_W4_rim_p_241) (fg_km4 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_W4_rim_p_259)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_240) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_240) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_241) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_241)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_240) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_240) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_241) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_241)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_240) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_W4_rim_p_240) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_241) (fg_km4 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_271)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_W4_rim_p_274) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_W4_rim_p_274) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_W4_rim_p_276) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_W4_rim_p_276)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_W4_rim_p_274) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_W4_rim_p_274) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_W4_rim_p_276) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_W4_rim_p_276)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_274) (fg_km4 hn hn0_4 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_277) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_276) (fg_km1_d1 hn hr1_4 rfl (le_of_ble rfl) s_W4_rim_p_276)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_274) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_274) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_276) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_276)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_274) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_274) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_276) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_276)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_W4_rim_p_282) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_W4_rim_p_282) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_W4_rim_p_259) (fg_km3 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_W4_rim_p_282)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_282) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_282) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_277) (fg_km3 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_282)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_282) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_282) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_239) (fg_km3 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_282)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_282) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_282) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_271) (fg_km3 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_282)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_259) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_259) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_277) (fg_km3 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_259)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_259) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_259) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_239) (fg_km3 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_259)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_259) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_259) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_271) (fg_km3 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_259)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_277) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_277) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_239) (fg_km3 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_277)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_277) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_277) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_271) (fg_km3 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_277)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_239) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_239) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_271) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_239)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_W4_rim_p_284 : FcLB (evalCNF [[1, 9], [4, 8], [3, 7, 10], [6, 9, 10], [0, 6, 7, 8]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_283

theorem s_W4_rim_p_285 : FcLB (evalCNF [[1, 9], [4, 8, 11], [6, 9, 10], [0, 6, 7, 8], [3, 7, 10, 11]]) 13 :=
  have hn : isNormCNF [[1, 9], [4, 8, 11], [6, 9, 10], [0, 6, 7, 8], [3, 7, 10, 11]] = true := rfl
  have hr0_0 : restrictCNF [[1, 9], [4, 8, 11], [6, 9, 10], [0, 6, 7, 8], [3, 7, 10, 11]] 0 false = [[1, 9], [4, 8, 11], [6, 7, 8], [6, 9, 10], [3, 7, 10, 11]] := rfl
  have hr1_0 : restrictCNF [[1, 9], [4, 8, 11], [6, 9, 10], [0, 6, 7, 8], [3, 7, 10, 11]] 0 true = [[1, 9], [4, 8, 11], [6, 9, 10], [3, 7, 10, 11]] := rfl
  have hn1_0 : isNormCNF [[1, 9], [4, 8, 11], [6, 9, 10], [3, 7, 10, 11]] = true := rfl
  have hr0_1 : restrictCNF [[1, 9], [4, 8, 11], [6, 9, 10], [0, 6, 7, 8], [3, 7, 10, 11]] 1 false = [[9], [4, 8, 11], [0, 6, 7, 8], [3, 7, 10, 11]] := rfl
  have hn0_1 : isNormCNF [[9], [4, 8, 11], [0, 6, 7, 8], [3, 7, 10, 11]] = true := rfl
  have hr1_1 : restrictCNF [[1, 9], [4, 8, 11], [6, 9, 10], [0, 6, 7, 8], [3, 7, 10, 11]] 1 true = [[4, 8, 11], [6, 9, 10], [0, 6, 7, 8], [3, 7, 10, 11]] := rfl
  have hn1_1 : isNormCNF [[4, 8, 11], [6, 9, 10], [0, 6, 7, 8], [3, 7, 10, 11]] = true := rfl
  have hr0_3 : restrictCNF [[1, 9], [4, 8, 11], [6, 9, 10], [0, 6, 7, 8], [3, 7, 10, 11]] 3 false = [[1, 9], [4, 8, 11], [6, 9, 10], [7, 10, 11], [0, 6, 7, 8]] := rfl
  have hn0_3 : isNormCNF [[1, 9], [4, 8, 11], [6, 9, 10], [7, 10, 11], [0, 6, 7, 8]] = true := rfl
  have hr1_3 : restrictCNF [[1, 9], [4, 8, 11], [6, 9, 10], [0, 6, 7, 8], [3, 7, 10, 11]] 3 true = [[1, 9], [4, 8, 11], [6, 9, 10], [0, 6, 7, 8]] := rfl
  have hn1_3 : isNormCNF [[1, 9], [4, 8, 11], [6, 9, 10], [0, 6, 7, 8]] = true := rfl
  have hr0_4 : restrictCNF [[1, 9], [4, 8, 11], [6, 9, 10], [0, 6, 7, 8], [3, 7, 10, 11]] 4 false = [[1, 9], [8, 11], [6, 9, 10], [0, 6, 7, 8], [3, 7, 10, 11]] := rfl
  have hn0_4 : isNormCNF [[1, 9], [8, 11], [6, 9, 10], [0, 6, 7, 8], [3, 7, 10, 11]] = true := rfl
  have hr1_4 : restrictCNF [[1, 9], [4, 8, 11], [6, 9, 10], [0, 6, 7, 8], [3, 7, 10, 11]] 4 true = [[1, 9], [6, 9, 10], [0, 6, 7, 8], [3, 7, 10, 11]] := rfl
  have hn1_4 : isNormCNF [[1, 9], [6, 9, 10], [0, 6, 7, 8], [3, 7, 10, 11]] = true := rfl
  have hr0_6 : restrictCNF [[1, 9], [4, 8, 11], [6, 9, 10], [0, 6, 7, 8], [3, 7, 10, 11]] 6 false = [[1, 9], [9, 10], [0, 7, 8], [4, 8, 11], [3, 7, 10, 11]] := rfl
  have hn0_6 : isNormCNF [[1, 9], [9, 10], [0, 7, 8], [4, 8, 11], [3, 7, 10, 11]] = true := rfl
  have hr1_6 : restrictCNF [[1, 9], [4, 8, 11], [6, 9, 10], [0, 6, 7, 8], [3, 7, 10, 11]] 6 true = [[1, 9], [4, 8, 11], [3, 7, 10, 11]] := rfl
  have hn1_6 : isNormCNF [[1, 9], [4, 8, 11], [3, 7, 10, 11]] = true := rfl
  have hr0_7 : restrictCNF [[1, 9], [4, 8, 11], [6, 9, 10], [0, 6, 7, 8], [3, 7, 10, 11]] 7 false = [[1, 9], [0, 6, 8], [3, 10, 11], [4, 8, 11], [6, 9, 10]] := rfl
  have hn0_7 : isNormCNF [[1, 9], [0, 6, 8], [3, 10, 11], [4, 8, 11], [6, 9, 10]] = true := rfl
  have hr1_7 : restrictCNF [[1, 9], [4, 8, 11], [6, 9, 10], [0, 6, 7, 8], [3, 7, 10, 11]] 7 true = [[1, 9], [4, 8, 11], [6, 9, 10]] := rfl
  have hn1_7 : isNormCNF [[1, 9], [4, 8, 11], [6, 9, 10]] = true := rfl
  have hr0_8 : restrictCNF [[1, 9], [4, 8, 11], [6, 9, 10], [0, 6, 7, 8], [3, 7, 10, 11]] 8 false = [[1, 9], [4, 11], [0, 6, 7], [6, 9, 10], [3, 7, 10, 11]] := rfl
  have hn0_8 : isNormCNF [[1, 9], [4, 11], [0, 6, 7], [6, 9, 10], [3, 7, 10, 11]] = true := rfl
  have hr1_8 : restrictCNF [[1, 9], [4, 8, 11], [6, 9, 10], [0, 6, 7, 8], [3, 7, 10, 11]] 8 true = [[1, 9], [6, 9, 10], [3, 7, 10, 11]] := rfl
  have hn1_8 : isNormCNF [[1, 9], [6, 9, 10], [3, 7, 10, 11]] = true := rfl
  have hr0_9 : restrictCNF [[1, 9], [4, 8, 11], [6, 9, 10], [0, 6, 7, 8], [3, 7, 10, 11]] 9 false = [[1], [6, 10], [4, 8, 11], [0, 6, 7, 8], [3, 7, 10, 11]] := rfl
  have hn0_9 : isNormCNF [[1], [6, 10], [4, 8, 11], [0, 6, 7, 8], [3, 7, 10, 11]] = true := rfl
  have hr1_9 : restrictCNF [[1, 9], [4, 8, 11], [6, 9, 10], [0, 6, 7, 8], [3, 7, 10, 11]] 9 true = [[4, 8, 11], [0, 6, 7, 8], [3, 7, 10, 11]] := rfl
  have hn1_9 : isNormCNF [[4, 8, 11], [0, 6, 7, 8], [3, 7, 10, 11]] = true := rfl
  have hr0_10 : restrictCNF [[1, 9], [4, 8, 11], [6, 9, 10], [0, 6, 7, 8], [3, 7, 10, 11]] 10 false = [[1, 9], [6, 9], [3, 7, 11], [4, 8, 11], [0, 6, 7, 8]] := rfl
  have hn0_10 : isNormCNF [[1, 9], [6, 9], [3, 7, 11], [4, 8, 11], [0, 6, 7, 8]] = true := rfl
  have hr1_10 : restrictCNF [[1, 9], [4, 8, 11], [6, 9, 10], [0, 6, 7, 8], [3, 7, 10, 11]] 10 true = [[1, 9], [4, 8, 11], [0, 6, 7, 8]] := rfl
  have hn1_10 : isNormCNF [[1, 9], [4, 8, 11], [0, 6, 7, 8]] = true := rfl
  have hr0_11 : restrictCNF [[1, 9], [4, 8, 11], [6, 9, 10], [0, 6, 7, 8], [3, 7, 10, 11]] 11 false = [[1, 9], [4, 8], [3, 7, 10], [6, 9, 10], [0, 6, 7, 8]] := rfl
  have hn0_11 : isNormCNF [[1, 9], [4, 8], [3, 7, 10], [6, 9, 10], [0, 6, 7, 8]] = true := rfl
  have hr1_11 : restrictCNF [[1, 9], [4, 8, 11], [6, 9, 10], [0, 6, 7, 8], [3, 7, 10, 11]] 11 true = [[1, 9], [6, 9, 10], [0, 6, 7, 8]] := rfl
  have hn1_11 : isNormCNF [[1, 9], [6, 9, 10], [0, 6, 7, 8]] = true := rfl
  cnf_first_gate (vs := [0, 1, 3, 4, 6, 7, 8, 9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_W4_rim_p_135) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_W4_rim_p_135) (fg_km2_d2 hn hn1_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_W4_rim_p_141) (fg_km2_d2 hn hn1_0 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_W4_rim_p_142)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_W4_rim_p_135) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_W4_rim_p_135) (fg_km2_d2 hn hn1_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_W4_rim_p_144) (fg_km3 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_W4_rim_p_135)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_W4_rim_p_135) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_W4_rim_p_135) (fg_km2_d2 hn hn1_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_W4_rim_p_147) (fg_km2_d2 hn hn1_0 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_W4_rim_p_153)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_W4_rim_p_135) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_W4_rim_p_135) (fg_km2_d2 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_W4_rim_p_159) (fg_km4 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_W4_rim_p_159)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_W4_rim_p_135) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_W4_rim_p_135) (fg_km2_d2 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_W4_rim_p_176) (fg_km4 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_W4_rim_p_176)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_135) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_W4_rim_p_135) (fg_km2_d2 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_221) (fg_km4 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_221)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_135) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_135) (fg_km2_d2 hn hn1_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_223) (fg_km3 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_135)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_135) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_135) (fg_km2_d2 hn hn1_0 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_229) (fg_km3 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_135)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_135) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_135) (fg_km2_d2 hn hn1_0 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_284) (fg_km3 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_135)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_W4_rim_p_141) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_W4_rim_p_141) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_W4_rim_p_142) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_W4_rim_p_142)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_W4_rim_p_141) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_W4_rim_p_141) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_W4_rim_p_142) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_W4_rim_p_142)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_W4_rim_p_141) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_W4_rim_p_141) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_W4_rim_p_142) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_W4_rim_p_142)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_W4_rim_p_141) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_W4_rim_p_141) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_W4_rim_p_142) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_W4_rim_p_142)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_141) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_141) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_142) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_142)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_141) (fg_km4 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_223) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_142) (fg_km1_d1 hn hr1_1 rfl (le_of_ble rfl) s_W4_rim_p_142)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_141) (fg_km1_d2 hn hn1_10 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_141) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_142) (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_142)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_141) (fg_km1_d2 hn hn1_11 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_141) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_142) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_142)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_W4_rim_p_144) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_W4_rim_p_144) (fg_km2_d2 hn hn1_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_W4_rim_p_147) (fg_km2_d2 hn hn1_3 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_W4_rim_p_153)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_W4_rim_p_144) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_W4_rim_p_144) (fg_km2_d2 hn hn1_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_W4_rim_p_159) (fg_km3 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_W4_rim_p_144)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_W4_rim_p_144) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_W4_rim_p_144) (fg_km2_d2 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_W4_rim_p_176) (fg_km4 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_W4_rim_p_176)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_144) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_144) (fg_km2_d2 hn hn1_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_221) (fg_km3 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_144)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_144) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_144) (fg_km2_d2 hn hn1_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_223) (fg_km3 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_144)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_144) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_W4_rim_p_144) (fg_km2_d2 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_229) (fg_km4 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_229)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_144) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_W4_rim_p_144) (fg_km2_d2 hn hn1_3 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_284) (fg_km4 hn hn1_3 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_284)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_W4_rim_p_147) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_W4_rim_p_147) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_W4_rim_p_153) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_W4_rim_p_153)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_W4_rim_p_147) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_W4_rim_p_147) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_W4_rim_p_153) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_W4_rim_p_153)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_147) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_W4_rim_p_147) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_153) (fg_km4 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_221)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_147) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_147) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_153) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_153)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_147) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_147) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_153) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_153)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_147) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_W4_rim_p_147) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_153) (fg_km4 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_284)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_W4_rim_p_159) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_W4_rim_p_159) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_W4_rim_p_176) (fg_km3 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_W4_rim_p_159)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_159) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_159) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_221) (fg_km3 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_159)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_159) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_159) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_223) (fg_km3 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_159)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_159) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_159) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_229) (fg_km3 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_159)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_159) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_159) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_284) (fg_km3 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_159)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_176) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_176) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_221) (fg_km3 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_176)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_176) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_176) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_223) (fg_km3 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_176)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_176) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_176) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_229) (fg_km3 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_176)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_176) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_176) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_284) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_176)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_221) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_221) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_223) (fg_km3 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_221)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_221) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_221) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_229) (fg_km3 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_221)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_221) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_221) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_284) (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_221)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_223) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_223) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_229) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_223)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_223) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_223) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_284) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_223)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_229) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_229) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_284) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_229)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_W4_rim_p_286 : FcLB (evalCNF [[1, 9], [4, 8, 11], [0, 6, 7, 8], [2, 6, 9, 10], [3, 7, 10, 11]]) 14 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_285

theorem s_W4_rim_p_287 : FcLB (evalCNF [[5, 9], [9, 10], [4, 8, 11], [5, 7, 8], [7, 10, 11]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_32

theorem s_W4_rim_p_288 : FcLB (evalCNF [[5, 9], [2, 9, 10], [4, 8, 11], [5, 7, 8], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_287

theorem s_W4_rim_p_289 : FcLB (evalCNF [[4, 8, 11], [5, 7, 8], [7, 10, 11]]) 7 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_48

theorem s_W4_rim_p_290 : FcLB (evalCNF [[2, 10], [4, 8, 11], [5, 7, 8], [7, 10, 11]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_289

theorem s_W4_rim_p_291 : FcLB (evalCNF [[2, 9, 10], [4, 8, 11], [5, 7, 8], [7, 10, 11]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_290

theorem s_W4_rim_p_292 : FcLB (evalCNF [[1, 9], [7, 8], [2, 9, 10], [4, 8, 11], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_157

theorem s_W4_rim_p_293 : FcLB (evalCNF [[2, 10], [4, 11], [7, 10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_rim_p_294 : FcLB (evalCNF [[2, 10], [4, 8, 11], [7, 10, 11]]) 6 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_293

theorem s_W4_rim_p_295 : FcLB (evalCNF [[5], [2, 10], [4, 8, 11], [7, 10, 11]]) 7 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_294

theorem s_W4_rim_p_296 : FcLB (evalCNF [[7, 8], [4, 8, 11], [7, 10, 11]]) 6 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_9

theorem s_W4_rim_p_297 : FcLB (evalCNF [[2, 10], [7, 8], [4, 8, 11], [7, 10, 11]]) 7 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_296

theorem s_W4_rim_p_298 : FcLB (evalCNF [[1], [2, 10], [7, 8], [4, 8, 11], [7, 10, 11]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_297

theorem s_W4_rim_p_299 : FcLB (evalCNF [[1, 5], [4, 8], [5, 7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_rim_p_300 : FcLB (evalCNF [[1, 5], [4, 8, 11], [5, 7, 8]]) 6 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_299

theorem s_W4_rim_p_301 : FcLB (evalCNF [[10], [1, 5], [4, 8, 11], [5, 7, 8]]) 7 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_300

theorem s_W4_rim_p_302 : FcLB (evalCNF [[1, 5], [4, 8, 11], [5, 7, 8], [7, 10, 11]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_289

theorem s_W4_rim_p_303 : FcLB (evalCNF [[7, 11], [4, 8, 11], [5, 7, 8]]) 6 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_52

theorem s_W4_rim_p_304 : FcLB (evalCNF [[1, 5], [7, 11], [4, 8, 11], [5, 7, 8]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_303

theorem s_W4_rim_p_305 : FcLB (evalCNF [[2], [1, 5], [7, 11], [4, 8, 11], [5, 7, 8]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_304

theorem s_W4_rim_p_306 : FcLB (evalCNF [[2, 10], [8, 11], [5, 7, 8], [7, 10, 11]]) 7 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_48

theorem s_W4_rim_p_307 : FcLB (evalCNF [[1, 5], [2, 10], [8, 11], [5, 7, 8], [7, 10, 11]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_306

theorem s_W4_rim_p_308 : FcLB (evalCNF [[1, 5], [2, 10], [5, 7, 8], [7, 10, 11]]) 7 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_rim_p_309 : FcLB (evalCNF [[4, 11], [5, 7], [7, 10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_rim_p_310 : FcLB (evalCNF [[2, 10], [5, 7], [7, 10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_rim_p_311 : FcLB (evalCNF [[5], [4, 11]]) 2 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_184

theorem s_W4_rim_p_312 : FcLB (evalCNF [[4, 11], [5, 7]]) 3 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_311

theorem s_W4_rim_p_313 : FcLB (evalCNF [[10], [4, 11], [5, 7]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_312

theorem s_W4_rim_p_314 : FcLB (evalCNF [[2]]) 0 :=
  cnf_triv [[2]]

theorem s_W4_rim_p_315 : FcLB (evalCNF [[2, 10]]) 1 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_314

theorem s_W4_rim_p_316 : FcLB (evalCNF [[5], [2, 10]]) 2 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_315

theorem s_W4_rim_p_317 : FcLB (evalCNF [[2, 10], [5, 7]]) 3 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_316

theorem s_W4_rim_p_318 : FcLB (evalCNF [[11], [2, 10], [5, 7]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_317

theorem s_W4_rim_p_319 : FcLB (evalCNF [[5]]) 0 :=
  cnf_triv [[5]]

theorem s_W4_rim_p_320 : FcLB (evalCNF [[5, 7]]) 1 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_319

theorem s_W4_rim_p_321 : FcLB (evalCNF [[11], [5, 7]]) 2 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_320

theorem s_W4_rim_p_322 : FcLB (evalCNF [[10], [11], [5, 7]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_321

theorem s_W4_rim_p_323 : FcLB (evalCNF [[2, 10], [4, 11], [5, 7], [7, 10, 11]]) 7 :=
  cnf_f1_pair_cc (v1 := 2) (v2 := 4) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_W4_rim_p_309 s_W4_rim_p_310 s_W4_rim_p_313 s_W4_rim_p_318 s_W4_rim_p_322

theorem s_W4_rim_p_324 : FcLB (evalCNF [[1, 5], [2, 10], [4, 11], [5, 7], [7, 10, 11]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_323

theorem s_W4_rim_p_325 : FcLB (evalCNF [[4, 8], [7, 10], [5, 7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_rim_p_326 : FcLB (evalCNF [[1, 5], [7, 10], [5, 7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_rim_p_327 : FcLB (evalCNF [[4], [7, 10]]) 2 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_89

theorem s_W4_rim_p_328 : FcLB (evalCNF [[4, 8], [7, 10]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_327

theorem s_W4_rim_p_329 : FcLB (evalCNF [[5], [4, 8], [7, 10]]) 4 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_328

theorem s_W4_rim_p_330 : FcLB (evalCNF [[1], [7, 10]]) 2 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_89

theorem s_W4_rim_p_331 : FcLB (evalCNF [[1, 5], [7, 10]]) 3 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_330

theorem s_W4_rim_p_332 : FcLB (evalCNF [[8], [1, 5], [7, 10]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_331

theorem s_W4_rim_p_333 : FcLB (evalCNF [[8], [7, 10]]) 2 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_89

theorem s_W4_rim_p_334 : FcLB (evalCNF [[5], [8], [7, 10]]) 3 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_333

theorem s_W4_rim_p_335 : FcLB (evalCNF [[1, 5], [4, 8], [7, 10], [5, 7, 8]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 4) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_W4_rim_p_325 s_W4_rim_p_326 s_W4_rim_p_329 s_W4_rim_p_332 s_W4_rim_p_334

theorem s_W4_rim_p_336 : FcLB (evalCNF [[1, 5], [2, 10], [4, 8], [7, 10], [5, 7, 8]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_335

theorem s_W4_rim_p_337 : FcLB (evalCNF [[2, 10], [8, 11], [10, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_rim_p_338 : FcLB (evalCNF [[5], [2, 10], [8, 11], [10, 11]]) 5 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_337

theorem s_W4_rim_p_339 : FcLB (evalCNF [[2, 10], [5, 8], [8, 11], [10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_rim_p_340 : FcLB (evalCNF [[1, 5], [2, 10], [5, 8], [8, 11], [10, 11]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W4_rim_p_338 s_W4_rim_p_339

theorem s_W4_rim_p_341 : FcLB (evalCNF [[1, 5], [2, 10], [5, 8], [10, 11], [4, 8, 11]]) 8 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_340

theorem s_W4_rim_p_342 : FcLB (evalCNF [[1, 5], [2, 10], [4, 8, 11], [5, 7, 8], [7, 10, 11]]) 10 :=
  have hn : isNormCNF [[1, 5], [2, 10], [4, 8, 11], [5, 7, 8], [7, 10, 11]] = true := rfl
  have hr0_1 : restrictCNF [[1, 5], [2, 10], [4, 8, 11], [5, 7, 8], [7, 10, 11]] 1 false = [[5], [2, 10], [4, 8, 11], [7, 10, 11]] := rfl
  have hn0_1 : isNormCNF [[5], [2, 10], [4, 8, 11], [7, 10, 11]] = true := rfl
  have hr1_1 : restrictCNF [[1, 5], [2, 10], [4, 8, 11], [5, 7, 8], [7, 10, 11]] 1 true = [[2, 10], [4, 8, 11], [5, 7, 8], [7, 10, 11]] := rfl
  have hr0_2 : restrictCNF [[1, 5], [2, 10], [4, 8, 11], [5, 7, 8], [7, 10, 11]] 2 false = [[10], [1, 5], [4, 8, 11], [5, 7, 8]] := rfl
  have hn0_2 : isNormCNF [[10], [1, 5], [4, 8, 11], [5, 7, 8]] = true := rfl
  have hr1_2 : restrictCNF [[1, 5], [2, 10], [4, 8, 11], [5, 7, 8], [7, 10, 11]] 2 true = [[1, 5], [4, 8, 11], [5, 7, 8], [7, 10, 11]] := rfl
  have hn1_2 : isNormCNF [[1, 5], [4, 8, 11], [5, 7, 8], [7, 10, 11]] = true := rfl
  have hr0_4 : restrictCNF [[1, 5], [2, 10], [4, 8, 11], [5, 7, 8], [7, 10, 11]] 4 false = [[1, 5], [2, 10], [8, 11], [5, 7, 8], [7, 10, 11]] := rfl
  have hn0_4 : isNormCNF [[1, 5], [2, 10], [8, 11], [5, 7, 8], [7, 10, 11]] = true := rfl
  have hr1_4 : restrictCNF [[1, 5], [2, 10], [4, 8, 11], [5, 7, 8], [7, 10, 11]] 4 true = [[1, 5], [2, 10], [5, 7, 8], [7, 10, 11]] := rfl
  have hn1_4 : isNormCNF [[1, 5], [2, 10], [5, 7, 8], [7, 10, 11]] = true := rfl
  have hr0_5 : restrictCNF [[1, 5], [2, 10], [4, 8, 11], [5, 7, 8], [7, 10, 11]] 5 false = [[1], [2, 10], [7, 8], [4, 8, 11], [7, 10, 11]] := rfl
  have hn0_5 : isNormCNF [[1], [2, 10], [7, 8], [4, 8, 11], [7, 10, 11]] = true := rfl
  have hr1_5 : restrictCNF [[1, 5], [2, 10], [4, 8, 11], [5, 7, 8], [7, 10, 11]] 5 true = [[2, 10], [4, 8, 11], [7, 10, 11]] := rfl
  have hn1_5 : isNormCNF [[2, 10], [4, 8, 11], [7, 10, 11]] = true := rfl
  have hr0_7 : restrictCNF [[1, 5], [2, 10], [4, 8, 11], [5, 7, 8], [7, 10, 11]] 7 false = [[1, 5], [2, 10], [5, 8], [10, 11], [4, 8, 11]] := rfl
  have hn0_7 : isNormCNF [[1, 5], [2, 10], [5, 8], [10, 11], [4, 8, 11]] = true := rfl
  have hr1_7 : restrictCNF [[1, 5], [2, 10], [4, 8, 11], [5, 7, 8], [7, 10, 11]] 7 true = [[1, 5], [2, 10], [4, 8, 11]] := rfl
  have hn1_7 : isNormCNF [[1, 5], [2, 10], [4, 8, 11]] = true := rfl
  have hr0_8 : restrictCNF [[1, 5], [2, 10], [4, 8, 11], [5, 7, 8], [7, 10, 11]] 8 false = [[1, 5], [2, 10], [4, 11], [5, 7], [7, 10, 11]] := rfl
  have hn0_8 : isNormCNF [[1, 5], [2, 10], [4, 11], [5, 7], [7, 10, 11]] = true := rfl
  have hr1_8 : restrictCNF [[1, 5], [2, 10], [4, 8, 11], [5, 7, 8], [7, 10, 11]] 8 true = [[1, 5], [2, 10], [7, 10, 11]] := rfl
  have hn1_8 : isNormCNF [[1, 5], [2, 10], [7, 10, 11]] = true := rfl
  have hr0_10 : restrictCNF [[1, 5], [2, 10], [4, 8, 11], [5, 7, 8], [7, 10, 11]] 10 false = [[2], [1, 5], [7, 11], [4, 8, 11], [5, 7, 8]] := rfl
  have hn0_10 : isNormCNF [[2], [1, 5], [7, 11], [4, 8, 11], [5, 7, 8]] = true := rfl
  have hr1_10 : restrictCNF [[1, 5], [2, 10], [4, 8, 11], [5, 7, 8], [7, 10, 11]] 10 true = [[1, 5], [4, 8, 11], [5, 7, 8]] := rfl
  have hn1_10 : isNormCNF [[1, 5], [4, 8, 11], [5, 7, 8]] = true := rfl
  have hr0_11 : restrictCNF [[1, 5], [2, 10], [4, 8, 11], [5, 7, 8], [7, 10, 11]] 11 false = [[1, 5], [2, 10], [4, 8], [7, 10], [5, 7, 8]] := rfl
  have hn0_11 : isNormCNF [[1, 5], [2, 10], [4, 8], [7, 10], [5, 7, 8]] = true := rfl
  have hr1_11 : restrictCNF [[1, 5], [2, 10], [4, 8, 11], [5, 7, 8], [7, 10, 11]] 11 true = [[1, 5], [2, 10], [5, 7, 8]] := rfl
  have hn1_11 : isNormCNF [[1, 5], [2, 10], [5, 7, 8]] = true := rfl
  cnf_first_gate (vs := [1, 2, 4, 5, 7, 8, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_W4_rim_p_295) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_W4_rim_p_295) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_W4_rim_p_290) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_W4_rim_p_290)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_W4_rim_p_295) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_W4_rim_p_295) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_W4_rim_p_290) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_W4_rim_p_290)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_W4_rim_p_295) (fg_km4 hn hn0_1 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_W4_rim_p_298) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_W4_rim_p_290) (fg_km1_d1 hn hr1_1 rfl (le_of_ble rfl) s_W4_rim_p_290)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_W4_rim_p_295) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_W4_rim_p_295) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_W4_rim_p_290) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_W4_rim_p_290)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_295) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_295) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_290) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_290)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_295) (fg_km1_d2 hn hn1_10 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_295) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_290) (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_290)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_295) (fg_km1_d2 hn hn1_11 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_295) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_290) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_290)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_W4_rim_p_301) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_W4_rim_p_301) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_W4_rim_p_302) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_W4_rim_p_302)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_W4_rim_p_301) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_W4_rim_p_301) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_W4_rim_p_302) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_W4_rim_p_302)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_W4_rim_p_301) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_W4_rim_p_301) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_W4_rim_p_302) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_W4_rim_p_302)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_301) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_301) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_302) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_302)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_301) (fg_km4 hn hn0_2 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_305) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_302) (fg_km1_d1 hn hr1_2 rfl (le_of_ble rfl) s_W4_rim_p_302)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_301) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_301) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_302) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_302)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_W4_rim_p_307) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_W4_rim_p_307) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_W4_rim_p_308) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_W4_rim_p_308)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_W4_rim_p_307) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_W4_rim_p_307) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_W4_rim_p_308) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_W4_rim_p_308)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_307) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_W4_rim_p_307) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_308) (fg_km4 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_324)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_307) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_307) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_308) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_308)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_307) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_W4_rim_p_307) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_308) (fg_km4 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_336)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_W4_rim_p_298) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_W4_rim_p_298) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_W4_rim_p_341) (fg_km3 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_W4_rim_p_298)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_298) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_298) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_324) (fg_km3 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_298)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_298) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_298) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_305) (fg_km3 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_298)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_298) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_298) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_336) (fg_km3 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_298)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_341) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_341) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_324) (fg_km3 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_341)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_341) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_341) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_305) (fg_km3 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_341)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_341) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_341) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_336) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_341)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_324) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_324) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_305) (fg_km3 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_324)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_324) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_324) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_336) (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_324)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_305) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_305) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_336) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_305)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_W4_rim_p_343 : FcLB (evalCNF [[9, 10], [1, 5, 9], [4, 8, 11], [5, 7, 8], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_287

theorem s_W4_rim_p_344 : FcLB (evalCNF [[1, 5, 9], [4, 8, 11], [5, 7, 8], [7, 10, 11]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_302

theorem s_W4_rim_p_345 : FcLB (evalCNF [[5, 9], [7, 11], [8, 11], [5, 7, 8]]) 6 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_224

theorem s_W4_rim_p_346 : FcLB (evalCNF [[2, 9], [5, 9], [7, 11], [8, 11], [5, 7, 8]]) 8 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W4_rim_p_53 s_W4_rim_p_345

theorem s_W4_rim_p_347 : FcLB (evalCNF [[2, 9], [5, 9], [7, 11], [4, 8, 11], [5, 7, 8]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_346

theorem s_W4_rim_p_348 : FcLB (evalCNF [[2, 9], [7, 11], [1, 5, 9], [4, 8, 11], [5, 7, 8]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_347

theorem s_W4_rim_p_349 : FcLB (evalCNF [[5, 9], [8, 11], [2, 9, 10], [5, 7, 8], [7, 10, 11]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_32

theorem s_W4_rim_p_350 : FcLB (evalCNF [[8, 11], [1, 5, 9], [2, 9, 10], [5, 7, 8], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_349

theorem s_W4_rim_p_351 : FcLB (evalCNF [[5, 7], [5, 9], [9, 10], [7, 10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_rim_p_352 : FcLB (evalCNF [[5, 9], [7, 10], [9, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_rim_p_353 : FcLB (evalCNF [[5, 9], [9, 10], [7, 10, 11]]) 5 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_352

theorem s_W4_rim_p_354 : FcLB (evalCNF [[5, 9], [9, 10], [5, 7, 8], [7, 10, 11]]) 7 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W4_rim_p_351 s_W4_rim_p_353

theorem s_W4_rim_p_355 : FcLB (evalCNF [[5, 9], [2, 9, 10], [5, 7, 8], [7, 10, 11]]) 8 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_354

theorem s_W4_rim_p_356 : FcLB (evalCNF [[1, 5, 9], [2, 9, 10], [5, 7, 8], [7, 10, 11]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_355

theorem s_W4_rim_p_357 : FcLB (evalCNF [[5, 7], [5, 9], [9, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_rim_p_358 : FcLB (evalCNF [[11], [5, 7], [5, 9], [9, 10]]) 5 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_357

theorem s_W4_rim_p_359 : FcLB (evalCNF [[4, 11], [5, 7], [5, 9], [9, 10], [7, 10, 11]]) 7 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W4_rim_p_358 s_W4_rim_p_351

theorem s_W4_rim_p_360 : FcLB (evalCNF [[5, 7], [9, 10], [7, 10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_rim_p_361 : FcLB (evalCNF [[5], [9, 10]]) 2 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_22

theorem s_W4_rim_p_362 : FcLB (evalCNF [[5, 7], [9, 10]]) 3 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_361

theorem s_W4_rim_p_363 : FcLB (evalCNF [[11], [5, 7], [9, 10]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_362

theorem s_W4_rim_p_364 : FcLB (evalCNF [[4, 11], [5, 7], [9, 10], [7, 10, 11]]) 7 :=
  cnf_f1_pair_cc (v1 := 4) (v2 := 5) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_W4_rim_p_360 s_W4_rim_p_181 s_W4_rim_p_363 s_W4_rim_p_187 s_W4_rim_p_191

theorem s_W4_rim_p_365 : FcLB (evalCNF [[4, 11], [5, 7], [9, 10], [1, 5, 9], [7, 10, 11]]) 9 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W4_rim_p_359 s_W4_rim_p_364

theorem s_W4_rim_p_366 : FcLB (evalCNF [[4, 11], [5, 7], [1, 5, 9], [2, 9, 10], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_365

theorem s_W4_rim_p_367 : FcLB (evalCNF [[8], [5, 9], [7, 10], [9, 10]]) 5 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_352

theorem s_W4_rim_p_368 : FcLB (evalCNF [[5, 9], [7, 10], [9, 10], [5, 7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_rim_p_369 : FcLB (evalCNF [[4, 8], [5, 9], [7, 10], [9, 10], [5, 7, 8]]) 7 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W4_rim_p_367 s_W4_rim_p_368

theorem s_W4_rim_p_370 : FcLB (evalCNF [[5, 9], [7, 10], [5, 7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_rim_p_371 : FcLB (evalCNF [[8], [5, 9], [7, 10]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_117

theorem s_W4_rim_p_372 : FcLB (evalCNF [[4, 8], [5, 9], [7, 10], [5, 7, 8]]) 7 :=
  cnf_f1_pair_cc (v1 := 4) (v2 := 9) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_W4_rim_p_370 s_W4_rim_p_325 s_W4_rim_p_371 s_W4_rim_p_329 s_W4_rim_p_334

theorem s_W4_rim_p_373 : FcLB (evalCNF [[4, 8], [5, 9], [7, 10], [2, 9, 10], [5, 7, 8]]) 9 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W4_rim_p_369 s_W4_rim_p_372

theorem s_W4_rim_p_374 : FcLB (evalCNF [[4, 8], [7, 10], [1, 5, 9], [2, 9, 10], [5, 7, 8]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_373

theorem s_W4_rim_p_375 : FcLB (evalCNF [[5, 8], [5, 9], [9, 10], [10, 11], [4, 8, 11]]) 8 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_31

theorem s_W4_rim_p_376 : FcLB (evalCNF [[5, 8], [5, 9], [10, 11], [2, 9, 10], [4, 8, 11]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_375

theorem s_W4_rim_p_377 : FcLB (evalCNF [[5, 8], [10, 11], [1, 5, 9], [2, 9, 10], [4, 8, 11]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_376

theorem s_W4_rim_p_378 : FcLB (evalCNF [[1, 5, 9], [2, 9, 10], [4, 8, 11], [5, 7, 8], [7, 10, 11]]) 12 :=
  have hn : isNormCNF [[1, 5, 9], [2, 9, 10], [4, 8, 11], [5, 7, 8], [7, 10, 11]] = true := rfl
  have hr0_1 : restrictCNF [[1, 5, 9], [2, 9, 10], [4, 8, 11], [5, 7, 8], [7, 10, 11]] 1 false = [[5, 9], [2, 9, 10], [4, 8, 11], [5, 7, 8], [7, 10, 11]] := rfl
  have hr1_1 : restrictCNF [[1, 5, 9], [2, 9, 10], [4, 8, 11], [5, 7, 8], [7, 10, 11]] 1 true = [[2, 9, 10], [4, 8, 11], [5, 7, 8], [7, 10, 11]] := rfl
  have hn1_1 : isNormCNF [[2, 9, 10], [4, 8, 11], [5, 7, 8], [7, 10, 11]] = true := rfl
  have hr0_2 : restrictCNF [[1, 5, 9], [2, 9, 10], [4, 8, 11], [5, 7, 8], [7, 10, 11]] 2 false = [[9, 10], [1, 5, 9], [4, 8, 11], [5, 7, 8], [7, 10, 11]] := rfl
  have hn0_2 : isNormCNF [[9, 10], [1, 5, 9], [4, 8, 11], [5, 7, 8], [7, 10, 11]] = true := rfl
  have hr1_2 : restrictCNF [[1, 5, 9], [2, 9, 10], [4, 8, 11], [5, 7, 8], [7, 10, 11]] 2 true = [[1, 5, 9], [4, 8, 11], [5, 7, 8], [7, 10, 11]] := rfl
  have hn1_2 : isNormCNF [[1, 5, 9], [4, 8, 11], [5, 7, 8], [7, 10, 11]] = true := rfl
  have hr0_4 : restrictCNF [[1, 5, 9], [2, 9, 10], [4, 8, 11], [5, 7, 8], [7, 10, 11]] 4 false = [[8, 11], [1, 5, 9], [2, 9, 10], [5, 7, 8], [7, 10, 11]] := rfl
  have hn0_4 : isNormCNF [[8, 11], [1, 5, 9], [2, 9, 10], [5, 7, 8], [7, 10, 11]] = true := rfl
  have hr1_4 : restrictCNF [[1, 5, 9], [2, 9, 10], [4, 8, 11], [5, 7, 8], [7, 10, 11]] 4 true = [[1, 5, 9], [2, 9, 10], [5, 7, 8], [7, 10, 11]] := rfl
  have hn1_4 : isNormCNF [[1, 5, 9], [2, 9, 10], [5, 7, 8], [7, 10, 11]] = true := rfl
  have hr0_5 : restrictCNF [[1, 5, 9], [2, 9, 10], [4, 8, 11], [5, 7, 8], [7, 10, 11]] 5 false = [[1, 9], [7, 8], [2, 9, 10], [4, 8, 11], [7, 10, 11]] := rfl
  have hn0_5 : isNormCNF [[1, 9], [7, 8], [2, 9, 10], [4, 8, 11], [7, 10, 11]] = true := rfl
  have hr1_5 : restrictCNF [[1, 5, 9], [2, 9, 10], [4, 8, 11], [5, 7, 8], [7, 10, 11]] 5 true = [[2, 9, 10], [4, 8, 11], [7, 10, 11]] := rfl
  have hn1_5 : isNormCNF [[2, 9, 10], [4, 8, 11], [7, 10, 11]] = true := rfl
  have hr0_7 : restrictCNF [[1, 5, 9], [2, 9, 10], [4, 8, 11], [5, 7, 8], [7, 10, 11]] 7 false = [[5, 8], [10, 11], [1, 5, 9], [2, 9, 10], [4, 8, 11]] := rfl
  have hn0_7 : isNormCNF [[5, 8], [10, 11], [1, 5, 9], [2, 9, 10], [4, 8, 11]] = true := rfl
  have hr1_7 : restrictCNF [[1, 5, 9], [2, 9, 10], [4, 8, 11], [5, 7, 8], [7, 10, 11]] 7 true = [[1, 5, 9], [2, 9, 10], [4, 8, 11]] := rfl
  have hn1_7 : isNormCNF [[1, 5, 9], [2, 9, 10], [4, 8, 11]] = true := rfl
  have hr0_8 : restrictCNF [[1, 5, 9], [2, 9, 10], [4, 8, 11], [5, 7, 8], [7, 10, 11]] 8 false = [[4, 11], [5, 7], [1, 5, 9], [2, 9, 10], [7, 10, 11]] := rfl
  have hn0_8 : isNormCNF [[4, 11], [5, 7], [1, 5, 9], [2, 9, 10], [7, 10, 11]] = true := rfl
  have hr1_8 : restrictCNF [[1, 5, 9], [2, 9, 10], [4, 8, 11], [5, 7, 8], [7, 10, 11]] 8 true = [[1, 5, 9], [2, 9, 10], [7, 10, 11]] := rfl
  have hn1_8 : isNormCNF [[1, 5, 9], [2, 9, 10], [7, 10, 11]] = true := rfl
  have hr0_9 : restrictCNF [[1, 5, 9], [2, 9, 10], [4, 8, 11], [5, 7, 8], [7, 10, 11]] 9 false = [[1, 5], [2, 10], [4, 8, 11], [5, 7, 8], [7, 10, 11]] := rfl
  have hn0_9 : isNormCNF [[1, 5], [2, 10], [4, 8, 11], [5, 7, 8], [7, 10, 11]] = true := rfl
  have hr1_9 : restrictCNF [[1, 5, 9], [2, 9, 10], [4, 8, 11], [5, 7, 8], [7, 10, 11]] 9 true = [[4, 8, 11], [5, 7, 8], [7, 10, 11]] := rfl
  have hn1_9 : isNormCNF [[4, 8, 11], [5, 7, 8], [7, 10, 11]] = true := rfl
  have hr0_10 : restrictCNF [[1, 5, 9], [2, 9, 10], [4, 8, 11], [5, 7, 8], [7, 10, 11]] 10 false = [[2, 9], [7, 11], [1, 5, 9], [4, 8, 11], [5, 7, 8]] := rfl
  have hn0_10 : isNormCNF [[2, 9], [7, 11], [1, 5, 9], [4, 8, 11], [5, 7, 8]] = true := rfl
  have hr1_10 : restrictCNF [[1, 5, 9], [2, 9, 10], [4, 8, 11], [5, 7, 8], [7, 10, 11]] 10 true = [[1, 5, 9], [4, 8, 11], [5, 7, 8]] := rfl
  have hn1_10 : isNormCNF [[1, 5, 9], [4, 8, 11], [5, 7, 8]] = true := rfl
  have hr0_11 : restrictCNF [[1, 5, 9], [2, 9, 10], [4, 8, 11], [5, 7, 8], [7, 10, 11]] 11 false = [[4, 8], [7, 10], [1, 5, 9], [2, 9, 10], [5, 7, 8]] := rfl
  have hn0_11 : isNormCNF [[4, 8], [7, 10], [1, 5, 9], [2, 9, 10], [5, 7, 8]] = true := rfl
  have hr1_11 : restrictCNF [[1, 5, 9], [2, 9, 10], [4, 8, 11], [5, 7, 8], [7, 10, 11]] 11 true = [[1, 5, 9], [2, 9, 10], [5, 7, 8]] := rfl
  have hn1_11 : isNormCNF [[1, 5, 9], [2, 9, 10], [5, 7, 8]] = true := rfl
  cnf_first_gate (vs := [1, 2, 4, 5, 7, 8, 9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_W4_rim_p_288) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_W4_rim_p_288) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_W4_rim_p_291) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_W4_rim_p_291)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_W4_rim_p_288) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_W4_rim_p_288) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_W4_rim_p_291) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_W4_rim_p_291)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_W4_rim_p_288) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_W4_rim_p_288) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_W4_rim_p_291) (fg_km4 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_W4_rim_p_292)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_W4_rim_p_288) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_W4_rim_p_288) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_W4_rim_p_291) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_W4_rim_p_291)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_288) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_288) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_291) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_291)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_288) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_W4_rim_p_288) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_291) (fg_km4 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_342)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_288) (fg_km1_d2 hn hn1_10 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_288) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_291) (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_291)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_288) (fg_km1_d2 hn hn1_11 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_288) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_291) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_291)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_W4_rim_p_343) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_W4_rim_p_343) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_W4_rim_p_344) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_W4_rim_p_344)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_W4_rim_p_343) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_W4_rim_p_343) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_W4_rim_p_344) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_W4_rim_p_344)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_W4_rim_p_343) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_W4_rim_p_343) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_W4_rim_p_344) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_W4_rim_p_344)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_343) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_343) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_344) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_344)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_343) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_W4_rim_p_343) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_344) (fg_km4 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_342)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_343) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_W4_rim_p_343) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_344) (fg_km4 hn hn1_2 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_348)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_343) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_343) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_344) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_344)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_W4_rim_p_350) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_W4_rim_p_350) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_W4_rim_p_356) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_W4_rim_p_356)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_W4_rim_p_350) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_W4_rim_p_350) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_W4_rim_p_356) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_W4_rim_p_356)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_350) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_W4_rim_p_350) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_356) (fg_km4 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_366)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_350) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_350) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_356) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_356)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_350) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_350) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_356) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_356)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_350) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_W4_rim_p_350) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_356) (fg_km4 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_374)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_W4_rim_p_292) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_W4_rim_p_292) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_W4_rim_p_377) (fg_km3 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_W4_rim_p_292)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_292) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_292) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_366) (fg_km3 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_292)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_292) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_292) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_342) (fg_km3 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_292)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_292) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_292) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_348) (fg_km3 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_292)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_292) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_292) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_374) (fg_km3 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_292)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_377) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_377) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_366) (fg_km3 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_377)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_377) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_377) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_342) (fg_km3 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_377)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_377) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_377) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_348) (fg_km3 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_377)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_377) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_377) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_374) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_377)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_366) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_366) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_342) (fg_km3 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_366)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_366) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_366) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_348) (fg_km3 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_366)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_366) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_366) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_374) (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_366)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_342) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_342) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_348) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_342)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_342) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_342) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_374) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_342)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_348) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_348) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_374) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_348)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_W4_rim_p_379 : FcLB (evalCNF [[1, 5, 9], [2, 9, 10], [4, 8, 11], [5, 7, 8], [3, 7, 10, 11]]) 13 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_378

theorem s_W4_rim_p_380 : FcLB (evalCNF [[1, 5, 9], [2, 9, 10], [4, 8, 11], [0, 5, 7, 8], [3, 7, 10, 11]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_379

theorem s_W4_rim_p_381 : FcLB (evalCNF [[5, 9], [10, 11], [4, 8, 11], [5, 6, 8], [6, 9, 10]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_33

theorem s_W4_rim_p_382 : FcLB (evalCNF [[5, 9], [3, 10, 11], [4, 8, 11], [5, 6, 8], [6, 9, 10]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_381

theorem s_W4_rim_p_383 : FcLB (evalCNF [[6, 10], [8, 11], [10, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_rim_p_384 : FcLB (evalCNF [[8, 11], [10, 11], [6, 9, 10]]) 5 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_383

theorem s_W4_rim_p_385 : FcLB (evalCNF [[8, 11], [10, 11], [5, 6, 8], [6, 9, 10]]) 7 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W4_rim_p_162 s_W4_rim_p_384

theorem s_W4_rim_p_386 : FcLB (evalCNF [[10, 11], [4, 8, 11], [5, 6, 8], [6, 9, 10]]) 8 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_385

theorem s_W4_rim_p_387 : FcLB (evalCNF [[3, 10, 11], [4, 8, 11], [5, 6, 8], [6, 9, 10]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_386

theorem s_W4_rim_p_388 : FcLB (evalCNF [[5], [6, 10], [8, 11], [10, 11]]) 5 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_383

theorem s_W4_rim_p_389 : FcLB (evalCNF [[6, 10], [8, 11], [10, 11], [5, 6, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_rim_p_390 : FcLB (evalCNF [[1, 5], [6, 10], [8, 11], [10, 11], [5, 6, 8]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W4_rim_p_388 s_W4_rim_p_389

theorem s_W4_rim_p_391 : FcLB (evalCNF [[6, 10], [8, 11], [5, 6, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_rim_p_392 : FcLB (evalCNF [[1, 5], [8, 11], [5, 6, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_rim_p_393 : FcLB (evalCNF [[5], [6, 10], [8, 11]]) 4 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_77

theorem s_W4_rim_p_394 : FcLB (evalCNF [[1], [8, 11]]) 2 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_3

theorem s_W4_rim_p_395 : FcLB (evalCNF [[1, 5], [8, 11]]) 3 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_394

theorem s_W4_rim_p_396 : FcLB (evalCNF [[6], [1, 5], [8, 11]]) 4 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_395

theorem s_W4_rim_p_397 : FcLB (evalCNF [[5], [6], [8, 11]]) 3 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_76

theorem s_W4_rim_p_398 : FcLB (evalCNF [[1, 5], [6, 10], [8, 11], [5, 6, 8]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 10) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_W4_rim_p_391 s_W4_rim_p_392 s_W4_rim_p_393 s_W4_rim_p_396 s_W4_rim_p_397

theorem s_W4_rim_p_399 : FcLB (evalCNF [[1, 5], [6, 10], [8, 11], [3, 10, 11], [5, 6, 8]]) 9 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W4_rim_p_390 s_W4_rim_p_398

theorem s_W4_rim_p_400 : FcLB (evalCNF [[1, 5], [6, 10], [3, 10, 11], [4, 8, 11], [5, 6, 8]]) 10 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_399

theorem s_W4_rim_p_401 : FcLB (evalCNF [[10, 11], [1, 5, 9], [4, 8, 11], [5, 6, 8], [6, 9, 10]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_381

theorem s_W4_rim_p_402 : FcLB (evalCNF [[5, 9], [5, 6, 8], [6, 9, 10]]) 6 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_43

theorem s_W4_rim_p_403 : FcLB (evalCNF [[4, 8], [5, 9], [5, 6, 8], [6, 9, 10]]) 7 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_402

theorem s_W4_rim_p_404 : FcLB (evalCNF [[4, 8], [1, 5, 9], [5, 6, 8], [6, 9, 10]]) 8 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_403

theorem s_W4_rim_p_405 : FcLB (evalCNF [[1, 5, 9], [4, 8, 11], [5, 6, 8], [6, 9, 10]]) 9 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_404

theorem s_W4_rim_p_406 : FcLB (evalCNF [[11], [5, 6], [5, 9], [6, 9]]) 5 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_42

theorem s_W4_rim_p_407 : FcLB (evalCNF [[5, 9], [6, 9], [8, 11], [5, 6, 8]]) 6 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_406

theorem s_W4_rim_p_408 : FcLB (evalCNF [[3, 11], [5, 9], [6, 9], [8, 11], [5, 6, 8]]) 8 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W4_rim_p_55 s_W4_rim_p_407

theorem s_W4_rim_p_409 : FcLB (evalCNF [[3, 11], [5, 9], [6, 9], [4, 8, 11], [5, 6, 8]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_408

theorem s_W4_rim_p_410 : FcLB (evalCNF [[3, 11], [6, 9], [1, 5, 9], [4, 8, 11], [5, 6, 8]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_409

theorem s_W4_rim_p_411 : FcLB (evalCNF [[3, 10], [4, 8], [5, 9], [5, 6, 8], [6, 9, 10]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_403

theorem s_W4_rim_p_412 : FcLB (evalCNF [[3, 10], [4, 8], [5, 6, 8], [6, 9, 10]]) 7 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_rim_p_413 : FcLB (evalCNF [[4, 8], [6, 10], [5, 6, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_rim_p_414 : FcLB (evalCNF [[1, 5], [6, 10], [5, 6, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_rim_p_415 : FcLB (evalCNF [[4], [6, 10]]) 2 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_93

theorem s_W4_rim_p_416 : FcLB (evalCNF [[4, 8], [6, 10]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_415

theorem s_W4_rim_p_417 : FcLB (evalCNF [[5], [4, 8], [6, 10]]) 4 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_416

theorem s_W4_rim_p_418 : FcLB (evalCNF [[1], [6, 10]]) 2 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_93

theorem s_W4_rim_p_419 : FcLB (evalCNF [[1, 5], [6, 10]]) 3 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_418

theorem s_W4_rim_p_420 : FcLB (evalCNF [[8], [1, 5], [6, 10]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_419

theorem s_W4_rim_p_421 : FcLB (evalCNF [[8], [6, 10]]) 2 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_93

theorem s_W4_rim_p_422 : FcLB (evalCNF [[5], [8], [6, 10]]) 3 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_421

theorem s_W4_rim_p_423 : FcLB (evalCNF [[1, 5], [4, 8], [6, 10], [5, 6, 8]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 4) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_W4_rim_p_413 s_W4_rim_p_414 s_W4_rim_p_417 s_W4_rim_p_420 s_W4_rim_p_422

theorem s_W4_rim_p_424 : FcLB (evalCNF [[1, 5], [3, 10], [4, 8], [6, 10], [5, 6, 8]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_423

theorem s_W4_rim_p_425 : FcLB (evalCNF [[1, 5], [4, 8], [5, 6, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_rim_p_426 : FcLB (evalCNF [[4, 8], [1, 5, 9], [5, 6, 8]]) 6 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_425

theorem s_W4_rim_p_427 : FcLB (evalCNF [[10], [4, 8], [1, 5, 9], [5, 6, 8]]) 7 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_426

theorem s_W4_rim_p_428 : FcLB (evalCNF [[4, 8], [5, 9], [6, 9], [5, 6, 8]]) 6 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_54

theorem s_W4_rim_p_429 : FcLB (evalCNF [[4, 8], [6, 9], [1, 5, 9], [5, 6, 8]]) 7 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_428

theorem s_W4_rim_p_430 : FcLB (evalCNF [[3], [4, 8], [6, 9], [1, 5, 9], [5, 6, 8]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_429

theorem s_W4_rim_p_431 : FcLB (evalCNF [[3, 10], [1, 5, 9], [6, 9, 10]]) 6 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_272

theorem s_W4_rim_p_432 : FcLB (evalCNF [[8], [3, 10], [1, 5, 9], [6, 9, 10]]) 7 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_431

theorem s_W4_rim_p_433 : FcLB (evalCNF [[3, 10], [5, 9], [5, 6, 8], [6, 9, 10]]) 7 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_402

theorem s_W4_rim_p_434 : FcLB (evalCNF [[3, 10], [1, 5, 9], [5, 6, 8], [6, 9, 10]]) 8 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_433

theorem s_W4_rim_p_435 : FcLB (evalCNF [[3, 10], [5, 6], [5, 9], [6, 9, 10]]) 6 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_43

theorem s_W4_rim_p_436 : FcLB (evalCNF [[3, 10], [5, 6], [1, 5, 9], [6, 9, 10]]) 7 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_435

theorem s_W4_rim_p_437 : FcLB (evalCNF [[4], [3, 10], [5, 6], [1, 5, 9], [6, 9, 10]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_436

theorem s_W4_rim_p_438 : FcLB (evalCNF [[4, 8], [5, 8], [5, 9]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_rim_p_439 : FcLB (evalCNF [[10], [4, 8], [5, 8], [5, 9]]) 5 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_438

theorem s_W4_rim_p_440 : FcLB (evalCNF [[4, 8], [5, 8], [5, 9], [9, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_rim_p_441 : FcLB (evalCNF [[3, 10], [4, 8], [5, 8], [5, 9], [9, 10]]) 7 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W4_rim_p_439 s_W4_rim_p_440

theorem s_W4_rim_p_442 : FcLB (evalCNF [[3, 10], [4, 8], [5, 8], [9, 10], [1, 5, 9]]) 8 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_441

theorem s_W4_rim_p_443 : FcLB (evalCNF [[3, 10], [4, 8], [1, 5, 9], [5, 6, 8], [6, 9, 10]]) 10 :=
  have hn : isNormCNF [[3, 10], [4, 8], [1, 5, 9], [5, 6, 8], [6, 9, 10]] = true := rfl
  have hr0_1 : restrictCNF [[3, 10], [4, 8], [1, 5, 9], [5, 6, 8], [6, 9, 10]] 1 false = [[3, 10], [4, 8], [5, 9], [5, 6, 8], [6, 9, 10]] := rfl
  have hr1_1 : restrictCNF [[3, 10], [4, 8], [1, 5, 9], [5, 6, 8], [6, 9, 10]] 1 true = [[3, 10], [4, 8], [5, 6, 8], [6, 9, 10]] := rfl
  have hn1_1 : isNormCNF [[3, 10], [4, 8], [5, 6, 8], [6, 9, 10]] = true := rfl
  have hr0_3 : restrictCNF [[3, 10], [4, 8], [1, 5, 9], [5, 6, 8], [6, 9, 10]] 3 false = [[10], [4, 8], [1, 5, 9], [5, 6, 8]] := rfl
  have hn0_3 : isNormCNF [[10], [4, 8], [1, 5, 9], [5, 6, 8]] = true := rfl
  have hr1_3 : restrictCNF [[3, 10], [4, 8], [1, 5, 9], [5, 6, 8], [6, 9, 10]] 3 true = [[4, 8], [1, 5, 9], [5, 6, 8], [6, 9, 10]] := rfl
  have hn1_3 : isNormCNF [[4, 8], [1, 5, 9], [5, 6, 8], [6, 9, 10]] = true := rfl
  have hr0_4 : restrictCNF [[3, 10], [4, 8], [1, 5, 9], [5, 6, 8], [6, 9, 10]] 4 false = [[8], [3, 10], [1, 5, 9], [6, 9, 10]] := rfl
  have hn0_4 : isNormCNF [[8], [3, 10], [1, 5, 9], [6, 9, 10]] = true := rfl
  have hr1_4 : restrictCNF [[3, 10], [4, 8], [1, 5, 9], [5, 6, 8], [6, 9, 10]] 4 true = [[3, 10], [1, 5, 9], [5, 6, 8], [6, 9, 10]] := rfl
  have hn1_4 : isNormCNF [[3, 10], [1, 5, 9], [5, 6, 8], [6, 9, 10]] = true := rfl
  have hr0_5 : restrictCNF [[3, 10], [4, 8], [1, 5, 9], [5, 6, 8], [6, 9, 10]] 5 false = [[1, 9], [3, 10], [4, 8], [6, 8], [6, 9, 10]] := rfl
  have hn0_5 : isNormCNF [[1, 9], [3, 10], [4, 8], [6, 8], [6, 9, 10]] = true := rfl
  have hr1_5 : restrictCNF [[3, 10], [4, 8], [1, 5, 9], [5, 6, 8], [6, 9, 10]] 5 true = [[3, 10], [4, 8], [6, 9, 10]] := rfl
  have hn1_5 : isNormCNF [[3, 10], [4, 8], [6, 9, 10]] = true := rfl
  have hr0_6 : restrictCNF [[3, 10], [4, 8], [1, 5, 9], [5, 6, 8], [6, 9, 10]] 6 false = [[3, 10], [4, 8], [5, 8], [9, 10], [1, 5, 9]] := rfl
  have hn0_6 : isNormCNF [[3, 10], [4, 8], [5, 8], [9, 10], [1, 5, 9]] = true := rfl
  have hr1_6 : restrictCNF [[3, 10], [4, 8], [1, 5, 9], [5, 6, 8], [6, 9, 10]] 6 true = [[3, 10], [4, 8], [1, 5, 9]] := rfl
  have hn1_6 : isNormCNF [[3, 10], [4, 8], [1, 5, 9]] = true := rfl
  have hr0_8 : restrictCNF [[3, 10], [4, 8], [1, 5, 9], [5, 6, 8], [6, 9, 10]] 8 false = [[4], [3, 10], [5, 6], [1, 5, 9], [6, 9, 10]] := rfl
  have hn0_8 : isNormCNF [[4], [3, 10], [5, 6], [1, 5, 9], [6, 9, 10]] = true := rfl
  have hr1_8 : restrictCNF [[3, 10], [4, 8], [1, 5, 9], [5, 6, 8], [6, 9, 10]] 8 true = [[3, 10], [1, 5, 9], [6, 9, 10]] := rfl
  have hn1_8 : isNormCNF [[3, 10], [1, 5, 9], [6, 9, 10]] = true := rfl
  have hr0_9 : restrictCNF [[3, 10], [4, 8], [1, 5, 9], [5, 6, 8], [6, 9, 10]] 9 false = [[1, 5], [3, 10], [4, 8], [6, 10], [5, 6, 8]] := rfl
  have hn0_9 : isNormCNF [[1, 5], [3, 10], [4, 8], [6, 10], [5, 6, 8]] = true := rfl
  have hr1_9 : restrictCNF [[3, 10], [4, 8], [1, 5, 9], [5, 6, 8], [6, 9, 10]] 9 true = [[3, 10], [4, 8], [5, 6, 8]] := rfl
  have hn1_9 : isNormCNF [[3, 10], [4, 8], [5, 6, 8]] = true := rfl
  have hr0_10 : restrictCNF [[3, 10], [4, 8], [1, 5, 9], [5, 6, 8], [6, 9, 10]] 10 false = [[3], [4, 8], [6, 9], [1, 5, 9], [5, 6, 8]] := rfl
  have hn0_10 : isNormCNF [[3], [4, 8], [6, 9], [1, 5, 9], [5, 6, 8]] = true := rfl
  have hr1_10 : restrictCNF [[3, 10], [4, 8], [1, 5, 9], [5, 6, 8], [6, 9, 10]] 10 true = [[4, 8], [1, 5, 9], [5, 6, 8]] := rfl
  have hn1_10 : isNormCNF [[4, 8], [1, 5, 9], [5, 6, 8]] = true := rfl
  cnf_first_gate (vs := [1, 3, 4, 5, 6, 8, 9, 10]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_W4_rim_p_411) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_W4_rim_p_411) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_W4_rim_p_412) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_W4_rim_p_412)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_W4_rim_p_411) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_W4_rim_p_411) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_W4_rim_p_412) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_W4_rim_p_412)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_W4_rim_p_411) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_W4_rim_p_411) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_W4_rim_p_412) (fg_km4 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_W4_rim_p_259)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_W4_rim_p_411) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_W4_rim_p_411) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_W4_rim_p_412) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_W4_rim_p_412)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_411) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_411) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_412) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_412)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_411) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_W4_rim_p_411) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_412) (fg_km4 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_424)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_411) (fg_km1_d2 hn hn1_10 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_411) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_412) (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_412)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_W4_rim_p_427) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_W4_rim_p_427) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_W4_rim_p_404) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_W4_rim_p_404)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_W4_rim_p_427) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_W4_rim_p_427) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_W4_rim_p_404) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_W4_rim_p_404)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_W4_rim_p_427) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_W4_rim_p_427) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_W4_rim_p_404) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_W4_rim_p_404)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_427) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_427) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_404) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_404)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_427) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_427) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_404) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_404)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_427) (fg_km4 hn hn0_3 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_430) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_404) (fg_km1_d1 hn hr1_3 rfl (le_of_ble rfl) s_W4_rim_p_404)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_W4_rim_p_432) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_W4_rim_p_432) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_W4_rim_p_434) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_W4_rim_p_434)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_W4_rim_p_432) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_W4_rim_p_432) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_W4_rim_p_434) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_W4_rim_p_434)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_432) (fg_km4 hn hn0_4 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_437) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_434) (fg_km1_d1 hn hr1_4 rfl (le_of_ble rfl) s_W4_rim_p_434)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_432) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_432) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_434) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_434)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_432) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_432) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_434) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_434)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_W4_rim_p_259) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_W4_rim_p_259) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_W4_rim_p_442) (fg_km3 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_W4_rim_p_259)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_259) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_259) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_437) (fg_km3 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_259)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_259) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_259) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_424) (fg_km3 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_259)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_259) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_259) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_430) (fg_km3 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_259)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_442) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_442) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_437) (fg_km3 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_442)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_442) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_442) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_424) (fg_km3 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_442)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_442) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_442) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_430) (fg_km3 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_442)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_437) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_437) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_424) (fg_km3 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_437)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_437) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_437) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_430) (fg_km3 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_437)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_424) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_424) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_430) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_424)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_W4_rim_p_444 : FcLB (evalCNF [[5, 9], [8, 11], [3, 10, 11], [5, 6, 8], [6, 9, 10]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_33

theorem s_W4_rim_p_445 : FcLB (evalCNF [[8, 11], [1, 5, 9], [3, 10, 11], [5, 6, 8], [6, 9, 10]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_444

theorem s_W4_rim_p_446 : FcLB (evalCNF [[1, 5, 9], [3, 10, 11], [5, 6, 8], [6, 9, 10]]) 9 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_434

theorem s_W4_rim_p_447 : FcLB (evalCNF [[11], [5, 6], [5, 9], [6, 9, 10]]) 6 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_43

theorem s_W4_rim_p_448 : FcLB (evalCNF [[5, 6], [5, 9], [10, 11], [6, 9, 10]]) 6 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_406

theorem s_W4_rim_p_449 : FcLB (evalCNF [[4, 11], [5, 6], [5, 9], [10, 11], [6, 9, 10]]) 8 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W4_rim_p_447 s_W4_rim_p_448

theorem s_W4_rim_p_450 : FcLB (evalCNF [[4, 11], [5, 6], [5, 9], [3, 10, 11], [6, 9, 10]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_449

theorem s_W4_rim_p_451 : FcLB (evalCNF [[4, 11], [5, 6], [1, 5, 9], [3, 10, 11], [6, 9, 10]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_450

theorem s_W4_rim_p_452 : FcLB (evalCNF [[5, 8], [5, 9], [9, 10], [3, 10, 11], [4, 8, 11]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_375

theorem s_W4_rim_p_453 : FcLB (evalCNF [[5, 8], [9, 10], [1, 5, 9], [3, 10, 11], [4, 8, 11]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_452

theorem s_W4_rim_p_454 : FcLB (evalCNF [[1, 5, 9], [3, 10, 11], [4, 8, 11], [5, 6, 8], [6, 9, 10]]) 12 :=
  have hn : isNormCNF [[1, 5, 9], [3, 10, 11], [4, 8, 11], [5, 6, 8], [6, 9, 10]] = true := rfl
  have hr0_1 : restrictCNF [[1, 5, 9], [3, 10, 11], [4, 8, 11], [5, 6, 8], [6, 9, 10]] 1 false = [[5, 9], [3, 10, 11], [4, 8, 11], [5, 6, 8], [6, 9, 10]] := rfl
  have hr1_1 : restrictCNF [[1, 5, 9], [3, 10, 11], [4, 8, 11], [5, 6, 8], [6, 9, 10]] 1 true = [[3, 10, 11], [4, 8, 11], [5, 6, 8], [6, 9, 10]] := rfl
  have hn1_1 : isNormCNF [[3, 10, 11], [4, 8, 11], [5, 6, 8], [6, 9, 10]] = true := rfl
  have hr0_3 : restrictCNF [[1, 5, 9], [3, 10, 11], [4, 8, 11], [5, 6, 8], [6, 9, 10]] 3 false = [[10, 11], [1, 5, 9], [4, 8, 11], [5, 6, 8], [6, 9, 10]] := rfl
  have hn0_3 : isNormCNF [[10, 11], [1, 5, 9], [4, 8, 11], [5, 6, 8], [6, 9, 10]] = true := rfl
  have hr1_3 : restrictCNF [[1, 5, 9], [3, 10, 11], [4, 8, 11], [5, 6, 8], [6, 9, 10]] 3 true = [[1, 5, 9], [4, 8, 11], [5, 6, 8], [6, 9, 10]] := rfl
  have hn1_3 : isNormCNF [[1, 5, 9], [4, 8, 11], [5, 6, 8], [6, 9, 10]] = true := rfl
  have hr0_4 : restrictCNF [[1, 5, 9], [3, 10, 11], [4, 8, 11], [5, 6, 8], [6, 9, 10]] 4 false = [[8, 11], [1, 5, 9], [3, 10, 11], [5, 6, 8], [6, 9, 10]] := rfl
  have hn0_4 : isNormCNF [[8, 11], [1, 5, 9], [3, 10, 11], [5, 6, 8], [6, 9, 10]] = true := rfl
  have hr1_4 : restrictCNF [[1, 5, 9], [3, 10, 11], [4, 8, 11], [5, 6, 8], [6, 9, 10]] 4 true = [[1, 5, 9], [3, 10, 11], [5, 6, 8], [6, 9, 10]] := rfl
  have hn1_4 : isNormCNF [[1, 5, 9], [3, 10, 11], [5, 6, 8], [6, 9, 10]] = true := rfl
  have hr0_5 : restrictCNF [[1, 5, 9], [3, 10, 11], [4, 8, 11], [5, 6, 8], [6, 9, 10]] 5 false = [[1, 9], [6, 8], [3, 10, 11], [4, 8, 11], [6, 9, 10]] := rfl
  have hn0_5 : isNormCNF [[1, 9], [6, 8], [3, 10, 11], [4, 8, 11], [6, 9, 10]] = true := rfl
  have hr1_5 : restrictCNF [[1, 5, 9], [3, 10, 11], [4, 8, 11], [5, 6, 8], [6, 9, 10]] 5 true = [[3, 10, 11], [4, 8, 11], [6, 9, 10]] := rfl
  have hn1_5 : isNormCNF [[3, 10, 11], [4, 8, 11], [6, 9, 10]] = true := rfl
  have hr0_6 : restrictCNF [[1, 5, 9], [3, 10, 11], [4, 8, 11], [5, 6, 8], [6, 9, 10]] 6 false = [[5, 8], [9, 10], [1, 5, 9], [3, 10, 11], [4, 8, 11]] := rfl
  have hn0_6 : isNormCNF [[5, 8], [9, 10], [1, 5, 9], [3, 10, 11], [4, 8, 11]] = true := rfl
  have hr1_6 : restrictCNF [[1, 5, 9], [3, 10, 11], [4, 8, 11], [5, 6, 8], [6, 9, 10]] 6 true = [[1, 5, 9], [3, 10, 11], [4, 8, 11]] := rfl
  have hn1_6 : isNormCNF [[1, 5, 9], [3, 10, 11], [4, 8, 11]] = true := rfl
  have hr0_8 : restrictCNF [[1, 5, 9], [3, 10, 11], [4, 8, 11], [5, 6, 8], [6, 9, 10]] 8 false = [[4, 11], [5, 6], [1, 5, 9], [3, 10, 11], [6, 9, 10]] := rfl
  have hn0_8 : isNormCNF [[4, 11], [5, 6], [1, 5, 9], [3, 10, 11], [6, 9, 10]] = true := rfl
  have hr1_8 : restrictCNF [[1, 5, 9], [3, 10, 11], [4, 8, 11], [5, 6, 8], [6, 9, 10]] 8 true = [[1, 5, 9], [3, 10, 11], [6, 9, 10]] := rfl
  have hn1_8 : isNormCNF [[1, 5, 9], [3, 10, 11], [6, 9, 10]] = true := rfl
  have hr0_9 : restrictCNF [[1, 5, 9], [3, 10, 11], [4, 8, 11], [5, 6, 8], [6, 9, 10]] 9 false = [[1, 5], [6, 10], [3, 10, 11], [4, 8, 11], [5, 6, 8]] := rfl
  have hn0_9 : isNormCNF [[1, 5], [6, 10], [3, 10, 11], [4, 8, 11], [5, 6, 8]] = true := rfl
  have hr1_9 : restrictCNF [[1, 5, 9], [3, 10, 11], [4, 8, 11], [5, 6, 8], [6, 9, 10]] 9 true = [[3, 10, 11], [4, 8, 11], [5, 6, 8]] := rfl
  have hn1_9 : isNormCNF [[3, 10, 11], [4, 8, 11], [5, 6, 8]] = true := rfl
  have hr0_10 : restrictCNF [[1, 5, 9], [3, 10, 11], [4, 8, 11], [5, 6, 8], [6, 9, 10]] 10 false = [[3, 11], [6, 9], [1, 5, 9], [4, 8, 11], [5, 6, 8]] := rfl
  have hn0_10 : isNormCNF [[3, 11], [6, 9], [1, 5, 9], [4, 8, 11], [5, 6, 8]] = true := rfl
  have hr1_10 : restrictCNF [[1, 5, 9], [3, 10, 11], [4, 8, 11], [5, 6, 8], [6, 9, 10]] 10 true = [[1, 5, 9], [4, 8, 11], [5, 6, 8]] := rfl
  have hn1_10 : isNormCNF [[1, 5, 9], [4, 8, 11], [5, 6, 8]] = true := rfl
  have hr0_11 : restrictCNF [[1, 5, 9], [3, 10, 11], [4, 8, 11], [5, 6, 8], [6, 9, 10]] 11 false = [[3, 10], [4, 8], [1, 5, 9], [5, 6, 8], [6, 9, 10]] := rfl
  have hn0_11 : isNormCNF [[3, 10], [4, 8], [1, 5, 9], [5, 6, 8], [6, 9, 10]] = true := rfl
  have hr1_11 : restrictCNF [[1, 5, 9], [3, 10, 11], [4, 8, 11], [5, 6, 8], [6, 9, 10]] 11 true = [[1, 5, 9], [5, 6, 8], [6, 9, 10]] := rfl
  have hn1_11 : isNormCNF [[1, 5, 9], [5, 6, 8], [6, 9, 10]] = true := rfl
  cnf_first_gate (vs := [1, 3, 4, 5, 6, 8, 9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_W4_rim_p_382) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_W4_rim_p_382) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_W4_rim_p_387) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_W4_rim_p_387)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_W4_rim_p_382) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_W4_rim_p_382) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_W4_rim_p_387) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_W4_rim_p_387)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_W4_rim_p_382) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_W4_rim_p_382) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_W4_rim_p_387) (fg_km4 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_W4_rim_p_175)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_W4_rim_p_382) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_W4_rim_p_382) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_W4_rim_p_387) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_W4_rim_p_387)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_382) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_382) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_387) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_387)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_382) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_W4_rim_p_382) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_387) (fg_km4 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_400)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_382) (fg_km1_d2 hn hn1_10 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_382) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_387) (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_387)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_382) (fg_km1_d2 hn hn1_11 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_382) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_387) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_387)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_W4_rim_p_401) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_W4_rim_p_401) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_W4_rim_p_405) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_W4_rim_p_405)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_W4_rim_p_401) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_W4_rim_p_401) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_W4_rim_p_405) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_W4_rim_p_405)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_W4_rim_p_401) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_W4_rim_p_401) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_W4_rim_p_405) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_W4_rim_p_405)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_401) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_401) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_405) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_405)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_401) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_401) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_405) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_405)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_401) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_W4_rim_p_401) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_405) (fg_km4 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_410)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_401) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_W4_rim_p_401) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_405) (fg_km4 hn hn1_3 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_443)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_W4_rim_p_445) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_W4_rim_p_445) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_W4_rim_p_446) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_W4_rim_p_446)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_W4_rim_p_445) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_W4_rim_p_445) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_W4_rim_p_446) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_W4_rim_p_446)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_445) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_W4_rim_p_445) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_446) (fg_km4 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_451)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_445) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_445) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_446) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_446)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_445) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_445) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_446) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_446)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_445) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_W4_rim_p_445) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_446) (fg_km4 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_443)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_W4_rim_p_175) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_W4_rim_p_175) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_W4_rim_p_453) (fg_km3 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_W4_rim_p_175)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_175) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_175) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_451) (fg_km3 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_175)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_175) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_175) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_400) (fg_km3 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_175)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_175) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_175) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_410) (fg_km3 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_175)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_175) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_175) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_443) (fg_km3 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_175)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_453) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_453) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_451) (fg_km3 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_W4_rim_p_453)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_453) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_453) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_400) (fg_km3 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_453)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_453) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_453) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_410) (fg_km3 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_453)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_453) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_453) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_443) (fg_km3 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_453)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_451) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_451) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_400) (fg_km3 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_W4_rim_p_451)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_451) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_451) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_410) (fg_km3 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_451)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_451) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_451) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_443) (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_451)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_400) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_400) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_410) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W4_rim_p_400)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_400) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_400) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_443) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_400)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_410) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_410) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_443) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_W4_rim_p_410)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_W4_rim_p_455 : FcLB (evalCNF [[1, 5, 9], [3, 10, 11], [4, 8, 11], [5, 6, 8], [2, 6, 9, 10]]) 13 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_454

theorem s_W4_rim_p_456 : FcLB (evalCNF [[1, 5, 9], [3, 10, 11], [4, 8, 11], [0, 5, 6, 8], [2, 6, 9, 10]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_455

theorem s_W4_rim_p_457 : FcLB (evalCNF [[5, 9], [5, 6, 7], [6, 9, 10], [7, 10, 11]]) 8 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W4_rim_p_125 s_W4_rim_p_44

theorem s_W4_rim_p_458 : FcLB (evalCNF [[4, 11], [5, 9], [5, 6, 7], [6, 9, 10], [7, 10, 11]]) 9 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_457

theorem s_W4_rim_p_459 : FcLB (evalCNF [[4, 11], [5, 9], [5, 6, 7], [7, 10, 11], [2, 6, 9, 10]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_458

theorem s_W4_rim_p_460 : FcLB (evalCNF [[4, 11], [1, 5, 9], [5, 6, 7], [7, 10, 11], [2, 6, 9, 10]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_459

theorem s_W4_rim_p_461 : FcLB (evalCNF [[4, 11], [5, 9], [7, 10, 11], [0, 5, 6, 7], [2, 6, 9, 10]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_459

theorem s_W4_rim_p_462 : FcLB (evalCNF [[4, 11], [6, 7], [2, 6, 10], [7, 10, 11]]) 7 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_204

theorem s_W4_rim_p_463 : FcLB (evalCNF [[4, 11], [0, 6, 7], [2, 6, 10], [7, 10, 11]]) 8 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_462

theorem s_W4_rim_p_464 : FcLB (evalCNF [[4, 11], [0, 6, 7], [7, 10, 11], [2, 6, 9, 10]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_463

theorem s_W4_rim_p_465 : FcLB (evalCNF [[4, 11], [7, 10, 11], [0, 5, 6, 7], [2, 6, 9, 10]]) 10 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_464

theorem s_W4_rim_p_466 : FcLB (evalCNF [[4, 11], [1, 5, 9], [5, 6, 7], [6, 9, 10], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_458

theorem s_W4_rim_p_467 : FcLB (evalCNF [[4, 11], [1, 5, 9], [6, 9, 10], [7, 10, 11], [0, 5, 6, 7]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_466

theorem s_W4_rim_p_468 : FcLB (evalCNF [[5, 6], [5, 9], [2, 6, 9]]) 5 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_42

theorem s_W4_rim_p_469 : FcLB (evalCNF [[5, 6], [1, 5, 9], [2, 6, 9]]) 6 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_468

theorem s_W4_rim_p_470 : FcLB (evalCNF [[0, 5, 6], [1, 5, 9], [2, 6, 9]]) 7 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_469

theorem s_W4_rim_p_471 : FcLB (evalCNF [[0, 5, 6], [1, 5, 9], [2, 6, 9, 10]]) 8 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_470

theorem s_W4_rim_p_472 : FcLB (evalCNF [[1, 5, 9], [0, 5, 6, 7], [2, 6, 9, 10]]) 9 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_471

theorem s_W4_rim_p_473 : FcLB (evalCNF [[11], [1, 5, 9], [0, 5, 6, 7], [2, 6, 9, 10]]) 10 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_472

theorem s_W4_rim_p_474 : FcLB (evalCNF [[5, 9], [5, 6, 7], [7, 10, 11], [2, 6, 9, 10]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_457

theorem s_W4_rim_p_475 : FcLB (evalCNF [[1, 5, 9], [5, 6, 7], [7, 10, 11], [2, 6, 9, 10]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_474

theorem s_W4_rim_p_476 : FcLB (evalCNF [[1, 5, 9], [7, 10, 11], [0, 5, 6, 7], [2, 6, 9, 10]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_475

theorem s_W4_rim_p_477 : FcLB (evalCNF [[1, 9], [4, 11], [0, 6, 7], [7, 10, 11], [2, 6, 9, 10]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_220

theorem s_W4_rim_p_478 : FcLB (evalCNF [[4, 11], [0, 5, 7], [1, 5, 9], [2, 9, 10], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_366

theorem s_W4_rim_p_479 : FcLB (evalCNF [[4, 11], [5, 6], [5, 9], [10, 11], [2, 6, 9, 10]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_449

theorem s_W4_rim_p_480 : FcLB (evalCNF [[4, 11], [5, 6], [10, 11], [1, 5, 9], [2, 6, 9, 10]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_479

theorem s_W4_rim_p_481 : FcLB (evalCNF [[4, 11], [10, 11], [0, 5, 6], [1, 5, 9], [2, 6, 9, 10]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_480

theorem s_W4_rim_p_482 : FcLB (evalCNF [[4, 11], [2, 6, 10], [7, 10, 11]]) 6 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_293

theorem s_W4_rim_p_483 : FcLB (evalCNF [[5], [4, 11], [2, 6, 10], [7, 10, 11]]) 7 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_482

theorem s_W4_rim_p_484 : FcLB (evalCNF [[6, 10], [5, 6, 7], [7, 10, 11]]) 6 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_95

theorem s_W4_rim_p_485 : FcLB (evalCNF [[4, 11], [6, 10], [5, 6, 7], [7, 10, 11]]) 7 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_484

theorem s_W4_rim_p_486 : FcLB (evalCNF [[4, 11], [2, 6, 10], [5, 6, 7], [7, 10, 11]]) 8 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_485

theorem s_W4_rim_p_487 : FcLB (evalCNF [[1], [4, 11], [6, 7], [2, 6, 10], [7, 10, 11]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_462

theorem s_W4_rim_p_488 : FcLB (evalCNF [[1, 5], [4, 11], [6, 10], [5, 6, 7], [7, 10, 11]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_485

theorem s_W4_rim_p_489 : FcLB (evalCNF [[1, 5], [4, 11], [5, 6, 7], [7, 10, 11]]) 7 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_rim_p_490 : FcLB (evalCNF [[2, 6], [7, 11], [5, 6, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_rim_p_491 : FcLB (evalCNF [[1, 5], [7, 11], [5, 6, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W4_rim_p_492 : FcLB (evalCNF [[2], [7, 11]]) 2 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_7

theorem s_W4_rim_p_493 : FcLB (evalCNF [[2, 6], [7, 11]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_492

theorem s_W4_rim_p_494 : FcLB (evalCNF [[5], [2, 6], [7, 11]]) 4 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_493

theorem s_W4_rim_p_495 : FcLB (evalCNF [[1], [7, 11]]) 2 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_7

theorem s_W4_rim_p_496 : FcLB (evalCNF [[1, 5], [7, 11]]) 3 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_495

theorem s_W4_rim_p_497 : FcLB (evalCNF [[6], [1, 5], [7, 11]]) 4 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_496

theorem s_W4_rim_p_498 : FcLB (evalCNF [[6], [7, 11]]) 2 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_7

theorem s_W4_rim_p_499 : FcLB (evalCNF [[5], [6], [7, 11]]) 3 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W4_rim_p_498

end FcKernel.Certs
