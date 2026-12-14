import FcKernel.CertHelpers
import FcKernel.Certs.COVER_W5_c0

namespace FcKernel.Certs

theorem s_COVER_W5_250 : FcLB (evalCNF [[9], [2, 3], [3, 4], [6, 7], [2, 4, 6]]) 7 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_249

theorem s_COVER_W5_251 : FcLB (evalCNF [[2, 3], [3, 4], [0, 2, 4]]) 5 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_247

theorem s_COVER_W5_252 : FcLB (evalCNF [[0, 9], [2, 3], [3, 4], [0, 2, 4]]) 6 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_251

theorem s_COVER_W5_253 : FcLB (evalCNF [[7], [0, 9], [2, 3], [3, 4], [0, 2, 4]]) 7 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_252

theorem s_COVER_W5_254 : FcLB (evalCNF [[2], [4], [0, 9], [6, 7], [7, 9]]) 6 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_241

theorem s_COVER_W5_255 : FcLB (evalCNF [[0, 9], [6, 7], [7, 9], [0, 4, 6]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_256 : FcLB (evalCNF [[3], [0, 9], [6, 7], [7, 9], [0, 4, 6]]) 6 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_255

theorem s_COVER_W5_257 : FcLB (evalCNF [[3], [0, 9], [6, 7], [7, 9], [0, 2, 6]]) 6 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_195

theorem s_COVER_W5_258 : FcLB (evalCNF [[0, 9], [2, 3], [3, 4], [6, 7], [7, 9], [0, 2, 4, 6]]) 9 :=
  have hn : isNormCNF [[0, 9], [2, 3], [3, 4], [6, 7], [7, 9], [0, 2, 4, 6]] = true := rfl
  have hr0_0 : restrictCNF [[0, 9], [2, 3], [3, 4], [6, 7], [7, 9], [0, 2, 4, 6]] 0 false = [[9], [2, 3], [3, 4], [6, 7], [2, 4, 6]] := rfl
  have hr1_0 : restrictCNF [[0, 9], [2, 3], [3, 4], [6, 7], [7, 9], [0, 2, 4, 6]] 0 true = [[2, 3], [3, 4], [6, 7], [7, 9]] := rfl
  have hn1_0 : isNormCNF [[2, 3], [3, 4], [6, 7], [7, 9]] = true := rfl
  have hr0_2 : restrictCNF [[0, 9], [2, 3], [3, 4], [6, 7], [7, 9], [0, 2, 4, 6]] 2 false = [[3], [0, 9], [6, 7], [7, 9], [0, 4, 6]] := rfl
  have hn0_2 : isNormCNF [[3], [0, 9], [6, 7], [7, 9], [0, 4, 6]] = true := rfl
  have hr1_2 : restrictCNF [[0, 9], [2, 3], [3, 4], [6, 7], [7, 9], [0, 2, 4, 6]] 2 true = [[0, 9], [3, 4], [6, 7], [7, 9]] := rfl
  have hn1_2 : isNormCNF [[0, 9], [3, 4], [6, 7], [7, 9]] = true := rfl
  have hr0_3 : restrictCNF [[0, 9], [2, 3], [3, 4], [6, 7], [7, 9], [0, 2, 4, 6]] 3 false = [[2], [4], [0, 9], [6, 7], [7, 9]] := rfl
  have hn0_3 : isNormCNF [[2], [4], [0, 9], [6, 7], [7, 9]] = true := rfl
  have hr1_3 : restrictCNF [[0, 9], [2, 3], [3, 4], [6, 7], [7, 9], [0, 2, 4, 6]] 3 true = [[0, 9], [6, 7], [7, 9], [0, 2, 4, 6]] := rfl
  have hn1_3 : isNormCNF [[0, 9], [6, 7], [7, 9], [0, 2, 4, 6]] = true := rfl
  have hr0_4 : restrictCNF [[0, 9], [2, 3], [3, 4], [6, 7], [7, 9], [0, 2, 4, 6]] 4 false = [[3], [0, 9], [6, 7], [7, 9], [0, 2, 6]] := rfl
  have hn0_4 : isNormCNF [[3], [0, 9], [6, 7], [7, 9], [0, 2, 6]] = true := rfl
  have hr1_4 : restrictCNF [[0, 9], [2, 3], [3, 4], [6, 7], [7, 9], [0, 2, 4, 6]] 4 true = [[0, 9], [2, 3], [6, 7], [7, 9]] := rfl
  have hn1_4 : isNormCNF [[0, 9], [2, 3], [6, 7], [7, 9]] = true := rfl
  have hr0_6 : restrictCNF [[0, 9], [2, 3], [3, 4], [6, 7], [7, 9], [0, 2, 4, 6]] 6 false = [[7], [0, 9], [2, 3], [3, 4], [0, 2, 4]] := rfl
  have hn0_6 : isNormCNF [[7], [0, 9], [2, 3], [3, 4], [0, 2, 4]] = true := rfl
  have hr1_6 : restrictCNF [[0, 9], [2, 3], [3, 4], [6, 7], [7, 9], [0, 2, 4, 6]] 6 true = [[0, 9], [2, 3], [3, 4], [7, 9]] := rfl
  have hn1_6 : isNormCNF [[0, 9], [2, 3], [3, 4], [7, 9]] = true := rfl
  have hr0_7 : restrictCNF [[0, 9], [2, 3], [3, 4], [6, 7], [7, 9], [0, 2, 4, 6]] 7 false = [[6], [9], [2, 3], [3, 4]] := rfl
  have hn0_7 : isNormCNF [[6], [9], [2, 3], [3, 4]] = true := rfl
  have hr1_7 : restrictCNF [[0, 9], [2, 3], [3, 4], [6, 7], [7, 9], [0, 2, 4, 6]] 7 true = [[0, 9], [2, 3], [3, 4], [0, 2, 4, 6]] := rfl
  have hn1_7 : isNormCNF [[0, 9], [2, 3], [3, 4], [0, 2, 4, 6]] = true := rfl
  have hr0_9 : restrictCNF [[0, 9], [2, 3], [3, 4], [6, 7], [7, 9], [0, 2, 4, 6]] 9 false = [[0], [7], [2, 3], [3, 4]] := rfl
  have hn0_9 : isNormCNF [[0], [7], [2, 3], [3, 4]] = true := rfl
  have hr1_9 : restrictCNF [[0, 9], [2, 3], [3, 4], [6, 7], [7, 9], [0, 2, 4, 6]] 9 true = [[2, 3], [3, 4], [6, 7], [0, 2, 4, 6]] := rfl
  have hn1_9 : isNormCNF [[2, 3], [3, 4], [6, 7], [0, 2, 4, 6]] = true := rfl
  cnf_first_gate (vs := [0, 2, 3, 4, 6, 7, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_250) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_250) (fg_km2_d2 hn hn1_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_256) (fg_km2_d2 hn hn1_0 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_237)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_250) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_250) (fg_km2_d2 hn hn1_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_254) (fg_km2_d2 hn hn1_0 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_232)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_250) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_250) (fg_km2_d2 hn hn1_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_257) (fg_km2_d2 hn hn1_0 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_242)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_250) (fg_km1_d2 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_250) (fg_km2_d2 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_253) (fg_km3 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_250)) (forall_mem_cons (forall_bool2 (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_COVER_W5_250) (fg_km1_d2 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_250) (fg_km4 hn hn1_0 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_234) (fg_km2_d2 hn hn1_0 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_234)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_250) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_250) (fg_km3 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_250) (fg_km2_d2 hn hn1_0 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_240)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_254) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_232) (fg_km2_d2 hn hn1_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_254) (fg_km2_d2 hn hn1_2 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_232)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_256) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_256) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_237) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_237)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_253) (fg_km1_d2 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_256) (fg_km2_d2 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_253) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_237)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_256) (fg_km2_d2 hn hn0_2 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_234) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_237) (fg_km2_d2 hn hn1_2 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_234)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_256) (fg_km1_d2 hn hn1_9 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_256) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_237) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_237)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_254) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_254) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_232) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_232)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_253) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_254) (fg_km2_d2 hn hn1_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_253) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_232)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_254) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_234) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_232) (fg_km2_d2 hn hn1_3 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_234)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_254) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_254) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_232) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_232)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_253) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_257) (fg_km2_d2 hn hn1_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_253) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_242)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_257) (fg_km2_d2 hn hn0_4 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_234) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_242) (fg_km2_d2 hn hn1_4 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_234)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_257) (fg_km2_d2 hn hn0_4 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_240) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_242) (fg_km2_d2 hn hn1_4 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_240)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_253) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_234) (fg_km4 hn hn1_6 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_234) (fg_km2_d2 hn hn1_6 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_234)) (forall_mem_cons (forall_bool2 (fg_km1_d1 hn hr0_6 rfl (le_of_ble rfl) s_COVER_W5_253) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_253) (fg_km4 hn hn1_6 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_240) (fg_km2_d2 hn hn1_6 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_240)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km3 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_234) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_240) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_234) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_234)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_W5_259 : FcLB (evalCNF [[9], [2, 3], [2, 4, 6], [3, 4, 5], [5, 6, 7]]) 9 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_192

theorem s_COVER_W5_260 : FcLB (evalCNF [[0, 9], [3, 5], [5, 7], [7, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_261 : FcLB (evalCNF [[0, 2], [0, 9], [2, 3], [3, 5]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_262 : FcLB (evalCNF [[0, 2], [2, 3], [3, 5], [5, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_263 : FcLB (evalCNF [[0, 2], [0, 9], [5, 7], [7, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_264 : FcLB (evalCNF [[2, 3], [3, 5]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_W5_265 : FcLB (evalCNF [[7], [2, 3], [3, 5]]) 3 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_264

theorem s_COVER_W5_266 : FcLB (evalCNF [[0], [7], [2, 3], [3, 5]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_265

theorem s_COVER_W5_267 : FcLB (evalCNF [[5, 7], [7, 9]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_W5_268 : FcLB (evalCNF [[3], [5, 7], [7, 9]]) 3 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_267

theorem s_COVER_W5_269 : FcLB (evalCNF [[0], [3], [5, 7], [7, 9]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_268

theorem s_COVER_W5_270 : FcLB (evalCNF [[0, 2], [2, 3]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_W5_271 : FcLB (evalCNF [[9], [0, 2], [2, 3]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_270

theorem s_COVER_W5_272 : FcLB (evalCNF [[5], [9], [0, 2], [2, 3]]) 4 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_271

theorem s_COVER_W5_273 : FcLB (evalCNF [[0, 9], [7, 9]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_W5_274 : FcLB (evalCNF [[2], [0, 9], [7, 9]]) 3 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_273

theorem s_COVER_W5_275 : FcLB (evalCNF [[2], [5], [0, 9], [7, 9]]) 4 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_274

theorem s_COVER_W5_276 : FcLB (evalCNF [[0, 2], [0, 9], [2, 3], [3, 5], [5, 7], [7, 9]]) 8 :=
  have hn : isNormCNF [[0, 2], [0, 9], [2, 3], [3, 5], [5, 7], [7, 9]] = true := rfl
  have hr0_0 : restrictCNF [[0, 2], [0, 9], [2, 3], [3, 5], [5, 7], [7, 9]] 0 false = [[2], [9], [3, 5], [5, 7]] := rfl
  have hn0_0 : isNormCNF [[2], [9], [3, 5], [5, 7]] = true := rfl
  have hr1_0 : restrictCNF [[0, 2], [0, 9], [2, 3], [3, 5], [5, 7], [7, 9]] 0 true = [[2, 3], [3, 5], [5, 7], [7, 9]] := rfl
  have hn1_0 : isNormCNF [[2, 3], [3, 5], [5, 7], [7, 9]] = true := rfl
  have hr0_2 : restrictCNF [[0, 2], [0, 9], [2, 3], [3, 5], [5, 7], [7, 9]] 2 false = [[0], [3], [5, 7], [7, 9]] := rfl
  have hn0_2 : isNormCNF [[0], [3], [5, 7], [7, 9]] = true := rfl
  have hr1_2 : restrictCNF [[0, 2], [0, 9], [2, 3], [3, 5], [5, 7], [7, 9]] 2 true = [[0, 9], [3, 5], [5, 7], [7, 9]] := rfl
  have hr0_3 : restrictCNF [[0, 2], [0, 9], [2, 3], [3, 5], [5, 7], [7, 9]] 3 false = [[2], [5], [0, 9], [7, 9]] := rfl
  have hn0_3 : isNormCNF [[2], [5], [0, 9], [7, 9]] = true := rfl
  have hr1_3 : restrictCNF [[0, 2], [0, 9], [2, 3], [3, 5], [5, 7], [7, 9]] 3 true = [[0, 2], [0, 9], [5, 7], [7, 9]] := rfl
  have hn1_3 : isNormCNF [[0, 2], [0, 9], [5, 7], [7, 9]] = true := rfl
  have hr0_5 : restrictCNF [[0, 2], [0, 9], [2, 3], [3, 5], [5, 7], [7, 9]] 5 false = [[3], [7], [0, 2], [0, 9]] := rfl
  have hn0_5 : isNormCNF [[3], [7], [0, 2], [0, 9]] = true := rfl
  have hr1_5 : restrictCNF [[0, 2], [0, 9], [2, 3], [3, 5], [5, 7], [7, 9]] 5 true = [[0, 2], [0, 9], [2, 3], [7, 9]] := rfl
  have hn1_5 : isNormCNF [[0, 2], [0, 9], [2, 3], [7, 9]] = true := rfl
  have hr0_7 : restrictCNF [[0, 2], [0, 9], [2, 3], [3, 5], [5, 7], [7, 9]] 7 false = [[5], [9], [0, 2], [2, 3]] := rfl
  have hn0_7 : isNormCNF [[5], [9], [0, 2], [2, 3]] = true := rfl
  have hr1_7 : restrictCNF [[0, 2], [0, 9], [2, 3], [3, 5], [5, 7], [7, 9]] 7 true = [[0, 2], [0, 9], [2, 3], [3, 5]] := rfl
  have hn1_7 : isNormCNF [[0, 2], [0, 9], [2, 3], [3, 5]] = true := rfl
  have hr0_9 : restrictCNF [[0, 2], [0, 9], [2, 3], [3, 5], [5, 7], [7, 9]] 9 false = [[0], [7], [2, 3], [3, 5]] := rfl
  have hn0_9 : isNormCNF [[0], [7], [2, 3], [3, 5]] = true := rfl
  have hr1_9 : restrictCNF [[0, 2], [0, 9], [2, 3], [3, 5], [5, 7], [7, 9]] 9 true = [[0, 2], [2, 3], [3, 5], [5, 7]] := rfl
  have hn1_9 : isNormCNF [[0, 2], [2, 3], [3, 5], [5, 7]] = true := rfl
  cnf_first_gate (vs := [0, 2, 3, 5, 7, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_2 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_269 rfl (le_of_ble rfl) s_COVER_W5_260) (fg_km2_d2 hn hn0_0 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_260) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_201) (fg_km2_d2 hn hn1_0 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_260)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_3 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_275 rfl (le_of_ble rfl) s_COVER_W5_263) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_263) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_201) (fg_km2_d2 hn hn1_0 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_263)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_211 rfl (le_of_ble rfl) s_COVER_W5_200) (fg_km2_d2 hn hn0_0 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_200) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_201) (fg_km2_d2 hn hn1_0 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_200)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_272 rfl (le_of_ble rfl) s_COVER_W5_261) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_261) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_201) (fg_km2_d2 hn hn1_0 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_261)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_266 rfl (le_of_ble rfl) s_COVER_W5_262) (fg_km2_d2 hn hn0_0 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_262) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_201) (fg_km2_d2 hn hn1_0 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_262)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_269 rfl (le_of_ble rfl) s_COVER_W5_260) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_263) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_260) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_260)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_269 rfl (le_of_ble rfl) s_COVER_W5_260) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_200) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_260) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_260)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_269 rfl (le_of_ble rfl) s_COVER_W5_260) (fg_km2_d2 hn hn0_2 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_261) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_260) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_260)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_269 rfl (le_of_ble rfl) s_COVER_W5_260) (fg_km2_d2 hn hn0_2 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_262) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_260) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_260)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_211 rfl (le_of_ble rfl) s_COVER_W5_200) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_200) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_263) (fg_km2_d2 hn hn1_3 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_200)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_272 rfl (le_of_ble rfl) s_COVER_W5_261) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_261) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_263) (fg_km2_d2 hn hn1_3 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_261)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_266 rfl (le_of_ble rfl) s_COVER_W5_262) (fg_km2_d2 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_262) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_263) (fg_km2_d2 hn hn1_3 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_262)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_272 rfl (le_of_ble rfl) s_COVER_W5_261) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_261) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_200) (fg_km2_d2 hn hn1_5 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_261)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_266 rfl (le_of_ble rfl) s_COVER_W5_262) (fg_km2_d2 hn hn0_5 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_262) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_200) (fg_km2_d2 hn hn1_5 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_262)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_272 rfl (le_of_ble rfl) s_COVER_W5_261) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_262) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_261) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_261)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_COVER_W5_277 : FcLB (evalCNF [[0, 9], [2, 3], [3, 5], [7, 9], [0, 2, 6], [5, 6, 7]]) 9 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_276

theorem s_COVER_W5_278 : FcLB (evalCNF [[5]]) 0 :=
  cnf_triv [[5]]

theorem s_COVER_W5_279 : FcLB (evalCNF [[5, 6]]) 1 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_278

theorem s_COVER_W5_280 : FcLB (evalCNF [[3], [5, 6]]) 2 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_279

theorem s_COVER_W5_281 : FcLB (evalCNF [[2, 3], [5, 6]]) 3 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_280

theorem s_COVER_W5_282 : FcLB (evalCNF [[2, 3], [3, 4, 5]]) 3 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_264

theorem s_COVER_W5_283 : FcLB (evalCNF [[4, 5], [5, 6]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_W5_284 : FcLB (evalCNF [[2], [4, 5], [5, 6]]) 3 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_283

theorem s_COVER_W5_285 : FcLB (evalCNF [[3], [4, 6], [5, 6]]) 3 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_170

theorem s_COVER_W5_286 : FcLB (evalCNF [[2, 3], [2, 4]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_W5_287 : FcLB (evalCNF [[5], [2, 3], [2, 4]]) 3 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_286

theorem s_COVER_W5_288 : FcLB (evalCNF [[2, 3], [2, 6], [3, 5], [5, 6]]) 3 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_W5_289 : FcLB (evalCNF [[2, 3], [5, 6], [2, 4, 6], [3, 4, 5]]) 6 :=
  have hn : isNormCNF [[2, 3], [5, 6], [2, 4, 6], [3, 4, 5]] = true := rfl
  have hr0_2 : restrictCNF [[2, 3], [5, 6], [2, 4, 6], [3, 4, 5]] 2 false = [[3], [4, 6], [5, 6]] := rfl
  have hr1_2 : restrictCNF [[2, 3], [5, 6], [2, 4, 6], [3, 4, 5]] 2 true = [[5, 6], [3, 4, 5]] := rfl
  have hr0_3 : restrictCNF [[2, 3], [5, 6], [2, 4, 6], [3, 4, 5]] 3 false = [[2], [4, 5], [5, 6]] := rfl
  have hn0_3 : isNormCNF [[2], [4, 5], [5, 6]] = true := rfl
  have hr1_3 : restrictCNF [[2, 3], [5, 6], [2, 4, 6], [3, 4, 5]] 3 true = [[5, 6], [2, 4, 6]] := rfl
  have hn1_3 : isNormCNF [[5, 6], [2, 4, 6]] = true := rfl
  have hr0_4 : restrictCNF [[2, 3], [5, 6], [2, 4, 6], [3, 4, 5]] 4 false = [[2, 3], [2, 6], [3, 5], [5, 6]] := rfl
  have hn0_4 : isNormCNF [[2, 3], [2, 6], [3, 5], [5, 6]] = true := rfl
  have hr1_4 : restrictCNF [[2, 3], [5, 6], [2, 4, 6], [3, 4, 5]] 4 true = [[2, 3], [5, 6]] := rfl
  have hn1_4 : isNormCNF [[2, 3], [5, 6]] = true := rfl
  have hr0_5 : restrictCNF [[2, 3], [5, 6], [2, 4, 6], [3, 4, 5]] 5 false = [[6], [2, 3], [3, 4]] := rfl
  have hn0_5 : isNormCNF [[6], [2, 3], [3, 4]] = true := rfl
  have hr1_5 : restrictCNF [[2, 3], [5, 6], [2, 4, 6], [3, 4, 5]] 5 true = [[2, 3], [2, 4, 6]] := rfl
  have hn1_5 : isNormCNF [[2, 3], [2, 4, 6]] = true := rfl
  have hr0_6 : restrictCNF [[2, 3], [5, 6], [2, 4, 6], [3, 4, 5]] 6 false = [[5], [2, 3], [2, 4]] := rfl
  have hn0_6 : isNormCNF [[5], [2, 3], [2, 4]] = true := rfl
  have hr1_6 : restrictCNF [[2, 3], [5, 6], [2, 4, 6], [3, 4, 5]] 6 true = [[2, 3], [3, 4, 5]] := rfl
  have hn1_6 : isNormCNF [[2, 3], [3, 4, 5]] = true := rfl
  cnf_first_gate (vs := [2, 3, 4, 5, 6]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_285) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_285) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_173) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_173)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_285) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_285) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_173) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_173)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_285) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_285) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_173) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_173)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_285) (fg_km1_d2 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_285) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_173) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_173)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_284) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_284) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_171) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_171)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_284) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_284) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_171) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_171)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_284) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_284) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_171) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_171)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_288) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_288) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_281) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_281)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_287) (fg_km2_d2 hn hn0_4 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_282) (fg_km2_d2 hn hn1_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_287) (fg_km2_d2 hn hn1_4 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_282)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_287) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_282) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_287) (fg_km2_d2 hn hn1_5 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_282)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_COVER_W5_290 : FcLB (evalCNF [[2, 3], [5, 6], [3, 4, 5], [0, 2, 4, 6]]) 7 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_289

theorem s_COVER_W5_291 : FcLB (evalCNF [[9], [2, 3], [5, 6], [3, 4, 5], [0, 2, 4, 6]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_290

theorem s_COVER_W5_292 : FcLB (evalCNF [[0, 9], [7, 9], [0, 4, 6]]) 5 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_196

theorem s_COVER_W5_293 : FcLB (evalCNF [[0, 9], [7, 9], [0, 4, 6], [5, 6, 7]]) 7 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_W5_255 s_COVER_W5_292

theorem s_COVER_W5_294 : FcLB (evalCNF [[3], [0, 9], [7, 9], [0, 4, 6], [5, 6, 7]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_293

theorem s_COVER_W5_295 : FcLB (evalCNF [[0, 9], [4, 5], [7, 9], [5, 6, 7]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_296 : FcLB (evalCNF [[2], [0, 9], [4, 5], [7, 9], [5, 6, 7]]) 7 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_295

theorem s_COVER_W5_297 : FcLB (evalCNF [[0, 9], [2, 3], [7, 9], [3, 4, 5], [5, 6, 7], [0, 2, 4, 6]]) 11 :=
  have hn : isNormCNF [[0, 9], [2, 3], [7, 9], [3, 4, 5], [5, 6, 7], [0, 2, 4, 6]] = true := rfl
  have hr0_0 : restrictCNF [[0, 9], [2, 3], [7, 9], [3, 4, 5], [5, 6, 7], [0, 2, 4, 6]] 0 false = [[9], [2, 3], [2, 4, 6], [3, 4, 5], [5, 6, 7]] := rfl
  have hn0_0 : isNormCNF [[9], [2, 3], [2, 4, 6], [3, 4, 5], [5, 6, 7]] = true := rfl
  have hr1_0 : restrictCNF [[0, 9], [2, 3], [7, 9], [3, 4, 5], [5, 6, 7], [0, 2, 4, 6]] 0 true = [[2, 3], [7, 9], [3, 4, 5], [5, 6, 7]] := rfl
  have hn1_0 : isNormCNF [[2, 3], [7, 9], [3, 4, 5], [5, 6, 7]] = true := rfl
  have hr0_2 : restrictCNF [[0, 9], [2, 3], [7, 9], [3, 4, 5], [5, 6, 7], [0, 2, 4, 6]] 2 false = [[3], [0, 9], [7, 9], [0, 4, 6], [5, 6, 7]] := rfl
  have hn0_2 : isNormCNF [[3], [0, 9], [7, 9], [0, 4, 6], [5, 6, 7]] = true := rfl
  have hr1_2 : restrictCNF [[0, 9], [2, 3], [7, 9], [3, 4, 5], [5, 6, 7], [0, 2, 4, 6]] 2 true = [[0, 9], [7, 9], [3, 4, 5], [5, 6, 7]] := rfl
  have hn1_2 : isNormCNF [[0, 9], [7, 9], [3, 4, 5], [5, 6, 7]] = true := rfl
  have hr0_3 : restrictCNF [[0, 9], [2, 3], [7, 9], [3, 4, 5], [5, 6, 7], [0, 2, 4, 6]] 3 false = [[2], [0, 9], [4, 5], [7, 9], [5, 6, 7]] := rfl
  have hn0_3 : isNormCNF [[2], [0, 9], [4, 5], [7, 9], [5, 6, 7]] = true := rfl
  have hr1_3 : restrictCNF [[0, 9], [2, 3], [7, 9], [3, 4, 5], [5, 6, 7], [0, 2, 4, 6]] 3 true = [[0, 9], [7, 9], [5, 6, 7], [0, 2, 4, 6]] := rfl
  have hn1_3 : isNormCNF [[0, 9], [7, 9], [5, 6, 7], [0, 2, 4, 6]] = true := rfl
  have hr0_4 : restrictCNF [[0, 9], [2, 3], [7, 9], [3, 4, 5], [5, 6, 7], [0, 2, 4, 6]] 4 false = [[0, 9], [2, 3], [3, 5], [7, 9], [0, 2, 6], [5, 6, 7]] := rfl
  have hn0_4 : isNormCNF [[0, 9], [2, 3], [3, 5], [7, 9], [0, 2, 6], [5, 6, 7]] = true := rfl
  have hr1_4 : restrictCNF [[0, 9], [2, 3], [7, 9], [3, 4, 5], [5, 6, 7], [0, 2, 4, 6]] 4 true = [[0, 9], [2, 3], [7, 9], [5, 6, 7]] := rfl
  have hn1_4 : isNormCNF [[0, 9], [2, 3], [7, 9], [5, 6, 7]] = true := rfl
  have hr0_5 : restrictCNF [[0, 9], [2, 3], [7, 9], [3, 4, 5], [5, 6, 7], [0, 2, 4, 6]] 5 false = [[0, 9], [2, 3], [3, 4], [6, 7], [7, 9], [0, 2, 4, 6]] := rfl
  have hr1_5 : restrictCNF [[0, 9], [2, 3], [7, 9], [3, 4, 5], [5, 6, 7], [0, 2, 4, 6]] 5 true = [[0, 9], [2, 3], [7, 9], [0, 2, 4, 6]] := rfl
  have hn1_5 : isNormCNF [[0, 9], [2, 3], [7, 9], [0, 2, 4, 6]] = true := rfl
  have hr0_6 : restrictCNF [[0, 9], [2, 3], [7, 9], [3, 4, 5], [5, 6, 7], [0, 2, 4, 6]] 6 false = [[0, 9], [2, 3], [5, 7], [7, 9], [0, 2, 4], [3, 4, 5]] := rfl
  have hn0_6 : isNormCNF [[0, 9], [2, 3], [5, 7], [7, 9], [0, 2, 4], [3, 4, 5]] = true := rfl
  have hr1_6 : restrictCNF [[0, 9], [2, 3], [7, 9], [3, 4, 5], [5, 6, 7], [0, 2, 4, 6]] 6 true = [[0, 9], [2, 3], [7, 9], [3, 4, 5]] := rfl
  have hn1_6 : isNormCNF [[0, 9], [2, 3], [7, 9], [3, 4, 5]] = true := rfl
  have hr0_7 : restrictCNF [[0, 9], [2, 3], [7, 9], [3, 4, 5], [5, 6, 7], [0, 2, 4, 6]] 7 false = [[9], [2, 3], [5, 6], [3, 4, 5], [0, 2, 4, 6]] := rfl
  have hn0_7 : isNormCNF [[9], [2, 3], [5, 6], [3, 4, 5], [0, 2, 4, 6]] = true := rfl
  have hr1_7 : restrictCNF [[0, 9], [2, 3], [7, 9], [3, 4, 5], [5, 6, 7], [0, 2, 4, 6]] 7 true = [[0, 9], [2, 3], [3, 4, 5], [0, 2, 4, 6]] := rfl
  have hn1_7 : isNormCNF [[0, 9], [2, 3], [3, 4, 5], [0, 2, 4, 6]] = true := rfl
  have hr0_9 : restrictCNF [[0, 9], [2, 3], [7, 9], [3, 4, 5], [5, 6, 7], [0, 2, 4, 6]] 9 false = [[0], [7], [2, 3], [3, 4, 5]] := rfl
  have hn0_9 : isNormCNF [[0], [7], [2, 3], [3, 4, 5]] = true := rfl
  have hr1_9 : restrictCNF [[0, 9], [2, 3], [7, 9], [3, 4, 5], [5, 6, 7], [0, 2, 4, 6]] 9 true = [[2, 3], [3, 4, 5], [5, 6, 7], [0, 2, 4, 6]] := rfl
  have hn1_9 : isNormCNF [[2, 3], [3, 4, 5], [5, 6, 7], [0, 2, 4, 6]] = true := rfl
  cnf_first_gate (vs := [0, 2, 3, 4, 5, 6, 7, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_259) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_259) (fg_km2_d2 hn hn1_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_294) (fg_km3 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_259)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_259) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_199) (fg_km3 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_259) (fg_km2_d2 hn hn1_0 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_199)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_259) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_259) (fg_km2_d2 hn hn1_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_277) (fg_km3 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_259)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_258) (fg_km1_d2 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_259) (fg_km2_d2 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_258) (fg_km4 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_258)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_222) (fg_km1_d2 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_259) (fg_km2_d2 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_222) (fg_km4 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_222)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_291) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_230) (fg_km2_d2 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_291) (fg_km2_d2 hn hn1_0 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_230)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_259) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_259) (fg_km3 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_259) (fg_km2_d2 hn hn1_0 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_193)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_294) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_199) (fg_km6 hn hn1_2 hr1_2 hr0_3 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_296 rfl (le_of_ble rfl) s_COVER_W5_199) (fg_km2_d2 hn hn1_2 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_199)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_294) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_294) (fg_km2_d2 hn hn1_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_277) (fg_km4 hn hn1_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_277)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_258) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_294) (fg_km2_d2 hn hn1_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_258) (fg_km4 hn hn1_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_258)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_222) (fg_km1_d2 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_294) (fg_km2_d2 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_222) (fg_km4 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_222)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_291) (fg_km2_d2 hn hn0_2 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_230) (fg_km2_d2 hn hn1_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_291) (fg_km2_d2 hn hn1_2 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_230)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_294) (fg_km2_d2 hn hn0_2 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_193) (fg_km4 hn hn1_2 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_193) (fg_km2_d2 hn hn1_2 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_193)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_277) (fg_km4 hn hn0_3 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_277) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_199) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_199)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_258) (fg_km4 hn hn0_3 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_258) (fg_km2_d2 hn hn1_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_258) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_199)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_222) (fg_km4 hn hn0_3 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_222) (fg_km2_d2 hn hn1_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_222) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_199)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_291) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_230) (fg_km2_d2 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_291) (fg_km2_d2 hn hn1_3 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_230)) (forall_mem_cons (forall_bool2 (fg_km4 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_193) (fg_km2_d2 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_193) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_199) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_199)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_258) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_277) (fg_km2_d2 hn hn1_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_258) (fg_km4 hn hn1_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_258)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_222) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_277) (fg_km2_d2 hn hn1_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_222) (fg_km4 hn hn1_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_222)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_291) (fg_km2_d2 hn hn0_4 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_230) (fg_km2_d2 hn hn1_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_291) (fg_km2_d2 hn hn1_4 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_230)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_277) (fg_km2_d2 hn hn0_4 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_193) (fg_km4 hn hn1_4 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_193) (fg_km2_d2 hn hn1_4 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_193)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_258) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_258) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_222) (fg_km3 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_258)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_258) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_258) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_291) (fg_km2_d2 hn hn1_5 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_230)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_258) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_258) (fg_km3 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_258) (fg_km2_d2 hn hn1_5 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_193)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_222) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_222) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_291) (fg_km2_d2 hn hn1_6 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_230)) (forall_mem_cons (forall_bool2 (fg_km1_d1 hn hr0_6 rfl (le_of_ble rfl) s_COVER_W5_222) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_222) (fg_km4 hn hn1_6 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_193) (fg_km2_d2 hn hn1_6 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_193)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_291) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_291) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_230) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_230)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_W5_298 : FcLB (evalCNF [[4, 6]]) 1 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_166

theorem s_COVER_W5_299 : FcLB (evalCNF [[4, 5]]) 1 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_278

theorem s_COVER_W5_300 : FcLB (evalCNF [[6]]) 0 :=
  cnf_triv [[6]]

theorem s_COVER_W5_301 : FcLB (evalCNF [[4], [6]]) 1 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_300

theorem s_COVER_W5_302 : FcLB (evalCNF [[5]]) 0 :=
  cnf_triv [[5]]

theorem s_COVER_W5_303 : FcLB (evalCNF [[4], [5]]) 1 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_302

theorem s_COVER_W5_304 : FcLB (evalCNF [[4, 5], [4, 6], [5, 6]]) 4 :=
  have hn : isNormCNF [[4, 5], [4, 6], [5, 6]] = true := rfl
  have hr0_4 : restrictCNF [[4, 5], [4, 6], [5, 6]] 4 false = [[5], [6]] := rfl
  have hn0_4 : isNormCNF [[5], [6]] = true := rfl
  have hr1_4 : restrictCNF [[4, 5], [4, 6], [5, 6]] 4 true = [[5, 6]] := rfl
  have hn1_4 : isNormCNF [[5, 6]] = true := rfl
  have hr0_5 : restrictCNF [[4, 5], [4, 6], [5, 6]] 5 false = [[4], [6]] := rfl
  have hr1_5 : restrictCNF [[4, 5], [4, 6], [5, 6]] 5 true = [[4, 6]] := rfl
  have hr0_6 : restrictCNF [[4, 5], [4, 6], [5, 6]] 6 false = [[4], [5]] := rfl
  have hn0_6 : isNormCNF [[4], [5]] = true := rfl
  have hr1_6 : restrictCNF [[4, 5], [4, 6], [5, 6]] 6 true = [[4, 5]] := rfl
  have hn1_6 : isNormCNF [[4, 5]] = true := rfl
  cnf_first_gate (vs := [4, 5, 6]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_301) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_298) (fg_km2_d2 hn hn1_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_301) (fg_km2_d2 hn hn1_4 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_298)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_303) (fg_km2_d2 hn hn0_4 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_299) (fg_km2_d2 hn hn1_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_303) (fg_km2_d2 hn hn1_4 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_299)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_301) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_301) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_298) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_298)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩

theorem s_COVER_W5_305 : FcLB (evalCNF [[4, 5], [5, 6], [0, 4, 6]]) 5 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_304

theorem s_COVER_W5_306 : FcLB (evalCNF [[4, 5], [0, 4, 6], [5, 6, 7]]) 6 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_305

theorem s_COVER_W5_307 : FcLB (evalCNF [[0, 4, 6], [3, 4, 5], [5, 6, 7]]) 7 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_306

theorem s_COVER_W5_308 : FcLB (evalCNF [[1, 3], [0, 4, 6], [3, 4, 5], [5, 6, 7]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_307

theorem s_COVER_W5_309 : FcLB (evalCNF [[0, 1], [0, 4], [1, 3], [3, 4, 5]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_310 : FcLB (evalCNF [[0, 4], [1, 3], [3, 4, 5]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_311 : FcLB (evalCNF [[0, 4], [1, 3], [0, 1, 9], [3, 4, 5]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_W5_309 s_COVER_W5_310

theorem s_COVER_W5_312 : FcLB (evalCNF [[1, 3], [0, 1, 9], [0, 4, 6], [3, 4, 5]]) 8 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_311

theorem s_COVER_W5_313 : FcLB (evalCNF [[0, 6], [0, 9], [7, 9], [5, 6, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_314 : FcLB (evalCNF [[0, 6], [7, 9], [5, 6, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_315 : FcLB (evalCNF [[0, 6], [7, 9], [0, 1, 9], [5, 6, 7]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_W5_313 s_COVER_W5_314

theorem s_COVER_W5_316 : FcLB (evalCNF [[7, 9], [0, 1, 9], [0, 4, 6], [5, 6, 7]]) 8 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_315

theorem s_COVER_W5_317 : FcLB (evalCNF [[1, 3], [0, 1, 9], [0, 4, 6], [3, 4, 5]]) 8 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_311

theorem s_COVER_W5_318 : FcLB (evalCNF [[4, 6]]) 1 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_0

theorem s_COVER_W5_319 : FcLB (evalCNF [[4], [6]]) 1 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_185

theorem s_COVER_W5_320 : FcLB (evalCNF [[5], [6]]) 1 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_302

theorem s_COVER_W5_321 : FcLB (evalCNF [[4, 5], [4, 6], [5, 6]]) 4 :=
  have hn : isNormCNF [[4, 5], [4, 6], [5, 6]] = true := rfl
  have hr0_4 : restrictCNF [[4, 5], [4, 6], [5, 6]] 4 false = [[5], [6]] := rfl
  have hn0_4 : isNormCNF [[5], [6]] = true := rfl
  have hr1_4 : restrictCNF [[4, 5], [4, 6], [5, 6]] 4 true = [[5, 6]] := rfl
  have hn1_4 : isNormCNF [[5, 6]] = true := rfl
  have hr0_5 : restrictCNF [[4, 5], [4, 6], [5, 6]] 5 false = [[4], [6]] := rfl
  have hr1_5 : restrictCNF [[4, 5], [4, 6], [5, 6]] 5 true = [[4, 6]] := rfl
  have hr0_6 : restrictCNF [[4, 5], [4, 6], [5, 6]] 6 false = [[4], [5]] := rfl
  have hn0_6 : isNormCNF [[4], [5]] = true := rfl
  have hr1_6 : restrictCNF [[4, 5], [4, 6], [5, 6]] 6 true = [[4, 5]] := rfl
  have hn1_6 : isNormCNF [[4, 5]] = true := rfl
  cnf_first_gate (vs := [4, 5, 6]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_319) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_318) (fg_km2_d2 hn hn1_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_319) (fg_km2_d2 hn hn1_4 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_318)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_320) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_320) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_279) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_279)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_319) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_319) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_318) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_318)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩

theorem s_COVER_W5_322 : FcLB (evalCNF [[4, 5], [5, 6], [0, 4, 6]]) 5 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_321

theorem s_COVER_W5_323 : FcLB (evalCNF [[5, 6], [0, 4, 6], [3, 4, 5]]) 6 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_322

theorem s_COVER_W5_324 : FcLB (evalCNF [[0, 4, 6], [3, 4, 5], [5, 6, 7]]) 7 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_323

theorem s_COVER_W5_325 : FcLB (evalCNF [[7, 9], [0, 4, 6], [3, 4, 5], [5, 6, 7]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_324

theorem s_COVER_W5_326 : FcLB (evalCNF [[0, 6], [1, 3], [3, 5], [5, 6, 7]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_327 : FcLB (evalCNF [[0, 6], [0, 9], [7, 9], [5, 6, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_328 : FcLB (evalCNF [[0, 6], [7, 9], [5, 6, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_329 : FcLB (evalCNF [[0, 6], [7, 9], [0, 1, 9], [5, 6, 7]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_W5_327 s_COVER_W5_328

theorem s_COVER_W5_330 : FcLB (evalCNF [[1, 3], [3, 5], [7, 9], [5, 6, 7]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_331 : FcLB (evalCNF [[0, 6], [1, 3], [3, 5], [0, 1, 9]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_332 : FcLB (evalCNF [[0, 6], [3, 5], [5, 6, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_333 : FcLB (evalCNF [[3, 5], [7, 9], [5, 6, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_334 : FcLB (evalCNF [[0, 6]]) 1 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_166

theorem s_COVER_W5_335 : FcLB (evalCNF [[5], [0, 6]]) 2 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_334

theorem s_COVER_W5_336 : FcLB (evalCNF [[0, 6], [3, 5]]) 3 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_335

theorem s_COVER_W5_337 : FcLB (evalCNF [[7], [0, 6], [3, 5]]) 4 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_336

theorem s_COVER_W5_338 : FcLB (evalCNF [[7, 9]]) 1 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_49

theorem s_COVER_W5_339 : FcLB (evalCNF [[5], [7, 9]]) 2 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_338

theorem s_COVER_W5_340 : FcLB (evalCNF [[3, 5], [7, 9]]) 3 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_339

theorem s_COVER_W5_341 : FcLB (evalCNF [[6], [3, 5], [7, 9]]) 4 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_340

theorem s_COVER_W5_342 : FcLB (evalCNF [[3, 5]]) 1 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_278

theorem s_COVER_W5_343 : FcLB (evalCNF [[6], [3, 5]]) 2 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_342

theorem s_COVER_W5_344 : FcLB (evalCNF [[6], [7], [3, 5]]) 3 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_343

theorem s_COVER_W5_345 : FcLB (evalCNF [[0, 6], [3, 5], [7, 9], [5, 6, 7]]) 7 :=
  cnf_f1_pair_cc (v1 := 9) (v2 := 0) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_W5_332 s_COVER_W5_333 s_COVER_W5_337 s_COVER_W5_341 s_COVER_W5_344

theorem s_COVER_W5_346 : FcLB (evalCNF [[1, 3], [3, 5], [7, 9], [0, 1, 9]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_347 : FcLB (evalCNF [[1, 3], [1, 9], [3, 5], [7, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_348 : FcLB (evalCNF [[6], [1, 3], [1, 9], [3, 5], [7, 9]]) 6 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_347

theorem s_COVER_W5_349 : FcLB (evalCNF [[0, 1], [0, 6], [1, 3], [3, 5]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_350 : FcLB (evalCNF [[7], [0, 1], [0, 6], [1, 3], [3, 5]]) 6 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_349

theorem s_COVER_W5_351 : FcLB (evalCNF [[3], [0, 6], [0, 9], [7, 9], [5, 6, 7]]) 6 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_313

theorem s_COVER_W5_352 : FcLB (evalCNF [[1, 3], [3, 5], [5, 7], [7, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_353 : FcLB (evalCNF [[0], [1, 3], [3, 5], [5, 7], [7, 9]]) 6 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_352

theorem s_COVER_W5_354 : FcLB (evalCNF [[0, 6], [1, 3], [3, 5], [5, 6]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_355 : FcLB (evalCNF [[9], [0, 6], [1, 3], [3, 5], [5, 6]]) 6 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_354

theorem s_COVER_W5_356 : FcLB (evalCNF [[1, 3], [7, 9], [0, 1, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_357 : FcLB (evalCNF [[0, 6], [7, 9], [0, 1, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_358 : FcLB (evalCNF [[1, 3]]) 1 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_19

theorem s_COVER_W5_359 : FcLB (evalCNF [[9], [1, 3]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_358

theorem s_COVER_W5_360 : FcLB (evalCNF [[1, 3], [7, 9]]) 3 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_359

theorem s_COVER_W5_361 : FcLB (evalCNF [[0], [1, 3], [7, 9]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_360

theorem s_COVER_W5_362 : FcLB (evalCNF [[9], [0, 6]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_334

theorem s_COVER_W5_363 : FcLB (evalCNF [[0, 6], [7, 9]]) 3 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_362

theorem s_COVER_W5_364 : FcLB (evalCNF [[1], [0, 6], [7, 9]]) 4 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_363

theorem s_COVER_W5_365 : FcLB (evalCNF [[1], [7, 9]]) 2 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_338

theorem s_COVER_W5_366 : FcLB (evalCNF [[0], [1], [7, 9]]) 3 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_365

theorem s_COVER_W5_367 : FcLB (evalCNF [[0, 6], [1, 3], [7, 9], [0, 1, 9]]) 7 :=
  cnf_f1_pair_cc (v1 := 6) (v2 := 3) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_W5_356 s_COVER_W5_357 s_COVER_W5_361 s_COVER_W5_364 s_COVER_W5_366

theorem s_COVER_W5_368 : FcLB (evalCNF [[0, 6], [6, 7], [7, 9], [0, 1, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_369 : FcLB (evalCNF [[3], [0, 6], [6, 7], [7, 9], [0, 1, 9]]) 6 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_368

theorem s_COVER_W5_370 : FcLB (evalCNF [[0, 6], [1, 3], [3, 5], [7, 9], [0, 1, 9], [5, 6, 7]]) 9 :=
  have hn : isNormCNF [[0, 6], [1, 3], [3, 5], [7, 9], [0, 1, 9], [5, 6, 7]] = true := rfl
  have hr0_0 : restrictCNF [[0, 6], [1, 3], [3, 5], [7, 9], [0, 1, 9], [5, 6, 7]] 0 false = [[6], [1, 3], [1, 9], [3, 5], [7, 9]] := rfl
  have hn0_0 : isNormCNF [[6], [1, 3], [1, 9], [3, 5], [7, 9]] = true := rfl
  have hr1_0 : restrictCNF [[0, 6], [1, 3], [3, 5], [7, 9], [0, 1, 9], [5, 6, 7]] 0 true = [[1, 3], [3, 5], [7, 9], [5, 6, 7]] := rfl
  have hn1_0 : isNormCNF [[1, 3], [3, 5], [7, 9], [5, 6, 7]] = true := rfl
  have hr0_1 : restrictCNF [[0, 6], [1, 3], [3, 5], [7, 9], [0, 1, 9], [5, 6, 7]] 1 false = [[3], [0, 6], [0, 9], [7, 9], [5, 6, 7]] := rfl
  have hn0_1 : isNormCNF [[3], [0, 6], [0, 9], [7, 9], [5, 6, 7]] = true := rfl
  have hr1_1 : restrictCNF [[0, 6], [1, 3], [3, 5], [7, 9], [0, 1, 9], [5, 6, 7]] 1 true = [[0, 6], [3, 5], [7, 9], [5, 6, 7]] := rfl
  have hn1_1 : isNormCNF [[0, 6], [3, 5], [7, 9], [5, 6, 7]] = true := rfl
  have hr0_3 : restrictCNF [[0, 6], [1, 3], [3, 5], [7, 9], [0, 1, 9], [5, 6, 7]] 3 false = [[1], [5], [0, 6], [7, 9]] := rfl
  have hn0_3 : isNormCNF [[1], [5], [0, 6], [7, 9]] = true := rfl
  have hr1_3 : restrictCNF [[0, 6], [1, 3], [3, 5], [7, 9], [0, 1, 9], [5, 6, 7]] 3 true = [[0, 6], [7, 9], [0, 1, 9], [5, 6, 7]] := rfl
  have hn1_3 : isNormCNF [[0, 6], [7, 9], [0, 1, 9], [5, 6, 7]] = true := rfl
  have hr0_5 : restrictCNF [[0, 6], [1, 3], [3, 5], [7, 9], [0, 1, 9], [5, 6, 7]] 5 false = [[3], [0, 6], [6, 7], [7, 9], [0, 1, 9]] := rfl
  have hn0_5 : isNormCNF [[3], [0, 6], [6, 7], [7, 9], [0, 1, 9]] = true := rfl
  have hr1_5 : restrictCNF [[0, 6], [1, 3], [3, 5], [7, 9], [0, 1, 9], [5, 6, 7]] 5 true = [[0, 6], [1, 3], [7, 9], [0, 1, 9]] := rfl
  have hn1_5 : isNormCNF [[0, 6], [1, 3], [7, 9], [0, 1, 9]] = true := rfl
  have hr0_6 : restrictCNF [[0, 6], [1, 3], [3, 5], [7, 9], [0, 1, 9], [5, 6, 7]] 6 false = [[0], [1, 3], [3, 5], [5, 7], [7, 9]] := rfl
  have hn0_6 : isNormCNF [[0], [1, 3], [3, 5], [5, 7], [7, 9]] = true := rfl
  have hr1_6 : restrictCNF [[0, 6], [1, 3], [3, 5], [7, 9], [0, 1, 9], [5, 6, 7]] 6 true = [[1, 3], [3, 5], [7, 9], [0, 1, 9]] := rfl
  have hn1_6 : isNormCNF [[1, 3], [3, 5], [7, 9], [0, 1, 9]] = true := rfl
  have hr0_7 : restrictCNF [[0, 6], [1, 3], [3, 5], [7, 9], [0, 1, 9], [5, 6, 7]] 7 false = [[9], [0, 6], [1, 3], [3, 5], [5, 6]] := rfl
  have hr1_7 : restrictCNF [[0, 6], [1, 3], [3, 5], [7, 9], [0, 1, 9], [5, 6, 7]] 7 true = [[0, 6], [1, 3], [3, 5], [0, 1, 9]] := rfl
  have hr0_9 : restrictCNF [[0, 6], [1, 3], [3, 5], [7, 9], [0, 1, 9], [5, 6, 7]] 9 false = [[7], [0, 1], [0, 6], [1, 3], [3, 5]] := rfl
  have hn0_9 : isNormCNF [[7], [0, 1], [0, 6], [1, 3], [3, 5]] = true := rfl
  have hr1_9 : restrictCNF [[0, 6], [1, 3], [3, 5], [7, 9], [0, 1, 9], [5, 6, 7]] 9 true = [[0, 6], [1, 3], [3, 5], [5, 6, 7]] := rfl
  have hn1_9 : isNormCNF [[0, 6], [1, 3], [3, 5], [5, 6, 7]] = true := rfl
  cnf_first_gate (vs := [0, 1, 3, 5, 6, 7, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W5_348) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W5_348) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W5_330) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W5_330)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_348) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_329) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_330) (fg_km2_d2 hn hn1_0 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_329)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_348) (fg_km1_d2 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_348) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_330) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_330)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_348) (fg_km1_d2 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_348) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_330) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_330)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_355) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_331) (fg_km2_d2 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_355) (fg_km2_d2 hn hn1_0 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_331)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_348) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_348) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_330) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_330)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_351) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_329) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_345) (fg_km2_d2 hn hn1_1 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_329)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_351) (fg_km1_d2 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_351) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_345) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_345)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_353) (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_346) (fg_km2_d2 hn hn1_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_353) (fg_km2_d2 hn hn1_1 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_346)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_355) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_331) (fg_km2_d2 hn hn1_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_355) (fg_km2_d2 hn hn1_1 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_331)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_350) (fg_km2_d2 hn hn0_1 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_326) (fg_km2_d2 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_350) (fg_km2_d2 hn hn1_1 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_326)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_369) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_367) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_329) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_329)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_353) (fg_km2_d2 hn hn0_3 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_346) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_329) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_329)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_355) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_331) (fg_km2_d2 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_355) (fg_km2_d2 hn hn1_3 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_331)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_350) (fg_km2_d2 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_326) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_329) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_329)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_353) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_346) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_353) (fg_km2_d2 hn hn1_5 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_346)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_355) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_331) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_355) (fg_km2_d2 hn hn1_5 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_331)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_350) (fg_km2_d2 hn hn0_5 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_326) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_350) (fg_km2_d2 hn hn1_5 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_326)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_355) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_331) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_355) (fg_km2_d2 hn hn1_6 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_331)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_350) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_326) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_350) (fg_km2_d2 hn hn1_6 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_326)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_355) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_355) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_331) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_331)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_W5_371 : FcLB (evalCNF [[1, 3], [1, 9], [3, 4], [4, 6]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_372 : FcLB (evalCNF [[1, 9], [4, 6], [6, 7], [7, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_373 : FcLB (evalCNF [[1, 3], [1, 9], [6, 7], [7, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_374 : FcLB (evalCNF [[3, 4], [4, 6], [6, 7], [7, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_375 : FcLB (evalCNF [[1, 3], [3, 4], [4, 6], [6, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_376 : FcLB (evalCNF [[1, 3], [1, 9], [3, 4], [7, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_377 : FcLB (evalCNF [[1, 9], [7, 9]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_W5_378 : FcLB (evalCNF [[3], [1, 9], [7, 9]]) 3 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_377

theorem s_COVER_W5_379 : FcLB (evalCNF [[3], [6], [1, 9], [7, 9]]) 4 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_378

theorem s_COVER_W5_380 : FcLB (evalCNF [[1, 3], [3, 4]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_W5_381 : FcLB (evalCNF [[9], [1, 3], [3, 4]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_380

theorem s_COVER_W5_382 : FcLB (evalCNF [[6], [9], [1, 3], [3, 4]]) 4 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_381

theorem s_COVER_W5_383 : FcLB (evalCNF [[6, 7], [7, 9]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_W5_384 : FcLB (evalCNF [[4], [6, 7], [7, 9]]) 3 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_383

theorem s_COVER_W5_385 : FcLB (evalCNF [[1], [4], [6, 7], [7, 9]]) 4 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_384

theorem s_COVER_W5_386 : FcLB (evalCNF [[3, 4], [4, 6]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_W5_387 : FcLB (evalCNF [[7], [3, 4], [4, 6]]) 3 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_386

theorem s_COVER_W5_388 : FcLB (evalCNF [[1], [7], [3, 4], [4, 6]]) 4 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_387

theorem s_COVER_W5_389 : FcLB (evalCNF [[4, 6], [6, 7]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_W5_390 : FcLB (evalCNF [[3], [4, 6], [6, 7]]) 3 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_389

theorem s_COVER_W5_391 : FcLB (evalCNF [[3], [9], [4, 6], [6, 7]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_390

theorem s_COVER_W5_392 : FcLB (evalCNF [[1, 3], [1, 9], [3, 4], [4, 6], [6, 7], [7, 9]]) 8 :=
  have hn : isNormCNF [[1, 3], [1, 9], [3, 4], [4, 6], [6, 7], [7, 9]] = true := rfl
  have hr0_1 : restrictCNF [[1, 3], [1, 9], [3, 4], [4, 6], [6, 7], [7, 9]] 1 false = [[3], [9], [4, 6], [6, 7]] := rfl
  have hn0_1 : isNormCNF [[3], [9], [4, 6], [6, 7]] = true := rfl
  have hr1_1 : restrictCNF [[1, 3], [1, 9], [3, 4], [4, 6], [6, 7], [7, 9]] 1 true = [[3, 4], [4, 6], [6, 7], [7, 9]] := rfl
  have hn1_1 : isNormCNF [[3, 4], [4, 6], [6, 7], [7, 9]] = true := rfl
  have hr0_3 : restrictCNF [[1, 3], [1, 9], [3, 4], [4, 6], [6, 7], [7, 9]] 3 false = [[1], [4], [6, 7], [7, 9]] := rfl
  have hn0_3 : isNormCNF [[1], [4], [6, 7], [7, 9]] = true := rfl
  have hr1_3 : restrictCNF [[1, 3], [1, 9], [3, 4], [4, 6], [6, 7], [7, 9]] 3 true = [[1, 9], [4, 6], [6, 7], [7, 9]] := rfl
  have hn1_3 : isNormCNF [[1, 9], [4, 6], [6, 7], [7, 9]] = true := rfl
  have hr0_4 : restrictCNF [[1, 3], [1, 9], [3, 4], [4, 6], [6, 7], [7, 9]] 4 false = [[3], [6], [1, 9], [7, 9]] := rfl
  have hn0_4 : isNormCNF [[3], [6], [1, 9], [7, 9]] = true := rfl
  have hr1_4 : restrictCNF [[1, 3], [1, 9], [3, 4], [4, 6], [6, 7], [7, 9]] 4 true = [[1, 3], [1, 9], [6, 7], [7, 9]] := rfl
  have hn1_4 : isNormCNF [[1, 3], [1, 9], [6, 7], [7, 9]] = true := rfl
  have hr0_6 : restrictCNF [[1, 3], [1, 9], [3, 4], [4, 6], [6, 7], [7, 9]] 6 false = [[4], [7], [1, 3], [1, 9]] := rfl
  have hn0_6 : isNormCNF [[4], [7], [1, 3], [1, 9]] = true := rfl
  have hr1_6 : restrictCNF [[1, 3], [1, 9], [3, 4], [4, 6], [6, 7], [7, 9]] 6 true = [[1, 3], [1, 9], [3, 4], [7, 9]] := rfl
  have hn1_6 : isNormCNF [[1, 3], [1, 9], [3, 4], [7, 9]] = true := rfl
  have hr0_7 : restrictCNF [[1, 3], [1, 9], [3, 4], [4, 6], [6, 7], [7, 9]] 7 false = [[6], [9], [1, 3], [3, 4]] := rfl
  have hn0_7 : isNormCNF [[6], [9], [1, 3], [3, 4]] = true := rfl
  have hr1_7 : restrictCNF [[1, 3], [1, 9], [3, 4], [4, 6], [6, 7], [7, 9]] 7 true = [[1, 3], [1, 9], [3, 4], [4, 6]] := rfl
  have hr0_9 : restrictCNF [[1, 3], [1, 9], [3, 4], [4, 6], [6, 7], [7, 9]] 9 false = [[1], [7], [3, 4], [4, 6]] := rfl
  have hn0_9 : isNormCNF [[1], [7], [3, 4], [4, 6]] = true := rfl
  have hr1_9 : restrictCNF [[1, 3], [1, 9], [3, 4], [4, 6], [6, 7], [7, 9]] 9 true = [[1, 3], [3, 4], [4, 6], [6, 7]] := rfl
  have hn1_9 : isNormCNF [[1, 3], [3, 4], [4, 6], [6, 7]] = true := rfl
  cnf_first_gate (vs := [1, 3, 4, 6, 7, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_3 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_385 rfl (le_of_ble rfl) s_COVER_W5_372) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_372) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_374) (fg_km2_d2 hn hn1_1 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_372)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_4 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_379 rfl (le_of_ble rfl) s_COVER_W5_373) (fg_km2_d2 hn hn0_1 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_373) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_374) (fg_km2_d2 hn hn1_1 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_373)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_391 rfl (le_of_ble rfl) s_COVER_W5_374) (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_376) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_374) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_374)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_382 rfl (le_of_ble rfl) s_COVER_W5_371) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_371) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_374) (fg_km2_d2 hn hn1_1 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_371)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_391 rfl (le_of_ble rfl) s_COVER_W5_374) (fg_km2_d2 hn hn0_1 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_375) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_374) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_374)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_385 rfl (le_of_ble rfl) s_COVER_W5_372) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_373) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_372) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_372)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_385 rfl (le_of_ble rfl) s_COVER_W5_372) (fg_km2_d2 hn hn0_3 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_376) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_372) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_372)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_382 rfl (le_of_ble rfl) s_COVER_W5_371) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_371) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_372) (fg_km2_d2 hn hn1_3 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_371)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_385 rfl (le_of_ble rfl) s_COVER_W5_372) (fg_km2_d2 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_375) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_372) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_372)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_379 rfl (le_of_ble rfl) s_COVER_W5_373) (fg_km2_d2 hn hn0_4 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_376) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_373) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_373)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_382 rfl (le_of_ble rfl) s_COVER_W5_371) (fg_km2_d2 hn hn0_4 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_371) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_373) (fg_km2_d2 hn hn1_4 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_371)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_379 rfl (le_of_ble rfl) s_COVER_W5_373) (fg_km2_d2 hn hn0_4 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_375) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_373) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_373)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_382 rfl (le_of_ble rfl) s_COVER_W5_371) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_371) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_376) (fg_km2_d2 hn hn1_6 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_371)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_388 rfl (le_of_ble rfl) s_COVER_W5_375) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_375) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_376) (fg_km2_d2 hn hn1_6 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_375)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_382 rfl (le_of_ble rfl) s_COVER_W5_371) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_375) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_371) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_371)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_COVER_W5_393 : FcLB (evalCNF [[1, 3], [1, 9], [4, 6], [7, 9], [3, 4, 5], [5, 6, 7]]) 9 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_392

theorem s_COVER_W5_394 : FcLB (evalCNF [[1, 3], [7, 9], [0, 1, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_395 : FcLB (evalCNF [[0, 6], [1, 3], [0, 1, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_396 : FcLB (evalCNF [[1, 3], [7, 9]]) 3 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_365

theorem s_COVER_W5_397 : FcLB (evalCNF [[0], [1, 3], [7, 9]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_396

theorem s_COVER_W5_398 : FcLB (evalCNF [[1], [0, 6]]) 2 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_334

theorem s_COVER_W5_399 : FcLB (evalCNF [[0, 6], [1, 3]]) 3 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_398

theorem s_COVER_W5_400 : FcLB (evalCNF [[9], [0, 6], [1, 3]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_399

theorem s_COVER_W5_401 : FcLB (evalCNF [[0], [9], [1, 3]]) 3 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_359

theorem s_COVER_W5_402 : FcLB (evalCNF [[0, 6], [1, 3], [7, 9], [0, 1, 9]]) 7 :=
  cnf_f1_pair_cc (v1 := 6) (v2 := 7) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_W5_394 s_COVER_W5_395 s_COVER_W5_397 s_COVER_W5_400 s_COVER_W5_401

theorem s_COVER_W5_403 : FcLB (evalCNF [[1, 3], [7, 9], [0, 1, 9], [0, 4, 6]]) 8 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_402

theorem s_COVER_W5_404 : FcLB (evalCNF [[1, 3], [7, 9], [0, 1, 9], [0, 4, 6]]) 8 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_402

theorem s_COVER_W5_405 : FcLB (evalCNF [[0, 9], [7, 9], [5, 6, 7]]) 5 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_235

theorem s_COVER_W5_406 : FcLB (evalCNF [[0, 9], [7, 9], [0, 4, 6], [5, 6, 7]]) 7 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_W5_313 s_COVER_W5_405

theorem s_COVER_W5_407 : FcLB (evalCNF [[3], [0, 9], [7, 9], [0, 4, 6], [5, 6, 7]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_406

theorem s_COVER_W5_408 : FcLB (evalCNF [[3], [0, 9], [7, 9], [0, 4, 6], [5, 6, 7]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_406

theorem s_COVER_W5_409 : FcLB (evalCNF [[4, 5]]) 1 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_0

theorem s_COVER_W5_410 : FcLB (evalCNF [[4], [5]]) 1 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_185

theorem s_COVER_W5_411 : FcLB (evalCNF [[5], [6]]) 1 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_300

theorem s_COVER_W5_412 : FcLB (evalCNF [[4, 5], [4, 6], [5, 6]]) 4 :=
  have hn : isNormCNF [[4, 5], [4, 6], [5, 6]] = true := rfl
  have hr0_4 : restrictCNF [[4, 5], [4, 6], [5, 6]] 4 false = [[5], [6]] := rfl
  have hn0_4 : isNormCNF [[5], [6]] = true := rfl
  have hr1_4 : restrictCNF [[4, 5], [4, 6], [5, 6]] 4 true = [[5, 6]] := rfl
  have hn1_4 : isNormCNF [[5, 6]] = true := rfl
  have hr0_5 : restrictCNF [[4, 5], [4, 6], [5, 6]] 5 false = [[4], [6]] := rfl
  have hn0_5 : isNormCNF [[4], [6]] = true := rfl
  have hr1_5 : restrictCNF [[4, 5], [4, 6], [5, 6]] 5 true = [[4, 6]] := rfl
  have hn1_5 : isNormCNF [[4, 6]] = true := rfl
  have hr0_6 : restrictCNF [[4, 5], [4, 6], [5, 6]] 6 false = [[4], [5]] := rfl
  have hr1_6 : restrictCNF [[4, 5], [4, 6], [5, 6]] 6 true = [[4, 5]] := rfl
  cnf_first_gate (vs := [4, 5, 6]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_411) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_411) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_167) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_167)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_410) (fg_km2_d2 hn hn0_4 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_409) (fg_km2_d2 hn hn1_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_410) (fg_km2_d2 hn hn1_4 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_409)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_410) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_409) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_410) (fg_km2_d2 hn hn1_5 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_409)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩

theorem s_COVER_W5_413 : FcLB (evalCNF [[4, 6], [5, 6], [3, 4, 5]]) 5 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_412

theorem s_COVER_W5_414 : FcLB (evalCNF [[5, 6], [0, 4, 6], [3, 4, 5]]) 6 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_413

theorem s_COVER_W5_415 : FcLB (evalCNF [[1, 3], [5, 6], [0, 4, 6], [3, 4, 5]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_414

theorem s_COVER_W5_416 : FcLB (evalCNF [[9], [1, 3], [5, 6], [0, 4, 6], [3, 4, 5]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_415

theorem s_COVER_W5_417 : FcLB (evalCNF [[0, 1], [1, 3], [3, 4]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_418 : FcLB (evalCNF [[0, 1], [1, 3], [3, 4, 5]]) 5 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_417

theorem s_COVER_W5_419 : FcLB (evalCNF [[0, 1], [1, 3], [0, 4, 6], [3, 4, 5]]) 7 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_W5_309 s_COVER_W5_418

theorem s_COVER_W5_420 : FcLB (evalCNF [[7], [0, 1], [1, 3], [0, 4, 6], [3, 4, 5]]) 8 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_419

theorem s_COVER_W5_421 : FcLB (evalCNF [[4, 5], [4, 6], [5, 6]]) 4 :=
  have hn : isNormCNF [[4, 5], [4, 6], [5, 6]] = true := rfl
  have hr0_4 : restrictCNF [[4, 5], [4, 6], [5, 6]] 4 false = [[5], [6]] := rfl
  have hr1_4 : restrictCNF [[4, 5], [4, 6], [5, 6]] 4 true = [[5, 6]] := rfl
  have hr0_5 : restrictCNF [[4, 5], [4, 6], [5, 6]] 5 false = [[4], [6]] := rfl
  have hn0_5 : isNormCNF [[4], [6]] = true := rfl
  have hr1_5 : restrictCNF [[4, 5], [4, 6], [5, 6]] 5 true = [[4, 6]] := rfl
  have hn1_5 : isNormCNF [[4, 6]] = true := rfl
  have hr0_6 : restrictCNF [[4, 5], [4, 6], [5, 6]] 6 false = [[4], [5]] := rfl
  have hn0_6 : isNormCNF [[4], [5]] = true := rfl
  have hr1_6 : restrictCNF [[4, 5], [4, 6], [5, 6]] 6 true = [[4, 5]] := rfl
  have hn1_6 : isNormCNF [[4, 5]] = true := rfl
  cnf_first_gate (vs := [4, 5, 6]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_411) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_411) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_167) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_167)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_411) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_411) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_167) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_167)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_410) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_409) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_410) (fg_km2_d2 hn hn1_5 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_409)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩

theorem s_COVER_W5_422 : FcLB (evalCNF [[4, 5], [4, 6], [5, 6, 7]]) 5 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_421

theorem s_COVER_W5_423 : FcLB (evalCNF [[4, 5], [0, 4, 6], [5, 6, 7]]) 6 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_422

theorem s_COVER_W5_424 : FcLB (evalCNF [[4, 5], [7, 9], [0, 4, 6], [5, 6, 7]]) 7 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_423

theorem s_COVER_W5_425 : FcLB (evalCNF [[1], [4, 5], [7, 9], [0, 4, 6], [5, 6, 7]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_424

theorem s_COVER_W5_426 : FcLB (evalCNF [[1, 9], [4, 6], [6, 7], [7, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_427 : FcLB (evalCNF [[1, 3], [3, 4], [4, 6], [6, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_428 : FcLB (evalCNF [[1, 3], [1, 9], [3, 4], [4, 6]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_429 : FcLB (evalCNF [[1, 3], [1, 9], [6, 7], [7, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_430 : FcLB (evalCNF [[6, 7], [7, 9]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_W5_431 : FcLB (evalCNF [[1], [6, 7], [7, 9]]) 3 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_430

theorem s_COVER_W5_432 : FcLB (evalCNF [[1], [4], [6, 7], [7, 9]]) 4 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_431

theorem s_COVER_W5_433 : FcLB (evalCNF [[7], [1, 3], [1, 9]]) 3 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_77

theorem s_COVER_W5_434 : FcLB (evalCNF [[4], [7], [1, 3], [1, 9]]) 4 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_433

theorem s_COVER_W5_435 : FcLB (evalCNF [[1, 3], [3, 4]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_W5_436 : FcLB (evalCNF [[6], [1, 3], [3, 4]]) 3 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_435

theorem s_COVER_W5_437 : FcLB (evalCNF [[6], [9], [1, 3], [3, 4]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_436

theorem s_COVER_W5_438 : FcLB (evalCNF [[3, 4], [4, 6]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_W5_439 : FcLB (evalCNF [[1], [3, 4], [4, 6]]) 3 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_438

theorem s_COVER_W5_440 : FcLB (evalCNF [[1], [7], [3, 4], [4, 6]]) 4 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_439

theorem s_COVER_W5_441 : FcLB (evalCNF [[1, 3], [1, 9], [3, 4], [4, 6], [6, 7], [7, 9]]) 8 :=
  have hn : isNormCNF [[1, 3], [1, 9], [3, 4], [4, 6], [6, 7], [7, 9]] = true := rfl
  have hr0_1 : restrictCNF [[1, 3], [1, 9], [3, 4], [4, 6], [6, 7], [7, 9]] 1 false = [[3], [9], [4, 6], [6, 7]] := rfl
  have hn0_1 : isNormCNF [[3], [9], [4, 6], [6, 7]] = true := rfl
  have hr1_1 : restrictCNF [[1, 3], [1, 9], [3, 4], [4, 6], [6, 7], [7, 9]] 1 true = [[3, 4], [4, 6], [6, 7], [7, 9]] := rfl
  have hn1_1 : isNormCNF [[3, 4], [4, 6], [6, 7], [7, 9]] = true := rfl
  have hr0_3 : restrictCNF [[1, 3], [1, 9], [3, 4], [4, 6], [6, 7], [7, 9]] 3 false = [[1], [4], [6, 7], [7, 9]] := rfl
  have hn0_3 : isNormCNF [[1], [4], [6, 7], [7, 9]] = true := rfl
  have hr1_3 : restrictCNF [[1, 3], [1, 9], [3, 4], [4, 6], [6, 7], [7, 9]] 3 true = [[1, 9], [4, 6], [6, 7], [7, 9]] := rfl
  have hn1_3 : isNormCNF [[1, 9], [4, 6], [6, 7], [7, 9]] = true := rfl
  have hr0_4 : restrictCNF [[1, 3], [1, 9], [3, 4], [4, 6], [6, 7], [7, 9]] 4 false = [[3], [6], [1, 9], [7, 9]] := rfl
  have hn0_4 : isNormCNF [[3], [6], [1, 9], [7, 9]] = true := rfl
  have hr1_4 : restrictCNF [[1, 3], [1, 9], [3, 4], [4, 6], [6, 7], [7, 9]] 4 true = [[1, 3], [1, 9], [6, 7], [7, 9]] := rfl
  have hn1_4 : isNormCNF [[1, 3], [1, 9], [6, 7], [7, 9]] = true := rfl
  have hr0_6 : restrictCNF [[1, 3], [1, 9], [3, 4], [4, 6], [6, 7], [7, 9]] 6 false = [[4], [7], [1, 3], [1, 9]] := rfl
  have hn0_6 : isNormCNF [[4], [7], [1, 3], [1, 9]] = true := rfl
  have hr1_6 : restrictCNF [[1, 3], [1, 9], [3, 4], [4, 6], [6, 7], [7, 9]] 6 true = [[1, 3], [1, 9], [3, 4], [7, 9]] := rfl
  have hr0_7 : restrictCNF [[1, 3], [1, 9], [3, 4], [4, 6], [6, 7], [7, 9]] 7 false = [[6], [9], [1, 3], [3, 4]] := rfl
  have hn0_7 : isNormCNF [[6], [9], [1, 3], [3, 4]] = true := rfl
  have hr1_7 : restrictCNF [[1, 3], [1, 9], [3, 4], [4, 6], [6, 7], [7, 9]] 7 true = [[1, 3], [1, 9], [3, 4], [4, 6]] := rfl
  have hn1_7 : isNormCNF [[1, 3], [1, 9], [3, 4], [4, 6]] = true := rfl
  have hr0_9 : restrictCNF [[1, 3], [1, 9], [3, 4], [4, 6], [6, 7], [7, 9]] 9 false = [[1], [7], [3, 4], [4, 6]] := rfl
  have hn0_9 : isNormCNF [[1], [7], [3, 4], [4, 6]] = true := rfl
  have hr1_9 : restrictCNF [[1, 3], [1, 9], [3, 4], [4, 6], [6, 7], [7, 9]] 9 true = [[1, 3], [3, 4], [4, 6], [6, 7]] := rfl
  have hn1_9 : isNormCNF [[1, 3], [3, 4], [4, 6], [6, 7]] = true := rfl
  cnf_first_gate (vs := [1, 3, 4, 6, 7, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_391 rfl (le_of_ble rfl) s_COVER_W5_374) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_426) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_374) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_374)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_391 rfl (le_of_ble rfl) s_COVER_W5_374) (fg_km2_d2 hn hn0_1 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_429) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_374) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_374)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_434 rfl (le_of_ble rfl) s_COVER_W5_376) (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_376) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_374) (fg_km2_d2 hn hn1_1 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_376)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_391 rfl (le_of_ble rfl) s_COVER_W5_374) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_428) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_374) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_374)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_391 rfl (le_of_ble rfl) s_COVER_W5_374) (fg_km2_d2 hn hn0_1 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_427) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_374) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_374)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_432 rfl (le_of_ble rfl) s_COVER_W5_426) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_429) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_426) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_426)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_434 rfl (le_of_ble rfl) s_COVER_W5_376) (fg_km2_d2 hn hn0_3 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_376) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_426) (fg_km2_d2 hn hn1_3 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_376)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_432 rfl (le_of_ble rfl) s_COVER_W5_426) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_428) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_426) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_426)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_432 rfl (le_of_ble rfl) s_COVER_W5_426) (fg_km2_d2 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_427) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_426) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_426)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_434 rfl (le_of_ble rfl) s_COVER_W5_376) (fg_km2_d2 hn hn0_4 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_376) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_429) (fg_km2_d2 hn hn1_4 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_376)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_437 rfl (le_of_ble rfl) s_COVER_W5_428) (fg_km2_d2 hn hn0_4 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_428) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_429) (fg_km2_d2 hn hn1_4 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_428)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_440 rfl (le_of_ble rfl) s_COVER_W5_427) (fg_km2_d2 hn hn0_4 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_427) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_429) (fg_km2_d2 hn hn1_4 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_427)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_434 rfl (le_of_ble rfl) s_COVER_W5_376) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_428) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_376) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_376)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_434 rfl (le_of_ble rfl) s_COVER_W5_376) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_427) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_376) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_376)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_7 hr0_7 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_440 rfl (le_of_ble rfl) s_COVER_W5_427) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_427) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_428) (fg_km2_d2 hn hn1_7 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_427)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_COVER_W5_442 : FcLB (evalCNF [[1, 3], [3, 4], [6, 7], [7, 9], [0, 1, 9], [0, 4, 6]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_441

theorem s_COVER_W5_443 : FcLB (evalCNF [[0, 4], [5, 7], [7, 9], [3, 4, 5]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_444 : FcLB (evalCNF [[0, 1], [0, 4], [1, 3], [3, 4, 5]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_445 : FcLB (evalCNF [[0, 4], [1, 3], [3, 4, 5]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_446 : FcLB (evalCNF [[0, 4], [1, 3], [0, 1, 9], [3, 4, 5]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_W5_444 s_COVER_W5_445

theorem s_COVER_W5_447 : FcLB (evalCNF [[1, 3], [5, 7], [7, 9], [3, 4, 5]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_448 : FcLB (evalCNF [[0, 4], [5, 7], [7, 9], [0, 1, 9]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_449 : FcLB (evalCNF [[0, 4], [5, 7], [3, 4, 5]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_450 : FcLB (evalCNF [[1, 3], [5, 7], [3, 4, 5]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_451 : FcLB (evalCNF [[0, 4]]) 1 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_0

theorem s_COVER_W5_452 : FcLB (evalCNF [[5], [0, 4]]) 2 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_451

theorem s_COVER_W5_453 : FcLB (evalCNF [[0, 4], [5, 7]]) 3 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_452

theorem s_COVER_W5_454 : FcLB (evalCNF [[3], [0, 4], [5, 7]]) 4 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_453

theorem s_COVER_W5_455 : FcLB (evalCNF [[5], [1, 3]]) 2 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_358

theorem s_COVER_W5_456 : FcLB (evalCNF [[1, 3], [5, 7]]) 3 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_455

theorem s_COVER_W5_457 : FcLB (evalCNF [[4], [1, 3], [5, 7]]) 4 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_456

theorem s_COVER_W5_458 : FcLB (evalCNF [[5, 7]]) 1 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_278

theorem s_COVER_W5_459 : FcLB (evalCNF [[4], [5, 7]]) 2 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_458

theorem s_COVER_W5_460 : FcLB (evalCNF [[3], [4], [5, 7]]) 3 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_459

theorem s_COVER_W5_461 : FcLB (evalCNF [[0, 4], [1, 3], [5, 7], [3, 4, 5]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 0) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_W5_449 s_COVER_W5_450 s_COVER_W5_454 s_COVER_W5_457 s_COVER_W5_460

theorem s_COVER_W5_462 : FcLB (evalCNF [[1, 3], [5, 7], [7, 9], [0, 1, 9]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_463 : FcLB (evalCNF [[1, 3], [1, 9], [5, 7], [7, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_464 : FcLB (evalCNF [[4], [1, 3], [1, 9], [5, 7], [7, 9]]) 6 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_463

theorem s_COVER_W5_465 : FcLB (evalCNF [[0, 4], [0, 9], [5, 7], [7, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_466 : FcLB (evalCNF [[3], [0, 4], [0, 9], [5, 7], [7, 9]]) 6 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_465

theorem s_COVER_W5_467 : FcLB (evalCNF [[7], [0, 1], [0, 4], [1, 3], [3, 4, 5]]) 6 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_309

theorem s_COVER_W5_468 : FcLB (evalCNF [[1, 3], [3, 5], [5, 7], [7, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_469 : FcLB (evalCNF [[0], [1, 3], [3, 5], [5, 7], [7, 9]]) 6 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_468

theorem s_COVER_W5_470 : FcLB (evalCNF [[0, 4], [4, 5], [5, 7], [7, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_471 : FcLB (evalCNF [[1], [0, 4], [4, 5], [5, 7], [7, 9]]) 6 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_470

theorem s_COVER_W5_472 : FcLB (evalCNF [[0, 4], [1, 3], [0, 1, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_473 : FcLB (evalCNF [[1], [0, 4]]) 2 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_451

theorem s_COVER_W5_474 : FcLB (evalCNF [[0, 4], [1, 3]]) 3 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_473

theorem s_COVER_W5_475 : FcLB (evalCNF [[9], [0, 4], [1, 3]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_474

theorem s_COVER_W5_476 : FcLB (evalCNF [[0, 4], [1, 3], [7, 9], [0, 1, 9]]) 7 :=
  cnf_f1_pair_cc (v1 := 4) (v2 := 7) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_W5_394 s_COVER_W5_472 s_COVER_W5_397 s_COVER_W5_475 s_COVER_W5_401

theorem s_COVER_W5_477 : FcLB (evalCNF [[0, 4], [1, 3], [3, 4], [0, 1, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_478 : FcLB (evalCNF [[7], [0, 4], [1, 3], [3, 4], [0, 1, 9]]) 6 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_477

theorem s_COVER_W5_479 : FcLB (evalCNF [[0, 4], [1, 3], [5, 7], [7, 9], [0, 1, 9], [3, 4, 5]]) 9 :=
  have hn : isNormCNF [[0, 4], [1, 3], [5, 7], [7, 9], [0, 1, 9], [3, 4, 5]] = true := rfl
  have hr0_0 : restrictCNF [[0, 4], [1, 3], [5, 7], [7, 9], [0, 1, 9], [3, 4, 5]] 0 false = [[4], [1, 3], [1, 9], [5, 7], [7, 9]] := rfl
  have hn0_0 : isNormCNF [[4], [1, 3], [1, 9], [5, 7], [7, 9]] = true := rfl
  have hr1_0 : restrictCNF [[0, 4], [1, 3], [5, 7], [7, 9], [0, 1, 9], [3, 4, 5]] 0 true = [[1, 3], [5, 7], [7, 9], [3, 4, 5]] := rfl
  have hn1_0 : isNormCNF [[1, 3], [5, 7], [7, 9], [3, 4, 5]] = true := rfl
  have hr0_1 : restrictCNF [[0, 4], [1, 3], [5, 7], [7, 9], [0, 1, 9], [3, 4, 5]] 1 false = [[3], [0, 4], [0, 9], [5, 7], [7, 9]] := rfl
  have hn0_1 : isNormCNF [[3], [0, 4], [0, 9], [5, 7], [7, 9]] = true := rfl
  have hr1_1 : restrictCNF [[0, 4], [1, 3], [5, 7], [7, 9], [0, 1, 9], [3, 4, 5]] 1 true = [[0, 4], [5, 7], [7, 9], [3, 4, 5]] := rfl
  have hn1_1 : isNormCNF [[0, 4], [5, 7], [7, 9], [3, 4, 5]] = true := rfl
  have hr0_3 : restrictCNF [[0, 4], [1, 3], [5, 7], [7, 9], [0, 1, 9], [3, 4, 5]] 3 false = [[1], [0, 4], [4, 5], [5, 7], [7, 9]] := rfl
  have hr1_3 : restrictCNF [[0, 4], [1, 3], [5, 7], [7, 9], [0, 1, 9], [3, 4, 5]] 3 true = [[0, 4], [5, 7], [7, 9], [0, 1, 9]] := rfl
  have hr0_4 : restrictCNF [[0, 4], [1, 3], [5, 7], [7, 9], [0, 1, 9], [3, 4, 5]] 4 false = [[0], [1, 3], [3, 5], [5, 7], [7, 9]] := rfl
  have hn0_4 : isNormCNF [[0], [1, 3], [3, 5], [5, 7], [7, 9]] = true := rfl
  have hr1_4 : restrictCNF [[0, 4], [1, 3], [5, 7], [7, 9], [0, 1, 9], [3, 4, 5]] 4 true = [[1, 3], [5, 7], [7, 9], [0, 1, 9]] := rfl
  have hn1_4 : isNormCNF [[1, 3], [5, 7], [7, 9], [0, 1, 9]] = true := rfl
  have hr0_5 : restrictCNF [[0, 4], [1, 3], [5, 7], [7, 9], [0, 1, 9], [3, 4, 5]] 5 false = [[7], [0, 4], [1, 3], [3, 4], [0, 1, 9]] := rfl
  have hn0_5 : isNormCNF [[7], [0, 4], [1, 3], [3, 4], [0, 1, 9]] = true := rfl
  have hr1_5 : restrictCNF [[0, 4], [1, 3], [5, 7], [7, 9], [0, 1, 9], [3, 4, 5]] 5 true = [[0, 4], [1, 3], [7, 9], [0, 1, 9]] := rfl
  have hn1_5 : isNormCNF [[0, 4], [1, 3], [7, 9], [0, 1, 9]] = true := rfl
  have hr0_7 : restrictCNF [[0, 4], [1, 3], [5, 7], [7, 9], [0, 1, 9], [3, 4, 5]] 7 false = [[5], [9], [0, 4], [1, 3]] := rfl
  have hn0_7 : isNormCNF [[5], [9], [0, 4], [1, 3]] = true := rfl
  have hr1_7 : restrictCNF [[0, 4], [1, 3], [5, 7], [7, 9], [0, 1, 9], [3, 4, 5]] 7 true = [[0, 4], [1, 3], [0, 1, 9], [3, 4, 5]] := rfl
  have hn1_7 : isNormCNF [[0, 4], [1, 3], [0, 1, 9], [3, 4, 5]] = true := rfl
  have hr0_9 : restrictCNF [[0, 4], [1, 3], [5, 7], [7, 9], [0, 1, 9], [3, 4, 5]] 9 false = [[7], [0, 1], [0, 4], [1, 3], [3, 4, 5]] := rfl
  have hn0_9 : isNormCNF [[7], [0, 1], [0, 4], [1, 3], [3, 4, 5]] = true := rfl
  have hr1_9 : restrictCNF [[0, 4], [1, 3], [5, 7], [7, 9], [0, 1, 9], [3, 4, 5]] 9 true = [[0, 4], [1, 3], [5, 7], [3, 4, 5]] := rfl
  have hn1_9 : isNormCNF [[0, 4], [1, 3], [5, 7], [3, 4, 5]] = true := rfl
  cnf_first_gate (vs := [0, 1, 3, 4, 5, 7, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W5_464) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W5_464) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W5_447) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W5_447)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_471) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_448) (fg_km2_d2 hn hn1_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_471) (fg_km2_d2 hn hn1_0 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_448)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_464) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_464) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_447) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_447)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_464) (fg_km1_d2 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_464) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_447) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_447)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_464) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_446) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_447) (fg_km2_d2 hn hn1_0 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_446)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_464) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_464) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_447) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_447)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_471) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_448) (fg_km2_d2 hn hn1_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_471) (fg_km2_d2 hn hn1_1 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_448)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_466) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_466) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_443) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_443)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_466) (fg_km1_d2 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_466) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_443) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_443)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_466) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_446) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_443) (fg_km2_d2 hn hn1_1 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_446)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_466) (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_466) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_443) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_443)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_471) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_471) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_448) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_448)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_471) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_471) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_448) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_448)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_471) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_471) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_448) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_448)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_471) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_471) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_448) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_448)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_469) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_469) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_462) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_462)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_469) (fg_km2_d2 hn hn0_4 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_446) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_462) (fg_km2_d2 hn hn1_4 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_446)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_469) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_469) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_462) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_462)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_478) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_446) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_476) (fg_km2_d2 hn hn1_5 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_446)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_467) (fg_km2_d2 hn hn0_5 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_461) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_467) (fg_km2_d2 hn hn1_5 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_461)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_467) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_461) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_446) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_446)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_W5_480 : FcLB (evalCNF [[9], [1, 3], [5, 6], [0, 4, 6], [3, 4, 5]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_415

theorem s_COVER_W5_481 : FcLB (evalCNF [[1, 3], [7, 9], [0, 1, 9], [0, 4, 6], [3, 4, 5], [5, 6, 7]]) 11 :=
  have hn : isNormCNF [[1, 3], [7, 9], [0, 1, 9], [0, 4, 6], [3, 4, 5], [5, 6, 7]] = true := rfl
  have hr0_0 : restrictCNF [[1, 3], [7, 9], [0, 1, 9], [0, 4, 6], [3, 4, 5], [5, 6, 7]] 0 false = [[1, 3], [1, 9], [4, 6], [7, 9], [3, 4, 5], [5, 6, 7]] := rfl
  have hn0_0 : isNormCNF [[1, 3], [1, 9], [4, 6], [7, 9], [3, 4, 5], [5, 6, 7]] = true := rfl
  have hr1_0 : restrictCNF [[1, 3], [7, 9], [0, 1, 9], [0, 4, 6], [3, 4, 5], [5, 6, 7]] 0 true = [[1, 3], [7, 9], [3, 4, 5], [5, 6, 7]] := rfl
  have hn1_0 : isNormCNF [[1, 3], [7, 9], [3, 4, 5], [5, 6, 7]] = true := rfl
  have hr0_1 : restrictCNF [[1, 3], [7, 9], [0, 1, 9], [0, 4, 6], [3, 4, 5], [5, 6, 7]] 1 false = [[3], [0, 9], [7, 9], [0, 4, 6], [5, 6, 7]] := rfl
  have hn0_1 : isNormCNF [[3], [0, 9], [7, 9], [0, 4, 6], [5, 6, 7]] = true := rfl
  have hr1_1 : restrictCNF [[1, 3], [7, 9], [0, 1, 9], [0, 4, 6], [3, 4, 5], [5, 6, 7]] 1 true = [[7, 9], [0, 4, 6], [3, 4, 5], [5, 6, 7]] := rfl
  have hn1_1 : isNormCNF [[7, 9], [0, 4, 6], [3, 4, 5], [5, 6, 7]] = true := rfl
  have hr0_3 : restrictCNF [[1, 3], [7, 9], [0, 1, 9], [0, 4, 6], [3, 4, 5], [5, 6, 7]] 3 false = [[1], [4, 5], [7, 9], [0, 4, 6], [5, 6, 7]] := rfl
  have hn0_3 : isNormCNF [[1], [4, 5], [7, 9], [0, 4, 6], [5, 6, 7]] = true := rfl
  have hr1_3 : restrictCNF [[1, 3], [7, 9], [0, 1, 9], [0, 4, 6], [3, 4, 5], [5, 6, 7]] 3 true = [[7, 9], [0, 1, 9], [0, 4, 6], [5, 6, 7]] := rfl
  have hn1_3 : isNormCNF [[7, 9], [0, 1, 9], [0, 4, 6], [5, 6, 7]] = true := rfl
  have hr0_4 : restrictCNF [[1, 3], [7, 9], [0, 1, 9], [0, 4, 6], [3, 4, 5], [5, 6, 7]] 4 false = [[0, 6], [1, 3], [3, 5], [7, 9], [0, 1, 9], [5, 6, 7]] := rfl
  have hn0_4 : isNormCNF [[0, 6], [1, 3], [3, 5], [7, 9], [0, 1, 9], [5, 6, 7]] = true := rfl
  have hr1_4 : restrictCNF [[1, 3], [7, 9], [0, 1, 9], [0, 4, 6], [3, 4, 5], [5, 6, 7]] 4 true = [[1, 3], [7, 9], [0, 1, 9], [5, 6, 7]] := rfl
  have hn1_4 : isNormCNF [[1, 3], [7, 9], [0, 1, 9], [5, 6, 7]] = true := rfl
  have hr0_5 : restrictCNF [[1, 3], [7, 9], [0, 1, 9], [0, 4, 6], [3, 4, 5], [5, 6, 7]] 5 false = [[1, 3], [3, 4], [6, 7], [7, 9], [0, 1, 9], [0, 4, 6]] := rfl
  have hn0_5 : isNormCNF [[1, 3], [3, 4], [6, 7], [7, 9], [0, 1, 9], [0, 4, 6]] = true := rfl
  have hr1_5 : restrictCNF [[1, 3], [7, 9], [0, 1, 9], [0, 4, 6], [3, 4, 5], [5, 6, 7]] 5 true = [[1, 3], [7, 9], [0, 1, 9], [0, 4, 6]] := rfl
  have hn1_5 : isNormCNF [[1, 3], [7, 9], [0, 1, 9], [0, 4, 6]] = true := rfl
  have hr0_6 : restrictCNF [[1, 3], [7, 9], [0, 1, 9], [0, 4, 6], [3, 4, 5], [5, 6, 7]] 6 false = [[0, 4], [1, 3], [5, 7], [7, 9], [0, 1, 9], [3, 4, 5]] := rfl
  have hn0_6 : isNormCNF [[0, 4], [1, 3], [5, 7], [7, 9], [0, 1, 9], [3, 4, 5]] = true := rfl
  have hr1_6 : restrictCNF [[1, 3], [7, 9], [0, 1, 9], [0, 4, 6], [3, 4, 5], [5, 6, 7]] 6 true = [[1, 3], [7, 9], [0, 1, 9], [3, 4, 5]] := rfl
  have hn1_6 : isNormCNF [[1, 3], [7, 9], [0, 1, 9], [3, 4, 5]] = true := rfl
  have hr0_7 : restrictCNF [[1, 3], [7, 9], [0, 1, 9], [0, 4, 6], [3, 4, 5], [5, 6, 7]] 7 false = [[9], [1, 3], [5, 6], [0, 4, 6], [3, 4, 5]] := rfl
  have hn0_7 : isNormCNF [[9], [1, 3], [5, 6], [0, 4, 6], [3, 4, 5]] = true := rfl
  have hr1_7 : restrictCNF [[1, 3], [7, 9], [0, 1, 9], [0, 4, 6], [3, 4, 5], [5, 6, 7]] 7 true = [[1, 3], [0, 1, 9], [0, 4, 6], [3, 4, 5]] := rfl
  have hn1_7 : isNormCNF [[1, 3], [0, 1, 9], [0, 4, 6], [3, 4, 5]] = true := rfl
  have hr0_9 : restrictCNF [[1, 3], [7, 9], [0, 1, 9], [0, 4, 6], [3, 4, 5], [5, 6, 7]] 9 false = [[7], [0, 1], [1, 3], [0, 4, 6], [3, 4, 5]] := rfl
  have hr1_9 : restrictCNF [[1, 3], [7, 9], [0, 1, 9], [0, 4, 6], [3, 4, 5], [5, 6, 7]] 9 true = [[1, 3], [0, 4, 6], [3, 4, 5], [5, 6, 7]] := rfl
  cnf_first_gate (vs := [0, 1, 3, 4, 5, 6, 7, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W5_408) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W5_325) (fg_km2_d2 hn hn1_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W5_407) (fg_km2_d2 hn hn1_0 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W5_325)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_425) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_316) (fg_km2_d2 hn hn1_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_425) (fg_km2_d2 hn hn1_0 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_316)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_370) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_393) (fg_km2_d2 hn hn1_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_370) (fg_km4 hn hn1_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_370)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_393) (fg_km1_d2 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_393) (fg_km2_d2 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_442) (fg_km2_d2 hn hn1_0 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_404)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_393) (fg_km1_d2 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_393) (fg_km2_d2 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_479) (fg_km3 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_393)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_480) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_317) (fg_km2_d2 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_480) (fg_km2_d2 hn hn1_0 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_317)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_420) (fg_km2_d2 hn hn0_0 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_308) (fg_km2_d2 hn hn1_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_420) (fg_km2_d2 hn hn1_0 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_308)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_408) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_408) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_325) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_325)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_370) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_408) (fg_km2_d2 hn hn1_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_370) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_325)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_408) (fg_km1_d2 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_408) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_325) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_325)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_408) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_408) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_325) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_325)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_408) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_408) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_325) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_325)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_420) (fg_km2_d2 hn hn0_1 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_308) (fg_km2_d2 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_420) (fg_km2_d2 hn hn1_1 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_308)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_370) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_425) (fg_km2_d2 hn hn1_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_370) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_316)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_425) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_425) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_316) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_316)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_425) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_425) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_316) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_316)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_480) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_317) (fg_km2_d2 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_416) (fg_km2_d2 hn hn1_3 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_312)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_420) (fg_km2_d2 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_308) (fg_km2_d2 hn hn1_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_420) (fg_km2_d2 hn hn1_3 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_308)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_370) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_370) (fg_km2_d2 hn hn1_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_442) (fg_km2_d2 hn hn1_4 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_404)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_370) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_370) (fg_km2_d2 hn hn1_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_479) (fg_km3 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_370)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_370) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_370) (fg_km2_d2 hn hn1_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_480) (fg_km2_d2 hn hn1_4 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_317)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_420) (fg_km2_d2 hn hn0_4 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_308) (fg_km2_d2 hn hn1_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_420) (fg_km2_d2 hn hn1_4 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_308)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_479) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_442) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_479) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_403)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_480) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_317) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_480) (fg_km2_d2 hn hn1_5 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_317)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_420) (fg_km2_d2 hn hn0_5 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_308) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_420) (fg_km2_d2 hn hn1_5 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_308)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_480) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_317) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_480) (fg_km2_d2 hn hn1_6 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_317)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_420) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_308) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_420) (fg_km2_d2 hn hn1_6 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_308)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_420) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_308) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_420) (fg_km2_d2 hn hn1_7 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_308)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_W5_482 : FcLB (evalCNF [[0, 1]]) 1 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_47

theorem s_COVER_W5_483 : FcLB (evalCNF [[4], [0, 1]]) 2 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_482

theorem s_COVER_W5_484 : FcLB (evalCNF [[0, 1], [3, 4]]) 3 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_483

theorem s_COVER_W5_485 : FcLB (evalCNF [[0, 1], [0, 2]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_W5_486 : FcLB (evalCNF [[0, 1], [0, 2, 4]]) 3 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_485

theorem s_COVER_W5_487 : FcLB (evalCNF [[0, 1], [1, 2, 3]]) 3 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_150

theorem s_COVER_W5_488 : FcLB (evalCNF [[0, 4], [3, 4]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_W5_489 : FcLB (evalCNF [[3, 4], [0, 2, 4]]) 3 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_488

theorem s_COVER_W5_490 : FcLB (evalCNF [[0, 1], [0, 2]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_W5_491 : FcLB (evalCNF [[3], [0, 1], [0, 2]]) 3 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_490

theorem s_COVER_W5_492 : FcLB (evalCNF [[4], [0, 1], [1, 2]]) 3 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_150

theorem s_COVER_W5_493 : FcLB (evalCNF [[2, 3], [3, 4]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_W5_494 : FcLB (evalCNF [[0], [2, 3], [3, 4]]) 3 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_493

theorem s_COVER_W5_495 : FcLB (evalCNF [[0, 1], [0, 4], [1, 3], [3, 4]]) 3 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_W5_496 : FcLB (evalCNF [[0, 1], [3, 4], [0, 2, 4], [1, 2, 3]]) 6 :=
  have hn : isNormCNF [[0, 1], [3, 4], [0, 2, 4], [1, 2, 3]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [3, 4], [0, 2, 4], [1, 2, 3]] 0 false = [[1], [2, 4], [3, 4]] := rfl
  have hn0_0 : isNormCNF [[1], [2, 4], [3, 4]] = true := rfl
  have hr1_0 : restrictCNF [[0, 1], [3, 4], [0, 2, 4], [1, 2, 3]] 0 true = [[3, 4], [1, 2, 3]] := rfl
  have hn1_0 : isNormCNF [[3, 4], [1, 2, 3]] = true := rfl
  have hr0_1 : restrictCNF [[0, 1], [3, 4], [0, 2, 4], [1, 2, 3]] 1 false = [[0], [2, 3], [3, 4]] := rfl
  have hn0_1 : isNormCNF [[0], [2, 3], [3, 4]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [3, 4], [0, 2, 4], [1, 2, 3]] 1 true = [[3, 4], [0, 2, 4]] := rfl
  have hn1_1 : isNormCNF [[3, 4], [0, 2, 4]] = true := rfl
  have hr0_2 : restrictCNF [[0, 1], [3, 4], [0, 2, 4], [1, 2, 3]] 2 false = [[0, 1], [0, 4], [1, 3], [3, 4]] := rfl
  have hn0_2 : isNormCNF [[0, 1], [0, 4], [1, 3], [3, 4]] = true := rfl
  have hr1_2 : restrictCNF [[0, 1], [3, 4], [0, 2, 4], [1, 2, 3]] 2 true = [[0, 1], [3, 4]] := rfl
  have hn1_2 : isNormCNF [[0, 1], [3, 4]] = true := rfl
  have hr0_3 : restrictCNF [[0, 1], [3, 4], [0, 2, 4], [1, 2, 3]] 3 false = [[4], [0, 1], [1, 2]] := rfl
  have hr1_3 : restrictCNF [[0, 1], [3, 4], [0, 2, 4], [1, 2, 3]] 3 true = [[0, 1], [0, 2, 4]] := rfl
  have hr0_4 : restrictCNF [[0, 1], [3, 4], [0, 2, 4], [1, 2, 3]] 4 false = [[3], [0, 1], [0, 2]] := rfl
  have hn0_4 : isNormCNF [[3], [0, 1], [0, 2]] = true := rfl
  have hr1_4 : restrictCNF [[0, 1], [3, 4], [0, 2, 4], [1, 2, 3]] 4 true = [[0, 1], [1, 2, 3]] := rfl
  have hn1_4 : isNormCNF [[0, 1], [1, 2, 3]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 4]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W5_494) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W5_489) (fg_km2_d2 hn hn1_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W5_494) (fg_km2_d2 hn hn1_0 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W5_489)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_495) (fg_km2_d2 hn hn0_0 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_484) (fg_km2_d2 hn hn1_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_495) (fg_km2_d2 hn hn1_0 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_484)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_492) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_486) (fg_km2_d2 hn hn1_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_492) (fg_km2_d2 hn hn1_0 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_486)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_491) (fg_km2_d2 hn hn0_0 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_487) (fg_km2_d2 hn hn1_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_491) (fg_km2_d2 hn hn1_0 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_487)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_494) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_494) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_489) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_489)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_492) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_486) (fg_km2_d2 hn hn1_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_492) (fg_km2_d2 hn hn1_1 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_486)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_491) (fg_km2_d2 hn hn0_1 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_487) (fg_km2_d2 hn hn1_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_491) (fg_km2_d2 hn hn1_1 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_487)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_492) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_486) (fg_km2_d2 hn hn1_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_492) (fg_km2_d2 hn hn1_2 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_486)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_491) (fg_km2_d2 hn hn0_2 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_487) (fg_km2_d2 hn hn1_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_491) (fg_km2_d2 hn hn1_2 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_487)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_492) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_492) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_486) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_486)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_COVER_W5_497 : FcLB (evalCNF [[3, 4], [0, 2, 4], [1, 2, 3]]) 6 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_251

theorem s_COVER_W5_498 : FcLB (evalCNF [[3, 4], [0, 1, 9], [0, 2, 4], [1, 2, 3]]) 8 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_W5_496 s_COVER_W5_497

theorem s_COVER_W5_499 : FcLB (evalCNF [[3, 4], [0, 1, 9], [1, 2, 3], [0, 2, 4, 6]]) 9 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_498

end FcKernel.Certs
