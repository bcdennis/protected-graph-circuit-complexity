import FcKernel.CertHelpers
import FcKernel.Certs.Grid3x3_rim_p_c0

namespace FcKernel.Certs

theorem s_Grid3x3_rim_p_250 : FcLB (evalCNF [[18], [13, 16], [17, 19]]) 4 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_249

theorem s_Grid3x3_rim_p_251 : FcLB (evalCNF [[6, 18]]) 1 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_181

theorem s_Grid3x3_rim_p_252 : FcLB (evalCNF [[19], [6, 18]]) 2 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_251

theorem s_Grid3x3_rim_p_253 : FcLB (evalCNF [[6, 18], [17, 19]]) 3 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_252

theorem s_Grid3x3_rim_p_254 : FcLB (evalCNF [[16], [6, 18], [17, 19]]) 4 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_253

theorem s_Grid3x3_rim_p_255 : FcLB (evalCNF [[16], [17, 19]]) 2 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_155

theorem s_Grid3x3_rim_p_256 : FcLB (evalCNF [[16], [18], [17, 19]]) 3 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_255

theorem s_Grid3x3_rim_p_257 : FcLB (evalCNF [[6, 18], [13, 16], [17, 19], [16, 18, 19]]) 7 :=
  cnf_f1_pair_cc (v1 := 6) (v2 := 13) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_rim_p_246 s_Grid3x3_rim_p_247 s_Grid3x3_rim_p_250 s_Grid3x3_rim_p_254 s_Grid3x3_rim_p_256

theorem s_Grid3x3_rim_p_258 : FcLB (evalCNF [[13, 16], [17, 19], [6, 14, 18], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_257

theorem s_Grid3x3_rim_p_259 : FcLB (evalCNF [[17, 19], [6, 14, 18], [13, 15, 16], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_258

theorem s_Grid3x3_rim_p_260 : FcLB (evalCNF [[9], [17, 19], [6, 14, 18], [13, 15, 16], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_259

theorem s_Grid3x3_rim_p_261 : FcLB (evalCNF [[9], [13, 16]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_8

theorem s_Grid3x3_rim_p_262 : FcLB (evalCNF [[0, 9], [13, 16]]) 3 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_261

theorem s_Grid3x3_rim_p_263 : FcLB (evalCNF [[14], [0, 9], [13, 16]]) 4 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_262

theorem s_Grid3x3_rim_p_264 : FcLB (evalCNF [[0, 9], [13, 16], [14, 18], [9, 13, 14]]) 7 :=
  cnf_f1_pair_cc (v1 := 16) (v2 := 18) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_rim_p_163 s_Grid3x3_rim_p_177 s_Grid3x3_rim_p_166 s_Grid3x3_rim_p_263 s_Grid3x3_rim_p_171

theorem s_Grid3x3_rim_p_265 : FcLB (evalCNF [[0, 9], [14, 18], [9, 13, 14], [13, 15, 16]]) 8 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_264

theorem s_Grid3x3_rim_p_266 : FcLB (evalCNF [[0, 9], [6, 14, 18], [9, 13, 14], [13, 15, 16]]) 9 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_265

theorem s_Grid3x3_rim_p_267 : FcLB (evalCNF [[19], [0, 9], [6, 14, 18], [9, 13, 14], [13, 15, 16]]) 10 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_266

theorem s_Grid3x3_rim_p_268 : FcLB (evalCNF [[0, 9], [13, 16], [17, 19], [6, 14, 18], [9, 13, 14], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_238

theorem s_Grid3x3_rim_p_269 : FcLB (evalCNF [[0, 9], [14, 18], [17, 19], [9, 13, 14], [13, 15, 16], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_39

theorem s_Grid3x3_rim_p_270 : FcLB (evalCNF [[14, 18], [17, 19], [13, 15, 16], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_158

theorem s_Grid3x3_rim_p_271 : FcLB (evalCNF [[17, 19], [6, 14, 18], [13, 15, 16], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_270

set_option maxHeartbeats 4000000 in
theorem s_Grid3x3_rim_p_272 : FcLB (evalCNF [[0, 9], [17, 19], [6, 14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]]) 13 :=
  have hn : isNormCNF [[0, 9], [17, 19], [6, 14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr0_0 : restrictCNF [[0, 9], [17, 19], [6, 14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]] 0 false = [[9], [17, 19], [6, 14, 18], [13, 15, 16], [16, 18, 19]] := rfl
  have hn0_0 : isNormCNF [[9], [17, 19], [6, 14, 18], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr1_0 : restrictCNF [[0, 9], [17, 19], [6, 14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]] 0 true = [[17, 19], [6, 14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]] := rfl
  have hn1_0 : isNormCNF [[17, 19], [6, 14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr0_6 : restrictCNF [[0, 9], [17, 19], [6, 14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]] 6 false = [[0, 9], [14, 18], [17, 19], [9, 13, 14], [13, 15, 16], [16, 18, 19]] := rfl
  have hn0_6 : isNormCNF [[0, 9], [14, 18], [17, 19], [9, 13, 14], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr1_6 : restrictCNF [[0, 9], [17, 19], [6, 14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]] 6 true = [[0, 9], [17, 19], [9, 13, 14], [13, 15, 16], [16, 18, 19]] := rfl
  have hn1_6 : isNormCNF [[0, 9], [17, 19], [9, 13, 14], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr0_9 : restrictCNF [[0, 9], [17, 19], [6, 14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]] 9 false = [[0], [13, 14], [17, 19], [6, 14, 18], [13, 15, 16], [16, 18, 19]] := rfl
  have hn0_9 : isNormCNF [[0], [13, 14], [17, 19], [6, 14, 18], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr1_9 : restrictCNF [[0, 9], [17, 19], [6, 14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]] 9 true = [[17, 19], [6, 14, 18], [13, 15, 16], [16, 18, 19]] := rfl
  have hn1_9 : isNormCNF [[17, 19], [6, 14, 18], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr0_13 : restrictCNF [[0, 9], [17, 19], [6, 14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]] 13 false = [[0, 9], [9, 14], [15, 16], [17, 19], [6, 14, 18], [16, 18, 19]] := rfl
  have hn0_13 : isNormCNF [[0, 9], [9, 14], [15, 16], [17, 19], [6, 14, 18], [16, 18, 19]] = true := rfl
  have hr1_13 : restrictCNF [[0, 9], [17, 19], [6, 14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]] 13 true = [[0, 9], [17, 19], [6, 14, 18], [16, 18, 19]] := rfl
  have hn1_13 : isNormCNF [[0, 9], [17, 19], [6, 14, 18], [16, 18, 19]] = true := rfl
  have hr0_14 : restrictCNF [[0, 9], [17, 19], [6, 14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]] 14 false = [[0, 9], [6, 18], [9, 13], [17, 19], [13, 15, 16], [16, 18, 19]] := rfl
  have hn0_14 : isNormCNF [[0, 9], [6, 18], [9, 13], [17, 19], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr1_14 : restrictCNF [[0, 9], [17, 19], [6, 14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]] 14 true = [[0, 9], [17, 19], [13, 15, 16], [16, 18, 19]] := rfl
  have hn1_14 : isNormCNF [[0, 9], [17, 19], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr0_15 : restrictCNF [[0, 9], [17, 19], [6, 14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]] 15 false = [[0, 9], [13, 16], [17, 19], [6, 14, 18], [9, 13, 14], [16, 18, 19]] := rfl
  have hn0_15 : isNormCNF [[0, 9], [13, 16], [17, 19], [6, 14, 18], [9, 13, 14], [16, 18, 19]] = true := rfl
  have hr1_15 : restrictCNF [[0, 9], [17, 19], [6, 14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]] 15 true = [[0, 9], [17, 19], [6, 14, 18], [9, 13, 14], [16, 18, 19]] := rfl
  have hn1_15 : isNormCNF [[0, 9], [17, 19], [6, 14, 18], [9, 13, 14], [16, 18, 19]] = true := rfl
  have hr0_16 : restrictCNF [[0, 9], [17, 19], [6, 14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]] 16 false = [[0, 9], [13, 15], [17, 19], [18, 19], [6, 14, 18], [9, 13, 14]] := rfl
  have hn0_16 : isNormCNF [[0, 9], [13, 15], [17, 19], [18, 19], [6, 14, 18], [9, 13, 14]] = true := rfl
  have hr1_16 : restrictCNF [[0, 9], [17, 19], [6, 14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]] 16 true = [[0, 9], [17, 19], [6, 14, 18], [9, 13, 14]] := rfl
  have hn1_16 : isNormCNF [[0, 9], [17, 19], [6, 14, 18], [9, 13, 14]] = true := rfl
  have hr0_17 : restrictCNF [[0, 9], [17, 19], [6, 14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]] 17 false = [[19], [0, 9], [6, 14, 18], [9, 13, 14], [13, 15, 16]] := rfl
  have hn0_17 : isNormCNF [[19], [0, 9], [6, 14, 18], [9, 13, 14], [13, 15, 16]] = true := rfl
  have hr1_17 : restrictCNF [[0, 9], [17, 19], [6, 14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]] 17 true = [[0, 9], [6, 14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]] := rfl
  have hr0_18 : restrictCNF [[0, 9], [17, 19], [6, 14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]] 18 false = [[0, 9], [6, 14], [16, 19], [17, 19], [9, 13, 14], [13, 15, 16]] := rfl
  have hn0_18 : isNormCNF [[0, 9], [6, 14], [16, 19], [17, 19], [9, 13, 14], [13, 15, 16]] = true := rfl
  have hr1_18 : restrictCNF [[0, 9], [17, 19], [6, 14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]] 18 true = [[0, 9], [17, 19], [9, 13, 14], [13, 15, 16]] := rfl
  have hn1_18 : isNormCNF [[0, 9], [17, 19], [9, 13, 14], [13, 15, 16]] = true := rfl
  have hr0_19 : restrictCNF [[0, 9], [17, 19], [6, 14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]] 19 false = [[17], [0, 9], [16, 18], [6, 14, 18], [9, 13, 14], [13, 15, 16]] := rfl
  have hn0_19 : isNormCNF [[17], [0, 9], [16, 18], [6, 14, 18], [9, 13, 14], [13, 15, 16]] = true := rfl
  have hr1_19 : restrictCNF [[0, 9], [17, 19], [6, 14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]] 19 true = [[0, 9], [6, 14, 18], [9, 13, 14], [13, 15, 16]] := rfl
  have hn1_19 : isNormCNF [[0, 9], [6, 14, 18], [9, 13, 14], [13, 15, 16]] = true := rfl
  cnf_first_gate (vs := [0, 6, 9, 13, 14, 15, 16, 17, 18, 19]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_260) (fg_km1_d2 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_260) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_239) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_239)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_260) (fg_km6 hn hn0_0 hr0_0 hr1_9 hr0_9 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_271 rfl (le_of_ble rfl) s_Grid3x3_rim_p_245) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_239) (fg_km1_d1 hn hr1_0 rfl (le_of_ble rfl) s_Grid3x3_rim_p_239)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_162) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_260) (fg_km2_d2 hn hn1_0 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_162) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_239)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_143) (fg_km1_d2 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_260) (fg_km2_d2 hn hn1_0 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_143) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_239)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_268) (fg_km2_d2 hn hn0_0 hr0_0 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_210) (fg_km2_d2 hn hn1_0 hr1_0 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_268) (fg_km2_d2 hn hn1_0 hr1_0 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_210)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_176) (fg_km1_d2 hn hn1_16 hr0_0 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_260) (fg_km2_d2 hn hn1_0 hr1_0 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_176) (fg_km1_d2 hn hn1_16 hr1_0 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_239)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_267) (fg_km2_d2 hn hn0_0 hr0_0 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_216) (fg_km2_d2 hn hn1_0 hr1_0 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_267) (fg_km2_d2 hn hn1_0 hr1_0 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_216)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_0 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_260) (fg_km1_d2 hn hn1_18 hr0_0 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_260) (fg_km1_d2 hn hn0_18 hr1_0 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_239) (fg_km1_d2 hn hn1_18 hr1_0 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_239)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_0 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_260) (fg_km1_d2 hn hn1_19 hr0_0 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_260) (fg_km1_d2 hn hn0_19 hr1_0 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_239) (fg_km1_d2 hn hn1_19 hr1_0 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_239)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_269) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_269) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_223) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_223)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_162) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_269) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_162) (fg_km1_d2 hn hn1_13 hr1_6 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_223)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_143) (fg_km1_d1 hn hr0_6 rfl (le_of_ble rfl) s_Grid3x3_rim_p_269) (fg_km2_d2 hn hn1_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_143) (fg_km4 hn hn1_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_143)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_268) (fg_km2_d2 hn hn0_6 hr0_6 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_210) (fg_km2_d2 hn hn1_6 hr1_6 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_268) (fg_km2_d2 hn hn1_6 hr1_6 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_210)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_176) (fg_km1_d2 hn hn1_16 hr0_6 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_269) (fg_km2_d2 hn hn1_6 hr1_6 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_176) (fg_km1_d2 hn hn1_16 hr1_6 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_223)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_267) (fg_km2_d2 hn hn0_6 hr0_6 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_216) (fg_km2_d2 hn hn1_6 hr1_6 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_267) (fg_km2_d2 hn hn1_6 hr1_6 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_216)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_6 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_269) (fg_km1_d1 hn hr0_6 rfl (le_of_ble rfl) s_Grid3x3_rim_p_269) (fg_km1_d2 hn hn0_18 hr1_6 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_223) (fg_km4 hn hn1_6 hr1_6 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_191)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_6 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_269) (fg_km1_d2 hn hn1_19 hr0_6 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_269) (fg_km1_d2 hn hn0_19 hr1_6 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_223) (fg_km1_d2 hn hn1_19 hr1_6 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_223)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_162) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_245) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_162) (fg_km4 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_162)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_143) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_245) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_143) (fg_km4 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_143)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_268) (fg_km2_d2 hn hn0_9 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_210) (fg_km2_d2 hn hn1_9 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_268) (fg_km2_d2 hn hn1_9 hr1_9 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_210)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_176) (fg_km1_d2 hn hn1_16 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_245) (fg_km2_d2 hn hn1_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_176) (fg_km4 hn hn1_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_176)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_267) (fg_km2_d2 hn hn0_9 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_216) (fg_km2_d2 hn hn1_9 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_267) (fg_km2_d2 hn hn1_9 hr1_9 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_216)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_9 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_245) (fg_km1_d2 hn hn1_18 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_245) (fg_km2_d2 hn hn1_9 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_191) (fg_km4 hn hn1_9 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_191)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_203) (fg_km1_d2 hn hn1_19 hr0_9 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_245) (fg_km2_d2 hn hn1_9 hr1_9 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_203) (fg_km6 hn hn1_9 hr1_9 hr1_19 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_198 rfl (le_of_ble rfl) s_Grid3x3_rim_p_203)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_143) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_162) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_143) (fg_km4 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_143)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_268) (fg_km2_d2 hn hn0_13 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_210) (fg_km2_d1 hn hr0_15 rfl (le_of_ble rfl) s_Grid3x3_rim_p_268) (fg_km3 hn hn1_15 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_162)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_176) (fg_km1_d2 hn hn1_16 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_162) (fg_km2_d2 hn hn1_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_176) (fg_km4 hn hn1_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_176)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_267) (fg_km2_d2 hn hn0_13 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_216) (fg_km2_d2 hn hn1_13 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_267) (fg_km2_d2 hn hn1_13 hr1_13 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_216)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_13 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_162) (fg_km1_d2 hn hn1_18 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_162) (fg_km2_d2 hn hn1_13 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_191) (fg_km3 hn hn1_18 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_162)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_13 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_162) (fg_km1_d2 hn hn1_19 hr0_13 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_162) (fg_km2_d2 hn hn1_13 hr1_13 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_203) (fg_km3 hn hn1_19 hr0_13 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_162)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_268) (fg_km2_d2 hn hn0_14 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_210) (fg_km2_d2 hn hn1_14 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_268) (fg_km2_d2 hn hn1_14 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_210)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_176) (fg_km1_d2 hn hn1_16 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_143) (fg_km2_d2 hn hn1_14 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_176) (fg_km4 hn hn1_14 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_176)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_267) (fg_km2_d2 hn hn0_14 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_216) (fg_km2_d2 hn hn1_14 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_267) (fg_km2_d2 hn hn1_14 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_216)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_14 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_143) (fg_km1_d2 hn hn1_18 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_143) (fg_km2_d2 hn hn1_14 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_191) (fg_km3 hn hn1_18 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_143)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_14 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_143) (fg_km1_d2 hn hn1_19 hr0_14 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_143) (fg_km2_d2 hn hn1_14 hr1_14 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_203) (fg_km3 hn hn1_19 hr0_14 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_143)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_268) (fg_km1_d1 hn hr0_15 rfl (le_of_ble rfl) s_Grid3x3_rim_p_268) (fg_km1_d2 hn hn0_16 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_210) (fg_km4 hn hn1_15 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_176)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_267) (fg_km2_d2 hn hn0_15 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_216) (fg_km2_d2 hn hn1_15 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_267) (fg_km2_d2 hn hn1_15 hr1_15 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_216)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_15 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_268) (fg_km1_d2 hn hn1_18 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_268) (fg_km1_d2 hn hn0_18 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_210) (fg_km1_d2 hn hn1_18 hr1_15 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_210)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_15 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_268) (fg_km1_d2 hn hn1_19 hr0_15 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_268) (fg_km1_d2 hn hn0_19 hr1_15 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_210) (fg_km1_d2 hn hn1_19 hr1_15 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_210)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_16 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_267) (fg_km2_d2 hn hn0_16 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_216) (fg_km2_d2 hn hn1_16 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_267) (fg_km2_d2 hn hn1_16 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_216)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_16 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_176) (fg_km1_d2 hn hn1_18 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_176) (fg_km2_d2 hn hn1_16 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_191) (fg_km3 hn hn1_18 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_176)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_16 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_176) (fg_km1_d2 hn hn1_19 hr0_16 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_176) (fg_km2_d2 hn hn1_16 hr1_16 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_203) (fg_km3 hn hn1_19 hr0_16 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_176)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_17 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_267) (fg_km1_d2 hn hn1_18 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_267) (fg_km1_d2 hn hn0_18 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_216) (fg_km1_d2 hn hn1_18 hr1_17 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_216)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_17 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_267) (fg_km6 hn hn0_17 hr0_17 hr1_19 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_198 rfl (le_of_ble rfl) s_Grid3x3_rim_p_203) (fg_km1_d2 hn hn0_19 hr1_17 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_216) (fg_km1_d1 hn hr1_17 rfl (le_of_ble rfl) s_Grid3x3_rim_p_216)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_18 hr0_18 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_203) (fg_km1_d2 hn hn1_19 hr0_18 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_191) (fg_km2_d2 hn hn1_18 hr1_18 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_203) (fg_km3 hn hn1_19 hr0_18 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_191)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_Grid3x3_rim_p_273 : FcLB (evalCNF [[0, 9], [17, 19], [6, 14, 18], [9, 13, 14], [12, 15, 17], [13, 15, 16], [16, 18, 19]]) 15 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_125 s_Grid3x3_rim_p_272

theorem s_Grid3x3_rim_p_274 : FcLB (evalCNF [[0, 9], [17, 19], [6, 14, 18], [9, 13, 14], [12, 15, 17], [16, 18, 19], [11, 13, 15, 16]]) 16 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_273

theorem s_Grid3x3_rim_p_275 : FcLB (evalCNF [[10, 11], [10, 12], [11, 16], [12, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_276 : FcLB (evalCNF [[11, 16], [12, 17], [16, 19], [17, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_277 : FcLB (evalCNF [[10, 12], [12, 17], [16, 19], [17, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_278 : FcLB (evalCNF [[10, 11], [11, 16], [16, 19], [17, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_279 : FcLB (evalCNF [[10, 11], [10, 12], [11, 16], [16, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_280 : FcLB (evalCNF [[10, 11], [10, 12], [12, 17], [17, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_281 : FcLB (evalCNF [[12, 17], [17, 19]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Grid3x3_rim_p_282 : FcLB (evalCNF [[10], [12, 17], [17, 19]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_281

theorem s_Grid3x3_rim_p_283 : FcLB (evalCNF [[10], [16], [12, 17], [17, 19]]) 4 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_282

theorem s_Grid3x3_rim_p_284 : FcLB (evalCNF [[10, 11], [10, 12]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Grid3x3_rim_p_285 : FcLB (evalCNF [[17], [10, 11], [10, 12]]) 3 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_284

theorem s_Grid3x3_rim_p_286 : FcLB (evalCNF [[16], [17], [10, 11], [10, 12]]) 4 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_285

theorem s_Grid3x3_rim_p_287 : FcLB (evalCNF [[16, 19], [17, 19]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Grid3x3_rim_p_288 : FcLB (evalCNF [[11], [16, 19], [17, 19]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_287

theorem s_Grid3x3_rim_p_289 : FcLB (evalCNF [[11], [12], [16, 19], [17, 19]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_288

theorem s_Grid3x3_rim_p_290 : FcLB (evalCNF [[10, 11], [11, 16]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Grid3x3_rim_p_291 : FcLB (evalCNF [[19], [10, 11], [11, 16]]) 3 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_290

theorem s_Grid3x3_rim_p_292 : FcLB (evalCNF [[12], [19], [10, 11], [11, 16]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_291

theorem s_Grid3x3_rim_p_293 : FcLB (evalCNF [[11, 16], [16, 19]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Grid3x3_rim_p_294 : FcLB (evalCNF [[10], [11, 16], [16, 19]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_293

theorem s_Grid3x3_rim_p_295 : FcLB (evalCNF [[10], [17], [11, 16], [16, 19]]) 4 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_294

theorem s_Grid3x3_rim_p_296 : FcLB (evalCNF [[10, 11], [10, 12], [11, 16], [12, 17], [16, 19], [17, 19]]) 8 :=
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
  have hn1_16 : isNormCNF [[10, 11], [10, 12], [12, 17], [17, 19]] = true := rfl
  have hr0_17 : restrictCNF [[10, 11], [10, 12], [11, 16], [12, 17], [16, 19], [17, 19]] 17 false = [[12], [19], [10, 11], [11, 16]] := rfl
  have hn0_17 : isNormCNF [[12], [19], [10, 11], [11, 16]] = true := rfl
  have hr1_17 : restrictCNF [[10, 11], [10, 12], [11, 16], [12, 17], [16, 19], [17, 19]] 17 true = [[10, 11], [10, 12], [11, 16], [16, 19]] := rfl
  have hn1_17 : isNormCNF [[10, 11], [10, 12], [11, 16], [16, 19]] = true := rfl
  have hr0_19 : restrictCNF [[10, 11], [10, 12], [11, 16], [12, 17], [16, 19], [17, 19]] 19 false = [[16], [17], [10, 11], [10, 12]] := rfl
  have hn0_19 : isNormCNF [[16], [17], [10, 11], [10, 12]] = true := rfl
  have hr1_19 : restrictCNF [[10, 11], [10, 12], [11, 16], [12, 17], [16, 19], [17, 19]] 19 true = [[10, 11], [10, 12], [11, 16], [12, 17]] := rfl
  cnf_first_gate (vs := [10, 11, 12, 16, 17, 19]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_289 rfl (le_of_ble rfl) s_Grid3x3_rim_p_276) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_277) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_276) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_276)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_289 rfl (le_of_ble rfl) s_Grid3x3_rim_p_276) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_278) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_276) (fg_km1_d2 hn hn1_12 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_276)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_10 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_289 rfl (le_of_ble rfl) s_Grid3x3_rim_p_276) (fg_km2_d2 hn hn0_10 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_280) (fg_km1_d2 hn hn0_16 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_276) (fg_km1_d2 hn hn1_16 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_276)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_10 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_289 rfl (le_of_ble rfl) s_Grid3x3_rim_p_276) (fg_km2_d2 hn hn0_10 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_279) (fg_km1_d2 hn hn0_17 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_276) (fg_km1_d2 hn hn1_17 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_276)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_19 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_286 rfl (le_of_ble rfl) s_Grid3x3_rim_p_275) (fg_km2_d2 hn hn0_10 hr0_10 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_275) (fg_km1_d2 hn hn0_19 hr1_10 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_276) (fg_km2_d2 hn hn1_10 hr1_10 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_275)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_283 rfl (le_of_ble rfl) s_Grid3x3_rim_p_277) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_278) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_277) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_277)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_11 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_283 rfl (le_of_ble rfl) s_Grid3x3_rim_p_277) (fg_km2_d2 hn hn0_11 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_280) (fg_km1_d2 hn hn0_16 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_277) (fg_km1_d2 hn hn1_16 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_277)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_11 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_283 rfl (le_of_ble rfl) s_Grid3x3_rim_p_277) (fg_km2_d2 hn hn0_11 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_279) (fg_km1_d2 hn hn0_17 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_277) (fg_km1_d2 hn hn1_17 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_277)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_19 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_286 rfl (le_of_ble rfl) s_Grid3x3_rim_p_275) (fg_km2_d2 hn hn0_11 hr0_11 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_275) (fg_km1_d2 hn hn0_19 hr1_11 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_277) (fg_km2_d2 hn hn1_11 hr1_11 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_275)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_295 rfl (le_of_ble rfl) s_Grid3x3_rim_p_278) (fg_km2_d2 hn hn0_12 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_280) (fg_km1_d2 hn hn0_16 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_278) (fg_km1_d2 hn hn1_16 hr1_12 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_278)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_295 rfl (le_of_ble rfl) s_Grid3x3_rim_p_278) (fg_km2_d2 hn hn0_12 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_279) (fg_km1_d2 hn hn0_17 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_278) (fg_km1_d2 hn hn1_17 hr1_12 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_278)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_19 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_286 rfl (le_of_ble rfl) s_Grid3x3_rim_p_275) (fg_km2_d2 hn hn0_12 hr0_12 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_275) (fg_km1_d2 hn hn0_19 hr1_12 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_278) (fg_km2_d2 hn hn1_12 hr1_12 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_275)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_16 hr0_16 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_292 rfl (le_of_ble rfl) s_Grid3x3_rim_p_279) (fg_km2_d2 hn hn0_16 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_279) (fg_km1_d2 hn hn0_17 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_280) (fg_km2_d2 hn hn1_16 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_279)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_16 hr0_16 hr0_19 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_286 rfl (le_of_ble rfl) s_Grid3x3_rim_p_275) (fg_km2_d2 hn hn0_16 hr0_16 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_275) (fg_km1_d2 hn hn0_19 hr1_16 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_280) (fg_km2_d2 hn hn1_16 hr1_16 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_275)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_17 hr0_17 hr0_19 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_286 rfl (le_of_ble rfl) s_Grid3x3_rim_p_275) (fg_km2_d2 hn hn0_17 hr0_17 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_275) (fg_km1_d2 hn hn0_19 hr1_17 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_279) (fg_km2_d2 hn hn1_17 hr1_17 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_275)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_Grid3x3_rim_p_297 : FcLB (evalCNF [[10, 11], [10, 12], [12, 17], [16, 19], [17, 19], [11, 13, 16]]) 9 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_296

theorem s_Grid3x3_rim_p_298 : FcLB (evalCNF [[14], [10, 11], [10, 12], [12, 17], [16, 19], [17, 19], [11, 13, 16]]) 10 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_297

theorem s_Grid3x3_rim_p_299 : FcLB (evalCNF [[10, 11], [10, 12], [12, 17], [13, 14], [16, 19], [17, 19], [11, 13, 16]]) 10 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_297

theorem s_Grid3x3_rim_p_300 : FcLB (evalCNF [[6, 14], [10, 11], [10, 12], [12, 17], [13, 14], [16, 19], [17, 19], [11, 13, 16]]) 12 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_298 s_Grid3x3_rim_p_299

theorem s_Grid3x3_rim_p_301 : FcLB (evalCNF [[6, 14], [10, 11], [10, 12], [12, 17], [16, 19], [17, 19], [9, 13, 14], [11, 13, 16]]) 13 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_300

theorem s_Grid3x3_rim_p_302 : FcLB (evalCNF [[9], [10, 11], [10, 12], [12, 17], [16, 19], [17, 19], [11, 13, 16]]) 10 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_297

theorem s_Grid3x3_rim_p_303 : FcLB (evalCNF [[9, 13], [10, 11], [10, 12], [12, 17], [16, 19], [17, 19], [11, 13, 16]]) 10 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_297

theorem s_Grid3x3_rim_p_304 : FcLB (evalCNF [[0, 9], [9, 13], [10, 11], [10, 12], [12, 17], [16, 19], [17, 19], [11, 13, 16]]) 12 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_302 s_Grid3x3_rim_p_303

theorem s_Grid3x3_rim_p_305 : FcLB (evalCNF [[0, 9], [10, 11], [10, 12], [12, 17], [16, 19], [17, 19], [9, 13, 14], [11, 13, 16]]) 13 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_304

theorem s_Grid3x3_rim_p_306 : FcLB (evalCNF [[11, 16], [12, 17], [16, 19], [17, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_307 : FcLB (evalCNF [[10, 11], [10, 12], [11, 16], [12, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_308 : FcLB (evalCNF [[10, 12], [12, 17]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Grid3x3_rim_p_309 : FcLB (evalCNF [[19], [10, 12], [12, 17]]) 3 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_308

theorem s_Grid3x3_rim_p_310 : FcLB (evalCNF [[11], [19], [10, 12], [12, 17]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_309

theorem s_Grid3x3_rim_p_311 : FcLB (evalCNF [[16, 19], [17, 19]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Grid3x3_rim_p_312 : FcLB (evalCNF [[12], [16, 19], [17, 19]]) 3 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_311

theorem s_Grid3x3_rim_p_313 : FcLB (evalCNF [[11], [12], [16, 19], [17, 19]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_312

theorem s_Grid3x3_rim_p_314 : FcLB (evalCNF [[10, 11], [10, 12]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Grid3x3_rim_p_315 : FcLB (evalCNF [[16], [10, 11], [10, 12]]) 3 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_314

theorem s_Grid3x3_rim_p_316 : FcLB (evalCNF [[16], [17], [10, 11], [10, 12]]) 4 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_315

theorem s_Grid3x3_rim_p_317 : FcLB (evalCNF [[10, 11], [10, 12], [11, 16], [12, 17], [16, 19], [17, 19]]) 8 :=
  have hn : isNormCNF [[10, 11], [10, 12], [11, 16], [12, 17], [16, 19], [17, 19]] = true := rfl
  have hr0_10 : restrictCNF [[10, 11], [10, 12], [11, 16], [12, 17], [16, 19], [17, 19]] 10 false = [[11], [12], [16, 19], [17, 19]] := rfl
  have hn0_10 : isNormCNF [[11], [12], [16, 19], [17, 19]] = true := rfl
  have hr1_10 : restrictCNF [[10, 11], [10, 12], [11, 16], [12, 17], [16, 19], [17, 19]] 10 true = [[11, 16], [12, 17], [16, 19], [17, 19]] := rfl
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
  have hn1_16 : isNormCNF [[10, 11], [10, 12], [12, 17], [17, 19]] = true := rfl
  have hr0_17 : restrictCNF [[10, 11], [10, 12], [11, 16], [12, 17], [16, 19], [17, 19]] 17 false = [[12], [19], [10, 11], [11, 16]] := rfl
  have hn0_17 : isNormCNF [[12], [19], [10, 11], [11, 16]] = true := rfl
  have hr1_17 : restrictCNF [[10, 11], [10, 12], [11, 16], [12, 17], [16, 19], [17, 19]] 17 true = [[10, 11], [10, 12], [11, 16], [16, 19]] := rfl
  have hn1_17 : isNormCNF [[10, 11], [10, 12], [11, 16], [16, 19]] = true := rfl
  have hr0_19 : restrictCNF [[10, 11], [10, 12], [11, 16], [12, 17], [16, 19], [17, 19]] 19 false = [[16], [17], [10, 11], [10, 12]] := rfl
  have hn0_19 : isNormCNF [[16], [17], [10, 11], [10, 12]] = true := rfl
  have hr1_19 : restrictCNF [[10, 11], [10, 12], [11, 16], [12, 17], [16, 19], [17, 19]] 19 true = [[10, 11], [10, 12], [11, 16], [12, 17]] := rfl
  have hn1_19 : isNormCNF [[10, 11], [10, 12], [11, 16], [12, 17]] = true := rfl
  cnf_first_gate (vs := [10, 11, 12, 16, 17, 19]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_313 rfl (le_of_ble rfl) s_Grid3x3_rim_p_306) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_277) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_306) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_306)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_313 rfl (le_of_ble rfl) s_Grid3x3_rim_p_306) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_278) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_306) (fg_km1_d2 hn hn1_12 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_306)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_10 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_313 rfl (le_of_ble rfl) s_Grid3x3_rim_p_306) (fg_km2_d2 hn hn0_10 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_280) (fg_km1_d2 hn hn0_16 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_306) (fg_km1_d2 hn hn1_16 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_306)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_10 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_313 rfl (le_of_ble rfl) s_Grid3x3_rim_p_306) (fg_km2_d2 hn hn0_10 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_279) (fg_km1_d2 hn hn0_17 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_306) (fg_km1_d2 hn hn1_17 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_306)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_19 hr0_10 hr1_10 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_313 rfl (le_of_ble rfl) s_Grid3x3_rim_p_306) (fg_km2_d2 hn hn0_10 hr0_10 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_307) (fg_km1_d2 hn hn0_19 hr1_10 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_306) (fg_km1_d2 hn hn1_19 hr1_10 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_306)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_295 rfl (le_of_ble rfl) s_Grid3x3_rim_p_278) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_278) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_277) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_278)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_310 rfl (le_of_ble rfl) s_Grid3x3_rim_p_280) (fg_km2_d2 hn hn0_11 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_280) (fg_km1_d2 hn hn0_16 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_277) (fg_km2_d2 hn hn1_11 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_280)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_292 rfl (le_of_ble rfl) s_Grid3x3_rim_p_279) (fg_km2_d2 hn hn0_11 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_279) (fg_km1_d2 hn hn0_17 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_277) (fg_km2_d2 hn hn1_11 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_279)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_19 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_316 rfl (le_of_ble rfl) s_Grid3x3_rim_p_307) (fg_km2_d2 hn hn0_11 hr0_11 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_307) (fg_km1_d2 hn hn0_19 hr1_11 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_277) (fg_km2_d2 hn hn1_11 hr1_11 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_307)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_310 rfl (le_of_ble rfl) s_Grid3x3_rim_p_280) (fg_km2_d2 hn hn0_12 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_280) (fg_km1_d2 hn hn0_16 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_278) (fg_km2_d2 hn hn1_12 hr1_12 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_280)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_292 rfl (le_of_ble rfl) s_Grid3x3_rim_p_279) (fg_km2_d2 hn hn0_12 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_279) (fg_km1_d2 hn hn0_17 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_278) (fg_km2_d2 hn hn1_12 hr1_12 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_279)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_19 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_316 rfl (le_of_ble rfl) s_Grid3x3_rim_p_307) (fg_km2_d2 hn hn0_12 hr0_12 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_307) (fg_km1_d2 hn hn0_19 hr1_12 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_278) (fg_km2_d2 hn hn1_12 hr1_12 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_307)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_16 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_310 rfl (le_of_ble rfl) s_Grid3x3_rim_p_280) (fg_km2_d2 hn hn0_16 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_279) (fg_km1_d2 hn hn0_17 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_280) (fg_km1_d2 hn hn1_17 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_280)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_16 hr0_16 hr0_19 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_316 rfl (le_of_ble rfl) s_Grid3x3_rim_p_307) (fg_km2_d2 hn hn0_16 hr0_16 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_307) (fg_km1_d2 hn hn0_19 hr1_16 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_280) (fg_km2_d2 hn hn1_16 hr1_16 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_307)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_17 hr0_17 hr0_19 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_316 rfl (le_of_ble rfl) s_Grid3x3_rim_p_307) (fg_km2_d2 hn hn0_17 hr0_17 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_307) (fg_km1_d2 hn hn0_19 hr1_17 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_279) (fg_km2_d2 hn hn1_17 hr1_17 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_307)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_Grid3x3_rim_p_318 : FcLB (evalCNF [[10, 11], [10, 12], [12, 17], [16, 19], [17, 19], [11, 13, 16]]) 9 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_317

theorem s_Grid3x3_rim_p_319 : FcLB (evalCNF [[14], [10, 11], [10, 12], [12, 17], [16, 19], [17, 19], [11, 13, 16]]) 10 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_318

theorem s_Grid3x3_rim_p_320 : FcLB (evalCNF [[6, 14], [10, 11], [10, 12], [12, 17], [16, 19], [17, 19], [11, 13, 16]]) 11 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_319

theorem s_Grid3x3_rim_p_321 : FcLB (evalCNF [[9], [6, 14], [10, 11], [10, 12], [12, 17], [16, 19], [17, 19], [11, 13, 16]]) 12 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_320

theorem s_Grid3x3_rim_p_322 : FcLB (evalCNF [[9], [10, 11], [10, 12], [12, 17], [16, 19], [17, 19], [11, 13, 16]]) 10 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_318

theorem s_Grid3x3_rim_p_323 : FcLB (evalCNF [[0, 9], [10, 11], [10, 12], [12, 17], [16, 19], [17, 19], [11, 13, 16]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_322

theorem s_Grid3x3_rim_p_324 : FcLB (evalCNF [[14], [0, 9], [10, 11], [10, 12], [12, 17], [16, 19], [17, 19], [11, 13, 16]]) 12 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_323

theorem s_Grid3x3_rim_p_325 : FcLB (evalCNF [[9], [14], [10, 11], [10, 12], [12, 17], [16, 19], [17, 19], [11, 13, 16]]) 11 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_298

theorem s_Grid3x3_rim_p_326 : FcLB (evalCNF [[0, 9], [6, 14], [10, 11], [10, 12], [12, 17], [16, 19], [17, 19], [9, 13, 14], [11, 13, 16]]) 15 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 6) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_rim_p_301 s_Grid3x3_rim_p_305 s_Grid3x3_rim_p_321 s_Grid3x3_rim_p_324 s_Grid3x3_rim_p_325

theorem s_Grid3x3_rim_p_327 : FcLB (evalCNF [[0, 9], [6, 14], [10, 11], [10, 12], [16, 19], [17, 19], [9, 13, 14], [12, 15, 17], [11, 13, 15, 16]]) 16 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_326

theorem s_Grid3x3_rim_p_328 : FcLB (evalCNF [[0, 9], [14, 18], [9, 13, 14], [11, 13, 16], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_38

theorem s_Grid3x3_rim_p_329 : FcLB (evalCNF [[10], [0, 9], [14, 18], [9, 13, 14], [11, 13, 16], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_328

theorem s_Grid3x3_rim_p_330 : FcLB (evalCNF [[0, 9], [10, 11], [14, 18], [9, 13, 14], [11, 13, 16], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_328

theorem s_Grid3x3_rim_p_331 : FcLB (evalCNF [[0, 9], [10, 11], [10, 12], [14, 18], [9, 13, 14], [11, 13, 16], [16, 18, 19]]) 13 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_329 s_Grid3x3_rim_p_330

theorem s_Grid3x3_rim_p_332 : FcLB (evalCNF [[0, 9], [10, 11], [10, 12], [14, 18], [9, 13, 14], [16, 18, 19], [11, 13, 15, 16]]) 14 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_331

theorem s_Grid3x3_rim_p_333 : FcLB (evalCNF [[0, 9], [10, 11], [10, 12], [6, 14, 18], [9, 13, 14], [16, 18, 19], [11, 13, 15, 16]]) 15 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_332

theorem s_Grid3x3_rim_p_334 : FcLB (evalCNF [[10, 11], [10, 12], [12, 17], [17, 19], [11, 13, 16], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_297

theorem s_Grid3x3_rim_p_335 : FcLB (evalCNF [[9], [10, 11], [10, 12], [12, 17], [17, 19], [11, 13, 16], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_334

theorem s_Grid3x3_rim_p_336 : FcLB (evalCNF [[0, 9], [10, 11], [10, 12], [12, 17], [17, 19], [11, 13, 16], [16, 18, 19]]) 12 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_335

theorem s_Grid3x3_rim_p_337 : FcLB (evalCNF [[0, 9], [13, 16], [14, 18], [17, 19], [9, 13, 14], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_214

theorem s_Grid3x3_rim_p_338 : FcLB (evalCNF [[0, 9], [12, 17], [13, 16], [14, 18], [17, 19], [9, 13, 14], [16, 18, 19]]) 12 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_102 s_Grid3x3_rim_p_337

theorem s_Grid3x3_rim_p_339 : FcLB (evalCNF [[0, 9], [12, 17], [14, 18], [17, 19], [9, 13, 14], [11, 13, 16], [16, 18, 19]]) 13 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_338

theorem s_Grid3x3_rim_p_340 : FcLB (evalCNF [[12], [0, 9], [9, 14], [14, 18], [17, 19], [18, 19]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_67

theorem s_Grid3x3_rim_p_341 : FcLB (evalCNF [[12, 17], [17, 19], [18, 19]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_342 : FcLB (evalCNF [[14], [12, 17], [17, 19], [18, 19]]) 5 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_341

theorem s_Grid3x3_rim_p_343 : FcLB (evalCNF [[12, 17], [14, 18], [17, 19], [18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_344 : FcLB (evalCNF [[9, 14], [12, 17], [14, 18], [17, 19], [18, 19]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_342 s_Grid3x3_rim_p_343

theorem s_Grid3x3_rim_p_345 : FcLB (evalCNF [[0, 9], [9, 14], [12, 17], [14, 18], [17, 19], [18, 19]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_344

theorem s_Grid3x3_rim_p_346 : FcLB (evalCNF [[0, 9], [9, 14], [10, 12], [12, 17], [14, 18], [17, 19], [18, 19]]) 10 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_340 s_Grid3x3_rim_p_345

theorem s_Grid3x3_rim_p_347 : FcLB (evalCNF [[0, 9], [10, 12], [12, 17], [14, 18], [17, 19], [18, 19], [9, 13, 14]]) 11 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_346

theorem s_Grid3x3_rim_p_348 : FcLB (evalCNF [[0, 9], [10, 12], [12, 17], [14, 18], [17, 19], [9, 13, 14], [16, 18, 19]]) 12 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_347

theorem s_Grid3x3_rim_p_349 : FcLB (evalCNF [[0, 9], [9, 13], [11, 13]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_350 : FcLB (evalCNF [[10], [0, 9], [9, 13], [11, 13]]) 5 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_349

theorem s_Grid3x3_rim_p_351 : FcLB (evalCNF [[0, 9], [9, 13], [10, 11], [11, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_352 : FcLB (evalCNF [[0, 9], [9, 13], [10, 11], [10, 12], [11, 13]]) 7 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_350 s_Grid3x3_rim_p_351

theorem s_Grid3x3_rim_p_353 : FcLB (evalCNF [[17], [0, 9], [9, 13], [10, 11], [10, 12], [11, 13]]) 8 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_352

theorem s_Grid3x3_rim_p_354 : FcLB (evalCNF [[10, 11], [10, 12], [12, 17]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_355 : FcLB (evalCNF [[13], [10, 11], [10, 12], [12, 17]]) 5 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_354

theorem s_Grid3x3_rim_p_356 : FcLB (evalCNF [[10, 11], [10, 12], [11, 13], [12, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_357 : FcLB (evalCNF [[9, 13], [10, 11], [10, 12], [11, 13], [12, 17]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_355 s_Grid3x3_rim_p_356

theorem s_Grid3x3_rim_p_358 : FcLB (evalCNF [[0, 9], [9, 13], [10, 11], [10, 12], [11, 13], [12, 17]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_357

theorem s_Grid3x3_rim_p_359 : FcLB (evalCNF [[0, 9], [9, 13], [10, 11], [10, 12], [11, 13], [12, 17], [17, 19]]) 10 :=
  cnf_split2 (v := 19) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_353 s_Grid3x3_rim_p_358

theorem s_Grid3x3_rim_p_360 : FcLB (evalCNF [[0, 9], [10, 11], [10, 12], [11, 13], [12, 17], [17, 19], [9, 13, 14]]) 11 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_359

theorem s_Grid3x3_rim_p_361 : FcLB (evalCNF [[0, 9], [10, 11], [10, 12], [12, 17], [17, 19], [9, 13, 14], [11, 13, 16]]) 12 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_360

theorem s_Grid3x3_rim_p_362 : FcLB (evalCNF [[13, 14], [13, 16], [14, 18]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_363 : FcLB (evalCNF [[19], [13, 14], [13, 16], [14, 18]]) 5 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_362

theorem s_Grid3x3_rim_p_364 : FcLB (evalCNF [[13, 14], [13, 16], [14, 18], [16, 18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_365 : FcLB (evalCNF [[13, 14], [13, 16], [14, 18], [17, 19], [16, 18, 19]]) 7 :=
  cnf_split2 (v := 17) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_363 s_Grid3x3_rim_p_364

theorem s_Grid3x3_rim_p_366 : FcLB (evalCNF [[13, 16], [17, 19], [16, 18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_367 : FcLB (evalCNF [[13, 16], [14, 18], [16, 18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_368 : FcLB (evalCNF [[13, 16], [17, 19]]) 3 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_255

theorem s_Grid3x3_rim_p_369 : FcLB (evalCNF [[18], [13, 16], [17, 19]]) 4 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_368

theorem s_Grid3x3_rim_p_370 : FcLB (evalCNF [[16], [14, 18]]) 2 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_13

theorem s_Grid3x3_rim_p_371 : FcLB (evalCNF [[13, 16], [14, 18]]) 3 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_370

theorem s_Grid3x3_rim_p_372 : FcLB (evalCNF [[19], [13, 16], [14, 18]]) 4 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_371

theorem s_Grid3x3_rim_p_373 : FcLB (evalCNF [[18], [19], [13, 16]]) 3 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_248

theorem s_Grid3x3_rim_p_374 : FcLB (evalCNF [[13, 16], [14, 18], [17, 19], [16, 18, 19]]) 7 :=
  cnf_f1_pair_cc (v1 := 14) (v2 := 17) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_rim_p_366 s_Grid3x3_rim_p_367 s_Grid3x3_rim_p_369 s_Grid3x3_rim_p_372 s_Grid3x3_rim_p_373

theorem s_Grid3x3_rim_p_375 : FcLB (evalCNF [[13, 16], [14, 18], [17, 19], [9, 13, 14], [16, 18, 19]]) 9 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_365 s_Grid3x3_rim_p_374

theorem s_Grid3x3_rim_p_376 : FcLB (evalCNF [[14, 18], [17, 19], [9, 13, 14], [11, 13, 16], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_375

theorem s_Grid3x3_rim_p_377 : FcLB (evalCNF [[0, 9], [14, 18], [17, 19], [9, 13, 14], [11, 13, 16], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_376

theorem s_Grid3x3_rim_p_378 : FcLB (evalCNF [[0, 9], [10, 11], [14, 18], [17, 19], [9, 13, 14], [11, 13, 16], [16, 18, 19]]) 12 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_377

theorem s_Grid3x3_rim_p_379 : FcLB (evalCNF [[0, 9], [11, 13], [9, 13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_380 : FcLB (evalCNF [[11, 13]]) 1 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_33

theorem s_Grid3x3_rim_p_381 : FcLB (evalCNF [[9], [11, 13]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_380

theorem s_Grid3x3_rim_p_382 : FcLB (evalCNF [[0, 9], [11, 13]]) 3 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_381

theorem s_Grid3x3_rim_p_383 : FcLB (evalCNF [[14], [0, 9], [11, 13]]) 4 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_382

theorem s_Grid3x3_rim_p_384 : FcLB (evalCNF [[9], [14, 18]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_29

theorem s_Grid3x3_rim_p_385 : FcLB (evalCNF [[0, 9], [14, 18]]) 3 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_384

theorem s_Grid3x3_rim_p_386 : FcLB (evalCNF [[13], [0, 9], [14, 18]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_385

theorem s_Grid3x3_rim_p_387 : FcLB (evalCNF [[0, 9], [11, 13], [14, 18], [9, 13, 14]]) 7 :=
  cnf_f1_pair_cc (v1 := 18) (v2 := 11) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_rim_p_379 s_Grid3x3_rim_p_163 s_Grid3x3_rim_p_383 s_Grid3x3_rim_p_386 s_Grid3x3_rim_p_186

theorem s_Grid3x3_rim_p_388 : FcLB (evalCNF [[10], [0, 9], [11, 13], [14, 18], [9, 13, 14]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_387

theorem s_Grid3x3_rim_p_389 : FcLB (evalCNF [[0, 9], [10, 11], [11, 13], [14, 18], [9, 13, 14]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_387

theorem s_Grid3x3_rim_p_390 : FcLB (evalCNF [[0, 9], [10, 11], [10, 12], [11, 13], [14, 18], [9, 13, 14]]) 10 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_388 s_Grid3x3_rim_p_389

theorem s_Grid3x3_rim_p_391 : FcLB (evalCNF [[0, 9], [10, 11], [10, 12], [14, 18], [9, 13, 14], [11, 13, 16]]) 11 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_390

theorem s_Grid3x3_rim_p_392 : FcLB (evalCNF [[0, 9], [10, 11], [10, 12], [12, 17], [14, 18], [9, 13, 14], [11, 13, 16]]) 12 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_391

theorem s_Grid3x3_rim_p_393 : FcLB (evalCNF [[10, 11], [11, 13], [13, 14]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_394 : FcLB (evalCNF [[12], [10, 11], [11, 13], [13, 14]]) 5 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_393

theorem s_Grid3x3_rim_p_395 : FcLB (evalCNF [[10, 11], [10, 12], [11, 13], [13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_396 : FcLB (evalCNF [[10, 11], [10, 12], [11, 13], [12, 17], [13, 14]]) 7 :=
  cnf_split2 (v := 17) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_394 s_Grid3x3_rim_p_395

theorem s_Grid3x3_rim_p_397 : FcLB (evalCNF [[10, 11], [10, 12], [11, 13], [12, 17], [13, 14], [17, 19]]) 8 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_396

theorem s_Grid3x3_rim_p_398 : FcLB (evalCNF [[11, 13], [13, 14], [14, 18]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_399 : FcLB (evalCNF [[19], [11, 13], [13, 14], [14, 18]]) 5 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_398

theorem s_Grid3x3_rim_p_400 : FcLB (evalCNF [[11, 13], [13, 14], [14, 18], [18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_401 : FcLB (evalCNF [[11, 13], [13, 14], [14, 18], [17, 19], [18, 19]]) 7 :=
  cnf_split2 (v := 17) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_399 s_Grid3x3_rim_p_400

theorem s_Grid3x3_rim_p_402 : FcLB (evalCNF [[11, 13], [12, 17], [13, 14], [14, 18], [17, 19], [18, 19]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_401

theorem s_Grid3x3_rim_p_403 : FcLB (evalCNF [[10, 11], [10, 12], [11, 13]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_404 : FcLB (evalCNF [[14], [10, 11], [10, 12], [11, 13]]) 5 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_403

theorem s_Grid3x3_rim_p_405 : FcLB (evalCNF [[10, 11], [10, 12], [11, 13], [13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_406 : FcLB (evalCNF [[10, 11], [10, 12], [11, 13], [13, 14], [14, 18]]) 7 :=
  cnf_split2 (v := 18) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_404 s_Grid3x3_rim_p_405

theorem s_Grid3x3_rim_p_407 : FcLB (evalCNF [[10, 11], [10, 12], [11, 13], [13, 14], [14, 18], [18, 19]]) 8 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_406

theorem s_Grid3x3_rim_p_408 : FcLB (evalCNF [[10, 11], [10, 12], [11, 13]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_409 : FcLB (evalCNF [[17], [10, 11], [10, 12], [11, 13]]) 5 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_408

theorem s_Grid3x3_rim_p_410 : FcLB (evalCNF [[10, 11], [10, 12], [11, 13], [12, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_411 : FcLB (evalCNF [[10, 11], [10, 12], [11, 13], [12, 17], [17, 19]]) 7 :=
  cnf_split2 (v := 19) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_409 s_Grid3x3_rim_p_410

theorem s_Grid3x3_rim_p_412 : FcLB (evalCNF [[10, 11], [10, 12], [11, 13], [12, 17], [17, 19], [18, 19]]) 8 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_411

theorem s_Grid3x3_rim_p_413 : FcLB (evalCNF [[10, 11], [10, 12], [12, 17]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_414 : FcLB (evalCNF [[19], [10, 11], [10, 12], [12, 17]]) 5 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_413

theorem s_Grid3x3_rim_p_415 : FcLB (evalCNF [[10, 11], [10, 12], [12, 17], [17, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_416 : FcLB (evalCNF [[10, 11], [10, 12], [12, 17], [17, 19], [18, 19]]) 7 :=
  cnf_split2 (v := 18) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_414 s_Grid3x3_rim_p_415

theorem s_Grid3x3_rim_p_417 : FcLB (evalCNF [[10, 11], [10, 12], [12, 17], [14, 18], [17, 19], [18, 19]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_416

theorem s_Grid3x3_rim_p_418 : FcLB (evalCNF [[10, 11], [10, 12], [11, 13], [12, 17], [13, 14]]) 7 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_355 s_Grid3x3_rim_p_356

theorem s_Grid3x3_rim_p_419 : FcLB (evalCNF [[10, 11], [10, 12], [11, 13], [12, 17], [13, 14], [14, 18]]) 8 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_418

theorem s_Grid3x3_rim_p_420 : FcLB (evalCNF [[10, 12], [12, 17], [17, 19]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_421 : FcLB (evalCNF [[18], [10, 12], [12, 17], [17, 19]]) 5 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_420

theorem s_Grid3x3_rim_p_422 : FcLB (evalCNF [[10, 12], [12, 17], [17, 19], [18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_423 : FcLB (evalCNF [[10, 12], [12, 17], [14, 18], [17, 19], [18, 19]]) 7 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_421 s_Grid3x3_rim_p_422

theorem s_Grid3x3_rim_p_424 : FcLB (evalCNF [[10, 12], [12, 17], [13, 14], [14, 18], [17, 19], [18, 19]]) 8 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_423

theorem s_Grid3x3_rim_p_425 : FcLB (evalCNF [[10, 11], [11, 13], [13, 14]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_426 : FcLB (evalCNF [[18], [10, 11], [11, 13], [13, 14]]) 5 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_425

theorem s_Grid3x3_rim_p_427 : FcLB (evalCNF [[10, 11], [11, 13], [13, 14], [14, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_428 : FcLB (evalCNF [[10, 11], [11, 13], [13, 14], [14, 18], [18, 19]]) 7 :=
  cnf_split2 (v := 19) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_426 s_Grid3x3_rim_p_427

theorem s_Grid3x3_rim_p_429 : FcLB (evalCNF [[10, 11], [11, 13], [13, 14], [14, 18], [17, 19], [18, 19]]) 8 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_428

theorem s_Grid3x3_rim_p_430 : FcLB (evalCNF [[14], [10, 11], [10, 12], [11, 13], [12, 17]]) 6 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_356

theorem s_Grid3x3_rim_p_431 : FcLB (evalCNF [[14], [19], [10, 11], [10, 12], [11, 13], [12, 17]]) 7 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_430

theorem s_Grid3x3_rim_p_432 : FcLB (evalCNF [[18], [10, 11], [10, 12], [11, 13], [13, 14]]) 6 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_395

theorem s_Grid3x3_rim_p_433 : FcLB (evalCNF [[17], [18], [10, 11], [10, 12], [11, 13], [13, 14]]) 7 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_432

theorem s_Grid3x3_rim_p_434 : FcLB (evalCNF [[10], [12, 17], [14, 18], [17, 19], [18, 19]]) 6 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_343

theorem s_Grid3x3_rim_p_435 : FcLB (evalCNF [[10], [13], [12, 17], [14, 18], [17, 19], [18, 19]]) 7 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_434

theorem s_Grid3x3_rim_p_436 : FcLB (evalCNF [[14], [10, 12], [12, 17], [17, 19], [18, 19]]) 6 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_422

theorem s_Grid3x3_rim_p_437 : FcLB (evalCNF [[11], [14], [10, 12], [12, 17], [17, 19], [18, 19]]) 7 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_436

theorem s_Grid3x3_rim_p_438 : FcLB (evalCNF [[18], [10, 11], [10, 12], [12, 17], [17, 19]]) 6 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_415

theorem s_Grid3x3_rim_p_439 : FcLB (evalCNF [[13], [18], [10, 11], [10, 12], [12, 17], [17, 19]]) 7 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_438

theorem s_Grid3x3_rim_p_440 : FcLB (evalCNF [[13, 14], [14, 18], [17, 19], [18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_441 : FcLB (evalCNF [[11], [13, 14], [14, 18], [17, 19], [18, 19]]) 6 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_440

theorem s_Grid3x3_rim_p_442 : FcLB (evalCNF [[11], [12], [13, 14], [14, 18], [17, 19], [18, 19]]) 7 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_441

theorem s_Grid3x3_rim_p_443 : FcLB (evalCNF [[19], [10, 11], [11, 13], [13, 14], [14, 18]]) 6 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_427

theorem s_Grid3x3_rim_p_444 : FcLB (evalCNF [[12], [19], [10, 11], [11, 13], [13, 14], [14, 18]]) 7 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_443

theorem s_Grid3x3_rim_p_445 : FcLB (evalCNF [[10, 11], [10, 12], [11, 13], [12, 17], [13, 14], [14, 18], [17, 19], [18, 19]]) 11 :=
  have hn : isNormCNF [[10, 11], [10, 12], [11, 13], [12, 17], [13, 14], [14, 18], [17, 19], [18, 19]] = true := rfl
  have hr0_10 : restrictCNF [[10, 11], [10, 12], [11, 13], [12, 17], [13, 14], [14, 18], [17, 19], [18, 19]] 10 false = [[11], [12], [13, 14], [14, 18], [17, 19], [18, 19]] := rfl
  have hn0_10 : isNormCNF [[11], [12], [13, 14], [14, 18], [17, 19], [18, 19]] = true := rfl
  have hr1_10 : restrictCNF [[10, 11], [10, 12], [11, 13], [12, 17], [13, 14], [14, 18], [17, 19], [18, 19]] 10 true = [[11, 13], [12, 17], [13, 14], [14, 18], [17, 19], [18, 19]] := rfl
  have hn1_10 : isNormCNF [[11, 13], [12, 17], [13, 14], [14, 18], [17, 19], [18, 19]] = true := rfl
  have hr0_11 : restrictCNF [[10, 11], [10, 12], [11, 13], [12, 17], [13, 14], [14, 18], [17, 19], [18, 19]] 11 false = [[10], [13], [12, 17], [14, 18], [17, 19], [18, 19]] := rfl
  have hn0_11 : isNormCNF [[10], [13], [12, 17], [14, 18], [17, 19], [18, 19]] = true := rfl
  have hr1_11 : restrictCNF [[10, 11], [10, 12], [11, 13], [12, 17], [13, 14], [14, 18], [17, 19], [18, 19]] 11 true = [[10, 12], [12, 17], [13, 14], [14, 18], [17, 19], [18, 19]] := rfl
  have hn1_11 : isNormCNF [[10, 12], [12, 17], [13, 14], [14, 18], [17, 19], [18, 19]] = true := rfl
  have hr0_12 : restrictCNF [[10, 11], [10, 12], [11, 13], [12, 17], [13, 14], [14, 18], [17, 19], [18, 19]] 12 false = [[10], [17], [11, 13], [13, 14], [14, 18], [18, 19]] := rfl
  have hn0_12 : isNormCNF [[10], [17], [11, 13], [13, 14], [14, 18], [18, 19]] = true := rfl
  have hr1_12 : restrictCNF [[10, 11], [10, 12], [11, 13], [12, 17], [13, 14], [14, 18], [17, 19], [18, 19]] 12 true = [[10, 11], [11, 13], [13, 14], [14, 18], [17, 19], [18, 19]] := rfl
  have hn1_12 : isNormCNF [[10, 11], [11, 13], [13, 14], [14, 18], [17, 19], [18, 19]] = true := rfl
  have hr0_13 : restrictCNF [[10, 11], [10, 12], [11, 13], [12, 17], [13, 14], [14, 18], [17, 19], [18, 19]] 13 false = [[11], [14], [10, 12], [12, 17], [17, 19], [18, 19]] := rfl
  have hn0_13 : isNormCNF [[11], [14], [10, 12], [12, 17], [17, 19], [18, 19]] = true := rfl
  have hr1_13 : restrictCNF [[10, 11], [10, 12], [11, 13], [12, 17], [13, 14], [14, 18], [17, 19], [18, 19]] 13 true = [[10, 11], [10, 12], [12, 17], [14, 18], [17, 19], [18, 19]] := rfl
  have hn1_13 : isNormCNF [[10, 11], [10, 12], [12, 17], [14, 18], [17, 19], [18, 19]] = true := rfl
  have hr0_14 : restrictCNF [[10, 11], [10, 12], [11, 13], [12, 17], [13, 14], [14, 18], [17, 19], [18, 19]] 14 false = [[13], [18], [10, 11], [10, 12], [12, 17], [17, 19]] := rfl
  have hn0_14 : isNormCNF [[13], [18], [10, 11], [10, 12], [12, 17], [17, 19]] = true := rfl
  have hr1_14 : restrictCNF [[10, 11], [10, 12], [11, 13], [12, 17], [13, 14], [14, 18], [17, 19], [18, 19]] 14 true = [[10, 11], [10, 12], [11, 13], [12, 17], [17, 19], [18, 19]] := rfl
  have hn1_14 : isNormCNF [[10, 11], [10, 12], [11, 13], [12, 17], [17, 19], [18, 19]] = true := rfl
  have hr0_17 : restrictCNF [[10, 11], [10, 12], [11, 13], [12, 17], [13, 14], [14, 18], [17, 19], [18, 19]] 17 false = [[12], [19], [10, 11], [11, 13], [13, 14], [14, 18]] := rfl
  have hn0_17 : isNormCNF [[12], [19], [10, 11], [11, 13], [13, 14], [14, 18]] = true := rfl
  have hr1_17 : restrictCNF [[10, 11], [10, 12], [11, 13], [12, 17], [13, 14], [14, 18], [17, 19], [18, 19]] 17 true = [[10, 11], [10, 12], [11, 13], [13, 14], [14, 18], [18, 19]] := rfl
  have hn1_17 : isNormCNF [[10, 11], [10, 12], [11, 13], [13, 14], [14, 18], [18, 19]] = true := rfl
  have hr0_18 : restrictCNF [[10, 11], [10, 12], [11, 13], [12, 17], [13, 14], [14, 18], [17, 19], [18, 19]] 18 false = [[14], [19], [10, 11], [10, 12], [11, 13], [12, 17]] := rfl
  have hn0_18 : isNormCNF [[14], [19], [10, 11], [10, 12], [11, 13], [12, 17]] = true := rfl
  have hr1_18 : restrictCNF [[10, 11], [10, 12], [11, 13], [12, 17], [13, 14], [14, 18], [17, 19], [18, 19]] 18 true = [[10, 11], [10, 12], [11, 13], [12, 17], [13, 14], [17, 19]] := rfl
  have hr0_19 : restrictCNF [[10, 11], [10, 12], [11, 13], [12, 17], [13, 14], [14, 18], [17, 19], [18, 19]] 19 false = [[17], [18], [10, 11], [10, 12], [11, 13], [13, 14]] := rfl
  have hn0_19 : isNormCNF [[17], [18], [10, 11], [10, 12], [11, 13], [13, 14]] = true := rfl
  have hr1_19 : restrictCNF [[10, 11], [10, 12], [11, 13], [12, 17], [13, 14], [14, 18], [17, 19], [18, 19]] 19 true = [[10, 11], [10, 12], [11, 13], [12, 17], [13, 14], [14, 18]] := rfl
  have hn1_19 : isNormCNF [[10, 11], [10, 12], [11, 13], [12, 17], [13, 14], [14, 18]] = true := rfl
  cnf_first_gate (vs := [10, 11, 12, 13, 14, 17, 18, 19]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_442 rfl (le_of_ble rfl) s_Grid3x3_rim_p_402) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_424) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_402) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_402)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_442 rfl (le_of_ble rfl) s_Grid3x3_rim_p_402) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_429) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_402) (fg_km1_d2 hn hn1_12 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_402)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_442 rfl (le_of_ble rfl) s_Grid3x3_rim_p_402) (fg_km2_d2 hn hn0_10 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_417) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_402) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_402)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_439 rfl (le_of_ble rfl) s_Grid3x3_rim_p_412) (fg_km2_d2 hn hn0_10 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_412) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_402) (fg_km2_d2 hn hn1_10 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_412)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_444 rfl (le_of_ble rfl) s_Grid3x3_rim_p_407) (fg_km2_d2 hn hn0_10 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_407) (fg_km1_d2 hn hn0_17 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_402) (fg_km2_d2 hn hn1_10 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_407)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_431 rfl (le_of_ble rfl) s_Grid3x3_rim_p_397) (fg_km2_d2 hn hn0_10 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_397) (fg_km1_d2 hn hn0_18 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_402) (fg_km2_d2 hn hn1_10 hr1_10 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_397)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_19 hr0_10 hr1_10 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_442 rfl (le_of_ble rfl) s_Grid3x3_rim_p_402) (fg_km2_d2 hn hn0_10 hr0_10 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_419) (fg_km1_d2 hn hn0_19 hr1_10 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_402) (fg_km1_d2 hn hn1_19 hr1_10 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_402)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_435 rfl (le_of_ble rfl) s_Grid3x3_rim_p_424) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_429) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_424) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_424)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_437 rfl (le_of_ble rfl) s_Grid3x3_rim_p_417) (fg_km2_d2 hn hn0_11 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_417) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_424) (fg_km2_d2 hn hn1_11 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_417)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_439 rfl (le_of_ble rfl) s_Grid3x3_rim_p_412) (fg_km2_d2 hn hn0_11 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_412) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_424) (fg_km2_d2 hn hn1_11 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_412)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_444 rfl (le_of_ble rfl) s_Grid3x3_rim_p_407) (fg_km2_d2 hn hn0_11 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_407) (fg_km1_d2 hn hn0_17 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_424) (fg_km2_d2 hn hn1_11 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_407)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_431 rfl (le_of_ble rfl) s_Grid3x3_rim_p_397) (fg_km2_d2 hn hn0_11 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_397) (fg_km1_d2 hn hn0_18 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_424) (fg_km2_d2 hn hn1_11 hr1_11 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_397)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_19 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_433 rfl (le_of_ble rfl) s_Grid3x3_rim_p_419) (fg_km2_d2 hn hn0_11 hr0_11 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_419) (fg_km1_d2 hn hn0_19 hr1_11 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_424) (fg_km2_d2 hn hn1_11 hr1_11 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_419)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_437 rfl (le_of_ble rfl) s_Grid3x3_rim_p_417) (fg_km2_d2 hn hn0_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_417) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_429) (fg_km2_d2 hn hn1_12 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_417)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_439 rfl (le_of_ble rfl) s_Grid3x3_rim_p_412) (fg_km2_d2 hn hn0_12 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_412) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_429) (fg_km2_d2 hn hn1_12 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_412)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_444 rfl (le_of_ble rfl) s_Grid3x3_rim_p_407) (fg_km2_d2 hn hn0_12 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_407) (fg_km1_d2 hn hn0_17 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_429) (fg_km2_d2 hn hn1_12 hr1_12 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_407)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_431 rfl (le_of_ble rfl) s_Grid3x3_rim_p_397) (fg_km2_d2 hn hn0_12 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_397) (fg_km1_d2 hn hn0_18 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_429) (fg_km2_d2 hn hn1_12 hr1_12 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_397)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_19 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_433 rfl (le_of_ble rfl) s_Grid3x3_rim_p_419) (fg_km2_d2 hn hn0_12 hr0_12 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_419) (fg_km1_d2 hn hn0_19 hr1_12 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_429) (fg_km2_d2 hn hn1_12 hr1_12 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_419)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_439 rfl (le_of_ble rfl) s_Grid3x3_rim_p_412) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_412) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_417) (fg_km2_d2 hn hn1_13 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_412)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_444 rfl (le_of_ble rfl) s_Grid3x3_rim_p_407) (fg_km2_d2 hn hn0_13 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_407) (fg_km1_d2 hn hn0_17 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_417) (fg_km2_d2 hn hn1_13 hr1_13 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_407)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_431 rfl (le_of_ble rfl) s_Grid3x3_rim_p_397) (fg_km2_d2 hn hn0_13 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_397) (fg_km1_d2 hn hn0_18 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_417) (fg_km2_d2 hn hn1_13 hr1_13 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_397)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_19 hr0_13 hr1_13 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_437 rfl (le_of_ble rfl) s_Grid3x3_rim_p_417) (fg_km2_d2 hn hn0_13 hr0_13 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_419) (fg_km1_d2 hn hn0_19 hr1_13 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_417) (fg_km1_d2 hn hn1_19 hr1_13 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_417)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_14 hr0_14 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_444 rfl (le_of_ble rfl) s_Grid3x3_rim_p_407) (fg_km2_d2 hn hn0_14 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_407) (fg_km1_d2 hn hn0_17 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_412) (fg_km2_d2 hn hn1_14 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_407)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_14 hr0_14 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_431 rfl (le_of_ble rfl) s_Grid3x3_rim_p_397) (fg_km2_d2 hn hn0_14 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_397) (fg_km1_d2 hn hn0_18 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_412) (fg_km2_d2 hn hn1_14 hr1_14 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_397)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_19 hr0_14 hr1_14 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_439 rfl (le_of_ble rfl) s_Grid3x3_rim_p_412) (fg_km2_d2 hn hn0_14 hr0_14 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_419) (fg_km1_d2 hn hn0_19 hr1_14 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_412) (fg_km1_d2 hn hn1_19 hr1_14 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_412)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_17 hr0_17 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_431 rfl (le_of_ble rfl) s_Grid3x3_rim_p_397) (fg_km2_d2 hn hn0_17 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_397) (fg_km1_d2 hn hn0_18 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_407) (fg_km2_d2 hn hn1_17 hr1_17 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_397)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_19 hr0_17 hr1_17 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_444 rfl (le_of_ble rfl) s_Grid3x3_rim_p_407) (fg_km2_d2 hn hn0_17 hr0_17 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_419) (fg_km1_d2 hn hn0_19 hr1_17 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_407) (fg_km1_d2 hn hn1_19 hr1_17 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_407)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_19 hr0_18 hr1_18 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_431 rfl (le_of_ble rfl) s_Grid3x3_rim_p_397) (fg_km2_d2 hn hn0_18 hr0_18 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_419) (fg_km1_d2 hn hn0_19 hr1_18 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_397) (fg_km1_d2 hn hn1_19 hr1_18 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_397)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_Grid3x3_rim_p_446 : FcLB (evalCNF [[10, 11], [10, 12], [11, 13], [12, 17], [14, 18], [17, 19], [18, 19], [9, 13, 14]]) 12 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_445

theorem s_Grid3x3_rim_p_447 : FcLB (evalCNF [[0, 9], [10, 11], [10, 12], [11, 13], [12, 17], [14, 18], [17, 19], [18, 19], [9, 13, 14]]) 13 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_446

theorem s_Grid3x3_rim_p_448 : FcLB (evalCNF [[10, 11], [10, 12], [11, 16], [16, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_449 : FcLB (evalCNF [[10, 12], [12, 17], [16, 19], [17, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_450 : FcLB (evalCNF [[10, 11], [11, 16], [16, 19], [17, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_451 : FcLB (evalCNF [[10, 12], [12, 17]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Grid3x3_rim_p_452 : FcLB (evalCNF [[11], [10, 12], [12, 17]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_451

theorem s_Grid3x3_rim_p_453 : FcLB (evalCNF [[11], [19], [10, 12], [12, 17]]) 4 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_452

theorem s_Grid3x3_rim_p_454 : FcLB (evalCNF [[10, 11], [11, 16]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Grid3x3_rim_p_455 : FcLB (evalCNF [[12], [10, 11], [11, 16]]) 3 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_454

theorem s_Grid3x3_rim_p_456 : FcLB (evalCNF [[12], [19], [10, 11], [11, 16]]) 4 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_455

theorem s_Grid3x3_rim_p_457 : FcLB (evalCNF [[12, 17], [17, 19]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Grid3x3_rim_p_458 : FcLB (evalCNF [[16], [12, 17], [17, 19]]) 3 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_457

theorem s_Grid3x3_rim_p_459 : FcLB (evalCNF [[10], [16], [12, 17], [17, 19]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_458

theorem s_Grid3x3_rim_p_460 : FcLB (evalCNF [[11, 16], [16, 19]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Grid3x3_rim_p_461 : FcLB (evalCNF [[17], [11, 16], [16, 19]]) 3 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_460

theorem s_Grid3x3_rim_p_462 : FcLB (evalCNF [[10], [17], [11, 16], [16, 19]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_461

theorem s_Grid3x3_rim_p_463 : FcLB (evalCNF [[10, 11], [10, 12], [11, 16], [12, 17], [16, 19], [17, 19]]) 8 :=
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
  have hn1_16 : isNormCNF [[10, 11], [10, 12], [12, 17], [17, 19]] = true := rfl
  have hr0_17 : restrictCNF [[10, 11], [10, 12], [11, 16], [12, 17], [16, 19], [17, 19]] 17 false = [[12], [19], [10, 11], [11, 16]] := rfl
  have hn0_17 : isNormCNF [[12], [19], [10, 11], [11, 16]] = true := rfl
  have hr1_17 : restrictCNF [[10, 11], [10, 12], [11, 16], [12, 17], [16, 19], [17, 19]] 17 true = [[10, 11], [10, 12], [11, 16], [16, 19]] := rfl
  have hr0_19 : restrictCNF [[10, 11], [10, 12], [11, 16], [12, 17], [16, 19], [17, 19]] 19 false = [[16], [17], [10, 11], [10, 12]] := rfl
  have hn0_19 : isNormCNF [[16], [17], [10, 11], [10, 12]] = true := rfl
  have hr1_19 : restrictCNF [[10, 11], [10, 12], [11, 16], [12, 17], [16, 19], [17, 19]] 19 true = [[10, 11], [10, 12], [11, 16], [12, 17]] := rfl
  have hn1_19 : isNormCNF [[10, 11], [10, 12], [11, 16], [12, 17]] = true := rfl
  cnf_first_gate (vs := [10, 11, 12, 16, 17, 19]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_459 rfl (le_of_ble rfl) s_Grid3x3_rim_p_449) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_449) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_276) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_449)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_289 rfl (le_of_ble rfl) s_Grid3x3_rim_p_276) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_450) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_276) (fg_km1_d2 hn hn1_12 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_276)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_453 rfl (le_of_ble rfl) s_Grid3x3_rim_p_415) (fg_km2_d2 hn hn0_10 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_415) (fg_km1_d2 hn hn0_16 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_276) (fg_km2_d2 hn hn1_10 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_415)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_456 rfl (le_of_ble rfl) s_Grid3x3_rim_p_448) (fg_km2_d2 hn hn0_10 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_448) (fg_km1_d2 hn hn0_17 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_276) (fg_km2_d2 hn hn1_10 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_448)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_19 hr0_10 hr1_10 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_289 rfl (le_of_ble rfl) s_Grid3x3_rim_p_276) (fg_km2_d2 hn hn0_10 hr0_10 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_275) (fg_km1_d2 hn hn0_19 hr1_10 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_276) (fg_km1_d2 hn hn1_19 hr1_10 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_276)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_459 rfl (le_of_ble rfl) s_Grid3x3_rim_p_449) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_450) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_449) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_449)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_11 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_459 rfl (le_of_ble rfl) s_Grid3x3_rim_p_449) (fg_km2_d2 hn hn0_11 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_415) (fg_km1_d2 hn hn0_16 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_449) (fg_km1_d2 hn hn1_16 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_449)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_456 rfl (le_of_ble rfl) s_Grid3x3_rim_p_448) (fg_km2_d2 hn hn0_11 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_448) (fg_km1_d2 hn hn0_17 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_449) (fg_km2_d2 hn hn1_11 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_448)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_19 hr0_11 hr1_11 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_459 rfl (le_of_ble rfl) s_Grid3x3_rim_p_449) (fg_km2_d2 hn hn0_11 hr0_11 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_275) (fg_km1_d2 hn hn0_19 hr1_11 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_449) (fg_km1_d2 hn hn1_19 hr1_11 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_449)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_453 rfl (le_of_ble rfl) s_Grid3x3_rim_p_415) (fg_km2_d2 hn hn0_12 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_415) (fg_km1_d2 hn hn0_16 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_450) (fg_km2_d2 hn hn1_12 hr1_12 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_415)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_456 rfl (le_of_ble rfl) s_Grid3x3_rim_p_448) (fg_km2_d2 hn hn0_12 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_448) (fg_km1_d2 hn hn0_17 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_450) (fg_km2_d2 hn hn1_12 hr1_12 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_448)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_19 hr0_12 hr1_12 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_462 rfl (le_of_ble rfl) s_Grid3x3_rim_p_450) (fg_km2_d2 hn hn0_12 hr0_12 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_275) (fg_km1_d2 hn hn0_19 hr1_12 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_450) (fg_km1_d2 hn hn1_19 hr1_12 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_450)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_16 hr0_16 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_456 rfl (le_of_ble rfl) s_Grid3x3_rim_p_448) (fg_km2_d2 hn hn0_16 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_448) (fg_km1_d2 hn hn0_17 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_415) (fg_km2_d2 hn hn1_16 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_448)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_19 hr0_16 hr1_16 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_453 rfl (le_of_ble rfl) s_Grid3x3_rim_p_415) (fg_km2_d2 hn hn0_16 hr0_16 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_275) (fg_km1_d2 hn hn0_19 hr1_16 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_415) (fg_km1_d2 hn hn1_19 hr1_16 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_415)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_19 hr0_17 hr1_17 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_456 rfl (le_of_ble rfl) s_Grid3x3_rim_p_448) (fg_km2_d2 hn hn0_17 hr0_17 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_275) (fg_km1_d2 hn hn0_19 hr1_17 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_448) (fg_km1_d2 hn hn1_19 hr1_17 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_448)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_Grid3x3_rim_p_464 : FcLB (evalCNF [[10, 11], [10, 12], [11, 16], [12, 17], [17, 19], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_463

theorem s_Grid3x3_rim_p_465 : FcLB (evalCNF [[14], [10, 11], [10, 12], [11, 16], [12, 17], [17, 19], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_464

theorem s_Grid3x3_rim_p_466 : FcLB (evalCNF [[10, 11], [10, 12], [11, 16], [12, 17], [14, 18], [17, 19], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_464

theorem s_Grid3x3_rim_p_467 : FcLB (evalCNF [[9, 14], [10, 11], [10, 12], [11, 16], [12, 17], [14, 18], [17, 19], [16, 18, 19]]) 12 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_465 s_Grid3x3_rim_p_466

theorem s_Grid3x3_rim_p_468 : FcLB (evalCNF [[0, 9], [9, 14], [10, 11], [10, 12], [11, 16], [12, 17], [14, 18], [17, 19], [16, 18, 19]]) 13 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_467

theorem s_Grid3x3_rim_p_469 : FcLB (evalCNF [[13, 14], [14, 18], [18, 19]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_470 : FcLB (evalCNF [[17], [13, 14], [14, 18], [18, 19]]) 5 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_469

theorem s_Grid3x3_rim_p_471 : FcLB (evalCNF [[12, 17], [13, 14], [14, 18], [17, 19], [18, 19]]) 7 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_470 s_Grid3x3_rim_p_45

theorem s_Grid3x3_rim_p_472 : FcLB (evalCNF [[10, 12], [12, 17], [13, 14], [14, 18], [17, 19], [18, 19]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_471

theorem s_Grid3x3_rim_p_473 : FcLB (evalCNF [[11, 13], [13, 14], [14, 18]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_474 : FcLB (evalCNF [[10], [11, 13], [13, 14], [14, 18]]) 5 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_473

theorem s_Grid3x3_rim_p_475 : FcLB (evalCNF [[10, 11], [11, 13], [13, 14], [14, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_476 : FcLB (evalCNF [[10, 11], [10, 12], [11, 13], [13, 14], [14, 18]]) 7 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_474 s_Grid3x3_rim_p_475

theorem s_Grid3x3_rim_p_477 : FcLB (evalCNF [[10, 11], [10, 12], [11, 13], [12, 17], [13, 14], [14, 18]]) 8 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_476

theorem s_Grid3x3_rim_p_478 : FcLB (evalCNF [[13], [14, 18], [17, 19], [18, 19]]) 5 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_204

theorem s_Grid3x3_rim_p_479 : FcLB (evalCNF [[11, 13], [13, 14], [14, 18], [17, 19], [18, 19]]) 7 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_478 s_Grid3x3_rim_p_440

theorem s_Grid3x3_rim_p_480 : FcLB (evalCNF [[10, 11], [11, 13], [13, 14], [14, 18], [17, 19], [18, 19]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_479

theorem s_Grid3x3_rim_p_481 : FcLB (evalCNF [[14, 18], [17, 19], [18, 19]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_482 : FcLB (evalCNF [[12], [14, 18], [17, 19], [18, 19]]) 5 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_481

theorem s_Grid3x3_rim_p_483 : FcLB (evalCNF [[12, 17], [14, 18], [17, 19], [18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_484 : FcLB (evalCNF [[10, 12], [12, 17], [14, 18], [17, 19], [18, 19]]) 7 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_482 s_Grid3x3_rim_p_483

theorem s_Grid3x3_rim_p_485 : FcLB (evalCNF [[10, 11], [10, 12], [12, 17], [14, 18], [17, 19], [18, 19]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_484

theorem s_Grid3x3_rim_p_486 : FcLB (evalCNF [[12, 17], [17, 19], [18, 19]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_487 : FcLB (evalCNF [[10], [12, 17], [17, 19], [18, 19]]) 5 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_486

theorem s_Grid3x3_rim_p_488 : FcLB (evalCNF [[10, 12], [12, 17], [17, 19], [18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_489 : FcLB (evalCNF [[10, 11], [10, 12], [12, 17], [17, 19], [18, 19]]) 7 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_487 s_Grid3x3_rim_p_488

theorem s_Grid3x3_rim_p_490 : FcLB (evalCNF [[10, 11], [10, 12], [11, 13], [12, 17], [17, 19], [18, 19]]) 8 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_489

theorem s_Grid3x3_rim_p_491 : FcLB (evalCNF [[12, 17], [13, 14], [14, 18], [17, 19], [18, 19]]) 7 :=
  cnf_split2 (v := 13) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_342 s_Grid3x3_rim_p_343

theorem s_Grid3x3_rim_p_492 : FcLB (evalCNF [[11, 13], [12, 17], [13, 14], [14, 18], [17, 19], [18, 19]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_491

theorem s_Grid3x3_rim_p_493 : FcLB (evalCNF [[10, 12], [12, 17], [17, 19]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_494 : FcLB (evalCNF [[11], [10, 12], [12, 17], [17, 19]]) 5 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_493

theorem s_Grid3x3_rim_p_495 : FcLB (evalCNF [[10, 11], [10, 12], [11, 13], [12, 17], [17, 19]]) 7 :=
  cnf_split2 (v := 13) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_494 s_Grid3x3_rim_p_280

theorem s_Grid3x3_rim_p_496 : FcLB (evalCNF [[10, 11], [10, 12], [11, 13], [12, 17], [13, 14], [17, 19]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_495

theorem s_Grid3x3_rim_p_497 : FcLB (evalCNF [[13, 14], [14, 18], [18, 19]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_498 : FcLB (evalCNF [[11], [13, 14], [14, 18], [18, 19]]) 5 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_497

theorem s_Grid3x3_rim_p_499 : FcLB (evalCNF [[11, 13], [13, 14], [14, 18], [18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

end FcKernel.Certs
