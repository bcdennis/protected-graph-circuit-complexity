import FcKernel.CertHelpers
import FcKernel.Certs.Grid3x3_v1_p_c0

namespace FcKernel.Certs

theorem s_Grid3x3_v1_p_250 : FcLB (evalCNF [[15], [10, 13], [14, 16]]) 4 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_249

theorem s_Grid3x3_v1_p_251 : FcLB (evalCNF [[5, 15]]) 1 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_181

theorem s_Grid3x3_v1_p_252 : FcLB (evalCNF [[16], [5, 15]]) 2 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_251

theorem s_Grid3x3_v1_p_253 : FcLB (evalCNF [[5, 15], [14, 16]]) 3 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_252

theorem s_Grid3x3_v1_p_254 : FcLB (evalCNF [[13], [5, 15], [14, 16]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_253

theorem s_Grid3x3_v1_p_255 : FcLB (evalCNF [[13], [14, 16]]) 2 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_155

theorem s_Grid3x3_v1_p_256 : FcLB (evalCNF [[13], [15], [14, 16]]) 3 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_255

theorem s_Grid3x3_v1_p_257 : FcLB (evalCNF [[5, 15], [10, 13], [14, 16], [13, 15, 16]]) 7 :=
  cnf_f1_pair_cc (v1 := 5) (v2 := 10) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_v1_p_246 s_Grid3x3_v1_p_247 s_Grid3x3_v1_p_250 s_Grid3x3_v1_p_254 s_Grid3x3_v1_p_256

theorem s_Grid3x3_v1_p_258 : FcLB (evalCNF [[10, 13], [14, 16], [5, 11, 15], [13, 15, 16]]) 8 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_257

theorem s_Grid3x3_v1_p_259 : FcLB (evalCNF [[14, 16], [5, 11, 15], [10, 12, 13], [13, 15, 16]]) 9 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_258

theorem s_Grid3x3_v1_p_260 : FcLB (evalCNF [[8], [14, 16], [5, 11, 15], [10, 12, 13], [13, 15, 16]]) 10 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_259

theorem s_Grid3x3_v1_p_261 : FcLB (evalCNF [[8], [10, 13]]) 2 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_8

theorem s_Grid3x3_v1_p_262 : FcLB (evalCNF [[0, 8], [10, 13]]) 3 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_261

theorem s_Grid3x3_v1_p_263 : FcLB (evalCNF [[11], [0, 8], [10, 13]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_262

theorem s_Grid3x3_v1_p_264 : FcLB (evalCNF [[0, 8], [10, 13], [11, 15], [8, 10, 11]]) 7 :=
  cnf_f1_pair_cc (v1 := 13) (v2 := 15) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_v1_p_163 s_Grid3x3_v1_p_177 s_Grid3x3_v1_p_166 s_Grid3x3_v1_p_263 s_Grid3x3_v1_p_171

theorem s_Grid3x3_v1_p_265 : FcLB (evalCNF [[0, 8], [11, 15], [8, 10, 11], [10, 12, 13]]) 8 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_264

theorem s_Grid3x3_v1_p_266 : FcLB (evalCNF [[0, 8], [5, 11, 15], [8, 10, 11], [10, 12, 13]]) 9 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_265

theorem s_Grid3x3_v1_p_267 : FcLB (evalCNF [[16], [0, 8], [5, 11, 15], [8, 10, 11], [10, 12, 13]]) 10 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_266

theorem s_Grid3x3_v1_p_268 : FcLB (evalCNF [[0, 8], [10, 13], [14, 16], [5, 11, 15], [8, 10, 11], [13, 15, 16]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_238

theorem s_Grid3x3_v1_p_269 : FcLB (evalCNF [[0, 8], [11, 15], [14, 16], [8, 10, 11], [10, 12, 13], [13, 15, 16]]) 11 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_39

theorem s_Grid3x3_v1_p_270 : FcLB (evalCNF [[11, 15], [14, 16], [10, 12, 13], [13, 15, 16]]) 8 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_158

theorem s_Grid3x3_v1_p_271 : FcLB (evalCNF [[14, 16], [5, 11, 15], [10, 12, 13], [13, 15, 16]]) 9 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_270

set_option maxHeartbeats 4000000 in
theorem s_Grid3x3_v1_p_272 : FcLB (evalCNF [[0, 8], [14, 16], [5, 11, 15], [8, 10, 11], [10, 12, 13], [13, 15, 16]]) 13 :=
  have hn : isNormCNF [[0, 8], [14, 16], [5, 11, 15], [8, 10, 11], [10, 12, 13], [13, 15, 16]] = true := rfl
  have hr0_0 : restrictCNF [[0, 8], [14, 16], [5, 11, 15], [8, 10, 11], [10, 12, 13], [13, 15, 16]] 0 false = [[8], [14, 16], [5, 11, 15], [10, 12, 13], [13, 15, 16]] := rfl
  have hn0_0 : isNormCNF [[8], [14, 16], [5, 11, 15], [10, 12, 13], [13, 15, 16]] = true := rfl
  have hr1_0 : restrictCNF [[0, 8], [14, 16], [5, 11, 15], [8, 10, 11], [10, 12, 13], [13, 15, 16]] 0 true = [[14, 16], [5, 11, 15], [8, 10, 11], [10, 12, 13], [13, 15, 16]] := rfl
  have hn1_0 : isNormCNF [[14, 16], [5, 11, 15], [8, 10, 11], [10, 12, 13], [13, 15, 16]] = true := rfl
  have hr0_5 : restrictCNF [[0, 8], [14, 16], [5, 11, 15], [8, 10, 11], [10, 12, 13], [13, 15, 16]] 5 false = [[0, 8], [11, 15], [14, 16], [8, 10, 11], [10, 12, 13], [13, 15, 16]] := rfl
  have hn0_5 : isNormCNF [[0, 8], [11, 15], [14, 16], [8, 10, 11], [10, 12, 13], [13, 15, 16]] = true := rfl
  have hr1_5 : restrictCNF [[0, 8], [14, 16], [5, 11, 15], [8, 10, 11], [10, 12, 13], [13, 15, 16]] 5 true = [[0, 8], [14, 16], [8, 10, 11], [10, 12, 13], [13, 15, 16]] := rfl
  have hn1_5 : isNormCNF [[0, 8], [14, 16], [8, 10, 11], [10, 12, 13], [13, 15, 16]] = true := rfl
  have hr0_8 : restrictCNF [[0, 8], [14, 16], [5, 11, 15], [8, 10, 11], [10, 12, 13], [13, 15, 16]] 8 false = [[0], [10, 11], [14, 16], [5, 11, 15], [10, 12, 13], [13, 15, 16]] := rfl
  have hn0_8 : isNormCNF [[0], [10, 11], [14, 16], [5, 11, 15], [10, 12, 13], [13, 15, 16]] = true := rfl
  have hr1_8 : restrictCNF [[0, 8], [14, 16], [5, 11, 15], [8, 10, 11], [10, 12, 13], [13, 15, 16]] 8 true = [[14, 16], [5, 11, 15], [10, 12, 13], [13, 15, 16]] := rfl
  have hn1_8 : isNormCNF [[14, 16], [5, 11, 15], [10, 12, 13], [13, 15, 16]] = true := rfl
  have hr0_10 : restrictCNF [[0, 8], [14, 16], [5, 11, 15], [8, 10, 11], [10, 12, 13], [13, 15, 16]] 10 false = [[0, 8], [8, 11], [12, 13], [14, 16], [5, 11, 15], [13, 15, 16]] := rfl
  have hn0_10 : isNormCNF [[0, 8], [8, 11], [12, 13], [14, 16], [5, 11, 15], [13, 15, 16]] = true := rfl
  have hr1_10 : restrictCNF [[0, 8], [14, 16], [5, 11, 15], [8, 10, 11], [10, 12, 13], [13, 15, 16]] 10 true = [[0, 8], [14, 16], [5, 11, 15], [13, 15, 16]] := rfl
  have hn1_10 : isNormCNF [[0, 8], [14, 16], [5, 11, 15], [13, 15, 16]] = true := rfl
  have hr0_11 : restrictCNF [[0, 8], [14, 16], [5, 11, 15], [8, 10, 11], [10, 12, 13], [13, 15, 16]] 11 false = [[0, 8], [5, 15], [8, 10], [14, 16], [10, 12, 13], [13, 15, 16]] := rfl
  have hn0_11 : isNormCNF [[0, 8], [5, 15], [8, 10], [14, 16], [10, 12, 13], [13, 15, 16]] = true := rfl
  have hr1_11 : restrictCNF [[0, 8], [14, 16], [5, 11, 15], [8, 10, 11], [10, 12, 13], [13, 15, 16]] 11 true = [[0, 8], [14, 16], [10, 12, 13], [13, 15, 16]] := rfl
  have hn1_11 : isNormCNF [[0, 8], [14, 16], [10, 12, 13], [13, 15, 16]] = true := rfl
  have hr0_12 : restrictCNF [[0, 8], [14, 16], [5, 11, 15], [8, 10, 11], [10, 12, 13], [13, 15, 16]] 12 false = [[0, 8], [10, 13], [14, 16], [5, 11, 15], [8, 10, 11], [13, 15, 16]] := rfl
  have hn0_12 : isNormCNF [[0, 8], [10, 13], [14, 16], [5, 11, 15], [8, 10, 11], [13, 15, 16]] = true := rfl
  have hr1_12 : restrictCNF [[0, 8], [14, 16], [5, 11, 15], [8, 10, 11], [10, 12, 13], [13, 15, 16]] 12 true = [[0, 8], [14, 16], [5, 11, 15], [8, 10, 11], [13, 15, 16]] := rfl
  have hn1_12 : isNormCNF [[0, 8], [14, 16], [5, 11, 15], [8, 10, 11], [13, 15, 16]] = true := rfl
  have hr0_13 : restrictCNF [[0, 8], [14, 16], [5, 11, 15], [8, 10, 11], [10, 12, 13], [13, 15, 16]] 13 false = [[0, 8], [10, 12], [14, 16], [15, 16], [5, 11, 15], [8, 10, 11]] := rfl
  have hn0_13 : isNormCNF [[0, 8], [10, 12], [14, 16], [15, 16], [5, 11, 15], [8, 10, 11]] = true := rfl
  have hr1_13 : restrictCNF [[0, 8], [14, 16], [5, 11, 15], [8, 10, 11], [10, 12, 13], [13, 15, 16]] 13 true = [[0, 8], [14, 16], [5, 11, 15], [8, 10, 11]] := rfl
  have hn1_13 : isNormCNF [[0, 8], [14, 16], [5, 11, 15], [8, 10, 11]] = true := rfl
  have hr0_14 : restrictCNF [[0, 8], [14, 16], [5, 11, 15], [8, 10, 11], [10, 12, 13], [13, 15, 16]] 14 false = [[16], [0, 8], [5, 11, 15], [8, 10, 11], [10, 12, 13]] := rfl
  have hn0_14 : isNormCNF [[16], [0, 8], [5, 11, 15], [8, 10, 11], [10, 12, 13]] = true := rfl
  have hr1_14 : restrictCNF [[0, 8], [14, 16], [5, 11, 15], [8, 10, 11], [10, 12, 13], [13, 15, 16]] 14 true = [[0, 8], [5, 11, 15], [8, 10, 11], [10, 12, 13], [13, 15, 16]] := rfl
  have hr0_15 : restrictCNF [[0, 8], [14, 16], [5, 11, 15], [8, 10, 11], [10, 12, 13], [13, 15, 16]] 15 false = [[0, 8], [5, 11], [13, 16], [14, 16], [8, 10, 11], [10, 12, 13]] := rfl
  have hn0_15 : isNormCNF [[0, 8], [5, 11], [13, 16], [14, 16], [8, 10, 11], [10, 12, 13]] = true := rfl
  have hr1_15 : restrictCNF [[0, 8], [14, 16], [5, 11, 15], [8, 10, 11], [10, 12, 13], [13, 15, 16]] 15 true = [[0, 8], [14, 16], [8, 10, 11], [10, 12, 13]] := rfl
  have hn1_15 : isNormCNF [[0, 8], [14, 16], [8, 10, 11], [10, 12, 13]] = true := rfl
  have hr0_16 : restrictCNF [[0, 8], [14, 16], [5, 11, 15], [8, 10, 11], [10, 12, 13], [13, 15, 16]] 16 false = [[14], [0, 8], [13, 15], [5, 11, 15], [8, 10, 11], [10, 12, 13]] := rfl
  have hn0_16 : isNormCNF [[14], [0, 8], [13, 15], [5, 11, 15], [8, 10, 11], [10, 12, 13]] = true := rfl
  have hr1_16 : restrictCNF [[0, 8], [14, 16], [5, 11, 15], [8, 10, 11], [10, 12, 13], [13, 15, 16]] 16 true = [[0, 8], [5, 11, 15], [8, 10, 11], [10, 12, 13]] := rfl
  have hn1_16 : isNormCNF [[0, 8], [5, 11, 15], [8, 10, 11], [10, 12, 13]] = true := rfl
  cnf_first_gate (vs := [0, 5, 8, 10, 11, 12, 13, 14, 15, 16]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_260) (fg_km1_d2 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_260) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_239) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_239)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_260) (fg_km6 hn hn0_0 hr0_0 hr1_8 hr0_8 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_271 rfl (le_of_ble rfl) s_Grid3x3_v1_p_245) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_239) (fg_km1_d1 hn hr1_0 rfl (le_of_ble rfl) s_Grid3x3_v1_p_239)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_162) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_260) (fg_km2_d2 hn hn1_0 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_162) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_239)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_143) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_260) (fg_km2_d2 hn hn1_0 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_143) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_239)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_268) (fg_km2_d2 hn hn0_0 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_210) (fg_km2_d2 hn hn1_0 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_268) (fg_km2_d2 hn hn1_0 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_210)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_176) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_260) (fg_km2_d2 hn hn1_0 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_176) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_239)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_267) (fg_km2_d2 hn hn0_0 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_216) (fg_km2_d2 hn hn1_0 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_267) (fg_km2_d2 hn hn1_0 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_216)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_0 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_260) (fg_km1_d2 hn hn1_15 hr0_0 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_260) (fg_km1_d2 hn hn0_15 hr1_0 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_239) (fg_km1_d2 hn hn1_15 hr1_0 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_239)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_0 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_260) (fg_km1_d2 hn hn1_16 hr0_0 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_260) (fg_km1_d2 hn hn0_16 hr1_0 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_239) (fg_km1_d2 hn hn1_16 hr1_0 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_239)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_269) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_269) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_223) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_223)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_162) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_269) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_162) (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_223)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_143) (fg_km1_d1 hn hr0_5 rfl (le_of_ble rfl) s_Grid3x3_v1_p_269) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_143) (fg_km4 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_143)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_268) (fg_km2_d2 hn hn0_5 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_210) (fg_km2_d2 hn hn1_5 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_268) (fg_km2_d2 hn hn1_5 hr1_5 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_210)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_176) (fg_km1_d2 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_269) (fg_km2_d2 hn hn1_5 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_176) (fg_km1_d2 hn hn1_13 hr1_5 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_223)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_267) (fg_km2_d2 hn hn0_5 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_216) (fg_km2_d2 hn hn1_5 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_267) (fg_km2_d2 hn hn1_5 hr1_5 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_216)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_5 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_269) (fg_km1_d1 hn hr0_5 rfl (le_of_ble rfl) s_Grid3x3_v1_p_269) (fg_km1_d2 hn hn0_15 hr1_5 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_223) (fg_km4 hn hn1_5 hr1_5 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_191)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_5 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_269) (fg_km1_d2 hn hn1_16 hr0_5 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_269) (fg_km1_d2 hn hn0_16 hr1_5 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_223) (fg_km1_d2 hn hn1_16 hr1_5 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_223)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_162) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_245) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_162) (fg_km4 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_162)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_143) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_245) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_143) (fg_km4 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_143)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_268) (fg_km2_d2 hn hn0_8 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_210) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_268) (fg_km2_d2 hn hn1_8 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_210)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_176) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_245) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_176) (fg_km4 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_176)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_267) (fg_km2_d2 hn hn0_8 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_216) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_267) (fg_km2_d2 hn hn1_8 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_216)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_8 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_245) (fg_km1_d2 hn hn1_15 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_245) (fg_km2_d2 hn hn1_8 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_191) (fg_km4 hn hn1_8 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_191)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_203) (fg_km1_d2 hn hn1_16 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_245) (fg_km2_d2 hn hn1_8 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_203) (fg_km6 hn hn1_8 hr1_8 hr1_16 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_198 rfl (le_of_ble rfl) s_Grid3x3_v1_p_203)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_143) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_162) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_143) (fg_km4 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_143)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_268) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_210) (fg_km2_d1 hn hr0_12 rfl (le_of_ble rfl) s_Grid3x3_v1_p_268) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_162)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_176) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_162) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_176) (fg_km4 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_176)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_267) (fg_km2_d2 hn hn0_10 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_216) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_267) (fg_km2_d2 hn hn1_10 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_216)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_10 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_162) (fg_km1_d2 hn hn1_15 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_162) (fg_km2_d2 hn hn1_10 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_191) (fg_km3 hn hn1_15 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_162)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_162) (fg_km1_d2 hn hn1_16 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_162) (fg_km2_d2 hn hn1_10 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_203) (fg_km3 hn hn1_16 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_162)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_268) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_210) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_268) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_210)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_176) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_143) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_176) (fg_km4 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_176)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_267) (fg_km2_d2 hn hn0_11 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_216) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_267) (fg_km2_d2 hn hn1_11 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_216)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_11 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_143) (fg_km1_d2 hn hn1_15 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_143) (fg_km2_d2 hn hn1_11 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_191) (fg_km3 hn hn1_15 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_143)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_11 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_143) (fg_km1_d2 hn hn1_16 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_143) (fg_km2_d2 hn hn1_11 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_203) (fg_km3 hn hn1_16 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_143)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_268) (fg_km1_d1 hn hr0_12 rfl (le_of_ble rfl) s_Grid3x3_v1_p_268) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_210) (fg_km4 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_176)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_267) (fg_km2_d2 hn hn0_12 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_216) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_267) (fg_km2_d2 hn hn1_12 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_216)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_12 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_268) (fg_km1_d2 hn hn1_15 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_268) (fg_km1_d2 hn hn0_15 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_210) (fg_km1_d2 hn hn1_15 hr1_12 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_210)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_12 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_268) (fg_km1_d2 hn hn1_16 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_268) (fg_km1_d2 hn hn0_16 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_210) (fg_km1_d2 hn hn1_16 hr1_12 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_210)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_267) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_216) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_267) (fg_km2_d2 hn hn1_13 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_216)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_13 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_176) (fg_km1_d2 hn hn1_15 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_176) (fg_km2_d2 hn hn1_13 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_191) (fg_km3 hn hn1_15 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_176)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_13 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_176) (fg_km1_d2 hn hn1_16 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_176) (fg_km2_d2 hn hn1_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_203) (fg_km3 hn hn1_16 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_176)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_14 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_267) (fg_km1_d2 hn hn1_15 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_267) (fg_km1_d2 hn hn0_15 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_216) (fg_km1_d2 hn hn1_15 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_216)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_267) (fg_km6 hn hn0_14 hr0_14 hr1_16 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_198 rfl (le_of_ble rfl) s_Grid3x3_v1_p_203) (fg_km1_d2 hn hn0_16 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_216) (fg_km1_d1 hn hr1_14 rfl (le_of_ble rfl) s_Grid3x3_v1_p_216)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_203) (fg_km1_d2 hn hn1_16 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_191) (fg_km2_d2 hn hn1_15 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_203) (fg_km3 hn hn1_16 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_191)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_Grid3x3_v1_p_273 : FcLB (evalCNF [[0, 8], [14, 16], [5, 11, 15], [8, 10, 11], [9, 12, 14], [10, 12, 13], [13, 15, 16]]) 15 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_v1_p_125 s_Grid3x3_v1_p_272

theorem s_Grid3x3_v1_p_274 : FcLB (evalCNF [[0, 8], [14, 16], [5, 11, 15], [8, 10, 11], [9, 12, 14], [13, 15, 16], [3, 10, 12, 13]]) 16 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_273

theorem s_Grid3x3_v1_p_275 : FcLB (evalCNF [[0, 8], [14, 16], [5, 11, 15], [9, 12, 14], [13, 15, 16], [2, 8, 10, 11], [3, 10, 12, 13]]) 17 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_274

theorem s_Grid3x3_v1_p_276 : FcLB (evalCNF [[0, 8], [14, 16], [5, 11, 15], [9, 12, 14], [2, 8, 10, 11], [3, 10, 12, 13], [6, 13, 15, 16]]) 18 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_275

theorem s_Grid3x3_v1_p_277 : FcLB (evalCNF [[0, 8], [5, 11, 15], [7, 14, 16], [9, 12, 14], [2, 8, 10, 11], [3, 10, 12, 13], [6, 13, 15, 16]]) 19 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_276

theorem s_Grid3x3_v1_p_278 : FcLB (evalCNF [[0, 8], [5, 11, 15], [7, 14, 16], [2, 8, 10, 11], [3, 10, 12, 13], [4, 9, 12, 14], [6, 13, 15, 16]]) 20 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_277

theorem s_Grid3x3_v1_p_279 : FcLB (evalCNF [[0, 8], [1, 9], [5, 11, 15], [7, 14, 16], [2, 8, 10, 11], [3, 10, 12, 13], [4, 9, 12, 14], [6, 13, 15, 16]]) 21 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_278

end FcKernel.Certs
