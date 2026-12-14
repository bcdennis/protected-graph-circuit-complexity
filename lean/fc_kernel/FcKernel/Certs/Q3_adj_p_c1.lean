import FcKernel.CertHelpers
import FcKernel.Certs.Q3_adj_p_c0

namespace FcKernel.Certs

theorem s_Q3_adj_p_250 : FcLB (evalCNF [[1], [14, 15]]) 2 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_37

theorem s_Q3_adj_p_251 : FcLB (evalCNF [[1, 10], [14, 15]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_250

theorem s_Q3_adj_p_252 : FcLB (evalCNF [[16], [1, 10], [14, 15]]) 4 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_251

theorem s_Q3_adj_p_253 : FcLB (evalCNF [[1, 10], [13, 16], [14, 15], [10, 14, 16]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 13) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Q3_adj_p_64 s_Q3_adj_p_249 s_Q3_adj_p_70 s_Q3_adj_p_252 s_Q3_adj_p_75

theorem s_Q3_adj_p_254 : FcLB (evalCNF [[1, 10], [14, 15], [10, 14, 16], [13, 16, 17]]) 8 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_253

theorem s_Q3_adj_p_255 : FcLB (evalCNF [[1, 10], [11, 13], [14, 15], [10, 14, 16], [13, 16, 17]]) 9 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_254

theorem s_Q3_adj_p_256 : FcLB (evalCNF [[11], [1, 10], [14, 15], [16, 17], [10, 14, 16], [12, 15, 17]]) 10 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_245

theorem s_Q3_adj_p_257 : FcLB (evalCNF [[1, 10], [10, 14], [11, 12], [12, 15], [14, 15]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_154 s_Q3_adj_p_155

theorem s_Q3_adj_p_258 : FcLB (evalCNF [[1, 10], [10, 14], [11, 12], [14, 15], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_257

theorem s_Q3_adj_p_259 : FcLB (evalCNF [[1, 10], [11, 12], [14, 15], [10, 14, 16], [12, 15, 17]]) 9 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_258

theorem s_Q3_adj_p_260 : FcLB (evalCNF [[10], [11, 12], [11, 13], [13, 16]]) 5 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1

theorem s_Q3_adj_p_261 : FcLB (evalCNF [[10, 16], [11, 12], [11, 13], [13, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_adj_p_262 : FcLB (evalCNF [[1, 10], [10, 16], [11, 12], [11, 13], [13, 16]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_260 s_Q3_adj_p_261

theorem s_Q3_adj_p_263 : FcLB (evalCNF [[1, 10], [10, 16], [11, 12], [11, 13], [13, 16, 17]]) 8 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_262

theorem s_Q3_adj_p_264 : FcLB (evalCNF [[15], [1, 10], [10, 16], [11, 12], [11, 13], [13, 16, 17]]) 9 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_263

theorem s_Q3_adj_p_265 : FcLB (evalCNF [[1], [11, 12], [11, 13], [12, 15, 17], [13, 16, 17]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_3

theorem s_Q3_adj_p_266 : FcLB (evalCNF [[1, 10], [11, 12], [11, 13], [12, 15, 17], [13, 16, 17]]) 9 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_265

theorem s_Q3_adj_p_267 : FcLB (evalCNF [[1, 10], [11, 12], [11, 13], [10, 14, 16], [13, 16, 17]]) 9 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_263

theorem s_Q3_adj_p_268 : FcLB (evalCNF [[10, 14], [11, 12], [11, 13], [13, 17], [14, 15], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_28

theorem s_Q3_adj_p_269 : FcLB (evalCNF [[1, 10], [10, 14], [11, 12], [11, 13], [13, 17], [14, 15], [12, 15, 17]]) 10 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_140 s_Q3_adj_p_268

theorem s_Q3_adj_p_270 : FcLB (evalCNF [[11, 12], [11, 13], [12, 15], [13, 16], [14, 15], [10, 14, 16]]) 9 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_225

theorem s_Q3_adj_p_271 : FcLB (evalCNF [[1, 10], [11, 12], [11, 13], [12, 15], [13, 16], [14, 15], [10, 14, 16]]) 10 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_270

theorem s_Q3_adj_p_272 : FcLB (evalCNF [[1, 10], [11, 12], [11, 13], [14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]]) 12 :=
  have hn : isNormCNF [[1, 10], [11, 12], [11, 13], [14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]] = true := rfl
  have hr0_1 : restrictCNF [[1, 10], [11, 12], [11, 13], [14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]] 1 false = [[10], [11, 12], [11, 13], [14, 15], [12, 15, 17], [13, 16, 17]] := rfl
  have hn0_1 : isNormCNF [[10], [11, 12], [11, 13], [14, 15], [12, 15, 17], [13, 16, 17]] = true := rfl
  have hr1_1 : restrictCNF [[1, 10], [11, 12], [11, 13], [14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]] 1 true = [[11, 12], [11, 13], [14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]] := rfl
  have hr0_10 : restrictCNF [[1, 10], [11, 12], [11, 13], [14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]] 10 false = [[1], [11, 12], [11, 13], [14, 15], [14, 16], [12, 15, 17], [13, 16, 17]] := rfl
  have hn0_10 : isNormCNF [[1], [11, 12], [11, 13], [14, 15], [14, 16], [12, 15, 17], [13, 16, 17]] = true := rfl
  have hr1_10 : restrictCNF [[1, 10], [11, 12], [11, 13], [14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]] 10 true = [[11, 12], [11, 13], [14, 15], [12, 15, 17], [13, 16, 17]] := rfl
  have hn1_10 : isNormCNF [[11, 12], [11, 13], [14, 15], [12, 15, 17], [13, 16, 17]] = true := rfl
  have hr0_11 : restrictCNF [[1, 10], [11, 12], [11, 13], [14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]] 11 false = [[12], [13], [1, 10], [14, 15], [10, 14, 16]] := rfl
  have hn0_11 : isNormCNF [[12], [13], [1, 10], [14, 15], [10, 14, 16]] = true := rfl
  have hr1_11 : restrictCNF [[1, 10], [11, 12], [11, 13], [14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]] 11 true = [[1, 10], [14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]] := rfl
  have hn1_11 : isNormCNF [[1, 10], [14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]] = true := rfl
  have hr0_12 : restrictCNF [[1, 10], [11, 12], [11, 13], [14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]] 12 false = [[11], [1, 10], [14, 15], [15, 17], [10, 14, 16], [13, 16, 17]] := rfl
  have hn0_12 : isNormCNF [[11], [1, 10], [14, 15], [15, 17], [10, 14, 16], [13, 16, 17]] = true := rfl
  have hr1_12 : restrictCNF [[1, 10], [11, 12], [11, 13], [14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]] 12 true = [[1, 10], [11, 13], [14, 15], [10, 14, 16], [13, 16, 17]] := rfl
  have hn1_12 : isNormCNF [[1, 10], [11, 13], [14, 15], [10, 14, 16], [13, 16, 17]] = true := rfl
  have hr0_13 : restrictCNF [[1, 10], [11, 12], [11, 13], [14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]] 13 false = [[11], [1, 10], [14, 15], [16, 17], [10, 14, 16], [12, 15, 17]] := rfl
  have hn0_13 : isNormCNF [[11], [1, 10], [14, 15], [16, 17], [10, 14, 16], [12, 15, 17]] = true := rfl
  have hr1_13 : restrictCNF [[1, 10], [11, 12], [11, 13], [14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]] 13 true = [[1, 10], [11, 12], [14, 15], [10, 14, 16], [12, 15, 17]] := rfl
  have hn1_13 : isNormCNF [[1, 10], [11, 12], [14, 15], [10, 14, 16], [12, 15, 17]] = true := rfl
  have hr0_14 : restrictCNF [[1, 10], [11, 12], [11, 13], [14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]] 14 false = [[15], [1, 10], [10, 16], [11, 12], [11, 13], [13, 16, 17]] := rfl
  have hn0_14 : isNormCNF [[15], [1, 10], [10, 16], [11, 12], [11, 13], [13, 16, 17]] = true := rfl
  have hr1_14 : restrictCNF [[1, 10], [11, 12], [11, 13], [14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]] 14 true = [[1, 10], [11, 12], [11, 13], [12, 15, 17], [13, 16, 17]] := rfl
  have hn1_14 : isNormCNF [[1, 10], [11, 12], [11, 13], [12, 15, 17], [13, 16, 17]] = true := rfl
  have hr0_15 : restrictCNF [[1, 10], [11, 12], [11, 13], [14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]] 15 false = [[14], [1, 10], [11, 12], [11, 13], [12, 17], [13, 16, 17]] := rfl
  have hn0_15 : isNormCNF [[14], [1, 10], [11, 12], [11, 13], [12, 17], [13, 16, 17]] = true := rfl
  have hr1_15 : restrictCNF [[1, 10], [11, 12], [11, 13], [14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]] 15 true = [[1, 10], [11, 12], [11, 13], [10, 14, 16], [13, 16, 17]] := rfl
  have hn1_15 : isNormCNF [[1, 10], [11, 12], [11, 13], [10, 14, 16], [13, 16, 17]] = true := rfl
  have hr0_16 : restrictCNF [[1, 10], [11, 12], [11, 13], [14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]] 16 false = [[1, 10], [10, 14], [11, 12], [11, 13], [13, 17], [14, 15], [12, 15, 17]] := rfl
  have hn0_16 : isNormCNF [[1, 10], [10, 14], [11, 12], [11, 13], [13, 17], [14, 15], [12, 15, 17]] = true := rfl
  have hr1_16 : restrictCNF [[1, 10], [11, 12], [11, 13], [14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]] 16 true = [[1, 10], [11, 12], [11, 13], [14, 15], [12, 15, 17]] := rfl
  have hn1_16 : isNormCNF [[1, 10], [11, 12], [11, 13], [14, 15], [12, 15, 17]] = true := rfl
  have hr0_17 : restrictCNF [[1, 10], [11, 12], [11, 13], [14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]] 17 false = [[1, 10], [11, 12], [11, 13], [12, 15], [13, 16], [14, 15], [10, 14, 16]] := rfl
  have hn0_17 : isNormCNF [[1, 10], [11, 12], [11, 13], [12, 15], [13, 16], [14, 15], [10, 14, 16]] = true := rfl
  have hr1_17 : restrictCNF [[1, 10], [11, 12], [11, 13], [14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]] 17 true = [[1, 10], [11, 12], [11, 13], [14, 15], [10, 14, 16]] := rfl
  have hn1_17 : isNormCNF [[1, 10], [11, 12], [11, 13], [14, 15], [10, 14, 16]] = true := rfl
  cnf_first_gate (vs := [1, 10, 11, 12, 13, 14, 15, 16, 17]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_5) (fg_km4 hn hn0_1 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_237) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_238) (fg_km1_d1 hn hr1_1 rfl (le_of_ble rfl) s_Q3_adj_p_238)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_5) (fg_km1_d2 hn hn1_11 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_5) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_238) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_238)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_5) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_5) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_238) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_238)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_5) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_5) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_238) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_238)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_5) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_5) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_238) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_238)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_1 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_5) (fg_km1_d2 hn hn1_15 hr0_1 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_5) (fg_km1_d2 hn hn0_15 hr1_1 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_238) (fg_km1_d2 hn hn1_15 hr1_1 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_238)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_1 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_5) (fg_km1_d2 hn hn1_16 hr0_1 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_5) (fg_km1_d2 hn hn0_16 hr1_1 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_238) (fg_km1_d2 hn hn1_16 hr1_1 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_238)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_1 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_5) (fg_km1_d2 hn hn1_17 hr0_1 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_5) (fg_km1_d2 hn hn0_17 hr1_1 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_238) (fg_km1_d2 hn hn1_17 hr1_1 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_238)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_237) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_237) (fg_km3 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_237) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_246)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_237) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_237) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_248) (fg_km2_d2 hn hn1_10 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_255)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_237) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_237) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_256) (fg_km2_d2 hn hn1_10 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_259)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_237) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_237) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_264) (fg_km2_d2 hn hn1_10 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_266)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_10 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_237) (fg_km1_d2 hn hn1_15 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_237) (fg_km3 hn hn0_15 hr0_10 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_237) (fg_km2_d2 hn hn1_10 hr1_10 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_267)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_237) (fg_km1_d2 hn hn1_16 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_237) (fg_km2_d2 hn hn1_10 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_269) (fg_km3 hn hn1_16 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_237)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_10 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_237) (fg_km1_d2 hn hn1_17 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_237) (fg_km2_d2 hn hn1_10 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_271) (fg_km3 hn hn1_17 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_237)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_248) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_255) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_246) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_246)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_256) (fg_km2_d2 hn hn0_11 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_259) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_246) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_246)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_264) (fg_km2_d2 hn hn0_11 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_266) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_246) (fg_km1_d2 hn hn1_14 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_246)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_15 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_246) (fg_km2_d2 hn hn0_11 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_267) (fg_km1_d2 hn hn0_15 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_246) (fg_km1_d2 hn hn1_15 hr1_11 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_246)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_269) (fg_km3 hn hn1_16 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_246) (fg_km1_d2 hn hn0_16 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_246) (fg_km1_d2 hn hn1_16 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_246)) (forall_mem_cons (forall_bool2 (fg_km2_d1 hn hr0_17 rfl (le_of_ble rfl) s_Q3_adj_p_271) (fg_km3 hn hn1_17 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_246) (fg_km1_d2 hn hn0_17 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_246) (fg_km1_d2 hn hn1_17 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_246)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_248) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_248) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_255) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_255)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_248) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_248) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_255) (fg_km1_d2 hn hn1_14 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_255)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_12 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_248) (fg_km1_d2 hn hn1_15 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_248) (fg_km1_d2 hn hn0_15 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_255) (fg_km1_d2 hn hn1_15 hr1_12 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_255)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_12 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_248) (fg_km1_d2 hn hn1_16 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_248) (fg_km1_d2 hn hn0_16 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_255) (fg_km1_d2 hn hn1_16 hr1_12 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_255)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_12 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_248) (fg_km1_d2 hn hn1_17 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_248) (fg_km1_d2 hn hn0_17 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_255) (fg_km1_d2 hn hn1_17 hr1_12 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_255)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_256) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_256) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_259) (fg_km1_d2 hn hn1_14 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_259)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_13 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_256) (fg_km1_d2 hn hn1_15 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_256) (fg_km1_d2 hn hn0_15 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_259) (fg_km1_d2 hn hn1_15 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_259)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_13 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_256) (fg_km1_d2 hn hn1_16 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_256) (fg_km1_d2 hn hn0_16 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_259) (fg_km1_d2 hn hn1_16 hr1_13 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_259)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_256) (fg_km1_d2 hn hn1_17 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_256) (fg_km1_d2 hn hn0_17 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_259) (fg_km1_d2 hn hn1_17 hr1_13 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_259)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_14 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_264) (fg_km1_d2 hn hn1_15 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_264) (fg_km1_d2 hn hn0_15 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_266) (fg_km1_d2 hn hn1_15 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_266)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_264) (fg_km1_d2 hn hn1_16 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_264) (fg_km1_d2 hn hn0_16 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_266) (fg_km1_d2 hn hn1_16 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_266)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_264) (fg_km1_d2 hn hn1_17 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_264) (fg_km1_d2 hn hn0_17 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_266) (fg_km1_d2 hn hn1_17 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_266)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_269) (fg_km4 hn hn0_15 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_269) (fg_km1_d2 hn hn0_16 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_267) (fg_km1_d2 hn hn1_16 hr1_15 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_267)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_271) (fg_km4 hn hn0_15 hr0_15 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_271) (fg_km1_d2 hn hn0_17 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_267) (fg_km1_d2 hn hn1_17 hr1_15 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_267)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_269) (fg_km1_d2 hn hn1_17 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_269) (fg_km2_d2 hn hn1_16 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_271) (fg_km3 hn hn1_17 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_269)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_Q3_adj_p_273 : FcLB (evalCNF [[1, 10], [11, 12], [11, 13], [4, 14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]]) 13 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_272

theorem s_Q3_adj_p_274 : FcLB (evalCNF [[11, 12], [13, 17], [12, 15, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_adj_p_275 : FcLB (evalCNF [[4, 15], [13, 17], [12, 15, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_adj_p_276 : FcLB (evalCNF [[15], [11, 12], [13, 17]]) 4 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_115

theorem s_Q3_adj_p_277 : FcLB (evalCNF [[4], [13, 17]]) 2 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_32

theorem s_Q3_adj_p_278 : FcLB (evalCNF [[4, 15], [13, 17]]) 3 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_277

theorem s_Q3_adj_p_279 : FcLB (evalCNF [[12], [4, 15], [13, 17]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_278

theorem s_Q3_adj_p_280 : FcLB (evalCNF [[15], [13, 17]]) 2 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_32

theorem s_Q3_adj_p_281 : FcLB (evalCNF [[12], [15], [13, 17]]) 3 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_280

theorem s_Q3_adj_p_282 : FcLB (evalCNF [[4, 15], [11, 12], [13, 17], [12, 15, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 4) (v2 := 11) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Q3_adj_p_274 s_Q3_adj_p_275 s_Q3_adj_p_276 s_Q3_adj_p_279 s_Q3_adj_p_281

theorem s_Q3_adj_p_283 : FcLB (evalCNF [[4, 15], [11, 12], [12, 15, 17], [13, 16, 17]]) 8 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_282

theorem s_Q3_adj_p_284 : FcLB (evalCNF [[11, 12], [4, 14, 15], [12, 15, 17], [13, 16, 17]]) 9 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_283

theorem s_Q3_adj_p_285 : FcLB (evalCNF [[10], [11, 12], [4, 14, 15], [12, 15, 17], [13, 16, 17]]) 10 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_284

theorem s_Q3_adj_p_286 : FcLB (evalCNF [[11, 12], [4, 14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]]) 11 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_24

theorem s_Q3_adj_p_287 : FcLB (evalCNF [[11, 12], [14, 16], [4, 14, 15], [12, 15, 17], [13, 16, 17]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_184

theorem s_Q3_adj_p_288 : FcLB (evalCNF [[1], [11, 12], [14, 16], [4, 14, 15], [12, 15, 17], [13, 16, 17]]) 10 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_287

theorem s_Q3_adj_p_289 : FcLB (evalCNF [[1, 10], [11, 12], [14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]]) 11 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_24

theorem s_Q3_adj_p_290 : FcLB (evalCNF [[10], [11, 12], [12, 17], [16, 17]]) 5 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_88

theorem s_Q3_adj_p_291 : FcLB (evalCNF [[10, 16], [11, 12], [12, 17], [16, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_adj_p_292 : FcLB (evalCNF [[1, 10], [10, 16], [11, 12], [12, 17], [16, 17]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_290 s_Q3_adj_p_291

theorem s_Q3_adj_p_293 : FcLB (evalCNF [[1, 10], [10, 16], [11, 12], [16, 17], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_292

theorem s_Q3_adj_p_294 : FcLB (evalCNF [[1, 10], [11, 12], [16, 17], [10, 14, 16], [12, 15, 17]]) 9 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_293

theorem s_Q3_adj_p_295 : FcLB (evalCNF [[1, 10], [11, 12], [10, 14, 16], [12, 15, 17], [13, 16, 17]]) 10 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_294

theorem s_Q3_adj_p_296 : FcLB (evalCNF [[4, 15], [16, 17], [12, 15, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_adj_p_297 : FcLB (evalCNF [[4], [16, 17]]) 2 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_13

theorem s_Q3_adj_p_298 : FcLB (evalCNF [[4, 15], [16, 17]]) 3 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_297

theorem s_Q3_adj_p_299 : FcLB (evalCNF [[12], [4, 15], [16, 17]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_298

theorem s_Q3_adj_p_300 : FcLB (evalCNF [[4, 15], [11, 12], [16, 17], [12, 15, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 4) (v2 := 11) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Q3_adj_p_11 s_Q3_adj_p_296 s_Q3_adj_p_19 s_Q3_adj_p_299 s_Q3_adj_p_21

theorem s_Q3_adj_p_301 : FcLB (evalCNF [[10], [4, 15], [11, 12], [16, 17], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_300

theorem s_Q3_adj_p_302 : FcLB (evalCNF [[4, 15], [10, 16], [11, 12], [16, 17], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_300

theorem s_Q3_adj_p_303 : FcLB (evalCNF [[1, 10], [4, 15], [10, 16], [11, 12], [16, 17], [12, 15, 17]]) 10 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_301 s_Q3_adj_p_302

theorem s_Q3_adj_p_304 : FcLB (evalCNF [[1, 10], [4, 15], [10, 16], [11, 12], [12, 15, 17], [13, 16, 17]]) 11 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_303

theorem s_Q3_adj_p_305 : FcLB (evalCNF [[4, 14], [16, 17], [10, 14, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_adj_p_306 : FcLB (evalCNF [[4, 14], [16, 17]]) 3 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_297

theorem s_Q3_adj_p_307 : FcLB (evalCNF [[10], [4, 14], [16, 17]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_306

theorem s_Q3_adj_p_308 : FcLB (evalCNF [[1, 10], [4, 14], [16, 17], [10, 14, 16]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 4) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Q3_adj_p_305 s_Q3_adj_p_240 s_Q3_adj_p_307 s_Q3_adj_p_243 s_Q3_adj_p_56

theorem s_Q3_adj_p_309 : FcLB (evalCNF [[12], [1, 10], [4, 14], [16, 17], [10, 14, 16]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_308

theorem s_Q3_adj_p_310 : FcLB (evalCNF [[1, 10], [4, 14], [12, 17], [16, 17], [10, 14, 16]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_308

theorem s_Q3_adj_p_311 : FcLB (evalCNF [[1, 10], [4, 14], [11, 12], [12, 17], [16, 17], [10, 14, 16]]) 10 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_309 s_Q3_adj_p_310

theorem s_Q3_adj_p_312 : FcLB (evalCNF [[1, 10], [4, 14], [11, 12], [12, 17], [10, 14, 16], [13, 16, 17]]) 11 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_311

theorem s_Q3_adj_p_313 : FcLB (evalCNF [[4, 14], [13, 16], [10, 14, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_adj_p_314 : FcLB (evalCNF [[1, 10], [13, 16], [10, 14, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_adj_p_315 : FcLB (evalCNF [[4], [13, 16]]) 2 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_67

theorem s_Q3_adj_p_316 : FcLB (evalCNF [[4, 14], [13, 16]]) 3 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_315

theorem s_Q3_adj_p_317 : FcLB (evalCNF [[10], [4, 14], [13, 16]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_316

theorem s_Q3_adj_p_318 : FcLB (evalCNF [[1], [13, 16]]) 2 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_67

theorem s_Q3_adj_p_319 : FcLB (evalCNF [[1, 10], [13, 16]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_318

theorem s_Q3_adj_p_320 : FcLB (evalCNF [[14], [1, 10], [13, 16]]) 4 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_319

theorem s_Q3_adj_p_321 : FcLB (evalCNF [[10], [14], [13, 16]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_68

theorem s_Q3_adj_p_322 : FcLB (evalCNF [[1, 10], [4, 14], [13, 16], [10, 14, 16]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 4) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Q3_adj_p_313 s_Q3_adj_p_314 s_Q3_adj_p_317 s_Q3_adj_p_320 s_Q3_adj_p_321

theorem s_Q3_adj_p_323 : FcLB (evalCNF [[1, 10], [4, 14], [10, 14, 16], [13, 16, 17]]) 8 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_322

theorem s_Q3_adj_p_324 : FcLB (evalCNF [[1, 10], [4, 14, 15], [10, 14, 16], [13, 16, 17]]) 9 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_323

theorem s_Q3_adj_p_325 : FcLB (evalCNF [[12], [1, 10], [4, 14, 15], [10, 14, 16], [13, 16, 17]]) 10 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_324

theorem s_Q3_adj_p_326 : FcLB (evalCNF [[1, 10], [4, 14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]]) 11 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_246

theorem s_Q3_adj_p_327 : FcLB (evalCNF [[15, 17], [4, 14, 15], [10, 14, 16], [13, 16, 17]]) 8 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_192

theorem s_Q3_adj_p_328 : FcLB (evalCNF [[1, 10], [15, 17], [4, 14, 15], [10, 14, 16], [13, 16, 17]]) 9 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_327

theorem s_Q3_adj_p_329 : FcLB (evalCNF [[11], [1, 10], [15, 17], [4, 14, 15], [10, 14, 16], [13, 16, 17]]) 10 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_328

theorem s_Q3_adj_p_330 : FcLB (evalCNF [[11, 12], [16, 17], [4, 14, 15], [10, 14, 16], [12, 15, 17]]) 10 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_23

theorem s_Q3_adj_p_331 : FcLB (evalCNF [[1, 10], [11, 12], [16, 17], [4, 14, 15], [10, 14, 16], [12, 15, 17]]) 11 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_330

theorem s_Q3_adj_p_332 : FcLB (evalCNF [[1, 10], [11, 12], [4, 14, 15], [10, 14, 16], [12, 15, 17]]) 10 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_259

theorem s_Q3_adj_p_333 : FcLB (evalCNF [[10], [11, 12], [13, 17], [14, 15], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_43

theorem s_Q3_adj_p_334 : FcLB (evalCNF [[1, 10], [10, 14], [11, 12], [13, 17], [14, 15], [12, 15, 17]]) 10 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_333 s_Q3_adj_p_141

theorem s_Q3_adj_p_335 : FcLB (evalCNF [[1, 10], [10, 14], [11, 12], [13, 17], [4, 14, 15], [12, 15, 17]]) 11 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_334

theorem s_Q3_adj_p_336 : FcLB (evalCNF [[12], [1, 10], [13, 16], [14, 15], [10, 14, 16]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_253

theorem s_Q3_adj_p_337 : FcLB (evalCNF [[1, 10], [12, 15], [13, 16], [14, 15], [10, 14, 16]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_253

theorem s_Q3_adj_p_338 : FcLB (evalCNF [[1, 10], [11, 12], [12, 15], [13, 16], [14, 15], [10, 14, 16]]) 10 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_336 s_Q3_adj_p_337

theorem s_Q3_adj_p_339 : FcLB (evalCNF [[1, 10], [11, 12], [12, 15], [13, 16], [4, 14, 15], [10, 14, 16]]) 11 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_338

theorem s_Q3_adj_p_340 : FcLB (evalCNF [[1, 10], [11, 12], [4, 14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]]) 13 :=
  have hn : isNormCNF [[1, 10], [11, 12], [4, 14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]] = true := rfl
  have hr0_1 : restrictCNF [[1, 10], [11, 12], [4, 14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]] 1 false = [[10], [11, 12], [4, 14, 15], [12, 15, 17], [13, 16, 17]] := rfl
  have hn0_1 : isNormCNF [[10], [11, 12], [4, 14, 15], [12, 15, 17], [13, 16, 17]] = true := rfl
  have hr1_1 : restrictCNF [[1, 10], [11, 12], [4, 14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]] 1 true = [[11, 12], [4, 14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]] := rfl
  have hr0_4 : restrictCNF [[1, 10], [11, 12], [4, 14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]] 4 false = [[1, 10], [11, 12], [14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]] := rfl
  have hn0_4 : isNormCNF [[1, 10], [11, 12], [14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]] = true := rfl
  have hr1_4 : restrictCNF [[1, 10], [11, 12], [4, 14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]] 4 true = [[1, 10], [11, 12], [10, 14, 16], [12, 15, 17], [13, 16, 17]] := rfl
  have hn1_4 : isNormCNF [[1, 10], [11, 12], [10, 14, 16], [12, 15, 17], [13, 16, 17]] = true := rfl
  have hr0_10 : restrictCNF [[1, 10], [11, 12], [4, 14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]] 10 false = [[1], [11, 12], [14, 16], [4, 14, 15], [12, 15, 17], [13, 16, 17]] := rfl
  have hn0_10 : isNormCNF [[1], [11, 12], [14, 16], [4, 14, 15], [12, 15, 17], [13, 16, 17]] = true := rfl
  have hr1_10 : restrictCNF [[1, 10], [11, 12], [4, 14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]] 10 true = [[11, 12], [4, 14, 15], [12, 15, 17], [13, 16, 17]] := rfl
  have hn1_10 : isNormCNF [[11, 12], [4, 14, 15], [12, 15, 17], [13, 16, 17]] = true := rfl
  have hr0_11 : restrictCNF [[1, 10], [11, 12], [4, 14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]] 11 false = [[12], [1, 10], [4, 14, 15], [10, 14, 16], [13, 16, 17]] := rfl
  have hn0_11 : isNormCNF [[12], [1, 10], [4, 14, 15], [10, 14, 16], [13, 16, 17]] = true := rfl
  have hr1_11 : restrictCNF [[1, 10], [11, 12], [4, 14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]] 11 true = [[1, 10], [4, 14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]] := rfl
  have hn1_11 : isNormCNF [[1, 10], [4, 14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]] = true := rfl
  have hr0_12 : restrictCNF [[1, 10], [11, 12], [4, 14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]] 12 false = [[11], [1, 10], [15, 17], [4, 14, 15], [10, 14, 16], [13, 16, 17]] := rfl
  have hn0_12 : isNormCNF [[11], [1, 10], [15, 17], [4, 14, 15], [10, 14, 16], [13, 16, 17]] = true := rfl
  have hr1_12 : restrictCNF [[1, 10], [11, 12], [4, 14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]] 12 true = [[1, 10], [4, 14, 15], [10, 14, 16], [13, 16, 17]] := rfl
  have hn1_12 : isNormCNF [[1, 10], [4, 14, 15], [10, 14, 16], [13, 16, 17]] = true := rfl
  have hr0_13 : restrictCNF [[1, 10], [11, 12], [4, 14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]] 13 false = [[1, 10], [11, 12], [16, 17], [4, 14, 15], [10, 14, 16], [12, 15, 17]] := rfl
  have hn0_13 : isNormCNF [[1, 10], [11, 12], [16, 17], [4, 14, 15], [10, 14, 16], [12, 15, 17]] = true := rfl
  have hr1_13 : restrictCNF [[1, 10], [11, 12], [4, 14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]] 13 true = [[1, 10], [11, 12], [4, 14, 15], [10, 14, 16], [12, 15, 17]] := rfl
  have hn1_13 : isNormCNF [[1, 10], [11, 12], [4, 14, 15], [10, 14, 16], [12, 15, 17]] = true := rfl
  have hr0_14 : restrictCNF [[1, 10], [11, 12], [4, 14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]] 14 false = [[1, 10], [4, 15], [10, 16], [11, 12], [12, 15, 17], [13, 16, 17]] := rfl
  have hn0_14 : isNormCNF [[1, 10], [4, 15], [10, 16], [11, 12], [12, 15, 17], [13, 16, 17]] = true := rfl
  have hr1_14 : restrictCNF [[1, 10], [11, 12], [4, 14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]] 14 true = [[1, 10], [11, 12], [12, 15, 17], [13, 16, 17]] := rfl
  have hn1_14 : isNormCNF [[1, 10], [11, 12], [12, 15, 17], [13, 16, 17]] = true := rfl
  have hr0_15 : restrictCNF [[1, 10], [11, 12], [4, 14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]] 15 false = [[1, 10], [4, 14], [11, 12], [12, 17], [10, 14, 16], [13, 16, 17]] := rfl
  have hn0_15 : isNormCNF [[1, 10], [4, 14], [11, 12], [12, 17], [10, 14, 16], [13, 16, 17]] = true := rfl
  have hr1_15 : restrictCNF [[1, 10], [11, 12], [4, 14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]] 15 true = [[1, 10], [11, 12], [10, 14, 16], [13, 16, 17]] := rfl
  have hn1_15 : isNormCNF [[1, 10], [11, 12], [10, 14, 16], [13, 16, 17]] = true := rfl
  have hr0_16 : restrictCNF [[1, 10], [11, 12], [4, 14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]] 16 false = [[1, 10], [10, 14], [11, 12], [13, 17], [4, 14, 15], [12, 15, 17]] := rfl
  have hn0_16 : isNormCNF [[1, 10], [10, 14], [11, 12], [13, 17], [4, 14, 15], [12, 15, 17]] = true := rfl
  have hr1_16 : restrictCNF [[1, 10], [11, 12], [4, 14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]] 16 true = [[1, 10], [11, 12], [4, 14, 15], [12, 15, 17]] := rfl
  have hn1_16 : isNormCNF [[1, 10], [11, 12], [4, 14, 15], [12, 15, 17]] = true := rfl
  have hr0_17 : restrictCNF [[1, 10], [11, 12], [4, 14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]] 17 false = [[1, 10], [11, 12], [12, 15], [13, 16], [4, 14, 15], [10, 14, 16]] := rfl
  have hn0_17 : isNormCNF [[1, 10], [11, 12], [12, 15], [13, 16], [4, 14, 15], [10, 14, 16]] = true := rfl
  have hr1_17 : restrictCNF [[1, 10], [11, 12], [4, 14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]] 17 true = [[1, 10], [11, 12], [4, 14, 15], [10, 14, 16]] := rfl
  have hn1_17 : isNormCNF [[1, 10], [11, 12], [4, 14, 15], [10, 14, 16]] = true := rfl
  cnf_first_gate (vs := [1, 4, 10, 11, 12, 13, 14, 15, 16, 17]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_Q3_adj_p_285) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_Q3_adj_p_285) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_Q3_adj_p_286) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_Q3_adj_p_286)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_285) (fg_km6 hn hn0_1 hr0_1 hr1_10 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_284 rfl (le_of_ble rfl) s_Q3_adj_p_288) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_286) (fg_km1_d1 hn hr1_1 rfl (le_of_ble rfl) s_Q3_adj_p_286)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_285) (fg_km1_d2 hn hn1_11 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_285) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_286) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_286)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_285) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_285) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_286) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_286)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_285) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_285) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_286) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_286)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_285) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_285) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_286) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_286)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_1 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_285) (fg_km1_d2 hn hn1_15 hr0_1 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_285) (fg_km1_d2 hn hn0_15 hr1_1 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_286) (fg_km1_d2 hn hn1_15 hr1_1 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_286)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_1 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_285) (fg_km1_d2 hn hn1_16 hr0_1 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_285) (fg_km1_d2 hn hn0_16 hr1_1 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_286) (fg_km1_d2 hn hn1_16 hr1_1 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_286)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_1 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_285) (fg_km1_d2 hn hn1_17 hr0_1 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_285) (fg_km1_d2 hn hn0_17 hr1_1 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_286) (fg_km1_d2 hn hn1_17 hr1_1 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_286)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_289) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_289) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_295) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_295)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_289) (fg_km1_d2 hn hn1_11 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_289) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_295) (fg_km1_d2 hn hn1_11 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_295)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_289) (fg_km1_d2 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_289) (fg_km1_d2 hn hn0_12 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_295) (fg_km1_d2 hn hn1_12 hr1_4 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_295)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_289) (fg_km1_d2 hn hn1_13 hr0_4 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_289) (fg_km1_d2 hn hn0_13 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_295) (fg_km1_d2 hn hn1_13 hr1_4 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_295)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_4 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_289) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_Q3_adj_p_289) (fg_km1_d2 hn hn0_14 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_295) (fg_km4 hn hn1_4 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_304)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_4 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_289) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_Q3_adj_p_289) (fg_km1_d2 hn hn0_15 hr1_4 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_295) (fg_km4 hn hn1_4 hr1_4 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_312)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_4 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_289) (fg_km1_d2 hn hn1_16 hr0_4 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_289) (fg_km1_d2 hn hn0_16 hr1_4 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_295) (fg_km1_d2 hn hn1_16 hr1_4 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_295)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_4 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_289) (fg_km1_d2 hn hn1_17 hr0_4 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_289) (fg_km1_d2 hn hn0_17 hr1_4 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_295) (fg_km1_d2 hn hn1_17 hr1_4 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_295)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_288) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_288) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_325) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_326)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_288) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_288) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_329) (fg_km5 hn hn1_12 hr1_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_284 rfl (le_of_ble rfl) s_Q3_adj_p_288)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_288) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_288) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_331) (fg_km2_d2 hn hn1_10 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_332)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_288) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_288) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_304) (fg_km4 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_304)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_10 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_288) (fg_km1_d2 hn hn1_15 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_288) (fg_km2_d2 hn hn1_10 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_312) (fg_km4 hn hn1_10 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_312)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_288) (fg_km1_d2 hn hn1_16 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_288) (fg_km2_d2 hn hn1_10 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_335) (fg_km4 hn hn1_10 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_335)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_10 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_288) (fg_km1_d2 hn hn1_17 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_288) (fg_km2_d2 hn hn1_10 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_339) (fg_km4 hn hn1_10 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_339)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_325) (fg_km6 hn hn0_11 hr0_11 hr1_12 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_324 rfl (le_of_ble rfl) s_Q3_adj_p_329) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_326) (fg_km1_d1 hn hr1_11 rfl (le_of_ble rfl) s_Q3_adj_p_326)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_325) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_325) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_326) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_326)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_325) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_325) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_326) (fg_km1_d2 hn hn1_14 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_326)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_11 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_325) (fg_km1_d2 hn hn1_15 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_325) (fg_km1_d2 hn hn0_15 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_326) (fg_km1_d2 hn hn1_15 hr1_11 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_326)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_11 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_325) (fg_km1_d2 hn hn1_16 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_325) (fg_km1_d2 hn hn0_16 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_326) (fg_km1_d2 hn hn1_16 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_326)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_11 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_325) (fg_km1_d2 hn hn1_17 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_325) (fg_km1_d2 hn hn0_17 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_326) (fg_km1_d2 hn hn1_17 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_326)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_329) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_329) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_331) (fg_km2_d2 hn hn1_12 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_332)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_329) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_329) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_304) (fg_km4 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_304)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_12 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_329) (fg_km1_d2 hn hn1_15 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_329) (fg_km2_d2 hn hn1_12 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_312) (fg_km4 hn hn1_12 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_312)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_12 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_329) (fg_km1_d2 hn hn1_16 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_329) (fg_km2_d2 hn hn1_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_335) (fg_km4 hn hn1_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_335)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_12 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_329) (fg_km1_d2 hn hn1_17 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_329) (fg_km2_d2 hn hn1_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_339) (fg_km4 hn hn1_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_339)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_331) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_331) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_332) (fg_km1_d2 hn hn1_14 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_332)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_13 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_331) (fg_km1_d2 hn hn1_15 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_331) (fg_km1_d2 hn hn0_15 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_332) (fg_km1_d2 hn hn1_15 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_332)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_13 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_331) (fg_km1_d1 hn hr0_13 rfl (le_of_ble rfl) s_Q3_adj_p_331) (fg_km1_d2 hn hn0_16 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_332) (fg_km4 hn hn1_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_335)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_331) (fg_km1_d1 hn hr0_13 rfl (le_of_ble rfl) s_Q3_adj_p_331) (fg_km1_d2 hn hn0_17 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_332) (fg_km4 hn hn1_13 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_339)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_14 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_304) (fg_km1_d2 hn hn1_15 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_304) (fg_km2_d2 hn hn1_14 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_312) (fg_km3 hn hn1_15 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_304)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_304) (fg_km1_d2 hn hn1_16 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_304) (fg_km2_d2 hn hn1_14 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_335) (fg_km3 hn hn1_16 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_304)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_304) (fg_km1_d2 hn hn1_17 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_304) (fg_km2_d2 hn hn1_14 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_339) (fg_km3 hn hn1_17 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_304)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_312) (fg_km1_d2 hn hn1_16 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_312) (fg_km2_d2 hn hn1_15 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_335) (fg_km3 hn hn1_16 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_312)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_15 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_312) (fg_km1_d2 hn hn1_17 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_312) (fg_km2_d2 hn hn1_15 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_339) (fg_km3 hn hn1_17 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_312)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_335) (fg_km1_d2 hn hn1_17 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_335) (fg_km2_d2 hn hn1_16 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_339) (fg_km3 hn hn1_17 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_335)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_Q3_adj_p_341 : FcLB (evalCNF [[1, 10], [11, 12], [3, 11, 13], [4, 14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]]) 15 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_273 s_Q3_adj_p_340

theorem s_Q3_adj_p_342 : FcLB (evalCNF [[1, 10], [11, 12], [3, 11, 13], [4, 14, 15], [10, 14, 16], [12, 15, 17], [7, 13, 16, 17]]) 16 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_341

theorem s_Q3_adj_p_343 : FcLB (evalCNF [[1, 10], [11, 12], [3, 11, 13], [4, 14, 15], [10, 14, 16], [6, 12, 15, 17], [7, 13, 16, 17]]) 17 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_342

theorem s_Q3_adj_p_344 : FcLB (evalCNF [[1, 10], [11, 12], [3, 11, 13], [4, 14, 15], [5, 10, 14, 16], [6, 12, 15, 17], [7, 13, 16, 17]]) 18 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_343

theorem s_Q3_adj_p_345 : FcLB (evalCNF [[1, 10], [2, 11, 12], [3, 11, 13], [4, 14, 15], [5, 10, 14, 16], [6, 12, 15, 17], [7, 13, 16, 17]]) 19 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_344

theorem s_Q3_adj_p_346 : FcLB (evalCNF [[11, 12], [14, 15], [14, 16], [9, 11, 13], [12, 15, 17], [13, 16, 17]]) 10 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_226

theorem s_Q3_adj_p_347 : FcLB (evalCNF [[9], [13, 16], [14, 15], [14, 16]]) 5 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_167

theorem s_Q3_adj_p_348 : FcLB (evalCNF [[9, 13], [13, 16], [14, 15], [14, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_adj_p_349 : FcLB (evalCNF [[1, 9], [9, 13], [13, 16], [14, 15], [14, 16]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_347 s_Q3_adj_p_348

theorem s_Q3_adj_p_350 : FcLB (evalCNF [[1, 9], [9, 13], [14, 15], [14, 16], [13, 16, 17]]) 8 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_349

theorem s_Q3_adj_p_351 : FcLB (evalCNF [[12], [1, 9], [9, 13], [14, 15], [14, 16], [13, 16, 17]]) 9 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_350

theorem s_Q3_adj_p_352 : FcLB (evalCNF [[1], [14, 15], [14, 16], [12, 15, 17], [13, 16, 17]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_183

theorem s_Q3_adj_p_353 : FcLB (evalCNF [[1, 9], [14, 15], [14, 16], [12, 15, 17], [13, 16, 17]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_352

theorem s_Q3_adj_p_354 : FcLB (evalCNF [[1, 9], [14, 15], [14, 16], [9, 11, 13], [13, 16, 17]]) 9 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_350

theorem s_Q3_adj_p_355 : FcLB (evalCNF [[9, 11], [11, 12], [14, 15], [14, 16], [16, 17], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_9

theorem s_Q3_adj_p_356 : FcLB (evalCNF [[1, 9], [9, 11], [11, 12], [14, 15], [14, 16], [16, 17], [12, 15, 17]]) 10 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_79 s_Q3_adj_p_355

theorem s_Q3_adj_p_357 : FcLB (evalCNF [[1, 9], [11, 12], [12, 17], [13, 17], [9, 11, 13]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_109 s_Q3_adj_p_110

theorem s_Q3_adj_p_358 : FcLB (evalCNF [[1, 9], [13, 17], [9, 11, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_adj_p_359 : FcLB (evalCNF [[1], [13, 17]]) 2 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_32

theorem s_Q3_adj_p_360 : FcLB (evalCNF [[1, 9], [13, 17]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_359

theorem s_Q3_adj_p_361 : FcLB (evalCNF [[11], [1, 9], [13, 17]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_360

theorem s_Q3_adj_p_362 : FcLB (evalCNF [[1, 9], [11, 12], [13, 17], [9, 11, 13]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 12) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Q3_adj_p_112 s_Q3_adj_p_358 s_Q3_adj_p_116 s_Q3_adj_p_361 s_Q3_adj_p_120

theorem s_Q3_adj_p_363 : FcLB (evalCNF [[1, 9], [11, 12], [13, 17], [9, 11, 13], [12, 15, 17]]) 9 :=
  cnf_split2 (v := 15) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_357 s_Q3_adj_p_362

theorem s_Q3_adj_p_364 : FcLB (evalCNF [[1, 9], [11, 12], [9, 11, 13], [12, 15, 17], [13, 16, 17]]) 10 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_363

theorem s_Q3_adj_p_365 : FcLB (evalCNF [[11, 12], [12, 17], [13, 16, 17]]) 5 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_108

theorem s_Q3_adj_p_366 : FcLB (evalCNF [[11, 12], [12, 17], [9, 11, 13], [13, 16, 17]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_0 s_Q3_adj_p_365

theorem s_Q3_adj_p_367 : FcLB (evalCNF [[1, 9], [11, 12], [12, 17], [9, 11, 13], [13, 16, 17]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_366

theorem s_Q3_adj_p_368 : FcLB (evalCNF [[14], [1, 9], [11, 12], [12, 17], [9, 11, 13], [13, 16, 17]]) 9 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_367

theorem s_Q3_adj_p_369 : FcLB (evalCNF [[1, 9], [13, 16], [9, 11, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_adj_p_370 : FcLB (evalCNF [[1, 9], [13, 16]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_318

theorem s_Q3_adj_p_371 : FcLB (evalCNF [[11], [1, 9], [13, 16]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_370

theorem s_Q3_adj_p_372 : FcLB (evalCNF [[1, 9], [11, 12], [13, 16], [9, 11, 13]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 12) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Q3_adj_p_128 s_Q3_adj_p_369 s_Q3_adj_p_132 s_Q3_adj_p_371 s_Q3_adj_p_136

theorem s_Q3_adj_p_373 : FcLB (evalCNF [[1, 9], [11, 12], [9, 11, 13], [13, 16, 17]]) 8 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_372

theorem s_Q3_adj_p_374 : FcLB (evalCNF [[1, 9], [11, 12], [14, 16], [9, 11, 13], [13, 16, 17]]) 9 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_373

theorem s_Q3_adj_p_375 : FcLB (evalCNF [[14], [1, 9], [11, 12], [13, 17], [9, 11, 13], [12, 15, 17]]) 10 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_363

theorem s_Q3_adj_p_376 : FcLB (evalCNF [[1, 9], [9, 11], [11, 12], [12, 15], [14, 15]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_101 s_Q3_adj_p_102

theorem s_Q3_adj_p_377 : FcLB (evalCNF [[1, 9], [9, 11], [11, 12], [14, 15], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_376

theorem s_Q3_adj_p_378 : FcLB (evalCNF [[1, 9], [11, 12], [14, 15], [9, 11, 13], [12, 15, 17]]) 9 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_377

theorem s_Q3_adj_p_379 : FcLB (evalCNF [[11, 12], [12, 15], [13, 16], [14, 15], [14, 16], [9, 11, 13]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_225

theorem s_Q3_adj_p_380 : FcLB (evalCNF [[1, 9], [11, 12], [12, 15], [13, 16], [14, 15], [14, 16], [9, 11, 13]]) 10 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_379

theorem s_Q3_adj_p_381 : FcLB (evalCNF [[1, 9], [11, 12], [14, 15], [14, 16], [9, 11, 13], [12, 15, 17], [13, 16, 17]]) 12 :=
  have hn : isNormCNF [[1, 9], [11, 12], [14, 15], [14, 16], [9, 11, 13], [12, 15, 17], [13, 16, 17]] = true := rfl
  have hr0_1 : restrictCNF [[1, 9], [11, 12], [14, 15], [14, 16], [9, 11, 13], [12, 15, 17], [13, 16, 17]] 1 false = [[9], [11, 12], [14, 15], [14, 16], [12, 15, 17], [13, 16, 17]] := rfl
  have hn0_1 : isNormCNF [[9], [11, 12], [14, 15], [14, 16], [12, 15, 17], [13, 16, 17]] = true := rfl
  have hr1_1 : restrictCNF [[1, 9], [11, 12], [14, 15], [14, 16], [9, 11, 13], [12, 15, 17], [13, 16, 17]] 1 true = [[11, 12], [14, 15], [14, 16], [9, 11, 13], [12, 15, 17], [13, 16, 17]] := rfl
  have hr0_9 : restrictCNF [[1, 9], [11, 12], [14, 15], [14, 16], [9, 11, 13], [12, 15, 17], [13, 16, 17]] 9 false = [[1], [11, 12], [11, 13], [14, 15], [14, 16], [12, 15, 17], [13, 16, 17]] := rfl
  have hn0_9 : isNormCNF [[1], [11, 12], [11, 13], [14, 15], [14, 16], [12, 15, 17], [13, 16, 17]] = true := rfl
  have hr1_9 : restrictCNF [[1, 9], [11, 12], [14, 15], [14, 16], [9, 11, 13], [12, 15, 17], [13, 16, 17]] 9 true = [[11, 12], [14, 15], [14, 16], [12, 15, 17], [13, 16, 17]] := rfl
  have hn1_9 : isNormCNF [[11, 12], [14, 15], [14, 16], [12, 15, 17], [13, 16, 17]] = true := rfl
  have hr0_11 : restrictCNF [[1, 9], [11, 12], [14, 15], [14, 16], [9, 11, 13], [12, 15, 17], [13, 16, 17]] 11 false = [[12], [1, 9], [9, 13], [14, 15], [14, 16], [13, 16, 17]] := rfl
  have hn0_11 : isNormCNF [[12], [1, 9], [9, 13], [14, 15], [14, 16], [13, 16, 17]] = true := rfl
  have hr1_11 : restrictCNF [[1, 9], [11, 12], [14, 15], [14, 16], [9, 11, 13], [12, 15, 17], [13, 16, 17]] 11 true = [[1, 9], [14, 15], [14, 16], [12, 15, 17], [13, 16, 17]] := rfl
  have hn1_11 : isNormCNF [[1, 9], [14, 15], [14, 16], [12, 15, 17], [13, 16, 17]] = true := rfl
  have hr0_12 : restrictCNF [[1, 9], [11, 12], [14, 15], [14, 16], [9, 11, 13], [12, 15, 17], [13, 16, 17]] 12 false = [[11], [1, 9], [14, 15], [14, 16], [15, 17], [13, 16, 17]] := rfl
  have hn0_12 : isNormCNF [[11], [1, 9], [14, 15], [14, 16], [15, 17], [13, 16, 17]] = true := rfl
  have hr1_12 : restrictCNF [[1, 9], [11, 12], [14, 15], [14, 16], [9, 11, 13], [12, 15, 17], [13, 16, 17]] 12 true = [[1, 9], [14, 15], [14, 16], [9, 11, 13], [13, 16, 17]] := rfl
  have hn1_12 : isNormCNF [[1, 9], [14, 15], [14, 16], [9, 11, 13], [13, 16, 17]] = true := rfl
  have hr0_13 : restrictCNF [[1, 9], [11, 12], [14, 15], [14, 16], [9, 11, 13], [12, 15, 17], [13, 16, 17]] 13 false = [[1, 9], [9, 11], [11, 12], [14, 15], [14, 16], [16, 17], [12, 15, 17]] := rfl
  have hn0_13 : isNormCNF [[1, 9], [9, 11], [11, 12], [14, 15], [14, 16], [16, 17], [12, 15, 17]] = true := rfl
  have hr1_13 : restrictCNF [[1, 9], [11, 12], [14, 15], [14, 16], [9, 11, 13], [12, 15, 17], [13, 16, 17]] 13 true = [[1, 9], [11, 12], [14, 15], [14, 16], [12, 15, 17]] := rfl
  have hn1_13 : isNormCNF [[1, 9], [11, 12], [14, 15], [14, 16], [12, 15, 17]] = true := rfl
  have hr0_14 : restrictCNF [[1, 9], [11, 12], [14, 15], [14, 16], [9, 11, 13], [12, 15, 17], [13, 16, 17]] 14 false = [[15], [16], [1, 9], [11, 12], [9, 11, 13]] := rfl
  have hn0_14 : isNormCNF [[15], [16], [1, 9], [11, 12], [9, 11, 13]] = true := rfl
  have hr1_14 : restrictCNF [[1, 9], [11, 12], [14, 15], [14, 16], [9, 11, 13], [12, 15, 17], [13, 16, 17]] 14 true = [[1, 9], [11, 12], [9, 11, 13], [12, 15, 17], [13, 16, 17]] := rfl
  have hn1_14 : isNormCNF [[1, 9], [11, 12], [9, 11, 13], [12, 15, 17], [13, 16, 17]] = true := rfl
  have hr0_15 : restrictCNF [[1, 9], [11, 12], [14, 15], [14, 16], [9, 11, 13], [12, 15, 17], [13, 16, 17]] 15 false = [[14], [1, 9], [11, 12], [12, 17], [9, 11, 13], [13, 16, 17]] := rfl
  have hn0_15 : isNormCNF [[14], [1, 9], [11, 12], [12, 17], [9, 11, 13], [13, 16, 17]] = true := rfl
  have hr1_15 : restrictCNF [[1, 9], [11, 12], [14, 15], [14, 16], [9, 11, 13], [12, 15, 17], [13, 16, 17]] 15 true = [[1, 9], [11, 12], [14, 16], [9, 11, 13], [13, 16, 17]] := rfl
  have hn1_15 : isNormCNF [[1, 9], [11, 12], [14, 16], [9, 11, 13], [13, 16, 17]] = true := rfl
  have hr0_16 : restrictCNF [[1, 9], [11, 12], [14, 15], [14, 16], [9, 11, 13], [12, 15, 17], [13, 16, 17]] 16 false = [[14], [1, 9], [11, 12], [13, 17], [9, 11, 13], [12, 15, 17]] := rfl
  have hn0_16 : isNormCNF [[14], [1, 9], [11, 12], [13, 17], [9, 11, 13], [12, 15, 17]] = true := rfl
  have hr1_16 : restrictCNF [[1, 9], [11, 12], [14, 15], [14, 16], [9, 11, 13], [12, 15, 17], [13, 16, 17]] 16 true = [[1, 9], [11, 12], [14, 15], [9, 11, 13], [12, 15, 17]] := rfl
  have hn1_16 : isNormCNF [[1, 9], [11, 12], [14, 15], [9, 11, 13], [12, 15, 17]] = true := rfl
  have hr0_17 : restrictCNF [[1, 9], [11, 12], [14, 15], [14, 16], [9, 11, 13], [12, 15, 17], [13, 16, 17]] 17 false = [[1, 9], [11, 12], [12, 15], [13, 16], [14, 15], [14, 16], [9, 11, 13]] := rfl
  have hn0_17 : isNormCNF [[1, 9], [11, 12], [12, 15], [13, 16], [14, 15], [14, 16], [9, 11, 13]] = true := rfl
  have hr1_17 : restrictCNF [[1, 9], [11, 12], [14, 15], [14, 16], [9, 11, 13], [12, 15, 17], [13, 16, 17]] 17 true = [[1, 9], [11, 12], [14, 15], [14, 16], [9, 11, 13]] := rfl
  have hn1_17 : isNormCNF [[1, 9], [11, 12], [14, 15], [14, 16], [9, 11, 13]] = true := rfl
  cnf_first_gate (vs := [1, 9, 11, 12, 13, 14, 15, 16, 17]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_185) (fg_km4 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_237) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_346) (fg_km1_d1 hn hr1_1 rfl (le_of_ble rfl) s_Q3_adj_p_346)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_185) (fg_km1_d2 hn hn1_11 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_185) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_346) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_346)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_185) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_185) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_346) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_346)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_185) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_185) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_346) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_346)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_185) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_185) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_346) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_346)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_1 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_185) (fg_km1_d2 hn hn1_15 hr0_1 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_185) (fg_km1_d2 hn hn0_15 hr1_1 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_346) (fg_km1_d2 hn hn1_15 hr1_1 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_346)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_1 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_185) (fg_km1_d2 hn hn1_16 hr0_1 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_185) (fg_km1_d2 hn hn0_16 hr1_1 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_346) (fg_km1_d2 hn hn1_16 hr1_1 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_346)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_1 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_185) (fg_km1_d2 hn hn1_17 hr0_1 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_185) (fg_km1_d2 hn hn0_17 hr1_1 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_346) (fg_km1_d2 hn hn1_17 hr1_1 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_346)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_237) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_237) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_351) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_353)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_237) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_237) (fg_km3 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_237) (fg_km2_d2 hn hn1_9 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_354)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_237) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_237) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_356) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_237)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_237) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_237) (fg_km3 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_237) (fg_km2_d2 hn hn1_9 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_364)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_9 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_237) (fg_km1_d2 hn hn1_15 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_237) (fg_km2_d2 hn hn1_9 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_368) (fg_km2_d2 hn hn1_9 hr1_9 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_374)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_237) (fg_km1_d2 hn hn1_16 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_237) (fg_km2_d2 hn hn1_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_375) (fg_km2_d2 hn hn1_9 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_378)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_237) (fg_km1_d2 hn hn1_17 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_237) (fg_km2_d2 hn hn1_9 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_380) (fg_km3 hn hn1_17 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_237)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_351) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_351) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_353) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_353)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_351) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_351) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_353) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_353)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_351) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_351) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_353) (fg_km1_d2 hn hn1_14 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_353)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_11 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_351) (fg_km1_d2 hn hn1_15 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_351) (fg_km1_d2 hn hn0_15 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_353) (fg_km1_d2 hn hn1_15 hr1_11 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_353)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_11 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_351) (fg_km1_d2 hn hn1_16 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_351) (fg_km1_d2 hn hn0_16 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_353) (fg_km1_d2 hn hn1_16 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_353)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_11 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_351) (fg_km1_d2 hn hn1_17 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_351) (fg_km1_d2 hn hn0_17 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_353) (fg_km1_d2 hn hn1_17 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_353)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_356) (fg_km4 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_356) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_354) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_354)) (forall_mem_cons (forall_bool2 (fg_km4 hn hn0_12 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_364) (fg_km2_d2 hn hn0_12 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_364) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_354) (fg_km1_d2 hn hn1_14 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_354)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_368) (fg_km2_d2 hn hn0_12 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_374) (fg_km1_d2 hn hn0_15 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_354) (fg_km1_d2 hn hn1_15 hr1_12 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_354)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_375) (fg_km2_d2 hn hn0_12 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_378) (fg_km1_d2 hn hn0_16 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_354) (fg_km1_d2 hn hn1_16 hr1_12 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_354)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_380) (fg_km4 hn hn0_12 hr0_12 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_380) (fg_km1_d2 hn hn0_17 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_354) (fg_km1_d2 hn hn1_17 hr1_12 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_354)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_356) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_356) (fg_km3 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_356) (fg_km2_d2 hn hn1_13 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_364)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_13 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_356) (fg_km1_d2 hn hn1_15 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_356) (fg_km2_d2 hn hn1_13 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_368) (fg_km2_d2 hn hn1_13 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_374)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_13 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_356) (fg_km1_d2 hn hn1_16 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_356) (fg_km2_d2 hn hn1_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_375) (fg_km2_d2 hn hn1_13 hr1_13 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_378)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_356) (fg_km1_d2 hn hn1_17 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_356) (fg_km2_d2 hn hn1_13 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_380) (fg_km3 hn hn1_17 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_356)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_368) (fg_km2_d2 hn hn0_14 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_374) (fg_km1_d2 hn hn0_15 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_364) (fg_km1_d2 hn hn1_15 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_364)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_375) (fg_km2_d2 hn hn0_14 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_378) (fg_km1_d2 hn hn0_16 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_364) (fg_km1_d2 hn hn1_16 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_364)) (forall_mem_cons (forall_bool2 (fg_km2_d1 hn hr0_17 rfl (le_of_ble rfl) s_Q3_adj_p_380) (fg_km3 hn hn1_17 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_364) (fg_km1_d2 hn hn0_17 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_364) (fg_km1_d2 hn hn1_17 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_364)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_368) (fg_km1_d2 hn hn1_16 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_368) (fg_km1_d2 hn hn0_16 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_374) (fg_km1_d2 hn hn1_16 hr1_15 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_374)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_15 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_368) (fg_km1_d2 hn hn1_17 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_368) (fg_km1_d2 hn hn0_17 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_374) (fg_km1_d2 hn hn1_17 hr1_15 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_374)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_375) (fg_km1_d2 hn hn1_17 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_375) (fg_km1_d2 hn hn0_17 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_378) (fg_km1_d2 hn hn1_17 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_378)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_Q3_adj_p_382 : FcLB (evalCNF [[1, 9], [14, 15], [14, 16], [2, 11, 12], [9, 11, 13], [12, 15, 17], [13, 16, 17]]) 13 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_381

theorem s_Q3_adj_p_383 : FcLB (evalCNF [[2, 12], [14, 15], [12, 15, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_adj_p_384 : FcLB (evalCNF [[2], [14, 15]]) 2 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_37

theorem s_Q3_adj_p_385 : FcLB (evalCNF [[2, 12], [14, 15]]) 3 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_384

theorem s_Q3_adj_p_386 : FcLB (evalCNF [[17], [2, 12], [14, 15]]) 4 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_385

theorem s_Q3_adj_p_387 : FcLB (evalCNF [[2, 12], [13, 17], [14, 15], [12, 15, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 2) (v2 := 13) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Q3_adj_p_29 s_Q3_adj_p_383 s_Q3_adj_p_35 s_Q3_adj_p_386 s_Q3_adj_p_42

theorem s_Q3_adj_p_388 : FcLB (evalCNF [[2, 12], [14, 15], [12, 15, 17], [13, 16, 17]]) 8 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_387

theorem s_Q3_adj_p_389 : FcLB (evalCNF [[14, 15], [2, 11, 12], [12, 15, 17], [13, 16, 17]]) 9 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_388

theorem s_Q3_adj_p_390 : FcLB (evalCNF [[9], [14, 15], [2, 11, 12], [12, 15, 17], [13, 16, 17]]) 10 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_389

theorem s_Q3_adj_p_391 : FcLB (evalCNF [[14, 15], [2, 11, 12], [9, 11, 13], [12, 15, 17], [13, 16, 17]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_45

theorem s_Q3_adj_p_392 : FcLB (evalCNF [[11, 13], [14, 15], [2, 11, 12], [12, 15, 17], [13, 16, 17]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_4

theorem s_Q3_adj_p_393 : FcLB (evalCNF [[1], [11, 13], [14, 15], [2, 11, 12], [12, 15, 17], [13, 16, 17]]) 10 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_392

theorem s_Q3_adj_p_394 : FcLB (evalCNF [[1, 9], [11, 12], [14, 15], [9, 11, 13], [12, 15, 17], [13, 16, 17]]) 11 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_45

theorem s_Q3_adj_p_395 : FcLB (evalCNF [[9], [13, 17], [14, 15], [15, 17]]) 5 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_147

theorem s_Q3_adj_p_396 : FcLB (evalCNF [[9, 13], [13, 17], [14, 15], [15, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_adj_p_397 : FcLB (evalCNF [[1, 9], [9, 13], [13, 17], [14, 15], [15, 17]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_395 s_Q3_adj_p_396

theorem s_Q3_adj_p_398 : FcLB (evalCNF [[1, 9], [9, 13], [14, 15], [15, 17], [13, 16, 17]]) 8 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_397

theorem s_Q3_adj_p_399 : FcLB (evalCNF [[1, 9], [9, 13], [14, 15], [12, 15, 17], [13, 16, 17]]) 9 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_398

theorem s_Q3_adj_p_400 : FcLB (evalCNF [[1, 9], [14, 15], [9, 11, 13], [12, 15, 17], [13, 16, 17]]) 10 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_399

theorem s_Q3_adj_p_401 : FcLB (evalCNF [[9], [2, 12], [13, 17], [14, 15], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_387

theorem s_Q3_adj_p_402 : FcLB (evalCNF [[2, 12], [9, 13], [13, 17], [14, 15], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_387

theorem s_Q3_adj_p_403 : FcLB (evalCNF [[1, 9], [2, 12], [9, 13], [13, 17], [14, 15], [12, 15, 17]]) 10 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_401 s_Q3_adj_p_402

theorem s_Q3_adj_p_404 : FcLB (evalCNF [[1, 9], [2, 12], [9, 13], [14, 15], [12, 15, 17], [13, 16, 17]]) 11 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_403

theorem s_Q3_adj_p_405 : FcLB (evalCNF [[2, 11], [13, 17], [9, 11, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_adj_p_406 : FcLB (evalCNF [[2], [13, 17]]) 2 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_32

theorem s_Q3_adj_p_407 : FcLB (evalCNF [[2, 11], [13, 17]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_406

theorem s_Q3_adj_p_408 : FcLB (evalCNF [[9], [2, 11], [13, 17]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_407

theorem s_Q3_adj_p_409 : FcLB (evalCNF [[1, 9], [2, 11], [13, 17], [9, 11, 13]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 2) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Q3_adj_p_405 s_Q3_adj_p_358 s_Q3_adj_p_408 s_Q3_adj_p_361 s_Q3_adj_p_120

theorem s_Q3_adj_p_410 : FcLB (evalCNF [[15], [1, 9], [2, 11], [13, 17], [9, 11, 13]]) 8 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_409

theorem s_Q3_adj_p_411 : FcLB (evalCNF [[1, 9], [2, 11], [13, 17], [15, 17], [9, 11, 13]]) 8 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_409

theorem s_Q3_adj_p_412 : FcLB (evalCNF [[1, 9], [2, 11], [13, 17], [14, 15], [15, 17], [9, 11, 13]]) 10 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_410 s_Q3_adj_p_411

theorem s_Q3_adj_p_413 : FcLB (evalCNF [[1, 9], [2, 11], [14, 15], [15, 17], [9, 11, 13], [13, 16, 17]]) 11 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_412

theorem s_Q3_adj_p_414 : FcLB (evalCNF [[9], [11, 12], [14, 15], [16, 17], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_22

theorem s_Q3_adj_p_415 : FcLB (evalCNF [[1, 9], [9, 11], [11, 12], [14, 15], [16, 17], [12, 15, 17]]) 10 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_414 s_Q3_adj_p_80

theorem s_Q3_adj_p_416 : FcLB (evalCNF [[1, 9], [9, 11], [14, 15], [16, 17], [2, 11, 12], [12, 15, 17]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_415

theorem s_Q3_adj_p_417 : FcLB (evalCNF [[2, 11], [13, 16], [9, 11, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_adj_p_418 : FcLB (evalCNF [[2], [13, 16]]) 2 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_67

theorem s_Q3_adj_p_419 : FcLB (evalCNF [[2, 11], [13, 16]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_418

theorem s_Q3_adj_p_420 : FcLB (evalCNF [[9], [2, 11], [13, 16]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_419

theorem s_Q3_adj_p_421 : FcLB (evalCNF [[1, 9], [2, 11], [13, 16], [9, 11, 13]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 2) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Q3_adj_p_417 s_Q3_adj_p_369 s_Q3_adj_p_420 s_Q3_adj_p_371 s_Q3_adj_p_136

theorem s_Q3_adj_p_422 : FcLB (evalCNF [[1, 9], [2, 11], [9, 11, 13], [13, 16, 17]]) 8 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_421

theorem s_Q3_adj_p_423 : FcLB (evalCNF [[1, 9], [2, 11, 12], [9, 11, 13], [13, 16, 17]]) 9 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_422

theorem s_Q3_adj_p_424 : FcLB (evalCNF [[15], [1, 9], [2, 11, 12], [9, 11, 13], [13, 16, 17]]) 10 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_423

theorem s_Q3_adj_p_425 : FcLB (evalCNF [[1, 9], [2, 11, 12], [9, 11, 13], [12, 15, 17], [13, 16, 17]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_364

theorem s_Q3_adj_p_426 : FcLB (evalCNF [[12, 17], [2, 11, 12], [9, 11, 13], [13, 16, 17]]) 8 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_366

theorem s_Q3_adj_p_427 : FcLB (evalCNF [[1, 9], [12, 17], [2, 11, 12], [9, 11, 13], [13, 16, 17]]) 9 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_426

theorem s_Q3_adj_p_428 : FcLB (evalCNF [[14], [1, 9], [12, 17], [2, 11, 12], [9, 11, 13], [13, 16, 17]]) 10 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_427

theorem s_Q3_adj_p_429 : FcLB (evalCNF [[13, 17], [14, 15], [2, 11, 12], [9, 11, 13], [12, 15, 17]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_44

theorem s_Q3_adj_p_430 : FcLB (evalCNF [[1, 9], [13, 17], [14, 15], [2, 11, 12], [9, 11, 13], [12, 15, 17]]) 11 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_429

theorem s_Q3_adj_p_431 : FcLB (evalCNF [[1, 9], [14, 15], [2, 11, 12], [9, 11, 13], [12, 15, 17]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_378

theorem s_Q3_adj_p_432 : FcLB (evalCNF [[15], [1, 9], [11, 12], [13, 16], [9, 11, 13]]) 8 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_372

theorem s_Q3_adj_p_433 : FcLB (evalCNF [[1, 9], [11, 12], [12, 15], [13, 16], [9, 11, 13]]) 8 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_372

theorem s_Q3_adj_p_434 : FcLB (evalCNF [[1, 9], [11, 12], [12, 15], [13, 16], [14, 15], [9, 11, 13]]) 10 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_432 s_Q3_adj_p_433

theorem s_Q3_adj_p_435 : FcLB (evalCNF [[1, 9], [12, 15], [13, 16], [14, 15], [2, 11, 12], [9, 11, 13]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_434

theorem s_Q3_adj_p_436 : FcLB (evalCNF [[1, 9], [14, 15], [2, 11, 12], [9, 11, 13], [12, 15, 17], [13, 16, 17]]) 13 :=
  have hn : isNormCNF [[1, 9], [14, 15], [2, 11, 12], [9, 11, 13], [12, 15, 17], [13, 16, 17]] = true := rfl
  have hr0_1 : restrictCNF [[1, 9], [14, 15], [2, 11, 12], [9, 11, 13], [12, 15, 17], [13, 16, 17]] 1 false = [[9], [14, 15], [2, 11, 12], [12, 15, 17], [13, 16, 17]] := rfl
  have hn0_1 : isNormCNF [[9], [14, 15], [2, 11, 12], [12, 15, 17], [13, 16, 17]] = true := rfl
  have hr1_1 : restrictCNF [[1, 9], [14, 15], [2, 11, 12], [9, 11, 13], [12, 15, 17], [13, 16, 17]] 1 true = [[14, 15], [2, 11, 12], [9, 11, 13], [12, 15, 17], [13, 16, 17]] := rfl
  have hr0_2 : restrictCNF [[1, 9], [14, 15], [2, 11, 12], [9, 11, 13], [12, 15, 17], [13, 16, 17]] 2 false = [[1, 9], [11, 12], [14, 15], [9, 11, 13], [12, 15, 17], [13, 16, 17]] := rfl
  have hn0_2 : isNormCNF [[1, 9], [11, 12], [14, 15], [9, 11, 13], [12, 15, 17], [13, 16, 17]] = true := rfl
  have hr1_2 : restrictCNF [[1, 9], [14, 15], [2, 11, 12], [9, 11, 13], [12, 15, 17], [13, 16, 17]] 2 true = [[1, 9], [14, 15], [9, 11, 13], [12, 15, 17], [13, 16, 17]] := rfl
  have hn1_2 : isNormCNF [[1, 9], [14, 15], [9, 11, 13], [12, 15, 17], [13, 16, 17]] = true := rfl
  have hr0_9 : restrictCNF [[1, 9], [14, 15], [2, 11, 12], [9, 11, 13], [12, 15, 17], [13, 16, 17]] 9 false = [[1], [11, 13], [14, 15], [2, 11, 12], [12, 15, 17], [13, 16, 17]] := rfl
  have hn0_9 : isNormCNF [[1], [11, 13], [14, 15], [2, 11, 12], [12, 15, 17], [13, 16, 17]] = true := rfl
  have hr1_9 : restrictCNF [[1, 9], [14, 15], [2, 11, 12], [9, 11, 13], [12, 15, 17], [13, 16, 17]] 9 true = [[14, 15], [2, 11, 12], [12, 15, 17], [13, 16, 17]] := rfl
  have hn1_9 : isNormCNF [[14, 15], [2, 11, 12], [12, 15, 17], [13, 16, 17]] = true := rfl
  have hr0_11 : restrictCNF [[1, 9], [14, 15], [2, 11, 12], [9, 11, 13], [12, 15, 17], [13, 16, 17]] 11 false = [[1, 9], [2, 12], [9, 13], [14, 15], [12, 15, 17], [13, 16, 17]] := rfl
  have hn0_11 : isNormCNF [[1, 9], [2, 12], [9, 13], [14, 15], [12, 15, 17], [13, 16, 17]] = true := rfl
  have hr1_11 : restrictCNF [[1, 9], [14, 15], [2, 11, 12], [9, 11, 13], [12, 15, 17], [13, 16, 17]] 11 true = [[1, 9], [14, 15], [12, 15, 17], [13, 16, 17]] := rfl
  have hn1_11 : isNormCNF [[1, 9], [14, 15], [12, 15, 17], [13, 16, 17]] = true := rfl
  have hr0_12 : restrictCNF [[1, 9], [14, 15], [2, 11, 12], [9, 11, 13], [12, 15, 17], [13, 16, 17]] 12 false = [[1, 9], [2, 11], [14, 15], [15, 17], [9, 11, 13], [13, 16, 17]] := rfl
  have hn0_12 : isNormCNF [[1, 9], [2, 11], [14, 15], [15, 17], [9, 11, 13], [13, 16, 17]] = true := rfl
  have hr1_12 : restrictCNF [[1, 9], [14, 15], [2, 11, 12], [9, 11, 13], [12, 15, 17], [13, 16, 17]] 12 true = [[1, 9], [14, 15], [9, 11, 13], [13, 16, 17]] := rfl
  have hn1_12 : isNormCNF [[1, 9], [14, 15], [9, 11, 13], [13, 16, 17]] = true := rfl
  have hr0_13 : restrictCNF [[1, 9], [14, 15], [2, 11, 12], [9, 11, 13], [12, 15, 17], [13, 16, 17]] 13 false = [[1, 9], [9, 11], [14, 15], [16, 17], [2, 11, 12], [12, 15, 17]] := rfl
  have hn0_13 : isNormCNF [[1, 9], [9, 11], [14, 15], [16, 17], [2, 11, 12], [12, 15, 17]] = true := rfl
  have hr1_13 : restrictCNF [[1, 9], [14, 15], [2, 11, 12], [9, 11, 13], [12, 15, 17], [13, 16, 17]] 13 true = [[1, 9], [14, 15], [2, 11, 12], [12, 15, 17]] := rfl
  have hn1_13 : isNormCNF [[1, 9], [14, 15], [2, 11, 12], [12, 15, 17]] = true := rfl
  have hr0_14 : restrictCNF [[1, 9], [14, 15], [2, 11, 12], [9, 11, 13], [12, 15, 17], [13, 16, 17]] 14 false = [[15], [1, 9], [2, 11, 12], [9, 11, 13], [13, 16, 17]] := rfl
  have hn0_14 : isNormCNF [[15], [1, 9], [2, 11, 12], [9, 11, 13], [13, 16, 17]] = true := rfl
  have hr1_14 : restrictCNF [[1, 9], [14, 15], [2, 11, 12], [9, 11, 13], [12, 15, 17], [13, 16, 17]] 14 true = [[1, 9], [2, 11, 12], [9, 11, 13], [12, 15, 17], [13, 16, 17]] := rfl
  have hn1_14 : isNormCNF [[1, 9], [2, 11, 12], [9, 11, 13], [12, 15, 17], [13, 16, 17]] = true := rfl
  have hr0_15 : restrictCNF [[1, 9], [14, 15], [2, 11, 12], [9, 11, 13], [12, 15, 17], [13, 16, 17]] 15 false = [[14], [1, 9], [12, 17], [2, 11, 12], [9, 11, 13], [13, 16, 17]] := rfl
  have hn0_15 : isNormCNF [[14], [1, 9], [12, 17], [2, 11, 12], [9, 11, 13], [13, 16, 17]] = true := rfl
  have hr1_15 : restrictCNF [[1, 9], [14, 15], [2, 11, 12], [9, 11, 13], [12, 15, 17], [13, 16, 17]] 15 true = [[1, 9], [2, 11, 12], [9, 11, 13], [13, 16, 17]] := rfl
  have hn1_15 : isNormCNF [[1, 9], [2, 11, 12], [9, 11, 13], [13, 16, 17]] = true := rfl
  have hr0_16 : restrictCNF [[1, 9], [14, 15], [2, 11, 12], [9, 11, 13], [12, 15, 17], [13, 16, 17]] 16 false = [[1, 9], [13, 17], [14, 15], [2, 11, 12], [9, 11, 13], [12, 15, 17]] := rfl
  have hn0_16 : isNormCNF [[1, 9], [13, 17], [14, 15], [2, 11, 12], [9, 11, 13], [12, 15, 17]] = true := rfl
  have hr1_16 : restrictCNF [[1, 9], [14, 15], [2, 11, 12], [9, 11, 13], [12, 15, 17], [13, 16, 17]] 16 true = [[1, 9], [14, 15], [2, 11, 12], [9, 11, 13], [12, 15, 17]] := rfl
  have hn1_16 : isNormCNF [[1, 9], [14, 15], [2, 11, 12], [9, 11, 13], [12, 15, 17]] = true := rfl
  have hr0_17 : restrictCNF [[1, 9], [14, 15], [2, 11, 12], [9, 11, 13], [12, 15, 17], [13, 16, 17]] 17 false = [[1, 9], [12, 15], [13, 16], [14, 15], [2, 11, 12], [9, 11, 13]] := rfl
  have hn0_17 : isNormCNF [[1, 9], [12, 15], [13, 16], [14, 15], [2, 11, 12], [9, 11, 13]] = true := rfl
  have hr1_17 : restrictCNF [[1, 9], [14, 15], [2, 11, 12], [9, 11, 13], [12, 15, 17], [13, 16, 17]] 17 true = [[1, 9], [14, 15], [2, 11, 12], [9, 11, 13]] := rfl
  have hn1_17 : isNormCNF [[1, 9], [14, 15], [2, 11, 12], [9, 11, 13]] = true := rfl
  cnf_first_gate (vs := [1, 2, 9, 11, 12, 13, 14, 15, 16, 17]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_Q3_adj_p_390) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_Q3_adj_p_390) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_Q3_adj_p_391) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_Q3_adj_p_391)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_390) (fg_km6 hn hn0_1 hr0_1 hr1_9 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_389 rfl (le_of_ble rfl) s_Q3_adj_p_393) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_391) (fg_km1_d1 hn hr1_1 rfl (le_of_ble rfl) s_Q3_adj_p_391)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_390) (fg_km1_d2 hn hn1_11 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_390) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_391) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_391)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_390) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_390) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_391) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_391)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_390) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_390) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_391) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_391)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_390) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_390) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_391) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_391)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_1 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_390) (fg_km1_d2 hn hn1_15 hr0_1 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_390) (fg_km1_d2 hn hn0_15 hr1_1 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_391) (fg_km1_d2 hn hn1_15 hr1_1 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_391)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_1 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_390) (fg_km1_d2 hn hn1_16 hr0_1 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_390) (fg_km1_d2 hn hn0_16 hr1_1 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_391) (fg_km1_d2 hn hn1_16 hr1_1 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_391)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_1 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_390) (fg_km1_d2 hn hn1_17 hr0_1 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_390) (fg_km1_d2 hn hn0_17 hr1_1 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_391) (fg_km1_d2 hn hn1_17 hr1_1 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_391)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_394) (fg_km1_d2 hn hn1_9 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_394) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_400) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_400)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_394) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_Q3_adj_p_394) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_400) (fg_km4 hn hn1_2 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_404)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_394) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_Q3_adj_p_394) (fg_km1_d2 hn hn0_12 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_400) (fg_km4 hn hn1_2 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_413)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_394) (fg_km1_d2 hn hn1_13 hr0_2 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_394) (fg_km1_d2 hn hn0_13 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_400) (fg_km1_d2 hn hn1_13 hr1_2 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_400)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_394) (fg_km1_d2 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_394) (fg_km1_d2 hn hn0_14 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_400) (fg_km1_d2 hn hn1_14 hr1_2 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_400)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_2 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_394) (fg_km1_d2 hn hn1_15 hr0_2 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_394) (fg_km1_d2 hn hn0_15 hr1_2 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_400) (fg_km1_d2 hn hn1_15 hr1_2 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_400)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_2 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_394) (fg_km1_d2 hn hn1_16 hr0_2 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_394) (fg_km1_d2 hn hn0_16 hr1_2 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_400) (fg_km1_d2 hn hn1_16 hr1_2 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_400)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_2 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_394) (fg_km1_d2 hn hn1_17 hr0_2 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_394) (fg_km1_d2 hn hn0_17 hr1_2 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_400) (fg_km1_d2 hn hn1_17 hr1_2 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_400)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_393) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_393) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_404) (fg_km4 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_404)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_393) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_393) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_413) (fg_km4 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_413)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_393) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_393) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_416) (fg_km4 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_416)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_393) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_393) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_424) (fg_km2_d2 hn hn1_9 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_425)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_9 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_393) (fg_km1_d2 hn hn1_15 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_393) (fg_km2_d2 hn hn1_9 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_428) (fg_km5 hn hn1_15 hr1_9 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_389 rfl (le_of_ble rfl) s_Q3_adj_p_393)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_393) (fg_km1_d2 hn hn1_16 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_393) (fg_km2_d2 hn hn1_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_430) (fg_km2_d2 hn hn1_9 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_431)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_393) (fg_km1_d2 hn hn1_17 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_393) (fg_km2_d2 hn hn1_9 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_435) (fg_km4 hn hn1_9 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_435)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_404) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_404) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_413) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_404)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_404) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_404) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_416) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_404)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_404) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_404) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_424) (fg_km2_d2 hn hn1_11 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_425)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_11 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_404) (fg_km1_d2 hn hn1_15 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_404) (fg_km2_d2 hn hn1_11 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_428) (fg_km3 hn hn1_15 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_404)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_11 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_404) (fg_km1_d2 hn hn1_16 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_404) (fg_km2_d2 hn hn1_11 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_430) (fg_km2_d2 hn hn1_11 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_431)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_11 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_404) (fg_km1_d2 hn hn1_17 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_404) (fg_km2_d2 hn hn1_11 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_435) (fg_km3 hn hn1_17 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_404)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_413) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_413) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_416) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_413)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_413) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_413) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_424) (fg_km2_d2 hn hn1_12 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_425)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_12 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_413) (fg_km1_d2 hn hn1_15 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_413) (fg_km2_d2 hn hn1_12 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_428) (fg_km3 hn hn1_15 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_413)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_12 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_413) (fg_km1_d2 hn hn1_16 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_413) (fg_km2_d2 hn hn1_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_430) (fg_km2_d2 hn hn1_12 hr1_12 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_431)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_12 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_413) (fg_km1_d2 hn hn1_17 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_413) (fg_km2_d2 hn hn1_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_435) (fg_km3 hn hn1_17 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_413)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_416) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_416) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_424) (fg_km2_d2 hn hn1_13 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_425)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_13 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_416) (fg_km1_d2 hn hn1_15 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_416) (fg_km2_d2 hn hn1_13 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_428) (fg_km3 hn hn1_15 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_416)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_13 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_416) (fg_km1_d2 hn hn1_16 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_416) (fg_km2_d1 hn hr0_16 rfl (le_of_ble rfl) s_Q3_adj_p_430) (fg_km3 hn hn1_16 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_416)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_416) (fg_km1_d2 hn hn1_17 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_416) (fg_km2_d2 hn hn1_13 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_435) (fg_km3 hn hn1_17 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_416)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_14 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_424) (fg_km6 hn hn0_14 hr0_14 hr1_15 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_423 rfl (le_of_ble rfl) s_Q3_adj_p_428) (fg_km1_d2 hn hn0_15 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_425) (fg_km1_d1 hn hr1_14 rfl (le_of_ble rfl) s_Q3_adj_p_425)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_424) (fg_km1_d2 hn hn1_16 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_424) (fg_km1_d2 hn hn0_16 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_425) (fg_km1_d2 hn hn1_16 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_425)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_424) (fg_km1_d2 hn hn1_17 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_424) (fg_km1_d2 hn hn0_17 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_425) (fg_km1_d2 hn hn1_17 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_425)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_428) (fg_km1_d2 hn hn1_16 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_428) (fg_km2_d2 hn hn1_15 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_430) (fg_km2_d2 hn hn1_15 hr1_15 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_431)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_15 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_428) (fg_km1_d2 hn hn1_17 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_428) (fg_km2_d2 hn hn1_15 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_435) (fg_km4 hn hn1_15 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_435)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_430) (fg_km1_d1 hn hr0_16 rfl (le_of_ble rfl) s_Q3_adj_p_430) (fg_km1_d2 hn hn0_17 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_431) (fg_km4 hn hn1_16 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_435)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_Q3_adj_p_437 : FcLB (evalCNF [[1, 9], [14, 15], [2, 11, 12], [5, 14, 16], [9, 11, 13], [12, 15, 17], [13, 16, 17]]) 15 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_382 s_Q3_adj_p_436

theorem s_Q3_adj_p_438 : FcLB (evalCNF [[1, 9], [14, 15], [2, 11, 12], [5, 14, 16], [9, 11, 13], [12, 15, 17], [7, 13, 16, 17]]) 16 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_437

theorem s_Q3_adj_p_439 : FcLB (evalCNF [[1, 9], [14, 15], [2, 11, 12], [5, 14, 16], [9, 11, 13], [6, 12, 15, 17], [7, 13, 16, 17]]) 17 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_438

theorem s_Q3_adj_p_440 : FcLB (evalCNF [[1, 9], [2, 11, 12], [4, 14, 15], [5, 14, 16], [9, 11, 13], [6, 12, 15, 17], [7, 13, 16, 17]]) 18 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_439

theorem s_Q3_adj_p_441 : FcLB (evalCNF [[1, 9], [2, 11, 12], [4, 14, 15], [5, 14, 16], [3, 9, 11, 13], [6, 12, 15, 17], [7, 13, 16, 17]]) 19 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_440

theorem s_Q3_adj_p_442 : FcLB (evalCNF [[11, 12], [1, 9, 10], [4, 14, 15], [3, 9, 11, 13], [5, 10, 14, 16], [6, 12, 15, 17], [7, 13, 16, 17]]) 19 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_204

theorem s_Q3_adj_p_443 : FcLB (evalCNF [[14, 15], [15, 17]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Q3_adj_p_444 : FcLB (evalCNF [[13], [14, 15], [15, 17]]) 3 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_443

theorem s_Q3_adj_p_445 : FcLB (evalCNF [[10], [13], [14, 15], [15, 17]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_444

theorem s_Q3_adj_p_446 : FcLB (evalCNF [[9, 10], [10, 14], [14, 15], [15, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_adj_p_447 : FcLB (evalCNF [[9, 10], [9, 13], [13, 17], [15, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_adj_p_448 : FcLB (evalCNF [[9, 10], [9, 13], [10, 14], [14, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_adj_p_449 : FcLB (evalCNF [[13, 17], [15, 17]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Q3_adj_p_450 : FcLB (evalCNF [[14], [13, 17], [15, 17]]) 3 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_449

theorem s_Q3_adj_p_451 : FcLB (evalCNF [[9], [14], [13, 17], [15, 17]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_450

theorem s_Q3_adj_p_452 : FcLB (evalCNF [[10, 14], [14, 15]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Q3_adj_p_453 : FcLB (evalCNF [[17], [10, 14], [14, 15]]) 3 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_452

theorem s_Q3_adj_p_454 : FcLB (evalCNF [[9], [17], [10, 14], [14, 15]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_453

theorem s_Q3_adj_p_455 : FcLB (evalCNF [[9, 13], [13, 17]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Q3_adj_p_456 : FcLB (evalCNF [[15], [9, 13], [13, 17]]) 3 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_455

theorem s_Q3_adj_p_457 : FcLB (evalCNF [[10], [15], [9, 13], [13, 17]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_456

theorem s_Q3_adj_p_458 : FcLB (evalCNF [[9, 10], [9, 13]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Q3_adj_p_459 : FcLB (evalCNF [[17], [9, 10], [9, 13]]) 3 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_458

theorem s_Q3_adj_p_460 : FcLB (evalCNF [[14], [17], [9, 10], [9, 13]]) 4 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_459

theorem s_Q3_adj_p_461 : FcLB (evalCNF [[9, 10], [9, 13], [10, 14], [13, 17], [14, 15], [15, 17]]) 8 :=
  have hn : isNormCNF [[9, 10], [9, 13], [10, 14], [13, 17], [14, 15], [15, 17]] = true := rfl
  have hr0_9 : restrictCNF [[9, 10], [9, 13], [10, 14], [13, 17], [14, 15], [15, 17]] 9 false = [[10], [13], [14, 15], [15, 17]] := rfl
  have hn0_9 : isNormCNF [[10], [13], [14, 15], [15, 17]] = true := rfl
  have hr1_9 : restrictCNF [[9, 10], [9, 13], [10, 14], [13, 17], [14, 15], [15, 17]] 9 true = [[10, 14], [13, 17], [14, 15], [15, 17]] := rfl
  have hr0_10 : restrictCNF [[9, 10], [9, 13], [10, 14], [13, 17], [14, 15], [15, 17]] 10 false = [[9], [14], [13, 17], [15, 17]] := rfl
  have hn0_10 : isNormCNF [[9], [14], [13, 17], [15, 17]] = true := rfl
  have hr1_10 : restrictCNF [[9, 10], [9, 13], [10, 14], [13, 17], [14, 15], [15, 17]] 10 true = [[9, 13], [13, 17], [14, 15], [15, 17]] := rfl
  have hn1_10 : isNormCNF [[9, 13], [13, 17], [14, 15], [15, 17]] = true := rfl
  have hr0_13 : restrictCNF [[9, 10], [9, 13], [10, 14], [13, 17], [14, 15], [15, 17]] 13 false = [[9], [17], [10, 14], [14, 15]] := rfl
  have hn0_13 : isNormCNF [[9], [17], [10, 14], [14, 15]] = true := rfl
  have hr1_13 : restrictCNF [[9, 10], [9, 13], [10, 14], [13, 17], [14, 15], [15, 17]] 13 true = [[9, 10], [10, 14], [14, 15], [15, 17]] := rfl
  have hn1_13 : isNormCNF [[9, 10], [10, 14], [14, 15], [15, 17]] = true := rfl
  have hr0_14 : restrictCNF [[9, 10], [9, 13], [10, 14], [13, 17], [14, 15], [15, 17]] 14 false = [[10], [15], [9, 13], [13, 17]] := rfl
  have hn0_14 : isNormCNF [[10], [15], [9, 13], [13, 17]] = true := rfl
  have hr1_14 : restrictCNF [[9, 10], [9, 13], [10, 14], [13, 17], [14, 15], [15, 17]] 14 true = [[9, 10], [9, 13], [13, 17], [15, 17]] := rfl
  have hn1_14 : isNormCNF [[9, 10], [9, 13], [13, 17], [15, 17]] = true := rfl
  have hr0_15 : restrictCNF [[9, 10], [9, 13], [10, 14], [13, 17], [14, 15], [15, 17]] 15 false = [[14], [17], [9, 10], [9, 13]] := rfl
  have hn0_15 : isNormCNF [[14], [17], [9, 10], [9, 13]] = true := rfl
  have hr1_15 : restrictCNF [[9, 10], [9, 13], [10, 14], [13, 17], [14, 15], [15, 17]] 15 true = [[9, 10], [9, 13], [10, 14], [13, 17]] := rfl
  have hn1_15 : isNormCNF [[9, 10], [9, 13], [10, 14], [13, 17]] = true := rfl
  have hr0_17 : restrictCNF [[9, 10], [9, 13], [10, 14], [13, 17], [14, 15], [15, 17]] 17 false = [[13], [15], [9, 10], [10, 14]] := rfl
  have hn0_17 : isNormCNF [[13], [15], [9, 10], [10, 14]] = true := rfl
  have hr1_17 : restrictCNF [[9, 10], [9, 13], [10, 14], [13, 17], [14, 15], [15, 17]] 17 true = [[9, 10], [9, 13], [10, 14], [14, 15]] := rfl
  have hn1_17 : isNormCNF [[9, 10], [9, 13], [10, 14], [14, 15]] = true := rfl
  cnf_first_gate (vs := [9, 10, 13, 14, 15, 17]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_445 rfl (le_of_ble rfl) s_Q3_adj_p_149) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_396) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_149) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_149)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_445 rfl (le_of_ble rfl) s_Q3_adj_p_149) (fg_km2_d2 hn hn0_9 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_446) (fg_km1_d2 hn hn0_13 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_149) (fg_km1_d2 hn hn1_13 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_149)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_445 rfl (le_of_ble rfl) s_Q3_adj_p_149) (fg_km2_d2 hn hn0_9 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_447) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_149) (fg_km1_d2 hn hn1_14 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_149)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_9 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_445 rfl (le_of_ble rfl) s_Q3_adj_p_149) (fg_km2_d2 hn hn0_9 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_144) (fg_km1_d2 hn hn0_15 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_149) (fg_km1_d2 hn hn1_15 hr1_9 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_149)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_9 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_445 rfl (le_of_ble rfl) s_Q3_adj_p_149) (fg_km2_d2 hn hn0_9 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_448) (fg_km1_d2 hn hn0_17 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_149) (fg_km1_d2 hn hn1_17 hr1_9 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_149)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_451 rfl (le_of_ble rfl) s_Q3_adj_p_396) (fg_km2_d2 hn hn0_10 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_446) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_396) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_396)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_451 rfl (le_of_ble rfl) s_Q3_adj_p_396) (fg_km2_d2 hn hn0_10 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_447) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_396) (fg_km1_d2 hn hn1_14 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_396)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_10 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_451 rfl (le_of_ble rfl) s_Q3_adj_p_396) (fg_km2_d2 hn hn0_10 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_144) (fg_km1_d2 hn hn0_15 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_396) (fg_km1_d2 hn hn1_15 hr1_10 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_396)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_10 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_451 rfl (le_of_ble rfl) s_Q3_adj_p_396) (fg_km2_d2 hn hn0_10 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_448) (fg_km1_d2 hn hn0_17 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_396) (fg_km1_d2 hn hn1_17 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_396)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_454 rfl (le_of_ble rfl) s_Q3_adj_p_446) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_447) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_446) (fg_km1_d2 hn hn1_14 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_446)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_13 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_454 rfl (le_of_ble rfl) s_Q3_adj_p_446) (fg_km2_d2 hn hn0_13 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_144) (fg_km1_d2 hn hn0_15 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_446) (fg_km1_d2 hn hn1_15 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_446)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_13 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_454 rfl (le_of_ble rfl) s_Q3_adj_p_446) (fg_km2_d2 hn hn0_13 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_448) (fg_km1_d2 hn hn0_17 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_446) (fg_km1_d2 hn hn1_17 hr1_13 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_446)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_14 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_457 rfl (le_of_ble rfl) s_Q3_adj_p_447) (fg_km2_d2 hn hn0_14 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_144) (fg_km1_d2 hn hn0_15 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_447) (fg_km1_d2 hn hn1_15 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_447)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_14 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_457 rfl (le_of_ble rfl) s_Q3_adj_p_447) (fg_km2_d2 hn hn0_14 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_448) (fg_km1_d2 hn hn0_17 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_447) (fg_km1_d2 hn hn1_17 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_447)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_15 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_460 rfl (le_of_ble rfl) s_Q3_adj_p_144) (fg_km2_d2 hn hn0_15 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_448) (fg_km1_d2 hn hn0_17 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_144) (fg_km1_d2 hn hn1_17 hr1_15 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_144)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_Q3_adj_p_462 : FcLB (evalCNF [[9, 10], [9, 13], [14, 15], [15, 17], [10, 14, 16], [13, 16, 17]]) 9 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_461

theorem s_Q3_adj_p_463 : FcLB (evalCNF [[9, 10], [9, 13], [14, 15], [6, 15, 17], [10, 14, 16], [13, 16, 17]]) 10 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_462

theorem s_Q3_adj_p_464 : FcLB (evalCNF [[9, 10], [14, 15], [16, 17], [6, 15, 17], [10, 14, 16]]) 9 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_49 s_Q3_adj_p_57

theorem s_Q3_adj_p_465 : FcLB (evalCNF [[9, 10], [14, 15], [6, 15, 17], [10, 14, 16], [13, 16, 17]]) 10 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_464

theorem s_Q3_adj_p_466 : FcLB (evalCNF [[9, 10], [14, 15], [3, 9, 13], [6, 15, 17], [10, 14, 16], [13, 16, 17]]) 12 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_463 s_Q3_adj_p_465

theorem s_Q3_adj_p_467 : FcLB (evalCNF [[9, 10], [14, 15], [3, 9, 13], [6, 15, 17], [10, 14, 16], [7, 13, 16, 17]]) 13 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_466

theorem s_Q3_adj_p_468 : FcLB (evalCNF [[9, 10], [14, 15], [3, 9, 13], [6, 15, 17], [5, 10, 14, 16], [7, 13, 16, 17]]) 14 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_467

theorem s_Q3_adj_p_469 : FcLB (evalCNF [[9, 10], [3, 9, 13], [4, 14, 15], [6, 15, 17], [5, 10, 14, 16], [7, 13, 16, 17]]) 15 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_468

theorem s_Q3_adj_p_470 : FcLB (evalCNF [[1, 9, 10], [3, 9, 13], [4, 14, 15], [6, 15, 17], [5, 10, 14, 16], [7, 13, 16, 17]]) 16 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_469

theorem s_Q3_adj_p_471 : FcLB (evalCNF [[1, 9, 10], [3, 9, 13], [4, 14, 15], [5, 10, 14, 16], [6, 12, 15, 17], [7, 13, 16, 17]]) 17 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_470

theorem s_Q3_adj_p_472 : FcLB (evalCNF [[1, 9, 10], [4, 14, 15], [3, 9, 11, 13], [5, 10, 14, 16], [6, 12, 15, 17], [7, 13, 16, 17]]) 18 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_471

theorem s_Q3_adj_p_473 : FcLB (evalCNF [[9, 10], [9, 13], [14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]]) 10 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_462

theorem s_Q3_adj_p_474 : FcLB (evalCNF [[2], [9, 10], [9, 13], [14, 15], [15, 17], [10, 14, 16], [13, 16, 17]]) 10 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_462

theorem s_Q3_adj_p_475 : FcLB (evalCNF [[2, 12], [14, 15], [14, 16], [12, 15, 17], [13, 16, 17]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_183

theorem s_Q3_adj_p_476 : FcLB (evalCNF [[9], [2, 12], [14, 15], [14, 16], [12, 15, 17], [13, 16, 17]]) 9 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_475

theorem s_Q3_adj_p_477 : FcLB (evalCNF [[2, 12], [9, 13], [14, 15], [12, 15, 17], [13, 16, 17]]) 9 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_388

theorem s_Q3_adj_p_478 : FcLB (evalCNF [[2, 12], [14, 15], [14, 16], [16, 17], [12, 15, 17]]) 7 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_7 s_Q3_adj_p_8

theorem s_Q3_adj_p_479 : FcLB (evalCNF [[2, 12], [16, 17], [12, 15, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_adj_p_480 : FcLB (evalCNF [[2], [16, 17]]) 2 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_13

theorem s_Q3_adj_p_481 : FcLB (evalCNF [[2, 12], [16, 17]]) 3 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_480

theorem s_Q3_adj_p_482 : FcLB (evalCNF [[15], [2, 12], [16, 17]]) 4 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_481

theorem s_Q3_adj_p_483 : FcLB (evalCNF [[2, 12], [14, 15], [16, 17], [12, 15, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 2) (v2 := 14) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Q3_adj_p_10 s_Q3_adj_p_479 s_Q3_adj_p_16 s_Q3_adj_p_482 s_Q3_adj_p_21

theorem s_Q3_adj_p_484 : FcLB (evalCNF [[2, 12], [14, 15], [16, 17], [10, 14, 16], [12, 15, 17]]) 9 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_478 s_Q3_adj_p_483

theorem s_Q3_adj_p_485 : FcLB (evalCNF [[2, 12], [14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]]) 10 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_484

theorem s_Q3_adj_p_486 : FcLB (evalCNF [[9], [2, 12], [14, 15], [16, 17], [10, 14, 16], [12, 15, 17]]) 10 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_484

theorem s_Q3_adj_p_487 : FcLB (evalCNF [[12], [9, 10], [10, 14], [14, 15]]) 5 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_95

theorem s_Q3_adj_p_488 : FcLB (evalCNF [[9, 10], [10, 14], [12, 15], [14, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_adj_p_489 : FcLB (evalCNF [[2, 12], [9, 10], [10, 14], [12, 15], [14, 15]]) 7 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_487 s_Q3_adj_p_488

theorem s_Q3_adj_p_490 : FcLB (evalCNF [[2, 12], [9, 10], [10, 14], [14, 15], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_489

theorem s_Q3_adj_p_491 : FcLB (evalCNF [[2, 12], [9, 10], [14, 15], [10, 14, 16], [12, 15, 17]]) 9 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_490

theorem s_Q3_adj_p_492 : FcLB (evalCNF [[12], [9, 10], [9, 13], [13, 17]]) 5 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_142

theorem s_Q3_adj_p_493 : FcLB (evalCNF [[9, 10], [9, 13], [12, 17], [13, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_adj_p_494 : FcLB (evalCNF [[2, 12], [9, 10], [9, 13], [12, 17], [13, 17]]) 7 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_492 s_Q3_adj_p_493

theorem s_Q3_adj_p_495 : FcLB (evalCNF [[2, 12], [9, 10], [9, 13], [12, 17], [13, 16, 17]]) 8 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_494

theorem s_Q3_adj_p_496 : FcLB (evalCNF [[2, 12], [9, 10], [9, 13], [12, 15, 17], [13, 16, 17]]) 9 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_495

theorem s_Q3_adj_p_497 : FcLB (evalCNF [[14], [2, 12], [9, 10], [9, 13], [12, 17], [13, 16, 17]]) 9 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_495

theorem s_Q3_adj_p_498 : FcLB (evalCNF [[2], [9, 10], [9, 13], [10, 14, 16], [13, 16, 17]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_188

theorem s_Q3_adj_p_499 : FcLB (evalCNF [[2, 12], [9, 10], [9, 13], [10, 14, 16], [13, 16, 17]]) 9 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_498

end FcKernel.Certs
