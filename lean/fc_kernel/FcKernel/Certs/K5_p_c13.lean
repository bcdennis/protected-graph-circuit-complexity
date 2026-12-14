import FcKernel.CertHelpers
import FcKernel.Certs.K5_p_c0
import FcKernel.Certs.K5_p_c1
import FcKernel.Certs.K5_p_c2
import FcKernel.Certs.K5_p_c3
import FcKernel.Certs.K5_p_c4
import FcKernel.Certs.K5_p_c5
import FcKernel.Certs.K5_p_c6
import FcKernel.Certs.K5_p_c7
import FcKernel.Certs.K5_p_c8
import FcKernel.Certs.K5_p_c9
import FcKernel.Certs.K5_p_c11
import FcKernel.Certs.K5_p_c12

namespace FcKernel.Certs

theorem s_K5_p_3250 : FcLB (evalCNF [[4, 14], [9, 12], [1, 9, 10], [10, 12, 14]]) 7 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2055

theorem s_K5_p_3251 : FcLB (evalCNF [[0], [4, 14], [9, 12], [1, 9, 10], [10, 12, 14]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3250

theorem s_K5_p_3252 : FcLB (evalCNF [[0, 6], [4, 14], [9, 10], [6, 9, 12], [10, 12, 14]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3248

theorem s_K5_p_3253 : FcLB (evalCNF [[0, 6], [4, 14], [6, 9, 12], [10, 12, 14]]) 7 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_3254 : FcLB (evalCNF [[1, 9], [12, 14], [6, 9, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_3255 : FcLB (evalCNF [[0, 6], [12, 14], [6, 9, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_3256 : FcLB (evalCNF [[6], [1, 9], [12, 14]]) 4 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3171

theorem s_K5_p_3257 : FcLB (evalCNF [[0, 6], [12, 14]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1443

theorem s_K5_p_3258 : FcLB (evalCNF [[9], [0, 6], [12, 14]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3257

theorem s_K5_p_3259 : FcLB (evalCNF [[6], [9], [12, 14]]) 3 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_307

theorem s_K5_p_3260 : FcLB (evalCNF [[0, 6], [1, 9], [12, 14], [6, 9, 12]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 1) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_K5_p_3254 s_K5_p_3255 s_K5_p_3256 s_K5_p_3258 s_K5_p_3259

theorem s_K5_p_3261 : FcLB (evalCNF [[0, 6], [1, 9], [4, 14], [12, 14], [6, 9, 12]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3260

theorem s_K5_p_3262 : FcLB (evalCNF [[0, 6], [1, 9, 10], [6, 9, 12]]) 6 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3165

theorem s_K5_p_3263 : FcLB (evalCNF [[14], [0, 6], [1, 9, 10], [6, 9, 12]]) 7 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3262

theorem s_K5_p_3264 : FcLB (evalCNF [[0, 6], [1, 9, 10], [6, 9, 12], [10, 12, 14]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3237

theorem s_K5_p_3265 : FcLB (evalCNF [[10, 12], [1, 9, 10], [6, 9, 12]]) 6 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_932

theorem s_K5_p_3266 : FcLB (evalCNF [[0, 6], [10, 12], [1, 9, 10], [6, 9, 12]]) 7 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3265

theorem s_K5_p_3267 : FcLB (evalCNF [[4], [0, 6], [10, 12], [1, 9, 10], [6, 9, 12]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3266

theorem s_K5_p_3268 : FcLB (evalCNF [[4, 14], [9, 10], [10, 14]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_3269 : FcLB (evalCNF [[6], [4, 14], [9, 10], [10, 14]]) 5 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3268

theorem s_K5_p_3270 : FcLB (evalCNF [[4, 14], [6, 9], [9, 10], [10, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_3271 : FcLB (evalCNF [[0, 6], [4, 14], [6, 9], [9, 10], [10, 14]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_3269 s_K5_p_3270

theorem s_K5_p_3272 : FcLB (evalCNF [[0, 6], [4, 14], [6, 9], [10, 14], [1, 9, 10]]) 8 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3271

theorem s_K5_p_3273 : FcLB (evalCNF [[0, 6], [4, 14], [1, 9, 10], [6, 9, 12], [10, 12, 14]]) 10 :=
  have hn : isNormCNF [[0, 6], [4, 14], [1, 9, 10], [6, 9, 12], [10, 12, 14]] = true := rfl
  have hr0_0 : restrictCNF [[0, 6], [4, 14], [1, 9, 10], [6, 9, 12], [10, 12, 14]] 0 false = [[6], [4, 14], [1, 9, 10], [10, 12, 14]] := rfl
  have hn0_0 : isNormCNF [[6], [4, 14], [1, 9, 10], [10, 12, 14]] = true := rfl
  have hr1_0 : restrictCNF [[0, 6], [4, 14], [1, 9, 10], [6, 9, 12], [10, 12, 14]] 0 true = [[4, 14], [1, 9, 10], [6, 9, 12], [10, 12, 14]] := rfl
  have hr0_1 : restrictCNF [[0, 6], [4, 14], [1, 9, 10], [6, 9, 12], [10, 12, 14]] 1 false = [[0, 6], [4, 14], [9, 10], [6, 9, 12], [10, 12, 14]] := rfl
  have hn0_1 : isNormCNF [[0, 6], [4, 14], [9, 10], [6, 9, 12], [10, 12, 14]] = true := rfl
  have hr1_1 : restrictCNF [[0, 6], [4, 14], [1, 9, 10], [6, 9, 12], [10, 12, 14]] 1 true = [[0, 6], [4, 14], [6, 9, 12], [10, 12, 14]] := rfl
  have hn1_1 : isNormCNF [[0, 6], [4, 14], [6, 9, 12], [10, 12, 14]] = true := rfl
  have hr0_4 : restrictCNF [[0, 6], [4, 14], [1, 9, 10], [6, 9, 12], [10, 12, 14]] 4 false = [[14], [0, 6], [1, 9, 10], [6, 9, 12]] := rfl
  have hn0_4 : isNormCNF [[14], [0, 6], [1, 9, 10], [6, 9, 12]] = true := rfl
  have hr1_4 : restrictCNF [[0, 6], [4, 14], [1, 9, 10], [6, 9, 12], [10, 12, 14]] 4 true = [[0, 6], [1, 9, 10], [6, 9, 12], [10, 12, 14]] := rfl
  have hn1_4 : isNormCNF [[0, 6], [1, 9, 10], [6, 9, 12], [10, 12, 14]] = true := rfl
  have hr0_6 : restrictCNF [[0, 6], [4, 14], [1, 9, 10], [6, 9, 12], [10, 12, 14]] 6 false = [[0], [4, 14], [9, 12], [1, 9, 10], [10, 12, 14]] := rfl
  have hn0_6 : isNormCNF [[0], [4, 14], [9, 12], [1, 9, 10], [10, 12, 14]] = true := rfl
  have hr1_6 : restrictCNF [[0, 6], [4, 14], [1, 9, 10], [6, 9, 12], [10, 12, 14]] 6 true = [[4, 14], [1, 9, 10], [10, 12, 14]] := rfl
  have hn1_6 : isNormCNF [[4, 14], [1, 9, 10], [10, 12, 14]] = true := rfl
  have hr0_9 : restrictCNF [[0, 6], [4, 14], [1, 9, 10], [6, 9, 12], [10, 12, 14]] 9 false = [[0, 6], [1, 10], [4, 14], [6, 12], [10, 12, 14]] := rfl
  have hn0_9 : isNormCNF [[0, 6], [1, 10], [4, 14], [6, 12], [10, 12, 14]] = true := rfl
  have hr1_9 : restrictCNF [[0, 6], [4, 14], [1, 9, 10], [6, 9, 12], [10, 12, 14]] 9 true = [[0, 6], [4, 14], [10, 12, 14]] := rfl
  have hn1_9 : isNormCNF [[0, 6], [4, 14], [10, 12, 14]] = true := rfl
  have hr0_10 : restrictCNF [[0, 6], [4, 14], [1, 9, 10], [6, 9, 12], [10, 12, 14]] 10 false = [[0, 6], [1, 9], [4, 14], [12, 14], [6, 9, 12]] := rfl
  have hn0_10 : isNormCNF [[0, 6], [1, 9], [4, 14], [12, 14], [6, 9, 12]] = true := rfl
  have hr1_10 : restrictCNF [[0, 6], [4, 14], [1, 9, 10], [6, 9, 12], [10, 12, 14]] 10 true = [[0, 6], [4, 14], [6, 9, 12]] := rfl
  have hn1_10 : isNormCNF [[0, 6], [4, 14], [6, 9, 12]] = true := rfl
  have hr0_12 : restrictCNF [[0, 6], [4, 14], [1, 9, 10], [6, 9, 12], [10, 12, 14]] 12 false = [[0, 6], [4, 14], [6, 9], [10, 14], [1, 9, 10]] := rfl
  have hn0_12 : isNormCNF [[0, 6], [4, 14], [6, 9], [10, 14], [1, 9, 10]] = true := rfl
  have hr1_12 : restrictCNF [[0, 6], [4, 14], [1, 9, 10], [6, 9, 12], [10, 12, 14]] 12 true = [[0, 6], [4, 14], [1, 9, 10]] := rfl
  have hn1_12 : isNormCNF [[0, 6], [4, 14], [1, 9, 10]] = true := rfl
  have hr0_14 : restrictCNF [[0, 6], [4, 14], [1, 9, 10], [6, 9, 12], [10, 12, 14]] 14 false = [[4], [0, 6], [10, 12], [1, 9, 10], [6, 9, 12]] := rfl
  have hn0_14 : isNormCNF [[4], [0, 6], [10, 12], [1, 9, 10], [6, 9, 12]] = true := rfl
  have hr1_14 : restrictCNF [[0, 6], [4, 14], [1, 9, 10], [6, 9, 12], [10, 12, 14]] 14 true = [[0, 6], [1, 9, 10], [6, 9, 12]] := rfl
  have hn1_14 : isNormCNF [[0, 6], [1, 9, 10], [6, 9, 12]] = true := rfl
  cnf_first_gate (vs := [0, 1, 4, 6, 9, 10, 12, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_3247) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_3247) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_3249) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_3249)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_3247) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_3247) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_3249) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_3249)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3247) (fg_km4 hn hn0_0 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3251) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3249) (fg_km1_d1 hn hr1_0 rfl (le_of_ble rfl) s_K5_p_3249)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3247) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3247) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3249) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3249)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3247) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3247) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3249) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3249)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3247) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3247) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3249) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3249)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3247) (fg_km1_d2 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3247) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3249) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3249)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_3252) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_3252) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_3253) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_3253)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3252) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3252) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3253) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3253)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3252) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_3252) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3253) (fg_km4 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3105)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3252) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_3252) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3253) (fg_km4 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3261)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3252) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3252) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3253) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3253)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3252) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3252) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3253) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3253)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3263) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3263) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3264) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3264)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3263) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3263) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3264) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3264)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3263) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3263) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3264) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3264)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3263) (fg_km1_d2 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3263) (fg_km1_d2 hn hn0_12 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3264) (fg_km1_d2 hn hn1_12 hr1_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3264)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3263) (fg_km4 hn hn0_4 hr0_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3267) (fg_km1_d2 hn hn0_14 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3264) (fg_km1_d1 hn hr1_4 rfl (le_of_ble rfl) s_K5_p_3264)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3251) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3251) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3105) (fg_km3 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3251)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3251) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3251) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3261) (fg_km3 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3251)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3251) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3251) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3272) (fg_km3 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3251)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3251) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3251) (fg_km2_d2 hn hn1_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3267) (fg_km3 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3251)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3105) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3105) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3261) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3105)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3105) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3105) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3272) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3105)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3105) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3105) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3267) (fg_km3 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3105)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3261) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3261) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3272) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3261)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3261) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3261) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3267) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3261)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3272) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3272) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3267) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3272)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_3274 : FcLB (evalCNF [[4, 13], [9, 10], [10, 12], [6, 9, 12, 13]]) 7 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_933

theorem s_K5_p_3275 : FcLB (evalCNF [[0, 6], [9, 10], [10, 12], [6, 9, 12, 13]]) 7 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_933

theorem s_K5_p_3276 : FcLB (evalCNF [[0], [4, 13], [9, 10], [10, 12], [9, 12, 13]]) 7 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2075

theorem s_K5_p_3277 : FcLB (evalCNF [[10], [0, 6], [4, 13], [6, 12, 13]]) 6 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3086

theorem s_K5_p_3278 : FcLB (evalCNF [[0, 6], [4, 13], [6, 9, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_3279 : FcLB (evalCNF [[0, 6], [4, 13], [6, 9, 12, 13]]) 6 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3278

theorem s_K5_p_3280 : FcLB (evalCNF [[10], [0, 6], [4, 13], [6, 9, 13]]) 6 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3278

theorem s_K5_p_3281 : FcLB (evalCNF [[0, 6], [9, 10], [10, 12], [6, 9, 12]]) 6 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_932

theorem s_K5_p_3282 : FcLB (evalCNF [[4], [0, 6], [9, 10], [10, 12], [6, 9, 12]]) 7 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3281

theorem s_K5_p_3283 : FcLB (evalCNF [[0], [4, 13], [10, 12]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3109

theorem s_K5_p_3284 : FcLB (evalCNF [[0, 6], [4, 13], [10, 12]]) 5 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3283

theorem s_K5_p_3285 : FcLB (evalCNF [[0], [4, 13]]) 2 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1997

theorem s_K5_p_3286 : FcLB (evalCNF [[0, 6], [4, 13]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3285

theorem s_K5_p_3287 : FcLB (evalCNF [[12], [0, 6], [4, 13]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3286

theorem s_K5_p_3288 : FcLB (evalCNF [[9], [12], [0, 6], [4, 13]]) 5 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3287

theorem s_K5_p_3289 : FcLB (evalCNF [[0, 6], [4, 13], [9, 10], [10, 12], [6, 9, 12, 13]]) 9 :=
  have hn : isNormCNF [[0, 6], [4, 13], [9, 10], [10, 12], [6, 9, 12, 13]] = true := rfl
  have hr0_0 : restrictCNF [[0, 6], [4, 13], [9, 10], [10, 12], [6, 9, 12, 13]] 0 false = [[6], [4, 13], [9, 10], [10, 12]] := rfl
  have hn0_0 : isNormCNF [[6], [4, 13], [9, 10], [10, 12]] = true := rfl
  have hr1_0 : restrictCNF [[0, 6], [4, 13], [9, 10], [10, 12], [6, 9, 12, 13]] 0 true = [[4, 13], [9, 10], [10, 12], [6, 9, 12, 13]] := rfl
  have hr0_4 : restrictCNF [[0, 6], [4, 13], [9, 10], [10, 12], [6, 9, 12, 13]] 4 false = [[13], [0, 6], [9, 10], [10, 12]] := rfl
  have hn0_4 : isNormCNF [[13], [0, 6], [9, 10], [10, 12]] = true := rfl
  have hr1_4 : restrictCNF [[0, 6], [4, 13], [9, 10], [10, 12], [6, 9, 12, 13]] 4 true = [[0, 6], [9, 10], [10, 12], [6, 9, 12, 13]] := rfl
  have hn1_4 : isNormCNF [[0, 6], [9, 10], [10, 12], [6, 9, 12, 13]] = true := rfl
  have hr0_6 : restrictCNF [[0, 6], [4, 13], [9, 10], [10, 12], [6, 9, 12, 13]] 6 false = [[0], [4, 13], [9, 10], [10, 12], [9, 12, 13]] := rfl
  have hn0_6 : isNormCNF [[0], [4, 13], [9, 10], [10, 12], [9, 12, 13]] = true := rfl
  have hr1_6 : restrictCNF [[0, 6], [4, 13], [9, 10], [10, 12], [6, 9, 12, 13]] 6 true = [[4, 13], [9, 10], [10, 12]] := rfl
  have hn1_6 : isNormCNF [[4, 13], [9, 10], [10, 12]] = true := rfl
  have hr0_9 : restrictCNF [[0, 6], [4, 13], [9, 10], [10, 12], [6, 9, 12, 13]] 9 false = [[10], [0, 6], [4, 13], [6, 12, 13]] := rfl
  have hn0_9 : isNormCNF [[10], [0, 6], [4, 13], [6, 12, 13]] = true := rfl
  have hr1_9 : restrictCNF [[0, 6], [4, 13], [9, 10], [10, 12], [6, 9, 12, 13]] 9 true = [[0, 6], [4, 13], [10, 12]] := rfl
  have hn1_9 : isNormCNF [[0, 6], [4, 13], [10, 12]] = true := rfl
  have hr0_10 : restrictCNF [[0, 6], [4, 13], [9, 10], [10, 12], [6, 9, 12, 13]] 10 false = [[9], [12], [0, 6], [4, 13]] := rfl
  have hn0_10 : isNormCNF [[9], [12], [0, 6], [4, 13]] = true := rfl
  have hr1_10 : restrictCNF [[0, 6], [4, 13], [9, 10], [10, 12], [6, 9, 12, 13]] 10 true = [[0, 6], [4, 13], [6, 9, 12, 13]] := rfl
  have hn1_10 : isNormCNF [[0, 6], [4, 13], [6, 9, 12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[0, 6], [4, 13], [9, 10], [10, 12], [6, 9, 12, 13]] 12 false = [[10], [0, 6], [4, 13], [6, 9, 13]] := rfl
  have hn0_12 : isNormCNF [[10], [0, 6], [4, 13], [6, 9, 13]] = true := rfl
  have hr1_12 : restrictCNF [[0, 6], [4, 13], [9, 10], [10, 12], [6, 9, 12, 13]] 12 true = [[0, 6], [4, 13], [9, 10]] := rfl
  have hn1_12 : isNormCNF [[0, 6], [4, 13], [9, 10]] = true := rfl
  have hr0_13 : restrictCNF [[0, 6], [4, 13], [9, 10], [10, 12], [6, 9, 12, 13]] 13 false = [[4], [0, 6], [9, 10], [10, 12], [6, 9, 12]] := rfl
  have hn0_13 : isNormCNF [[4], [0, 6], [9, 10], [10, 12], [6, 9, 12]] = true := rfl
  have hr1_13 : restrictCNF [[0, 6], [4, 13], [9, 10], [10, 12], [6, 9, 12, 13]] 13 true = [[0, 6], [9, 10], [10, 12]] := rfl
  have hn1_13 : isNormCNF [[0, 6], [9, 10], [10, 12]] = true := rfl
  cnf_first_gate (vs := [0, 4, 6, 9, 10, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km3 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_3274) (fg_km2_d2 hn hn0_0 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_3275) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_3274) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_3274)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3276) (fg_km4 hn hn0_0 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3276) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3274) (fg_km1_d1 hn hr1_0 rfl (le_of_ble rfl) s_K5_p_3274)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3277) (fg_km3 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3274) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3274) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3274)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3274) (fg_km2_d2 hn hn0_0 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3279) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3274) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3274)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3280) (fg_km3 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3274) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3274) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3274)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3282) (fg_km3 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3274) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3274) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3274)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3276) (fg_km3 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3275) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3275) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3275)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3277) (fg_km3 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3275) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3275) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3275)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3275) (fg_km2_d2 hn hn0_4 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3279) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3275) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3275)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3280) (fg_km3 hn hn1_12 hr1_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3275) (fg_km1_d2 hn hn0_12 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3275) (fg_km1_d2 hn hn1_12 hr1_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3275)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3282) (fg_km4 hn hn0_4 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3282) (fg_km1_d2 hn hn0_13 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3275) (fg_km1_d1 hn hr1_4 rfl (le_of_ble rfl) s_K5_p_3275)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3276) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3276) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3277) (fg_km3 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3276)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3276) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3276) (fg_km3 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3276) (fg_km2_d2 hn hn1_6 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3279)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3276) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3276) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3280) (fg_km3 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3276)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3276) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3276) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3282) (fg_km3 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3276)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3277) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3277) (fg_km5 hn hn0_10 hr1_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3284 rfl (le_of_ble rfl) s_K5_p_3277) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3279)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3277) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3277) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3280) (fg_km5 hn hn1_12 hr1_9 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3284 rfl (le_of_ble rfl) s_K5_p_3277)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3277) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3277) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3282) (fg_km4 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3282)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3280) (fg_km5 hn hn1_12 hr0_10 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3288 rfl (le_of_ble rfl) s_K5_p_3279) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3279) (fg_km1_d2 hn hn1_12 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3279)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3282) (fg_km4 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3282) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3279) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3279)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3280) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3280) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3282) (fg_km4 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3282)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_3290 : FcLB (evalCNF [[0, 6], [4, 13], [10, 12], [1, 9, 10], [6, 9, 12, 13]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3289

set_option maxHeartbeats 4000000 in
theorem s_K5_p_3291 : FcLB (evalCNF [[0, 6], [1, 9, 10], [4, 13, 14], [10, 12, 14], [6, 9, 12, 13]]) 12 :=
  have hn : isNormCNF [[0, 6], [1, 9, 10], [4, 13, 14], [10, 12, 14], [6, 9, 12, 13]] = true := rfl
  have hr0_0 : restrictCNF [[0, 6], [1, 9, 10], [4, 13, 14], [10, 12, 14], [6, 9, 12, 13]] 0 false = [[6], [1, 9, 10], [4, 13, 14], [10, 12, 14]] := rfl
  have hn0_0 : isNormCNF [[6], [1, 9, 10], [4, 13, 14], [10, 12, 14]] = true := rfl
  have hr1_0 : restrictCNF [[0, 6], [1, 9, 10], [4, 13, 14], [10, 12, 14], [6, 9, 12, 13]] 0 true = [[1, 9, 10], [4, 13, 14], [10, 12, 14], [6, 9, 12, 13]] := rfl
  have hr0_1 : restrictCNF [[0, 6], [1, 9, 10], [4, 13, 14], [10, 12, 14], [6, 9, 12, 13]] 1 false = [[0, 6], [9, 10], [4, 13, 14], [10, 12, 14], [6, 9, 12, 13]] := rfl
  have hn0_1 : isNormCNF [[0, 6], [9, 10], [4, 13, 14], [10, 12, 14], [6, 9, 12, 13]] = true := rfl
  have hr1_1 : restrictCNF [[0, 6], [1, 9, 10], [4, 13, 14], [10, 12, 14], [6, 9, 12, 13]] 1 true = [[0, 6], [4, 13, 14], [10, 12, 14], [6, 9, 12, 13]] := rfl
  have hn1_1 : isNormCNF [[0, 6], [4, 13, 14], [10, 12, 14], [6, 9, 12, 13]] = true := rfl
  have hr0_4 : restrictCNF [[0, 6], [1, 9, 10], [4, 13, 14], [10, 12, 14], [6, 9, 12, 13]] 4 false = [[0, 6], [13, 14], [1, 9, 10], [10, 12, 14], [6, 9, 12, 13]] := rfl
  have hn0_4 : isNormCNF [[0, 6], [13, 14], [1, 9, 10], [10, 12, 14], [6, 9, 12, 13]] = true := rfl
  have hr1_4 : restrictCNF [[0, 6], [1, 9, 10], [4, 13, 14], [10, 12, 14], [6, 9, 12, 13]] 4 true = [[0, 6], [1, 9, 10], [10, 12, 14], [6, 9, 12, 13]] := rfl
  have hn1_4 : isNormCNF [[0, 6], [1, 9, 10], [10, 12, 14], [6, 9, 12, 13]] = true := rfl
  have hr0_6 : restrictCNF [[0, 6], [1, 9, 10], [4, 13, 14], [10, 12, 14], [6, 9, 12, 13]] 6 false = [[0], [1, 9, 10], [4, 13, 14], [9, 12, 13], [10, 12, 14]] := rfl
  have hn0_6 : isNormCNF [[0], [1, 9, 10], [4, 13, 14], [9, 12, 13], [10, 12, 14]] = true := rfl
  have hr1_6 : restrictCNF [[0, 6], [1, 9, 10], [4, 13, 14], [10, 12, 14], [6, 9, 12, 13]] 6 true = [[1, 9, 10], [4, 13, 14], [10, 12, 14]] := rfl
  have hn1_6 : isNormCNF [[1, 9, 10], [4, 13, 14], [10, 12, 14]] = true := rfl
  have hr0_9 : restrictCNF [[0, 6], [1, 9, 10], [4, 13, 14], [10, 12, 14], [6, 9, 12, 13]] 9 false = [[0, 6], [1, 10], [4, 13, 14], [6, 12, 13], [10, 12, 14]] := rfl
  have hn0_9 : isNormCNF [[0, 6], [1, 10], [4, 13, 14], [6, 12, 13], [10, 12, 14]] = true := rfl
  have hr1_9 : restrictCNF [[0, 6], [1, 9, 10], [4, 13, 14], [10, 12, 14], [6, 9, 12, 13]] 9 true = [[0, 6], [4, 13, 14], [10, 12, 14]] := rfl
  have hn1_9 : isNormCNF [[0, 6], [4, 13, 14], [10, 12, 14]] = true := rfl
  have hr0_10 : restrictCNF [[0, 6], [1, 9, 10], [4, 13, 14], [10, 12, 14], [6, 9, 12, 13]] 10 false = [[0, 6], [1, 9], [12, 14], [4, 13, 14], [6, 9, 12, 13]] := rfl
  have hn0_10 : isNormCNF [[0, 6], [1, 9], [12, 14], [4, 13, 14], [6, 9, 12, 13]] = true := rfl
  have hr1_10 : restrictCNF [[0, 6], [1, 9, 10], [4, 13, 14], [10, 12, 14], [6, 9, 12, 13]] 10 true = [[0, 6], [4, 13, 14], [6, 9, 12, 13]] := rfl
  have hn1_10 : isNormCNF [[0, 6], [4, 13, 14], [6, 9, 12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[0, 6], [1, 9, 10], [4, 13, 14], [10, 12, 14], [6, 9, 12, 13]] 12 false = [[0, 6], [10, 14], [1, 9, 10], [4, 13, 14], [6, 9, 13]] := rfl
  have hn0_12 : isNormCNF [[0, 6], [10, 14], [1, 9, 10], [4, 13, 14], [6, 9, 13]] = true := rfl
  have hr1_12 : restrictCNF [[0, 6], [1, 9, 10], [4, 13, 14], [10, 12, 14], [6, 9, 12, 13]] 12 true = [[0, 6], [1, 9, 10], [4, 13, 14]] := rfl
  have hn1_12 : isNormCNF [[0, 6], [1, 9, 10], [4, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[0, 6], [1, 9, 10], [4, 13, 14], [10, 12, 14], [6, 9, 12, 13]] 13 false = [[0, 6], [4, 14], [1, 9, 10], [6, 9, 12], [10, 12, 14]] := rfl
  have hn0_13 : isNormCNF [[0, 6], [4, 14], [1, 9, 10], [6, 9, 12], [10, 12, 14]] = true := rfl
  have hr1_13 : restrictCNF [[0, 6], [1, 9, 10], [4, 13, 14], [10, 12, 14], [6, 9, 12, 13]] 13 true = [[0, 6], [1, 9, 10], [10, 12, 14]] := rfl
  have hn1_13 : isNormCNF [[0, 6], [1, 9, 10], [10, 12, 14]] = true := rfl
  have hr0_14 : restrictCNF [[0, 6], [1, 9, 10], [4, 13, 14], [10, 12, 14], [6, 9, 12, 13]] 14 false = [[0, 6], [4, 13], [10, 12], [1, 9, 10], [6, 9, 12, 13]] := rfl
  have hn0_14 : isNormCNF [[0, 6], [4, 13], [10, 12], [1, 9, 10], [6, 9, 12, 13]] = true := rfl
  have hr1_14 : restrictCNF [[0, 6], [1, 9, 10], [4, 13, 14], [10, 12, 14], [6, 9, 12, 13]] 14 true = [[0, 6], [1, 9, 10], [6, 9, 12, 13]] := rfl
  have hn1_14 : isNormCNF [[0, 6], [1, 9, 10], [6, 9, 12, 13]] = true := rfl
  cnf_first_gate (vs := [0, 1, 4, 6, 9, 10, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_3230) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_3232) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_3233) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_3233)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_3235) (fg_km2_d2 hn hn0_0 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_3239) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_3233) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_3233)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_2046) (fg_km4 hn hn0_0 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_2046) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3233) (fg_km1_d1 hn hr1_0 rfl (le_of_ble rfl) s_K5_p_3233)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3122) (fg_km3 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3233) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3233) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3233)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3240) (fg_km3 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3233) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3233) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3233)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3245) (fg_km3 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3233) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3233) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3233)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3273) (fg_km3 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3233) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3233) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3233)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3290) (fg_km3 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3233) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3233) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3233)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_3230) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_3230) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_3232) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_3232)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3230) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3230) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3232) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3232)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3230) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_3230) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3232) (fg_km4 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3122)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3230) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_3230) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3232) (fg_km4 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3240)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3230) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3230) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3232) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3232)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3230) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3230) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3232) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3232)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3230) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3230) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3232) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3232)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3235) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3235) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3239) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3239)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3235) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3235) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3239) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3239)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3235) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3235) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3239) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3239)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3235) (fg_km1_d2 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3235) (fg_km1_d2 hn hn0_12 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3239) (fg_km1_d2 hn hn1_12 hr1_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3239)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3235) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_3235) (fg_km1_d2 hn hn0_13 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3239) (fg_km4 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3273)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3235) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_3235) (fg_km1_d2 hn hn0_14 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3239) (fg_km4 hn hn1_4 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3290)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2046) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2046) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3122) (fg_km3 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2046)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2046) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2046) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3240) (fg_km3 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2046)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2046) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2046) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3245) (fg_km3 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2046)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2046) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2046) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3273) (fg_km3 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2046)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2046) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2046) (fg_km2_d2 hn hn1_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3290) (fg_km3 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2046)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3122) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3122) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3240) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3122)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3122) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3122) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3245) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3122)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3122) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3122) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3273) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3122)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3122) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3122) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3290) (fg_km3 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3122)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3240) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3240) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3245) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3240)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3240) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3240) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3273) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3240)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3240) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3240) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3290) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3240)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3245) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3245) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3273) (fg_km4 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3273)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3245) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3245) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3290) (fg_km4 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3290)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3273) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3273) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3290) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3273)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_3292 : FcLB (evalCNF [[0, 6], [1, 9, 10], [4, 13, 14], [3, 10, 12, 14], [6, 9, 12, 13]]) 13 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3291

theorem s_K5_p_3293 : FcLB (evalCNF [[3, 10, 14], [1, 9, 10, 11], [4, 11, 13, 14]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3014

theorem s_K5_p_3294 : FcLB (evalCNF [[6], [3, 10, 14], [1, 9, 10, 11], [4, 11, 13, 14]]) 10 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3293

theorem s_K5_p_3295 : FcLB (evalCNF [[3, 10, 14], [6, 9, 13], [9, 10, 11], [4, 11, 13, 14]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2990

theorem s_K5_p_3296 : FcLB (evalCNF [[3, 10, 14], [6, 9, 13], [1, 9, 10, 11], [4, 11, 13, 14]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3295

theorem s_K5_p_3297 : FcLB (evalCNF [[9, 13], [3, 10, 14], [1, 9, 10, 11], [4, 11, 13, 14]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1078

theorem s_K5_p_3298 : FcLB (evalCNF [[0], [9, 13], [3, 10, 14], [1, 9, 10, 11], [4, 11, 13, 14]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3297

theorem s_K5_p_3299 : FcLB (evalCNF [[0, 6], [3, 10, 14], [6, 9, 13], [9, 10, 11], [4, 11, 13, 14]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3295

theorem s_K5_p_3300 : FcLB (evalCNF [[10, 14], [6, 9, 13], [1, 9, 10, 11], [4, 11, 13, 14]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2990

theorem s_K5_p_3301 : FcLB (evalCNF [[0, 6], [10, 14], [6, 9, 13], [1, 9, 10, 11], [4, 11, 13, 14]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3300

theorem s_K5_p_3302 : FcLB (evalCNF [[9, 11], [4, 11, 13], [6, 9, 13]]) 6 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_950

theorem s_K5_p_3303 : FcLB (evalCNF [[1, 9, 11], [4, 11, 13], [6, 9, 13]]) 7 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3302

theorem s_K5_p_3304 : FcLB (evalCNF [[0, 6], [1, 9, 11], [4, 11, 13], [6, 9, 13]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3303

theorem s_K5_p_3305 : FcLB (evalCNF [[0, 6], [1, 9, 11], [6, 9, 13], [4, 11, 13, 14]]) 9 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3304

theorem s_K5_p_3306 : FcLB (evalCNF [[0, 6], [6, 9, 13], [1, 9, 10, 11], [4, 11, 13, 14]]) 10 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3305

theorem s_K5_p_3307 : FcLB (evalCNF [[3, 10, 14], [6, 9, 13], [11, 13, 14], [1, 9, 10, 11]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3000

theorem s_K5_p_3308 : FcLB (evalCNF [[0, 6], [3, 10, 14], [6, 9, 13], [11, 13, 14], [1, 9, 10, 11]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3307

theorem s_K5_p_3309 : FcLB (evalCNF [[0, 6], [3, 14], [1, 9, 11], [6, 9, 13], [4, 11, 13, 14]]) 11 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3203

theorem s_K5_p_3310 : FcLB (evalCNF [[0, 6], [9, 10], [10, 14], [13, 14], [6, 9, 13]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_166 s_K5_p_3241

theorem s_K5_p_3311 : FcLB (evalCNF [[6], [9, 10], [13, 14]]) 4 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1040

theorem s_K5_p_3312 : FcLB (evalCNF [[0, 6], [9, 10], [13, 14], [6, 9, 13]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 10) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_K5_p_167 s_K5_p_3185 s_K5_p_3311 s_K5_p_3188 s_K5_p_3189

theorem s_K5_p_3313 : FcLB (evalCNF [[0, 6], [9, 10], [13, 14], [3, 10, 14], [6, 9, 13]]) 9 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_3310 s_K5_p_3312

theorem s_K5_p_3314 : FcLB (evalCNF [[0, 6], [9, 10], [3, 10, 14], [4, 13, 14], [6, 9, 13]]) 10 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3313

theorem s_K5_p_3315 : FcLB (evalCNF [[0, 6], [1, 9, 10], [3, 10, 14], [4, 13, 14], [6, 9, 13]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3314

theorem s_K5_p_3316 : FcLB (evalCNF [[6], [10, 14], [11, 14], [9, 10, 11]]) 6 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_78

theorem s_K5_p_3317 : FcLB (evalCNF [[6, 9], [10, 14], [11, 14], [9, 10, 11]]) 6 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_78

theorem s_K5_p_3318 : FcLB (evalCNF [[0, 6], [6, 9], [10, 14], [11, 14], [9, 10, 11]]) 8 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_3316 s_K5_p_3317

theorem s_K5_p_3319 : FcLB (evalCNF [[0, 6], [6, 9], [10, 14], [4, 11, 14], [9, 10, 11]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3318

theorem s_K5_p_3320 : FcLB (evalCNF [[0, 6], [6, 9], [3, 10, 14], [4, 11, 14], [9, 10, 11]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3319

theorem s_K5_p_3321 : FcLB (evalCNF [[0, 6], [6, 9], [3, 10, 14], [4, 11, 14], [1, 9, 10, 11]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3320

theorem s_K5_p_3322 : FcLB (evalCNF [[3, 10], [4, 11], [9, 10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_3323 : FcLB (evalCNF [[3, 10], [4, 11, 13], [9, 10, 11]]) 6 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3322

theorem s_K5_p_3324 : FcLB (evalCNF [[6], [3, 10], [4, 11, 13], [9, 10, 11]]) 7 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3323

theorem s_K5_p_3325 : FcLB (evalCNF [[4, 11, 13], [6, 9, 13], [9, 10, 11]]) 7 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_947

theorem s_K5_p_3326 : FcLB (evalCNF [[3, 10], [4, 11, 13], [6, 9, 13], [9, 10, 11]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3325

theorem s_K5_p_3327 : FcLB (evalCNF [[9, 13], [4, 11, 13], [9, 10, 11]]) 6 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_14

theorem s_K5_p_3328 : FcLB (evalCNF [[3, 10], [9, 13], [4, 11, 13], [9, 10, 11]]) 7 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3327

theorem s_K5_p_3329 : FcLB (evalCNF [[0], [3, 10], [9, 13], [4, 11, 13], [9, 10, 11]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3328

theorem s_K5_p_3330 : FcLB (evalCNF [[0, 6], [4, 11, 13], [6, 9, 13]]) 6 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3278

theorem s_K5_p_3331 : FcLB (evalCNF [[10], [0, 6], [4, 11, 13], [6, 9, 13]]) 7 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3330

theorem s_K5_p_3332 : FcLB (evalCNF [[0, 6], [4, 11, 13], [6, 9, 13], [9, 10, 11]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3325

theorem s_K5_p_3333 : FcLB (evalCNF [[0, 6], [9, 11], [4, 11, 13], [6, 9, 13]]) 7 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3302

theorem s_K5_p_3334 : FcLB (evalCNF [[3], [0, 6], [9, 11], [4, 11, 13], [6, 9, 13]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3333

theorem s_K5_p_3335 : FcLB (evalCNF [[3, 10], [11, 13], [6, 9, 13], [9, 10, 11]]) 7 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_947

theorem s_K5_p_3336 : FcLB (evalCNF [[0, 6], [3, 10], [11, 13], [6, 9, 13], [9, 10, 11]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3335

theorem s_K5_p_3337 : FcLB (evalCNF [[0, 6], [3, 10], [6, 9, 13], [9, 10, 11]]) 7 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_3338 : FcLB (evalCNF [[4, 13], [9, 10], [6, 9, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_3339 : FcLB (evalCNF [[0, 6], [9, 10], [6, 9, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_3340 : FcLB (evalCNF [[9], [4, 13]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1997

theorem s_K5_p_3341 : FcLB (evalCNF [[4, 13], [9, 10]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3340

theorem s_K5_p_3342 : FcLB (evalCNF [[6], [4, 13], [9, 10]]) 4 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3341

theorem s_K5_p_3343 : FcLB (evalCNF [[0, 6], [9, 10]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2146

theorem s_K5_p_3344 : FcLB (evalCNF [[13], [0, 6], [9, 10]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3343

theorem s_K5_p_3345 : FcLB (evalCNF [[6], [13], [9, 10]]) 3 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_47

theorem s_K5_p_3346 : FcLB (evalCNF [[0, 6], [4, 13], [9, 10], [6, 9, 13]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 4) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_K5_p_3338 s_K5_p_3339 s_K5_p_3342 s_K5_p_3344 s_K5_p_3345

theorem s_K5_p_3347 : FcLB (evalCNF [[0, 6], [3, 10], [4, 13], [9, 10], [6, 9, 13]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3346

theorem s_K5_p_3348 : FcLB (evalCNF [[4, 11], [6, 9], [9, 10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_3349 : FcLB (evalCNF [[3, 10], [6, 9], [9, 10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_3350 : FcLB (evalCNF [[6], [4, 11]]) 2 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2155

theorem s_K5_p_3351 : FcLB (evalCNF [[4, 11], [6, 9]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3350

theorem s_K5_p_3352 : FcLB (evalCNF [[10], [4, 11], [6, 9]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3351

theorem s_K5_p_3353 : FcLB (evalCNF [[3]]) 0 :=
  cnf_triv [[3]]

theorem s_K5_p_3354 : FcLB (evalCNF [[3, 10]]) 1 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3353

theorem s_K5_p_3355 : FcLB (evalCNF [[6], [3, 10]]) 2 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3354

theorem s_K5_p_3356 : FcLB (evalCNF [[3, 10], [6, 9]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3355

theorem s_K5_p_3357 : FcLB (evalCNF [[11], [3, 10], [6, 9]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3356

theorem s_K5_p_3358 : FcLB (evalCNF [[6]]) 0 :=
  cnf_triv [[6]]

theorem s_K5_p_3359 : FcLB (evalCNF [[6, 9]]) 1 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3358

theorem s_K5_p_3360 : FcLB (evalCNF [[11], [6, 9]]) 2 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3359

theorem s_K5_p_3361 : FcLB (evalCNF [[10], [11], [6, 9]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3360

theorem s_K5_p_3362 : FcLB (evalCNF [[3, 10], [4, 11], [6, 9], [9, 10, 11]]) 7 :=
  cnf_f1_pair_cc (v1 := 3) (v2 := 4) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_K5_p_3348 s_K5_p_3349 s_K5_p_3352 s_K5_p_3357 s_K5_p_3361

theorem s_K5_p_3363 : FcLB (evalCNF [[0, 6], [3, 10], [4, 11], [6, 9], [9, 10, 11]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3362

theorem s_K5_p_3364 : FcLB (evalCNF [[3, 10], [10, 11], [11, 13]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_3365 : FcLB (evalCNF [[6], [3, 10], [10, 11], [11, 13]]) 5 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3364

theorem s_K5_p_3366 : FcLB (evalCNF [[3, 10], [6, 13], [10, 11], [11, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_3367 : FcLB (evalCNF [[0, 6], [3, 10], [6, 13], [10, 11], [11, 13]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_3365 s_K5_p_3366

theorem s_K5_p_3368 : FcLB (evalCNF [[0, 6], [3, 10], [6, 13], [10, 11], [4, 11, 13]]) 8 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3367

theorem s_K5_p_3369 : FcLB (evalCNF [[0, 6], [3, 10], [4, 11, 13], [6, 9, 13], [9, 10, 11]]) 10 :=
  have hn : isNormCNF [[0, 6], [3, 10], [4, 11, 13], [6, 9, 13], [9, 10, 11]] = true := rfl
  have hr0_0 : restrictCNF [[0, 6], [3, 10], [4, 11, 13], [6, 9, 13], [9, 10, 11]] 0 false = [[6], [3, 10], [4, 11, 13], [9, 10, 11]] := rfl
  have hn0_0 : isNormCNF [[6], [3, 10], [4, 11, 13], [9, 10, 11]] = true := rfl
  have hr1_0 : restrictCNF [[0, 6], [3, 10], [4, 11, 13], [6, 9, 13], [9, 10, 11]] 0 true = [[3, 10], [4, 11, 13], [6, 9, 13], [9, 10, 11]] := rfl
  have hr0_3 : restrictCNF [[0, 6], [3, 10], [4, 11, 13], [6, 9, 13], [9, 10, 11]] 3 false = [[10], [0, 6], [4, 11, 13], [6, 9, 13]] := rfl
  have hn0_3 : isNormCNF [[10], [0, 6], [4, 11, 13], [6, 9, 13]] = true := rfl
  have hr1_3 : restrictCNF [[0, 6], [3, 10], [4, 11, 13], [6, 9, 13], [9, 10, 11]] 3 true = [[0, 6], [4, 11, 13], [6, 9, 13], [9, 10, 11]] := rfl
  have hn1_3 : isNormCNF [[0, 6], [4, 11, 13], [6, 9, 13], [9, 10, 11]] = true := rfl
  have hr0_4 : restrictCNF [[0, 6], [3, 10], [4, 11, 13], [6, 9, 13], [9, 10, 11]] 4 false = [[0, 6], [3, 10], [11, 13], [6, 9, 13], [9, 10, 11]] := rfl
  have hn0_4 : isNormCNF [[0, 6], [3, 10], [11, 13], [6, 9, 13], [9, 10, 11]] = true := rfl
  have hr1_4 : restrictCNF [[0, 6], [3, 10], [4, 11, 13], [6, 9, 13], [9, 10, 11]] 4 true = [[0, 6], [3, 10], [6, 9, 13], [9, 10, 11]] := rfl
  have hn1_4 : isNormCNF [[0, 6], [3, 10], [6, 9, 13], [9, 10, 11]] = true := rfl
  have hr0_6 : restrictCNF [[0, 6], [3, 10], [4, 11, 13], [6, 9, 13], [9, 10, 11]] 6 false = [[0], [3, 10], [9, 13], [4, 11, 13], [9, 10, 11]] := rfl
  have hn0_6 : isNormCNF [[0], [3, 10], [9, 13], [4, 11, 13], [9, 10, 11]] = true := rfl
  have hr1_6 : restrictCNF [[0, 6], [3, 10], [4, 11, 13], [6, 9, 13], [9, 10, 11]] 6 true = [[3, 10], [4, 11, 13], [9, 10, 11]] := rfl
  have hn1_6 : isNormCNF [[3, 10], [4, 11, 13], [9, 10, 11]] = true := rfl
  have hr0_9 : restrictCNF [[0, 6], [3, 10], [4, 11, 13], [6, 9, 13], [9, 10, 11]] 9 false = [[0, 6], [3, 10], [6, 13], [10, 11], [4, 11, 13]] := rfl
  have hn0_9 : isNormCNF [[0, 6], [3, 10], [6, 13], [10, 11], [4, 11, 13]] = true := rfl
  have hr1_9 : restrictCNF [[0, 6], [3, 10], [4, 11, 13], [6, 9, 13], [9, 10, 11]] 9 true = [[0, 6], [3, 10], [4, 11, 13]] := rfl
  have hn1_9 : isNormCNF [[0, 6], [3, 10], [4, 11, 13]] = true := rfl
  have hr0_10 : restrictCNF [[0, 6], [3, 10], [4, 11, 13], [6, 9, 13], [9, 10, 11]] 10 false = [[3], [0, 6], [9, 11], [4, 11, 13], [6, 9, 13]] := rfl
  have hn0_10 : isNormCNF [[3], [0, 6], [9, 11], [4, 11, 13], [6, 9, 13]] = true := rfl
  have hr1_10 : restrictCNF [[0, 6], [3, 10], [4, 11, 13], [6, 9, 13], [9, 10, 11]] 10 true = [[0, 6], [4, 11, 13], [6, 9, 13]] := rfl
  have hn1_10 : isNormCNF [[0, 6], [4, 11, 13], [6, 9, 13]] = true := rfl
  have hr0_11 : restrictCNF [[0, 6], [3, 10], [4, 11, 13], [6, 9, 13], [9, 10, 11]] 11 false = [[0, 6], [3, 10], [4, 13], [9, 10], [6, 9, 13]] := rfl
  have hn0_11 : isNormCNF [[0, 6], [3, 10], [4, 13], [9, 10], [6, 9, 13]] = true := rfl
  have hr1_11 : restrictCNF [[0, 6], [3, 10], [4, 11, 13], [6, 9, 13], [9, 10, 11]] 11 true = [[0, 6], [3, 10], [6, 9, 13]] := rfl
  have hn1_11 : isNormCNF [[0, 6], [3, 10], [6, 9, 13]] = true := rfl
  have hr0_13 : restrictCNF [[0, 6], [3, 10], [4, 11, 13], [6, 9, 13], [9, 10, 11]] 13 false = [[0, 6], [3, 10], [4, 11], [6, 9], [9, 10, 11]] := rfl
  have hn0_13 : isNormCNF [[0, 6], [3, 10], [4, 11], [6, 9], [9, 10, 11]] = true := rfl
  have hr1_13 : restrictCNF [[0, 6], [3, 10], [4, 11, 13], [6, 9, 13], [9, 10, 11]] 13 true = [[0, 6], [3, 10], [9, 10, 11]] := rfl
  have hn1_13 : isNormCNF [[0, 6], [3, 10], [9, 10, 11]] = true := rfl
  cnf_first_gate (vs := [0, 3, 4, 6, 9, 10, 11, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_3324) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_3324) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_3326) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_3326)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_3324) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_3324) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_3326) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_3326)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3324) (fg_km4 hn hn0_0 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3329) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3326) (fg_km1_d1 hn hr1_0 rfl (le_of_ble rfl) s_K5_p_3326)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3324) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3324) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3326) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3326)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3324) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3324) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3326) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3326)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3324) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3324) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3326) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3326)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3324) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3324) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3326) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3326)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_3331) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_3331) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_3332) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_3332)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3331) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3331) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3332) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3332)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3331) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3331) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3332) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3332)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3331) (fg_km4 hn hn0_3 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3334) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3332) (fg_km1_d1 hn hr1_3 rfl (le_of_ble rfl) s_K5_p_3332)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3331) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3331) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3332) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3332)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3331) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3331) (fg_km1_d2 hn hn0_13 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3332) (fg_km1_d2 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3332)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3336) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3336) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3337) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3337)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3336) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3336) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3337) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3337)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3336) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3336) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3337) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3337)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3336) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_3336) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3337) (fg_km4 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3347)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3336) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_3336) (fg_km1_d2 hn hn0_13 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3337) (fg_km4 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3363)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3329) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3329) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3368) (fg_km3 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3329)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3329) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3329) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3334) (fg_km3 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3329)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3329) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3329) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3347) (fg_km3 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3329)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3329) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3329) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3363) (fg_km3 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3329)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3368) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3368) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3334) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3368)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3368) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3368) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3347) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3368)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3368) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3368) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3363) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3368)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3334) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3334) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3347) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3334)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3334) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3334) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3363) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3334)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3347) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3347) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3363) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3347)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_3370 : FcLB (evalCNF [[0, 6], [3, 10], [4, 11, 13], [6, 9, 13], [1, 9, 10, 11]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3369

set_option maxHeartbeats 4000000 in
theorem s_K5_p_3371 : FcLB (evalCNF [[0, 6], [3, 10, 14], [6, 9, 13], [1, 9, 10, 11], [4, 11, 13, 14]]) 13 :=
  have hn : isNormCNF [[0, 6], [3, 10, 14], [6, 9, 13], [1, 9, 10, 11], [4, 11, 13, 14]] = true := rfl
  have hr0_0 : restrictCNF [[0, 6], [3, 10, 14], [6, 9, 13], [1, 9, 10, 11], [4, 11, 13, 14]] 0 false = [[6], [3, 10, 14], [1, 9, 10, 11], [4, 11, 13, 14]] := rfl
  have hn0_0 : isNormCNF [[6], [3, 10, 14], [1, 9, 10, 11], [4, 11, 13, 14]] = true := rfl
  have hr1_0 : restrictCNF [[0, 6], [3, 10, 14], [6, 9, 13], [1, 9, 10, 11], [4, 11, 13, 14]] 0 true = [[3, 10, 14], [6, 9, 13], [1, 9, 10, 11], [4, 11, 13, 14]] := rfl
  have hr0_1 : restrictCNF [[0, 6], [3, 10, 14], [6, 9, 13], [1, 9, 10, 11], [4, 11, 13, 14]] 1 false = [[0, 6], [3, 10, 14], [6, 9, 13], [9, 10, 11], [4, 11, 13, 14]] := rfl
  have hn0_1 : isNormCNF [[0, 6], [3, 10, 14], [6, 9, 13], [9, 10, 11], [4, 11, 13, 14]] = true := rfl
  have hr1_1 : restrictCNF [[0, 6], [3, 10, 14], [6, 9, 13], [1, 9, 10, 11], [4, 11, 13, 14]] 1 true = [[0, 6], [3, 10, 14], [6, 9, 13], [4, 11, 13, 14]] := rfl
  have hn1_1 : isNormCNF [[0, 6], [3, 10, 14], [6, 9, 13], [4, 11, 13, 14]] = true := rfl
  have hr0_3 : restrictCNF [[0, 6], [3, 10, 14], [6, 9, 13], [1, 9, 10, 11], [4, 11, 13, 14]] 3 false = [[0, 6], [10, 14], [6, 9, 13], [1, 9, 10, 11], [4, 11, 13, 14]] := rfl
  have hn0_3 : isNormCNF [[0, 6], [10, 14], [6, 9, 13], [1, 9, 10, 11], [4, 11, 13, 14]] = true := rfl
  have hr1_3 : restrictCNF [[0, 6], [3, 10, 14], [6, 9, 13], [1, 9, 10, 11], [4, 11, 13, 14]] 3 true = [[0, 6], [6, 9, 13], [1, 9, 10, 11], [4, 11, 13, 14]] := rfl
  have hn1_3 : isNormCNF [[0, 6], [6, 9, 13], [1, 9, 10, 11], [4, 11, 13, 14]] = true := rfl
  have hr0_4 : restrictCNF [[0, 6], [3, 10, 14], [6, 9, 13], [1, 9, 10, 11], [4, 11, 13, 14]] 4 false = [[0, 6], [3, 10, 14], [6, 9, 13], [11, 13, 14], [1, 9, 10, 11]] := rfl
  have hn0_4 : isNormCNF [[0, 6], [3, 10, 14], [6, 9, 13], [11, 13, 14], [1, 9, 10, 11]] = true := rfl
  have hr1_4 : restrictCNF [[0, 6], [3, 10, 14], [6, 9, 13], [1, 9, 10, 11], [4, 11, 13, 14]] 4 true = [[0, 6], [3, 10, 14], [6, 9, 13], [1, 9, 10, 11]] := rfl
  have hn1_4 : isNormCNF [[0, 6], [3, 10, 14], [6, 9, 13], [1, 9, 10, 11]] = true := rfl
  have hr0_6 : restrictCNF [[0, 6], [3, 10, 14], [6, 9, 13], [1, 9, 10, 11], [4, 11, 13, 14]] 6 false = [[0], [9, 13], [3, 10, 14], [1, 9, 10, 11], [4, 11, 13, 14]] := rfl
  have hn0_6 : isNormCNF [[0], [9, 13], [3, 10, 14], [1, 9, 10, 11], [4, 11, 13, 14]] = true := rfl
  have hr1_6 : restrictCNF [[0, 6], [3, 10, 14], [6, 9, 13], [1, 9, 10, 11], [4, 11, 13, 14]] 6 true = [[3, 10, 14], [1, 9, 10, 11], [4, 11, 13, 14]] := rfl
  have hn1_6 : isNormCNF [[3, 10, 14], [1, 9, 10, 11], [4, 11, 13, 14]] = true := rfl
  have hr0_9 : restrictCNF [[0, 6], [3, 10, 14], [6, 9, 13], [1, 9, 10, 11], [4, 11, 13, 14]] 9 false = [[0, 6], [6, 13], [1, 10, 11], [3, 10, 14], [4, 11, 13, 14]] := rfl
  have hn0_9 : isNormCNF [[0, 6], [6, 13], [1, 10, 11], [3, 10, 14], [4, 11, 13, 14]] = true := rfl
  have hr1_9 : restrictCNF [[0, 6], [3, 10, 14], [6, 9, 13], [1, 9, 10, 11], [4, 11, 13, 14]] 9 true = [[0, 6], [3, 10, 14], [4, 11, 13, 14]] := rfl
  have hn1_9 : isNormCNF [[0, 6], [3, 10, 14], [4, 11, 13, 14]] = true := rfl
  have hr0_10 : restrictCNF [[0, 6], [3, 10, 14], [6, 9, 13], [1, 9, 10, 11], [4, 11, 13, 14]] 10 false = [[0, 6], [3, 14], [1, 9, 11], [6, 9, 13], [4, 11, 13, 14]] := rfl
  have hn0_10 : isNormCNF [[0, 6], [3, 14], [1, 9, 11], [6, 9, 13], [4, 11, 13, 14]] = true := rfl
  have hr1_10 : restrictCNF [[0, 6], [3, 10, 14], [6, 9, 13], [1, 9, 10, 11], [4, 11, 13, 14]] 10 true = [[0, 6], [6, 9, 13], [4, 11, 13, 14]] := rfl
  have hn1_10 : isNormCNF [[0, 6], [6, 9, 13], [4, 11, 13, 14]] = true := rfl
  have hr0_11 : restrictCNF [[0, 6], [3, 10, 14], [6, 9, 13], [1, 9, 10, 11], [4, 11, 13, 14]] 11 false = [[0, 6], [1, 9, 10], [3, 10, 14], [4, 13, 14], [6, 9, 13]] := rfl
  have hn0_11 : isNormCNF [[0, 6], [1, 9, 10], [3, 10, 14], [4, 13, 14], [6, 9, 13]] = true := rfl
  have hr1_11 : restrictCNF [[0, 6], [3, 10, 14], [6, 9, 13], [1, 9, 10, 11], [4, 11, 13, 14]] 11 true = [[0, 6], [3, 10, 14], [6, 9, 13]] := rfl
  have hn1_11 : isNormCNF [[0, 6], [3, 10, 14], [6, 9, 13]] = true := rfl
  have hr0_13 : restrictCNF [[0, 6], [3, 10, 14], [6, 9, 13], [1, 9, 10, 11], [4, 11, 13, 14]] 13 false = [[0, 6], [6, 9], [3, 10, 14], [4, 11, 14], [1, 9, 10, 11]] := rfl
  have hn0_13 : isNormCNF [[0, 6], [6, 9], [3, 10, 14], [4, 11, 14], [1, 9, 10, 11]] = true := rfl
  have hr1_13 : restrictCNF [[0, 6], [3, 10, 14], [6, 9, 13], [1, 9, 10, 11], [4, 11, 13, 14]] 13 true = [[0, 6], [3, 10, 14], [1, 9, 10, 11]] := rfl
  have hn1_13 : isNormCNF [[0, 6], [3, 10, 14], [1, 9, 10, 11]] = true := rfl
  have hr0_14 : restrictCNF [[0, 6], [3, 10, 14], [6, 9, 13], [1, 9, 10, 11], [4, 11, 13, 14]] 14 false = [[0, 6], [3, 10], [4, 11, 13], [6, 9, 13], [1, 9, 10, 11]] := rfl
  have hn0_14 : isNormCNF [[0, 6], [3, 10], [4, 11, 13], [6, 9, 13], [1, 9, 10, 11]] = true := rfl
  have hr1_14 : restrictCNF [[0, 6], [3, 10, 14], [6, 9, 13], [1, 9, 10, 11], [4, 11, 13, 14]] 14 true = [[0, 6], [6, 9, 13], [1, 9, 10, 11]] := rfl
  have hn1_14 : isNormCNF [[0, 6], [6, 9, 13], [1, 9, 10, 11]] = true := rfl
  cnf_first_gate (vs := [0, 1, 3, 4, 6, 9, 10, 11, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_3294) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_3294) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_3296) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_3296)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_3294) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_3294) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_3296) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_3296)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_3294) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_3294) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_3296) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_3296)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3294) (fg_km4 hn hn0_0 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3298) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3296) (fg_km1_d1 hn hr1_0 rfl (le_of_ble rfl) s_K5_p_3296)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3294) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3294) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3296) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3296)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3294) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3294) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3296) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3296)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3294) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3294) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3296) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3296)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3294) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3294) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3296) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3296)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3294) (fg_km1_d2 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3294) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3296) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3296)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_3299) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_3299) (fg_km2_d2 hn hn1_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_3301) (fg_km2_d2 hn hn1_1 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_3306)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_3299) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_3299) (fg_km2_d2 hn hn1_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_3308) (fg_km3 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_3299)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3299) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3299) (fg_km2_d2 hn hn1_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3298) (fg_km3 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3299)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3299) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_3299) (fg_km2_d2 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3132) (fg_km4 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3132)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3299) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_3299) (fg_km2_d2 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3309) (fg_km4 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3309)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3299) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_3299) (fg_km2_d2 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3315) (fg_km4 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3315)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3299) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3299) (fg_km2_d2 hn hn1_1 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3321) (fg_km3 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3299)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3299) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3299) (fg_km2_d2 hn hn1_1 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3370) (fg_km3 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3299)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_3301) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_3301) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_3306) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_3306)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3301) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3301) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3306) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3306)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3301) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3301) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3306) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3306)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3301) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_3301) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3306) (fg_km4 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3309)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3301) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3301) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3306) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3306)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3301) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3301) (fg_km1_d2 hn hn0_13 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3306) (fg_km1_d2 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3306)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3301) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_3301) (fg_km1_d2 hn hn0_14 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3306) (fg_km4 hn hn1_3 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3370)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3308) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3308) (fg_km2_d2 hn hn1_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3298) (fg_km3 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3308)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3308) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3308) (fg_km2_d2 hn hn1_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3132) (fg_km3 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3308)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3308) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3308) (fg_km2_d2 hn hn1_4 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3309) (fg_km3 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3308)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3308) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_3308) (fg_km2_d2 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3315) (fg_km4 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3315)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3308) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_3308) (fg_km2_d2 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3321) (fg_km4 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3321)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3308) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_3308) (fg_km2_d2 hn hn1_4 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3370) (fg_km4 hn hn1_4 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3370)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3298) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3298) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3132) (fg_km3 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3298)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3298) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3298) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3309) (fg_km3 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3298)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3298) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3298) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3315) (fg_km3 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3298)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3298) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3298) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3321) (fg_km3 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3298)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3298) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3298) (fg_km2_d2 hn hn1_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3370) (fg_km3 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3298)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3132) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3132) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3309) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3132)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3132) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3132) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3315) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3132)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3132) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3132) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3321) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3132)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3132) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3132) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3370) (fg_km3 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3132)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3309) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3309) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3315) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3309)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3309) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3309) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3321) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3309)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3309) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3309) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3370) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3309)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3315) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3315) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3321) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3315)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3315) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3315) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3370) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3315)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3321) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3321) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3370) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3321)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_3372 : FcLB (evalCNF [[1, 10, 11], [4, 11, 14], [3, 10, 12, 14]]) 8 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3013

theorem s_K5_p_3373 : FcLB (evalCNF [[4, 11, 14], [1, 9, 10, 11], [3, 10, 12, 14]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3372

theorem s_K5_p_3374 : FcLB (evalCNF [[6], [4, 11, 14], [1, 9, 10, 11], [3, 10, 12, 14]]) 10 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3373

theorem s_K5_p_3375 : FcLB (evalCNF [[4, 11, 14], [6, 9, 12], [9, 10, 11], [3, 10, 12, 14]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2987

theorem s_K5_p_3376 : FcLB (evalCNF [[4, 11, 14], [6, 9, 12], [1, 9, 10, 11], [3, 10, 12, 14]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3375

theorem s_K5_p_3377 : FcLB (evalCNF [[9, 12], [4, 11, 14], [1, 9, 10, 11], [3, 10, 12, 14]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1087

theorem s_K5_p_3378 : FcLB (evalCNF [[0], [9, 12], [4, 11, 14], [1, 9, 10, 11], [3, 10, 12, 14]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3377

theorem s_K5_p_3379 : FcLB (evalCNF [[0, 6], [4, 11, 14], [6, 9, 12], [9, 10, 11], [3, 10, 12, 14]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3375

theorem s_K5_p_3380 : FcLB (evalCNF [[4, 11, 14], [6, 9, 12], [10, 12, 14], [1, 9, 10, 11]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2987

theorem s_K5_p_3381 : FcLB (evalCNF [[0, 6], [4, 11, 14], [6, 9, 12], [10, 12, 14], [1, 9, 10, 11]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3380

theorem s_K5_p_3382 : FcLB (evalCNF [[11, 14], [6, 9, 12], [1, 9, 10, 11], [3, 10, 12, 14]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3003

theorem s_K5_p_3383 : FcLB (evalCNF [[0, 6], [11, 14], [6, 9, 12], [1, 9, 10, 11], [3, 10, 12, 14]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3382

theorem s_K5_p_3384 : FcLB (evalCNF [[9, 10], [3, 10, 12], [6, 9, 12]]) 6 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_932

theorem s_K5_p_3385 : FcLB (evalCNF [[1, 9, 10], [3, 10, 12], [6, 9, 12]]) 7 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3384

theorem s_K5_p_3386 : FcLB (evalCNF [[0, 6], [1, 9, 10], [3, 10, 12], [6, 9, 12]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3385

theorem s_K5_p_3387 : FcLB (evalCNF [[0, 6], [1, 9, 10], [6, 9, 12], [3, 10, 12, 14]]) 9 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3386

theorem s_K5_p_3388 : FcLB (evalCNF [[0, 6], [6, 9, 12], [1, 9, 10, 11], [3, 10, 12, 14]]) 10 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3387

theorem s_K5_p_3389 : FcLB (evalCNF [[0, 6], [9, 11], [11, 14], [12, 14], [6, 9, 12]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_846 s_K5_p_3204

theorem s_K5_p_3390 : FcLB (evalCNF [[6], [9, 11], [12, 14]]) 4 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1033

theorem s_K5_p_3391 : FcLB (evalCNF [[0, 6], [9, 11], [12, 14], [6, 9, 12]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 11) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_K5_p_847 s_K5_p_3255 s_K5_p_3390 s_K5_p_3258 s_K5_p_3259

theorem s_K5_p_3392 : FcLB (evalCNF [[0, 6], [9, 11], [12, 14], [4, 11, 14], [6, 9, 12]]) 9 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_3389 s_K5_p_3391

theorem s_K5_p_3393 : FcLB (evalCNF [[0, 6], [9, 11], [3, 12, 14], [4, 11, 14], [6, 9, 12]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3392

theorem s_K5_p_3394 : FcLB (evalCNF [[0, 6], [1, 9, 11], [3, 12, 14], [4, 11, 14], [6, 9, 12]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3393

theorem s_K5_p_3395 : FcLB (evalCNF [[0, 6], [4, 14], [1, 9, 10], [6, 9, 12], [3, 10, 12, 14]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3273

theorem s_K5_p_3396 : FcLB (evalCNF [[4, 11], [3, 10, 12], [9, 10, 11]]) 6 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3322

theorem s_K5_p_3397 : FcLB (evalCNF [[6], [4, 11], [3, 10, 12], [9, 10, 11]]) 7 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3396

theorem s_K5_p_3398 : FcLB (evalCNF [[4, 11], [10, 12], [6, 9, 12], [9, 10, 11]]) 7 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_928

theorem s_K5_p_3399 : FcLB (evalCNF [[4, 11], [3, 10, 12], [6, 9, 12], [9, 10, 11]]) 8 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3398

theorem s_K5_p_3400 : FcLB (evalCNF [[4, 11], [9, 12], [3, 10, 12], [9, 10, 11]]) 7 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2199

theorem s_K5_p_3401 : FcLB (evalCNF [[0], [4, 11], [9, 12], [3, 10, 12], [9, 10, 11]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3400

theorem s_K5_p_3402 : FcLB (evalCNF [[0, 6], [4, 11], [10, 12], [6, 9, 12], [9, 10, 11]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3398

theorem s_K5_p_3403 : FcLB (evalCNF [[0, 6], [4, 11], [6, 9, 12], [9, 10, 11]]) 7 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_3404 : FcLB (evalCNF [[3, 12], [9, 11], [6, 9, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_3405 : FcLB (evalCNF [[0, 6], [9, 11], [6, 9, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_3406 : FcLB (evalCNF [[9], [3, 12]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3221

theorem s_K5_p_3407 : FcLB (evalCNF [[3, 12], [9, 11]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3406

theorem s_K5_p_3408 : FcLB (evalCNF [[6], [3, 12], [9, 11]]) 4 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3407

theorem s_K5_p_3409 : FcLB (evalCNF [[0, 6], [9, 11]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1663

theorem s_K5_p_3410 : FcLB (evalCNF [[12], [0, 6], [9, 11]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3409

theorem s_K5_p_3411 : FcLB (evalCNF [[6], [12], [9, 11]]) 3 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_248

theorem s_K5_p_3412 : FcLB (evalCNF [[0, 6], [3, 12], [9, 11], [6, 9, 12]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 3) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_K5_p_3404 s_K5_p_3405 s_K5_p_3408 s_K5_p_3410 s_K5_p_3411

theorem s_K5_p_3413 : FcLB (evalCNF [[0, 6], [3, 12], [4, 11], [9, 11], [6, 9, 12]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3412

theorem s_K5_p_3414 : FcLB (evalCNF [[0, 6], [3, 10, 12], [6, 9, 12]]) 6 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3213

theorem s_K5_p_3415 : FcLB (evalCNF [[11], [0, 6], [3, 10, 12], [6, 9, 12]]) 7 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3414

theorem s_K5_p_3416 : FcLB (evalCNF [[3, 10, 12], [6, 9, 12], [9, 10, 11]]) 7 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_928

theorem s_K5_p_3417 : FcLB (evalCNF [[0, 6], [3, 10, 12], [6, 9, 12], [9, 10, 11]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3416

theorem s_K5_p_3418 : FcLB (evalCNF [[0, 6], [9, 10], [3, 10, 12], [6, 9, 12]]) 7 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3384

theorem s_K5_p_3419 : FcLB (evalCNF [[4], [0, 6], [9, 10], [3, 10, 12], [6, 9, 12]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3418

theorem s_K5_p_3420 : FcLB (evalCNF [[4, 11], [10, 11], [10, 12]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_3421 : FcLB (evalCNF [[6], [4, 11], [10, 11], [10, 12]]) 5 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3420

theorem s_K5_p_3422 : FcLB (evalCNF [[4, 11], [6, 12], [10, 11], [10, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_3423 : FcLB (evalCNF [[0, 6], [4, 11], [6, 12], [10, 11], [10, 12]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_3421 s_K5_p_3422

theorem s_K5_p_3424 : FcLB (evalCNF [[0, 6], [4, 11], [6, 12], [10, 11], [3, 10, 12]]) 8 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3423

theorem s_K5_p_3425 : FcLB (evalCNF [[0, 6], [4, 11], [3, 10, 12], [6, 9, 12], [9, 10, 11]]) 10 :=
  have hn : isNormCNF [[0, 6], [4, 11], [3, 10, 12], [6, 9, 12], [9, 10, 11]] = true := rfl
  have hr0_0 : restrictCNF [[0, 6], [4, 11], [3, 10, 12], [6, 9, 12], [9, 10, 11]] 0 false = [[6], [4, 11], [3, 10, 12], [9, 10, 11]] := rfl
  have hn0_0 : isNormCNF [[6], [4, 11], [3, 10, 12], [9, 10, 11]] = true := rfl
  have hr1_0 : restrictCNF [[0, 6], [4, 11], [3, 10, 12], [6, 9, 12], [9, 10, 11]] 0 true = [[4, 11], [3, 10, 12], [6, 9, 12], [9, 10, 11]] := rfl
  have hr0_3 : restrictCNF [[0, 6], [4, 11], [3, 10, 12], [6, 9, 12], [9, 10, 11]] 3 false = [[0, 6], [4, 11], [10, 12], [6, 9, 12], [9, 10, 11]] := rfl
  have hn0_3 : isNormCNF [[0, 6], [4, 11], [10, 12], [6, 9, 12], [9, 10, 11]] = true := rfl
  have hr1_3 : restrictCNF [[0, 6], [4, 11], [3, 10, 12], [6, 9, 12], [9, 10, 11]] 3 true = [[0, 6], [4, 11], [6, 9, 12], [9, 10, 11]] := rfl
  have hn1_3 : isNormCNF [[0, 6], [4, 11], [6, 9, 12], [9, 10, 11]] = true := rfl
  have hr0_4 : restrictCNF [[0, 6], [4, 11], [3, 10, 12], [6, 9, 12], [9, 10, 11]] 4 false = [[11], [0, 6], [3, 10, 12], [6, 9, 12]] := rfl
  have hn0_4 : isNormCNF [[11], [0, 6], [3, 10, 12], [6, 9, 12]] = true := rfl
  have hr1_4 : restrictCNF [[0, 6], [4, 11], [3, 10, 12], [6, 9, 12], [9, 10, 11]] 4 true = [[0, 6], [3, 10, 12], [6, 9, 12], [9, 10, 11]] := rfl
  have hn1_4 : isNormCNF [[0, 6], [3, 10, 12], [6, 9, 12], [9, 10, 11]] = true := rfl
  have hr0_6 : restrictCNF [[0, 6], [4, 11], [3, 10, 12], [6, 9, 12], [9, 10, 11]] 6 false = [[0], [4, 11], [9, 12], [3, 10, 12], [9, 10, 11]] := rfl
  have hn0_6 : isNormCNF [[0], [4, 11], [9, 12], [3, 10, 12], [9, 10, 11]] = true := rfl
  have hr1_6 : restrictCNF [[0, 6], [4, 11], [3, 10, 12], [6, 9, 12], [9, 10, 11]] 6 true = [[4, 11], [3, 10, 12], [9, 10, 11]] := rfl
  have hn1_6 : isNormCNF [[4, 11], [3, 10, 12], [9, 10, 11]] = true := rfl
  have hr0_9 : restrictCNF [[0, 6], [4, 11], [3, 10, 12], [6, 9, 12], [9, 10, 11]] 9 false = [[0, 6], [4, 11], [6, 12], [10, 11], [3, 10, 12]] := rfl
  have hn0_9 : isNormCNF [[0, 6], [4, 11], [6, 12], [10, 11], [3, 10, 12]] = true := rfl
  have hr1_9 : restrictCNF [[0, 6], [4, 11], [3, 10, 12], [6, 9, 12], [9, 10, 11]] 9 true = [[0, 6], [4, 11], [3, 10, 12]] := rfl
  have hn1_9 : isNormCNF [[0, 6], [4, 11], [3, 10, 12]] = true := rfl
  have hr0_10 : restrictCNF [[0, 6], [4, 11], [3, 10, 12], [6, 9, 12], [9, 10, 11]] 10 false = [[0, 6], [3, 12], [4, 11], [9, 11], [6, 9, 12]] := rfl
  have hn0_10 : isNormCNF [[0, 6], [3, 12], [4, 11], [9, 11], [6, 9, 12]] = true := rfl
  have hr1_10 : restrictCNF [[0, 6], [4, 11], [3, 10, 12], [6, 9, 12], [9, 10, 11]] 10 true = [[0, 6], [4, 11], [6, 9, 12]] := rfl
  have hn1_10 : isNormCNF [[0, 6], [4, 11], [6, 9, 12]] = true := rfl
  have hr0_11 : restrictCNF [[0, 6], [4, 11], [3, 10, 12], [6, 9, 12], [9, 10, 11]] 11 false = [[4], [0, 6], [9, 10], [3, 10, 12], [6, 9, 12]] := rfl
  have hn0_11 : isNormCNF [[4], [0, 6], [9, 10], [3, 10, 12], [6, 9, 12]] = true := rfl
  have hr1_11 : restrictCNF [[0, 6], [4, 11], [3, 10, 12], [6, 9, 12], [9, 10, 11]] 11 true = [[0, 6], [3, 10, 12], [6, 9, 12]] := rfl
  have hn1_11 : isNormCNF [[0, 6], [3, 10, 12], [6, 9, 12]] = true := rfl
  have hr0_12 : restrictCNF [[0, 6], [4, 11], [3, 10, 12], [6, 9, 12], [9, 10, 11]] 12 false = [[0, 6], [3, 10], [4, 11], [6, 9], [9, 10, 11]] := rfl
  have hn0_12 : isNormCNF [[0, 6], [3, 10], [4, 11], [6, 9], [9, 10, 11]] = true := rfl
  have hr1_12 : restrictCNF [[0, 6], [4, 11], [3, 10, 12], [6, 9, 12], [9, 10, 11]] 12 true = [[0, 6], [4, 11], [9, 10, 11]] := rfl
  have hn1_12 : isNormCNF [[0, 6], [4, 11], [9, 10, 11]] = true := rfl
  cnf_first_gate (vs := [0, 3, 4, 6, 9, 10, 11, 12]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_3397) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_3397) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_3399) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_3399)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_3397) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_3397) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_3399) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_3399)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3397) (fg_km4 hn hn0_0 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3401) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3399) (fg_km1_d1 hn hr1_0 rfl (le_of_ble rfl) s_K5_p_3399)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3397) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3397) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3399) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3399)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3397) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3397) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3399) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3399)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3397) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3397) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3399) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3399)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3397) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3397) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3399) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3399)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_3402) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_3402) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_3403) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_3403)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3402) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3402) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3403) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3403)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3402) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3402) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3403) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3403)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3402) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_3402) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3403) (fg_km4 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3413)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3402) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3402) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3403) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3403)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3402) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_3402) (fg_km1_d2 hn hn0_12 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3403) (fg_km4 hn hn1_3 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3363)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3415) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3415) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3417) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3417)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3415) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3415) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3417) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3417)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3415) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3415) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3417) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3417)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3415) (fg_km4 hn hn0_4 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3419) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3417) (fg_km1_d1 hn hr1_4 rfl (le_of_ble rfl) s_K5_p_3417)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3415) (fg_km1_d2 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3415) (fg_km1_d2 hn hn0_12 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3417) (fg_km1_d2 hn hn1_12 hr1_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3417)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3401) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3401) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3424) (fg_km3 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3401)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3401) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3401) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3413) (fg_km3 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3401)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3401) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3401) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3419) (fg_km3 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3401)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3401) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3401) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3363) (fg_km3 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3401)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3424) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3424) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3413) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3424)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3424) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3424) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3419) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3424)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3424) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3424) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3363) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3424)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3413) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3413) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3419) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3413)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3413) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3413) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3363) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3413)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3419) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3419) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3363) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3419)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_3426 : FcLB (evalCNF [[0, 6], [4, 11], [3, 10, 12], [6, 9, 12], [1, 9, 10, 11]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3425

set_option maxHeartbeats 4000000 in
theorem s_K5_p_3427 : FcLB (evalCNF [[0, 6], [4, 11, 14], [6, 9, 12], [1, 9, 10, 11], [3, 10, 12, 14]]) 13 :=
  have hn : isNormCNF [[0, 6], [4, 11, 14], [6, 9, 12], [1, 9, 10, 11], [3, 10, 12, 14]] = true := rfl
  have hr0_0 : restrictCNF [[0, 6], [4, 11, 14], [6, 9, 12], [1, 9, 10, 11], [3, 10, 12, 14]] 0 false = [[6], [4, 11, 14], [1, 9, 10, 11], [3, 10, 12, 14]] := rfl
  have hn0_0 : isNormCNF [[6], [4, 11, 14], [1, 9, 10, 11], [3, 10, 12, 14]] = true := rfl
  have hr1_0 : restrictCNF [[0, 6], [4, 11, 14], [6, 9, 12], [1, 9, 10, 11], [3, 10, 12, 14]] 0 true = [[4, 11, 14], [6, 9, 12], [1, 9, 10, 11], [3, 10, 12, 14]] := rfl
  have hr0_1 : restrictCNF [[0, 6], [4, 11, 14], [6, 9, 12], [1, 9, 10, 11], [3, 10, 12, 14]] 1 false = [[0, 6], [4, 11, 14], [6, 9, 12], [9, 10, 11], [3, 10, 12, 14]] := rfl
  have hn0_1 : isNormCNF [[0, 6], [4, 11, 14], [6, 9, 12], [9, 10, 11], [3, 10, 12, 14]] = true := rfl
  have hr1_1 : restrictCNF [[0, 6], [4, 11, 14], [6, 9, 12], [1, 9, 10, 11], [3, 10, 12, 14]] 1 true = [[0, 6], [4, 11, 14], [6, 9, 12], [3, 10, 12, 14]] := rfl
  have hn1_1 : isNormCNF [[0, 6], [4, 11, 14], [6, 9, 12], [3, 10, 12, 14]] = true := rfl
  have hr0_3 : restrictCNF [[0, 6], [4, 11, 14], [6, 9, 12], [1, 9, 10, 11], [3, 10, 12, 14]] 3 false = [[0, 6], [4, 11, 14], [6, 9, 12], [10, 12, 14], [1, 9, 10, 11]] := rfl
  have hn0_3 : isNormCNF [[0, 6], [4, 11, 14], [6, 9, 12], [10, 12, 14], [1, 9, 10, 11]] = true := rfl
  have hr1_3 : restrictCNF [[0, 6], [4, 11, 14], [6, 9, 12], [1, 9, 10, 11], [3, 10, 12, 14]] 3 true = [[0, 6], [4, 11, 14], [6, 9, 12], [1, 9, 10, 11]] := rfl
  have hn1_3 : isNormCNF [[0, 6], [4, 11, 14], [6, 9, 12], [1, 9, 10, 11]] = true := rfl
  have hr0_4 : restrictCNF [[0, 6], [4, 11, 14], [6, 9, 12], [1, 9, 10, 11], [3, 10, 12, 14]] 4 false = [[0, 6], [11, 14], [6, 9, 12], [1, 9, 10, 11], [3, 10, 12, 14]] := rfl
  have hn0_4 : isNormCNF [[0, 6], [11, 14], [6, 9, 12], [1, 9, 10, 11], [3, 10, 12, 14]] = true := rfl
  have hr1_4 : restrictCNF [[0, 6], [4, 11, 14], [6, 9, 12], [1, 9, 10, 11], [3, 10, 12, 14]] 4 true = [[0, 6], [6, 9, 12], [1, 9, 10, 11], [3, 10, 12, 14]] := rfl
  have hn1_4 : isNormCNF [[0, 6], [6, 9, 12], [1, 9, 10, 11], [3, 10, 12, 14]] = true := rfl
  have hr0_6 : restrictCNF [[0, 6], [4, 11, 14], [6, 9, 12], [1, 9, 10, 11], [3, 10, 12, 14]] 6 false = [[0], [9, 12], [4, 11, 14], [1, 9, 10, 11], [3, 10, 12, 14]] := rfl
  have hn0_6 : isNormCNF [[0], [9, 12], [4, 11, 14], [1, 9, 10, 11], [3, 10, 12, 14]] = true := rfl
  have hr1_6 : restrictCNF [[0, 6], [4, 11, 14], [6, 9, 12], [1, 9, 10, 11], [3, 10, 12, 14]] 6 true = [[4, 11, 14], [1, 9, 10, 11], [3, 10, 12, 14]] := rfl
  have hn1_6 : isNormCNF [[4, 11, 14], [1, 9, 10, 11], [3, 10, 12, 14]] = true := rfl
  have hr0_9 : restrictCNF [[0, 6], [4, 11, 14], [6, 9, 12], [1, 9, 10, 11], [3, 10, 12, 14]] 9 false = [[0, 6], [6, 12], [1, 10, 11], [4, 11, 14], [3, 10, 12, 14]] := rfl
  have hn0_9 : isNormCNF [[0, 6], [6, 12], [1, 10, 11], [4, 11, 14], [3, 10, 12, 14]] = true := rfl
  have hr1_9 : restrictCNF [[0, 6], [4, 11, 14], [6, 9, 12], [1, 9, 10, 11], [3, 10, 12, 14]] 9 true = [[0, 6], [4, 11, 14], [3, 10, 12, 14]] := rfl
  have hn1_9 : isNormCNF [[0, 6], [4, 11, 14], [3, 10, 12, 14]] = true := rfl
  have hr0_10 : restrictCNF [[0, 6], [4, 11, 14], [6, 9, 12], [1, 9, 10, 11], [3, 10, 12, 14]] 10 false = [[0, 6], [1, 9, 11], [3, 12, 14], [4, 11, 14], [6, 9, 12]] := rfl
  have hn0_10 : isNormCNF [[0, 6], [1, 9, 11], [3, 12, 14], [4, 11, 14], [6, 9, 12]] = true := rfl
  have hr1_10 : restrictCNF [[0, 6], [4, 11, 14], [6, 9, 12], [1, 9, 10, 11], [3, 10, 12, 14]] 10 true = [[0, 6], [4, 11, 14], [6, 9, 12]] := rfl
  have hn1_10 : isNormCNF [[0, 6], [4, 11, 14], [6, 9, 12]] = true := rfl
  have hr0_11 : restrictCNF [[0, 6], [4, 11, 14], [6, 9, 12], [1, 9, 10, 11], [3, 10, 12, 14]] 11 false = [[0, 6], [4, 14], [1, 9, 10], [6, 9, 12], [3, 10, 12, 14]] := rfl
  have hn0_11 : isNormCNF [[0, 6], [4, 14], [1, 9, 10], [6, 9, 12], [3, 10, 12, 14]] = true := rfl
  have hr1_11 : restrictCNF [[0, 6], [4, 11, 14], [6, 9, 12], [1, 9, 10, 11], [3, 10, 12, 14]] 11 true = [[0, 6], [6, 9, 12], [3, 10, 12, 14]] := rfl
  have hn1_11 : isNormCNF [[0, 6], [6, 9, 12], [3, 10, 12, 14]] = true := rfl
  have hr0_12 : restrictCNF [[0, 6], [4, 11, 14], [6, 9, 12], [1, 9, 10, 11], [3, 10, 12, 14]] 12 false = [[0, 6], [6, 9], [3, 10, 14], [4, 11, 14], [1, 9, 10, 11]] := rfl
  have hn0_12 : isNormCNF [[0, 6], [6, 9], [3, 10, 14], [4, 11, 14], [1, 9, 10, 11]] = true := rfl
  have hr1_12 : restrictCNF [[0, 6], [4, 11, 14], [6, 9, 12], [1, 9, 10, 11], [3, 10, 12, 14]] 12 true = [[0, 6], [4, 11, 14], [1, 9, 10, 11]] := rfl
  have hn1_12 : isNormCNF [[0, 6], [4, 11, 14], [1, 9, 10, 11]] = true := rfl
  have hr0_14 : restrictCNF [[0, 6], [4, 11, 14], [6, 9, 12], [1, 9, 10, 11], [3, 10, 12, 14]] 14 false = [[0, 6], [4, 11], [3, 10, 12], [6, 9, 12], [1, 9, 10, 11]] := rfl
  have hn0_14 : isNormCNF [[0, 6], [4, 11], [3, 10, 12], [6, 9, 12], [1, 9, 10, 11]] = true := rfl
  have hr1_14 : restrictCNF [[0, 6], [4, 11, 14], [6, 9, 12], [1, 9, 10, 11], [3, 10, 12, 14]] 14 true = [[0, 6], [6, 9, 12], [1, 9, 10, 11]] := rfl
  have hn1_14 : isNormCNF [[0, 6], [6, 9, 12], [1, 9, 10, 11]] = true := rfl
  cnf_first_gate (vs := [0, 1, 3, 4, 6, 9, 10, 11, 12, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_3374) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_3374) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_3376) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_3376)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_3374) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_3374) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_3376) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_3376)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_3374) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_3374) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_3376) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_3376)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3374) (fg_km4 hn hn0_0 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3378) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3376) (fg_km1_d1 hn hr1_0 rfl (le_of_ble rfl) s_K5_p_3376)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3374) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3374) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3376) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3376)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3374) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3374) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3376) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3376)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3374) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3374) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3376) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3376)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3374) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3374) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3376) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3376)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3374) (fg_km1_d2 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3374) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3376) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3376)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_3379) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_3379) (fg_km2_d2 hn hn1_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_3381) (fg_km3 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_3379)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_3379) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_3379) (fg_km2_d2 hn hn1_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_3383) (fg_km2_d2 hn hn1_1 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_3388)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3379) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3379) (fg_km2_d2 hn hn1_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3378) (fg_km3 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3379)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3379) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_3379) (fg_km2_d2 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3137) (fg_km4 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3137)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3379) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_3379) (fg_km2_d2 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3394) (fg_km4 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3394)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3379) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_3379) (fg_km2_d2 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3395) (fg_km4 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3395)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3379) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3379) (fg_km2_d2 hn hn1_1 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3321) (fg_km3 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3379)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3379) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3379) (fg_km2_d2 hn hn1_1 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3426) (fg_km3 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3379)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_3381) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_3381) (fg_km2_d2 hn hn1_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_3383) (fg_km2_d2 hn hn1_3 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_3388)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3381) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3381) (fg_km2_d2 hn hn1_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3378) (fg_km3 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3381)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3381) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3381) (fg_km2_d2 hn hn1_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3137) (fg_km3 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3381)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3381) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_3381) (fg_km2_d2 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3394) (fg_km4 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3394)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3381) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3381) (fg_km2_d2 hn hn1_3 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3395) (fg_km3 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3381)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3381) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_3381) (fg_km2_d2 hn hn1_3 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3321) (fg_km4 hn hn1_3 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3321)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3381) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_3381) (fg_km2_d2 hn hn1_3 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3426) (fg_km4 hn hn1_3 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3426)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3383) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3383) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3388) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3388)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3383) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3383) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3388) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3388)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3383) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3383) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3388) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3388)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3383) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_3383) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3388) (fg_km4 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3395)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3383) (fg_km1_d2 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3383) (fg_km1_d2 hn hn0_12 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3388) (fg_km1_d2 hn hn1_12 hr1_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3388)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3383) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_3383) (fg_km1_d2 hn hn0_14 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3388) (fg_km4 hn hn1_4 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3426)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3378) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3378) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3137) (fg_km3 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3378)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3378) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3378) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3394) (fg_km3 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3378)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3378) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3378) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3395) (fg_km3 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3378)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3378) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3378) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3321) (fg_km3 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3378)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3378) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3378) (fg_km2_d2 hn hn1_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3426) (fg_km3 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3378)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3137) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3137) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3394) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3137)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3137) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3137) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3395) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3137)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3137) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3137) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3321) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3137)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3137) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3137) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3426) (fg_km3 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3137)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3394) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3394) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3395) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3394)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3394) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3394) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3321) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3394)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3394) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3394) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3426) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3394)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3395) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3395) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3321) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3395)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3395) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3395) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3426) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3395)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3321) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3321) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3426) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3321)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_3428 : FcLB (evalCNF [[0, 6], [10, 12], [4, 11, 13], [9, 10, 11], [6, 9, 12, 13]]) 10 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2988

theorem s_K5_p_3429 : FcLB (evalCNF [[4, 11, 13], [9, 10, 11], [6, 9, 12, 13]]) 8 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3325

theorem s_K5_p_3430 : FcLB (evalCNF [[0, 6], [4, 11, 13], [9, 10, 11], [6, 9, 12, 13]]) 9 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3429

theorem s_K5_p_3431 : FcLB (evalCNF [[3, 10, 12], [4, 11, 13], [9, 10, 11], [6, 9, 12, 13]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2988

theorem s_K5_p_3432 : FcLB (evalCNF [[0, 6], [11, 13], [3, 10, 12], [9, 10, 11], [6, 9, 12, 13]]) 10 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3001

theorem s_K5_p_3433 : FcLB (evalCNF [[3, 10, 12], [9, 10, 11], [6, 9, 12, 13]]) 8 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3416

theorem s_K5_p_3434 : FcLB (evalCNF [[0, 6], [3, 10, 12], [9, 10, 11], [6, 9, 12, 13]]) 9 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3433

theorem s_K5_p_3435 : FcLB (evalCNF [[0], [3, 10, 12], [4, 11, 13], [9, 10, 11], [9, 12, 13]]) 10 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1080

theorem s_K5_p_3436 : FcLB (evalCNF [[10, 11], [10, 12], [6, 12, 13]]) 5 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_456

theorem s_K5_p_3437 : FcLB (evalCNF [[10, 11], [10, 12], [4, 11, 13], [6, 12, 13]]) 7 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_3138 s_K5_p_3436

theorem s_K5_p_3438 : FcLB (evalCNF [[10, 11], [3, 10, 12], [4, 11, 13], [6, 12, 13]]) 8 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3437

theorem s_K5_p_3439 : FcLB (evalCNF [[0, 6], [10, 11], [3, 10, 12], [4, 11, 13], [6, 12, 13]]) 9 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3438

theorem s_K5_p_3440 : FcLB (evalCNF [[0, 6], [3, 12], [9, 11], [4, 11, 13], [6, 9, 12, 13]]) 10 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3226

theorem s_K5_p_3441 : FcLB (evalCNF [[0, 6], [4, 13], [9, 10], [3, 10, 12], [6, 9, 12, 13]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3289

set_option maxHeartbeats 4000000 in
theorem s_K5_p_3442 : FcLB (evalCNF [[0, 6], [3, 10, 12], [4, 11, 13], [9, 10, 11], [6, 9, 12, 13]]) 12 :=
  have hn : isNormCNF [[0, 6], [3, 10, 12], [4, 11, 13], [9, 10, 11], [6, 9, 12, 13]] = true := rfl
  have hr0_0 : restrictCNF [[0, 6], [3, 10, 12], [4, 11, 13], [9, 10, 11], [6, 9, 12, 13]] 0 false = [[6], [3, 10, 12], [4, 11, 13], [9, 10, 11]] := rfl
  have hn0_0 : isNormCNF [[6], [3, 10, 12], [4, 11, 13], [9, 10, 11]] = true := rfl
  have hr1_0 : restrictCNF [[0, 6], [3, 10, 12], [4, 11, 13], [9, 10, 11], [6, 9, 12, 13]] 0 true = [[3, 10, 12], [4, 11, 13], [9, 10, 11], [6, 9, 12, 13]] := rfl
  have hr0_3 : restrictCNF [[0, 6], [3, 10, 12], [4, 11, 13], [9, 10, 11], [6, 9, 12, 13]] 3 false = [[0, 6], [10, 12], [4, 11, 13], [9, 10, 11], [6, 9, 12, 13]] := rfl
  have hn0_3 : isNormCNF [[0, 6], [10, 12], [4, 11, 13], [9, 10, 11], [6, 9, 12, 13]] = true := rfl
  have hr1_3 : restrictCNF [[0, 6], [3, 10, 12], [4, 11, 13], [9, 10, 11], [6, 9, 12, 13]] 3 true = [[0, 6], [4, 11, 13], [9, 10, 11], [6, 9, 12, 13]] := rfl
  have hn1_3 : isNormCNF [[0, 6], [4, 11, 13], [9, 10, 11], [6, 9, 12, 13]] = true := rfl
  have hr0_4 : restrictCNF [[0, 6], [3, 10, 12], [4, 11, 13], [9, 10, 11], [6, 9, 12, 13]] 4 false = [[0, 6], [11, 13], [3, 10, 12], [9, 10, 11], [6, 9, 12, 13]] := rfl
  have hn0_4 : isNormCNF [[0, 6], [11, 13], [3, 10, 12], [9, 10, 11], [6, 9, 12, 13]] = true := rfl
  have hr1_4 : restrictCNF [[0, 6], [3, 10, 12], [4, 11, 13], [9, 10, 11], [6, 9, 12, 13]] 4 true = [[0, 6], [3, 10, 12], [9, 10, 11], [6, 9, 12, 13]] := rfl
  have hn1_4 : isNormCNF [[0, 6], [3, 10, 12], [9, 10, 11], [6, 9, 12, 13]] = true := rfl
  have hr0_6 : restrictCNF [[0, 6], [3, 10, 12], [4, 11, 13], [9, 10, 11], [6, 9, 12, 13]] 6 false = [[0], [3, 10, 12], [4, 11, 13], [9, 10, 11], [9, 12, 13]] := rfl
  have hn0_6 : isNormCNF [[0], [3, 10, 12], [4, 11, 13], [9, 10, 11], [9, 12, 13]] = true := rfl
  have hr1_6 : restrictCNF [[0, 6], [3, 10, 12], [4, 11, 13], [9, 10, 11], [6, 9, 12, 13]] 6 true = [[3, 10, 12], [4, 11, 13], [9, 10, 11]] := rfl
  have hn1_6 : isNormCNF [[3, 10, 12], [4, 11, 13], [9, 10, 11]] = true := rfl
  have hr0_9 : restrictCNF [[0, 6], [3, 10, 12], [4, 11, 13], [9, 10, 11], [6, 9, 12, 13]] 9 false = [[0, 6], [10, 11], [3, 10, 12], [4, 11, 13], [6, 12, 13]] := rfl
  have hn0_9 : isNormCNF [[0, 6], [10, 11], [3, 10, 12], [4, 11, 13], [6, 12, 13]] = true := rfl
  have hr1_9 : restrictCNF [[0, 6], [3, 10, 12], [4, 11, 13], [9, 10, 11], [6, 9, 12, 13]] 9 true = [[0, 6], [3, 10, 12], [4, 11, 13]] := rfl
  have hn1_9 : isNormCNF [[0, 6], [3, 10, 12], [4, 11, 13]] = true := rfl
  have hr0_10 : restrictCNF [[0, 6], [3, 10, 12], [4, 11, 13], [9, 10, 11], [6, 9, 12, 13]] 10 false = [[0, 6], [3, 12], [9, 11], [4, 11, 13], [6, 9, 12, 13]] := rfl
  have hn0_10 : isNormCNF [[0, 6], [3, 12], [9, 11], [4, 11, 13], [6, 9, 12, 13]] = true := rfl
  have hr1_10 : restrictCNF [[0, 6], [3, 10, 12], [4, 11, 13], [9, 10, 11], [6, 9, 12, 13]] 10 true = [[0, 6], [4, 11, 13], [6, 9, 12, 13]] := rfl
  have hn1_10 : isNormCNF [[0, 6], [4, 11, 13], [6, 9, 12, 13]] = true := rfl
  have hr0_11 : restrictCNF [[0, 6], [3, 10, 12], [4, 11, 13], [9, 10, 11], [6, 9, 12, 13]] 11 false = [[0, 6], [4, 13], [9, 10], [3, 10, 12], [6, 9, 12, 13]] := rfl
  have hn0_11 : isNormCNF [[0, 6], [4, 13], [9, 10], [3, 10, 12], [6, 9, 12, 13]] = true := rfl
  have hr1_11 : restrictCNF [[0, 6], [3, 10, 12], [4, 11, 13], [9, 10, 11], [6, 9, 12, 13]] 11 true = [[0, 6], [3, 10, 12], [6, 9, 12, 13]] := rfl
  have hn1_11 : isNormCNF [[0, 6], [3, 10, 12], [6, 9, 12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[0, 6], [3, 10, 12], [4, 11, 13], [9, 10, 11], [6, 9, 12, 13]] 12 false = [[0, 6], [3, 10], [4, 11, 13], [6, 9, 13], [9, 10, 11]] := rfl
  have hn0_12 : isNormCNF [[0, 6], [3, 10], [4, 11, 13], [6, 9, 13], [9, 10, 11]] = true := rfl
  have hr1_12 : restrictCNF [[0, 6], [3, 10, 12], [4, 11, 13], [9, 10, 11], [6, 9, 12, 13]] 12 true = [[0, 6], [4, 11, 13], [9, 10, 11]] := rfl
  have hn1_12 : isNormCNF [[0, 6], [4, 11, 13], [9, 10, 11]] = true := rfl
  have hr0_13 : restrictCNF [[0, 6], [3, 10, 12], [4, 11, 13], [9, 10, 11], [6, 9, 12, 13]] 13 false = [[0, 6], [4, 11], [3, 10, 12], [6, 9, 12], [9, 10, 11]] := rfl
  have hn0_13 : isNormCNF [[0, 6], [4, 11], [3, 10, 12], [6, 9, 12], [9, 10, 11]] = true := rfl
  have hr1_13 : restrictCNF [[0, 6], [3, 10, 12], [4, 11, 13], [9, 10, 11], [6, 9, 12, 13]] 13 true = [[0, 6], [3, 10, 12], [9, 10, 11]] := rfl
  have hn1_13 : isNormCNF [[0, 6], [3, 10, 12], [9, 10, 11]] = true := rfl
  cnf_first_gate (vs := [0, 3, 4, 6, 9, 10, 11, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_3428) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_3430) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_3431) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_3431)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_3432) (fg_km2_d2 hn hn0_0 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_3434) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_3431) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_3431)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3435) (fg_km4 hn hn0_0 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3435) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3431) (fg_km1_d1 hn hr1_0 rfl (le_of_ble rfl) s_K5_p_3431)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3439) (fg_km3 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3431) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3431) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3431)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3440) (fg_km3 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3431) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3431) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3431)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3441) (fg_km3 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3431) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3431) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3431)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3369) (fg_km3 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3431) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3431) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3431)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3425) (fg_km3 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3431) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3431) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3431)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_3428) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_3428) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_3430) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_3430)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3428) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3428) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3430) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3430)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3428) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3428) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3430) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3430)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3428) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_3428) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3430) (fg_km4 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3440)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3428) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3428) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3430) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3430)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3428) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_3428) (fg_km1_d2 hn hn0_12 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3430) (fg_km4 hn hn1_3 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3369)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3428) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3428) (fg_km1_d2 hn hn0_13 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3430) (fg_km1_d2 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3430)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3432) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3432) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3434) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3434)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3432) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3432) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3434) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3434)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3432) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3432) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3434) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3434)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3432) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_3432) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3434) (fg_km4 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3441)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3432) (fg_km1_d2 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3432) (fg_km1_d2 hn hn0_12 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3434) (fg_km1_d2 hn hn1_12 hr1_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3434)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3432) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_3432) (fg_km1_d2 hn hn0_13 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3434) (fg_km4 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3425)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3435) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3435) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3439) (fg_km3 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3435)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3435) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3435) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3440) (fg_km3 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3435)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3435) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3435) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3441) (fg_km3 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3435)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3435) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3435) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3369) (fg_km3 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3435)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3435) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3435) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3425) (fg_km3 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3435)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3439) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3439) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3440) (fg_km4 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3440)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3439) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3439) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3441) (fg_km4 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3441)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3439) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3439) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3369) (fg_km4 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3369)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3439) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3439) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3425) (fg_km4 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3425)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3440) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3440) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3441) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3440)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3440) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3440) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3369) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3440)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3440) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3440) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3425) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3440)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3441) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3441) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3369) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3441)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3441) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3441) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3425) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3441)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3369) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3369) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3425) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3369)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_3443 : FcLB (evalCNF [[0, 6], [3, 10, 12], [4, 11, 13], [1, 9, 10, 11], [6, 9, 12, 13]]) 13 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3442

set_option maxHeartbeats 4000000 in
theorem s_K5_p_3444 : FcLB (evalCNF [[0, 6], [1, 9, 10, 11], [3, 10, 12, 14], [4, 11, 13, 14], [6, 9, 12, 13]]) 15 :=
  have hn : isNormCNF [[0, 6], [1, 9, 10, 11], [3, 10, 12, 14], [4, 11, 13, 14], [6, 9, 12, 13]] = true := rfl
  have hr0_0 : restrictCNF [[0, 6], [1, 9, 10, 11], [3, 10, 12, 14], [4, 11, 13, 14], [6, 9, 12, 13]] 0 false = [[6], [1, 9, 10, 11], [3, 10, 12, 14], [4, 11, 13, 14]] := rfl
  have hn0_0 : isNormCNF [[6], [1, 9, 10, 11], [3, 10, 12, 14], [4, 11, 13, 14]] = true := rfl
  have hr1_0 : restrictCNF [[0, 6], [1, 9, 10, 11], [3, 10, 12, 14], [4, 11, 13, 14], [6, 9, 12, 13]] 0 true = [[1, 9, 10, 11], [3, 10, 12, 14], [4, 11, 13, 14], [6, 9, 12, 13]] := rfl
  have hr0_1 : restrictCNF [[0, 6], [1, 9, 10, 11], [3, 10, 12, 14], [4, 11, 13, 14], [6, 9, 12, 13]] 1 false = [[0, 6], [9, 10, 11], [3, 10, 12, 14], [4, 11, 13, 14], [6, 9, 12, 13]] := rfl
  have hn0_1 : isNormCNF [[0, 6], [9, 10, 11], [3, 10, 12, 14], [4, 11, 13, 14], [6, 9, 12, 13]] = true := rfl
  have hr1_1 : restrictCNF [[0, 6], [1, 9, 10, 11], [3, 10, 12, 14], [4, 11, 13, 14], [6, 9, 12, 13]] 1 true = [[0, 6], [3, 10, 12, 14], [4, 11, 13, 14], [6, 9, 12, 13]] := rfl
  have hn1_1 : isNormCNF [[0, 6], [3, 10, 12, 14], [4, 11, 13, 14], [6, 9, 12, 13]] = true := rfl
  have hr0_3 : restrictCNF [[0, 6], [1, 9, 10, 11], [3, 10, 12, 14], [4, 11, 13, 14], [6, 9, 12, 13]] 3 false = [[0, 6], [10, 12, 14], [1, 9, 10, 11], [4, 11, 13, 14], [6, 9, 12, 13]] := rfl
  have hn0_3 : isNormCNF [[0, 6], [10, 12, 14], [1, 9, 10, 11], [4, 11, 13, 14], [6, 9, 12, 13]] = true := rfl
  have hr1_3 : restrictCNF [[0, 6], [1, 9, 10, 11], [3, 10, 12, 14], [4, 11, 13, 14], [6, 9, 12, 13]] 3 true = [[0, 6], [1, 9, 10, 11], [4, 11, 13, 14], [6, 9, 12, 13]] := rfl
  have hn1_3 : isNormCNF [[0, 6], [1, 9, 10, 11], [4, 11, 13, 14], [6, 9, 12, 13]] = true := rfl
  have hr0_4 : restrictCNF [[0, 6], [1, 9, 10, 11], [3, 10, 12, 14], [4, 11, 13, 14], [6, 9, 12, 13]] 4 false = [[0, 6], [11, 13, 14], [1, 9, 10, 11], [3, 10, 12, 14], [6, 9, 12, 13]] := rfl
  have hn0_4 : isNormCNF [[0, 6], [11, 13, 14], [1, 9, 10, 11], [3, 10, 12, 14], [6, 9, 12, 13]] = true := rfl
  have hr1_4 : restrictCNF [[0, 6], [1, 9, 10, 11], [3, 10, 12, 14], [4, 11, 13, 14], [6, 9, 12, 13]] 4 true = [[0, 6], [1, 9, 10, 11], [3, 10, 12, 14], [6, 9, 12, 13]] := rfl
  have hn1_4 : isNormCNF [[0, 6], [1, 9, 10, 11], [3, 10, 12, 14], [6, 9, 12, 13]] = true := rfl
  have hr0_6 : restrictCNF [[0, 6], [1, 9, 10, 11], [3, 10, 12, 14], [4, 11, 13, 14], [6, 9, 12, 13]] 6 false = [[0], [9, 12, 13], [1, 9, 10, 11], [3, 10, 12, 14], [4, 11, 13, 14]] := rfl
  have hn0_6 : isNormCNF [[0], [9, 12, 13], [1, 9, 10, 11], [3, 10, 12, 14], [4, 11, 13, 14]] = true := rfl
  have hr1_6 : restrictCNF [[0, 6], [1, 9, 10, 11], [3, 10, 12, 14], [4, 11, 13, 14], [6, 9, 12, 13]] 6 true = [[1, 9, 10, 11], [3, 10, 12, 14], [4, 11, 13, 14]] := rfl
  have hn1_6 : isNormCNF [[1, 9, 10, 11], [3, 10, 12, 14], [4, 11, 13, 14]] = true := rfl
  have hr0_9 : restrictCNF [[0, 6], [1, 9, 10, 11], [3, 10, 12, 14], [4, 11, 13, 14], [6, 9, 12, 13]] 9 false = [[0, 6], [1, 10, 11], [6, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]] := rfl
  have hn0_9 : isNormCNF [[0, 6], [1, 10, 11], [6, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]] = true := rfl
  have hr1_9 : restrictCNF [[0, 6], [1, 9, 10, 11], [3, 10, 12, 14], [4, 11, 13, 14], [6, 9, 12, 13]] 9 true = [[0, 6], [3, 10, 12, 14], [4, 11, 13, 14]] := rfl
  have hn1_9 : isNormCNF [[0, 6], [3, 10, 12, 14], [4, 11, 13, 14]] = true := rfl
  have hr0_10 : restrictCNF [[0, 6], [1, 9, 10, 11], [3, 10, 12, 14], [4, 11, 13, 14], [6, 9, 12, 13]] 10 false = [[0, 6], [1, 9, 11], [3, 12, 14], [4, 11, 13, 14], [6, 9, 12, 13]] := rfl
  have hn0_10 : isNormCNF [[0, 6], [1, 9, 11], [3, 12, 14], [4, 11, 13, 14], [6, 9, 12, 13]] = true := rfl
  have hr1_10 : restrictCNF [[0, 6], [1, 9, 10, 11], [3, 10, 12, 14], [4, 11, 13, 14], [6, 9, 12, 13]] 10 true = [[0, 6], [4, 11, 13, 14], [6, 9, 12, 13]] := rfl
  have hn1_10 : isNormCNF [[0, 6], [4, 11, 13, 14], [6, 9, 12, 13]] = true := rfl
  have hr0_11 : restrictCNF [[0, 6], [1, 9, 10, 11], [3, 10, 12, 14], [4, 11, 13, 14], [6, 9, 12, 13]] 11 false = [[0, 6], [1, 9, 10], [4, 13, 14], [3, 10, 12, 14], [6, 9, 12, 13]] := rfl
  have hn0_11 : isNormCNF [[0, 6], [1, 9, 10], [4, 13, 14], [3, 10, 12, 14], [6, 9, 12, 13]] = true := rfl
  have hr1_11 : restrictCNF [[0, 6], [1, 9, 10, 11], [3, 10, 12, 14], [4, 11, 13, 14], [6, 9, 12, 13]] 11 true = [[0, 6], [3, 10, 12, 14], [6, 9, 12, 13]] := rfl
  have hn1_11 : isNormCNF [[0, 6], [3, 10, 12, 14], [6, 9, 12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[0, 6], [1, 9, 10, 11], [3, 10, 12, 14], [4, 11, 13, 14], [6, 9, 12, 13]] 12 false = [[0, 6], [3, 10, 14], [6, 9, 13], [1, 9, 10, 11], [4, 11, 13, 14]] := rfl
  have hn0_12 : isNormCNF [[0, 6], [3, 10, 14], [6, 9, 13], [1, 9, 10, 11], [4, 11, 13, 14]] = true := rfl
  have hr1_12 : restrictCNF [[0, 6], [1, 9, 10, 11], [3, 10, 12, 14], [4, 11, 13, 14], [6, 9, 12, 13]] 12 true = [[0, 6], [1, 9, 10, 11], [4, 11, 13, 14]] := rfl
  have hn1_12 : isNormCNF [[0, 6], [1, 9, 10, 11], [4, 11, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[0, 6], [1, 9, 10, 11], [3, 10, 12, 14], [4, 11, 13, 14], [6, 9, 12, 13]] 13 false = [[0, 6], [4, 11, 14], [6, 9, 12], [1, 9, 10, 11], [3, 10, 12, 14]] := rfl
  have hn0_13 : isNormCNF [[0, 6], [4, 11, 14], [6, 9, 12], [1, 9, 10, 11], [3, 10, 12, 14]] = true := rfl
  have hr1_13 : restrictCNF [[0, 6], [1, 9, 10, 11], [3, 10, 12, 14], [4, 11, 13, 14], [6, 9, 12, 13]] 13 true = [[0, 6], [1, 9, 10, 11], [3, 10, 12, 14]] := rfl
  have hn1_13 : isNormCNF [[0, 6], [1, 9, 10, 11], [3, 10, 12, 14]] = true := rfl
  have hr0_14 : restrictCNF [[0, 6], [1, 9, 10, 11], [3, 10, 12, 14], [4, 11, 13, 14], [6, 9, 12, 13]] 14 false = [[0, 6], [3, 10, 12], [4, 11, 13], [1, 9, 10, 11], [6, 9, 12, 13]] := rfl
  have hn0_14 : isNormCNF [[0, 6], [3, 10, 12], [4, 11, 13], [1, 9, 10, 11], [6, 9, 12, 13]] = true := rfl
  have hr1_14 : restrictCNF [[0, 6], [1, 9, 10, 11], [3, 10, 12, 14], [4, 11, 13, 14], [6, 9, 12, 13]] 14 true = [[0, 6], [1, 9, 10, 11], [6, 9, 12, 13]] := rfl
  have hn1_14 : isNormCNF [[0, 6], [1, 9, 10, 11], [6, 9, 12, 13]] = true := rfl
  cnf_first_gate (vs := [0, 1, 3, 4, 6, 9, 10, 11, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_2995) (fg_km3 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_2996) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_2996) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_2996)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_2998) (fg_km3 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_2996) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_2996) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_2996)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_3008) (fg_km3 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_2996) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_2996) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_2996)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3010) (fg_km4 hn hn0_0 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3010) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_2996) (fg_km1_d1 hn hr1_0 rfl (le_of_ble rfl) s_K5_p_2996)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3145) (fg_km3 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2996) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2996) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2996)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3229) (fg_km3 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2996) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2996) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2996)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3292) (fg_km3 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2996) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2996) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2996)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3371) (fg_km3 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2996) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2996) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2996)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3427) (fg_km3 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2996) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2996) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2996)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3443) (fg_km3 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2996) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2996) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2996)) forall_mem_nil)))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_2995) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_2995) (fg_km2_d2 hn hn1_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_2998) (fg_km3 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_2995)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_2995) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_2995) (fg_km2_d2 hn hn1_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_3008) (fg_km3 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_2995)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_2995) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_2995) (fg_km2_d2 hn hn1_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3010) (fg_km3 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_2995)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2995) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_2995) (fg_km2_d2 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3145) (fg_km4 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3145)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2995) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_2995) (fg_km2_d2 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3229) (fg_km4 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3229)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2995) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_2995) (fg_km2_d2 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3292) (fg_km4 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3292)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2995) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2995) (fg_km2_d2 hn hn1_1 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3371) (fg_km3 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2995)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2995) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2995) (fg_km2_d2 hn hn1_1 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3427) (fg_km3 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2995)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2995) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2995) (fg_km2_d2 hn hn1_1 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3443) (fg_km3 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2995)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_2998) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_2998) (fg_km2_d2 hn hn1_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_3008) (fg_km3 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_2998)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_2998) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_2998) (fg_km2_d2 hn hn1_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3010) (fg_km3 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_2998)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2998) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2998) (fg_km2_d2 hn hn1_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3145) (fg_km3 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2998)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2998) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_2998) (fg_km2_d2 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3229) (fg_km4 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3229)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2998) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2998) (fg_km2_d2 hn hn1_3 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3292) (fg_km3 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2998)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2998) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_2998) (fg_km2_d2 hn hn1_3 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3371) (fg_km4 hn hn1_3 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3371)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2998) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2998) (fg_km2_d2 hn hn1_3 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3427) (fg_km3 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2998)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2998) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_2998) (fg_km2_d2 hn hn1_3 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3443) (fg_km4 hn hn1_3 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3443)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3008) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3008) (fg_km2_d2 hn hn1_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3010) (fg_km3 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3008)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3008) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3008) (fg_km2_d2 hn hn1_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3145) (fg_km3 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3008)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3008) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3008) (fg_km2_d2 hn hn1_4 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3229) (fg_km3 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3008)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3008) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_3008) (fg_km2_d2 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3292) (fg_km4 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3292)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3008) (fg_km1_d2 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3008) (fg_km2_d2 hn hn1_4 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3371) (fg_km3 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3008)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3008) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_3008) (fg_km2_d2 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3427) (fg_km4 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3427)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3008) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_3008) (fg_km2_d2 hn hn1_4 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3443) (fg_km4 hn hn1_4 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3443)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3010) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3010) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3145) (fg_km3 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3010)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3010) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3010) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3229) (fg_km3 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3010)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3010) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3010) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3292) (fg_km3 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3010)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3010) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3010) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3371) (fg_km3 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3010)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3010) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3010) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3427) (fg_km3 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3010)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3010) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3010) (fg_km2_d2 hn hn1_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3443) (fg_km3 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3010)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3145) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3145) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3229) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3145)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3145) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3145) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3292) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3145)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3145) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3145) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3371) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3145)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3145) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3145) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3427) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3145)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3145) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3145) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3443) (fg_km3 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3145)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3229) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3229) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3292) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3229)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3229) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3229) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3371) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3229)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3229) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3229) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3427) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3229)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3229) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3229) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3443) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3229)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3292) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3292) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3371) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3292)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3292) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3292) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3427) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3292)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3292) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3292) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3443) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3292)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3371) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3371) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3427) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3371)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3371) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3371) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3443) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3371)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3427) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3427) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3443) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3427)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_3445 : FcLB (evalCNF [[0, 6], [1, 9, 10, 11], [3, 10, 12, 14], [4, 11, 13, 14], [2, 6, 9, 12, 13]]) 16 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3444

theorem s_K5_p_3446 : FcLB (evalCNF [[0, 6, 8], [9, 10, 11], [10, 12, 14], [6, 9, 12, 13], [4, 8, 11, 13, 14]]) 14 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1133

theorem s_K5_p_3447 : FcLB (evalCNF [[0, 6, 8], [9, 10, 11], [3, 10, 12, 14], [6, 9, 12, 13], [4, 8, 11, 13, 14]]) 15 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3446

theorem s_K5_p_3448 : FcLB (evalCNF [[0, 6, 8], [9, 10, 11], [3, 10, 12, 14], [2, 6, 9, 12, 13], [4, 8, 11, 13, 14]]) 16 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3447

theorem s_K5_p_3449 : FcLB (evalCNF [[0, 6, 8], [1, 9, 10, 11], [3, 10, 12, 14], [6, 9, 12, 13], [4, 8, 11, 13, 14]]) 16 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3447

theorem s_K5_p_3450 : FcLB (evalCNF [[0, 6, 8], [9, 10, 11], [10, 12, 14], [2, 6, 9, 12, 13], [4, 8, 11, 13, 14]]) 15 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3446

theorem s_K5_p_3451 : FcLB (evalCNF [[0, 6, 8], [10, 12, 14], [1, 9, 10, 11], [2, 6, 9, 12, 13], [4, 8, 11, 13, 14]]) 16 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3450

theorem s_K5_p_3452 : FcLB (evalCNF [[0, 6, 8], [9, 10, 11], [3, 10, 12, 14], [6, 9, 12, 13], [8, 11, 13, 14]]) 14 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1133

theorem s_K5_p_3453 : FcLB (evalCNF [[0, 6, 8], [9, 10, 11], [3, 10, 12, 14], [8, 11, 13, 14], [2, 6, 9, 12, 13]]) 15 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3452

theorem s_K5_p_3454 : FcLB (evalCNF [[0, 6, 8], [1, 9, 10, 11], [3, 10, 12, 14], [8, 11, 13, 14], [2, 6, 9, 12, 13]]) 16 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3453

theorem s_K5_p_3455 : FcLB (evalCNF [[6, 8], [10, 11], [6, 12, 13], [10, 12, 14], [4, 8, 11, 13, 14]]) 11 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_477

theorem s_K5_p_3456 : FcLB (evalCNF [[6, 8], [10, 11], [6, 12, 13], [3, 10, 12, 14], [4, 8, 11, 13, 14]]) 12 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3455

theorem s_K5_p_3457 : FcLB (evalCNF [[6, 8], [10, 11], [2, 6, 12, 13], [3, 10, 12, 14], [4, 8, 11, 13, 14]]) 13 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3456

theorem s_K5_p_3458 : FcLB (evalCNF [[6, 8], [1, 10, 11], [2, 6, 12, 13], [3, 10, 12, 14], [4, 8, 11, 13, 14]]) 14 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3457

theorem s_K5_p_3459 : FcLB (evalCNF [[10, 11], [2, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1803

theorem s_K5_p_3460 : FcLB (evalCNF [[1, 10, 11], [2, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3459

theorem s_K5_p_3461 : FcLB (evalCNF [[1, 10, 11], [2, 12, 13], [3, 10, 12, 14], [4, 8, 11, 13, 14]]) 12 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3460

theorem s_K5_p_3462 : FcLB (evalCNF [[1, 10, 11], [2, 6, 12, 13], [3, 10, 12, 14], [4, 8, 11, 13, 14]]) 13 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3461

theorem s_K5_p_3463 : FcLB (evalCNF [[0, 8], [1, 10, 11], [2, 12, 13], [10, 12, 14], [4, 8, 11, 13, 14]]) 13 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1466

theorem s_K5_p_3464 : FcLB (evalCNF [[0, 8], [1, 10, 11], [2, 12, 13], [3, 10, 12, 14], [4, 8, 11, 13, 14]]) 14 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3463

theorem s_K5_p_3465 : FcLB (evalCNF [[0, 6], [1, 10, 11], [2, 6, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]]) 14 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3145

theorem s_K5_p_3466 : FcLB (evalCNF [[10, 11], [0, 6, 8], [2, 6, 12, 13], [3, 10, 12, 14], [4, 8, 11, 13, 14]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3457

theorem s_K5_p_3467 : FcLB (evalCNF [[6, 8], [3, 12, 14], [6, 12, 13], [8, 13, 14]]) 8 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_1180 s_K5_p_451

theorem s_K5_p_3468 : FcLB (evalCNF [[6, 8], [3, 12, 14], [6, 12, 13], [4, 8, 13, 14]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3467

theorem s_K5_p_3469 : FcLB (evalCNF [[6, 8], [3, 12, 14], [2, 6, 12, 13], [4, 8, 13, 14]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3468

theorem s_K5_p_3470 : FcLB (evalCNF [[0, 6, 8], [3, 12, 14], [2, 6, 12, 13], [4, 8, 13, 14]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3469

theorem s_K5_p_3471 : FcLB (evalCNF [[0, 6, 8], [3, 12, 14], [2, 6, 12, 13], [4, 8, 11, 13, 14]]) 12 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3470

theorem s_K5_p_3472 : FcLB (evalCNF [[0, 6, 8], [2, 6, 12, 13], [3, 10, 12, 14], [4, 8, 11, 13, 14]]) 13 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3471

theorem s_K5_p_3473 : FcLB (evalCNF [[6, 8], [3, 12, 14], [6, 12, 13], [8, 11, 13, 14]]) 9 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3467

theorem s_K5_p_3474 : FcLB (evalCNF [[1, 11], [6, 8], [3, 12, 14], [6, 12, 13], [8, 11, 13, 14]]) 10 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3473

theorem s_K5_p_3475 : FcLB (evalCNF [[3, 12, 14], [6, 12, 13], [8, 13, 14]]) 7 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_561

theorem s_K5_p_3476 : FcLB (evalCNF [[3, 12, 14], [6, 12, 13], [8, 11, 13, 14]]) 8 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3475

theorem s_K5_p_3477 : FcLB (evalCNF [[1, 11], [3, 12, 14], [6, 12, 13], [8, 11, 13, 14]]) 9 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3476

theorem s_K5_p_3478 : FcLB (evalCNF [[1], [6, 8], [12, 14], [6, 12, 13], [8, 13, 14]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1180

theorem s_K5_p_3479 : FcLB (evalCNF [[1, 11], [12, 14], [11, 13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_3480 : FcLB (evalCNF [[6], [1, 11], [12, 14], [11, 13, 14]]) 6 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3479

theorem s_K5_p_3481 : FcLB (evalCNF [[1, 11], [12, 14], [8, 11, 13, 14]]) 6 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1440

theorem s_K5_p_3482 : FcLB (evalCNF [[1, 11], [6, 8], [8, 11, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_3483 : FcLB (evalCNF [[1, 11], [6, 8], [8, 11, 13, 14]]) 6 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3482

theorem s_K5_p_3484 : FcLB (evalCNF [[6, 8], [6, 12], [12, 14], [8, 11, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_3485 : FcLB (evalCNF [[1, 11], [6, 8], [6, 12], [12, 14], [8, 11, 14]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_849 s_K5_p_3484

theorem s_K5_p_3486 : FcLB (evalCNF [[12], [1, 11], [6, 8], [8, 11, 13]]) 6 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3482

theorem s_K5_p_3487 : FcLB (evalCNF [[1], [12, 14], [6, 12, 13]]) 4 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1172

theorem s_K5_p_3488 : FcLB (evalCNF [[1, 11], [12, 14], [6, 12, 13]]) 5 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3487

theorem s_K5_p_3489 : FcLB (evalCNF [[1], [6, 8], [6, 13]]) 3 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1173

theorem s_K5_p_3490 : FcLB (evalCNF [[1, 11], [6, 8], [6, 13]]) 4 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3489

theorem s_K5_p_3491 : FcLB (evalCNF [[14], [1, 11], [6, 8], [6, 13]]) 5 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3490

theorem s_K5_p_3492 : FcLB (evalCNF [[1, 11], [6, 8], [12, 14], [6, 12, 13], [8, 11, 13, 14]]) 9 :=
  have hn : isNormCNF [[1, 11], [6, 8], [12, 14], [6, 12, 13], [8, 11, 13, 14]] = true := rfl
  have hr0_1 : restrictCNF [[1, 11], [6, 8], [12, 14], [6, 12, 13], [8, 11, 13, 14]] 1 false = [[11], [6, 8], [12, 14], [6, 12, 13]] := rfl
  have hn0_1 : isNormCNF [[11], [6, 8], [12, 14], [6, 12, 13]] = true := rfl
  have hr1_1 : restrictCNF [[1, 11], [6, 8], [12, 14], [6, 12, 13], [8, 11, 13, 14]] 1 true = [[6, 8], [12, 14], [6, 12, 13], [8, 11, 13, 14]] := rfl
  have hr0_6 : restrictCNF [[1, 11], [6, 8], [12, 14], [6, 12, 13], [8, 11, 13, 14]] 6 false = [[8], [1, 11], [12, 13], [12, 14]] := rfl
  have hn0_6 : isNormCNF [[8], [1, 11], [12, 13], [12, 14]] = true := rfl
  have hr1_6 : restrictCNF [[1, 11], [6, 8], [12, 14], [6, 12, 13], [8, 11, 13, 14]] 6 true = [[1, 11], [12, 14], [8, 11, 13, 14]] := rfl
  have hn1_6 : isNormCNF [[1, 11], [12, 14], [8, 11, 13, 14]] = true := rfl
  have hr0_8 : restrictCNF [[1, 11], [6, 8], [12, 14], [6, 12, 13], [8, 11, 13, 14]] 8 false = [[6], [1, 11], [12, 14], [11, 13, 14]] := rfl
  have hn0_8 : isNormCNF [[6], [1, 11], [12, 14], [11, 13, 14]] = true := rfl
  have hr1_8 : restrictCNF [[1, 11], [6, 8], [12, 14], [6, 12, 13], [8, 11, 13, 14]] 8 true = [[1, 11], [12, 14], [6, 12, 13]] := rfl
  have hn1_8 : isNormCNF [[1, 11], [12, 14], [6, 12, 13]] = true := rfl
  have hr0_11 : restrictCNF [[1, 11], [6, 8], [12, 14], [6, 12, 13], [8, 11, 13, 14]] 11 false = [[1], [6, 8], [12, 14], [6, 12, 13], [8, 13, 14]] := rfl
  have hn0_11 : isNormCNF [[1], [6, 8], [12, 14], [6, 12, 13], [8, 13, 14]] = true := rfl
  have hr1_11 : restrictCNF [[1, 11], [6, 8], [12, 14], [6, 12, 13], [8, 11, 13, 14]] 11 true = [[6, 8], [12, 14], [6, 12, 13]] := rfl
  have hn1_11 : isNormCNF [[6, 8], [12, 14], [6, 12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[1, 11], [6, 8], [12, 14], [6, 12, 13], [8, 11, 13, 14]] 12 false = [[14], [1, 11], [6, 8], [6, 13]] := rfl
  have hn0_12 : isNormCNF [[14], [1, 11], [6, 8], [6, 13]] = true := rfl
  have hr1_12 : restrictCNF [[1, 11], [6, 8], [12, 14], [6, 12, 13], [8, 11, 13, 14]] 12 true = [[1, 11], [6, 8], [8, 11, 13, 14]] := rfl
  have hn1_12 : isNormCNF [[1, 11], [6, 8], [8, 11, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[1, 11], [6, 8], [12, 14], [6, 12, 13], [8, 11, 13, 14]] 13 false = [[1, 11], [6, 8], [6, 12], [12, 14], [8, 11, 14]] := rfl
  have hn0_13 : isNormCNF [[1, 11], [6, 8], [6, 12], [12, 14], [8, 11, 14]] = true := rfl
  have hr1_13 : restrictCNF [[1, 11], [6, 8], [12, 14], [6, 12, 13], [8, 11, 13, 14]] 13 true = [[1, 11], [6, 8], [12, 14]] := rfl
  have hn1_13 : isNormCNF [[1, 11], [6, 8], [12, 14]] = true := rfl
  have hr0_14 : restrictCNF [[1, 11], [6, 8], [12, 14], [6, 12, 13], [8, 11, 13, 14]] 14 false = [[12], [1, 11], [6, 8], [8, 11, 13]] := rfl
  have hn0_14 : isNormCNF [[12], [1, 11], [6, 8], [8, 11, 13]] = true := rfl
  have hr1_14 : restrictCNF [[1, 11], [6, 8], [12, 14], [6, 12, 13], [8, 11, 13, 14]] 14 true = [[1, 11], [6, 8], [6, 12, 13]] := rfl
  have hn1_14 : isNormCNF [[1, 11], [6, 8], [6, 12, 13]] = true := rfl
  cnf_first_gate (vs := [1, 6, 8, 11, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_476) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_476) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_1244) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_1244)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_476) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_476) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1244) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1244)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_476) (fg_km4 hn hn0_1 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3478) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1244) (fg_km1_d1 hn hr1_1 rfl (le_of_ble rfl) s_K5_p_1244)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_476) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_476) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1244) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1244)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_476) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_476) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1244) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1244)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_476) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_476) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1244) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1244)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3480) (fg_km5 hn hn1_8 hr0_6 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2283 rfl (le_of_ble rfl) s_K5_p_3481) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3481) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3481)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3478) (fg_km4 hn hn0_6 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3478) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3481) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3481)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2283 rfl (le_of_ble rfl) s_K5_p_3481) (fg_km2_d2 hn hn0_6 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3483) (fg_km1_d2 hn hn0_12 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3481) (fg_km1_d2 hn hn1_12 hr1_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3481)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3485) (fg_km4 hn hn0_6 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3485) (fg_km1_d2 hn hn0_13 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3481) (fg_km1_d2 hn hn1_13 hr1_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3481)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3486) (fg_km5 hn hn1_14 hr0_6 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2283 rfl (le_of_ble rfl) s_K5_p_3481) (fg_km1_d2 hn hn0_14 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3481) (fg_km1_d2 hn hn1_14 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3481)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3480) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3480) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3478) (fg_km4 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3478)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3480) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3480) (fg_km5 hn hn0_12 hr1_8 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3488 rfl (le_of_ble rfl) s_K5_p_3480) (fg_km2_d2 hn hn1_8 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3483)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3480) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3480) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3485) (fg_km4 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3485)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3480) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3480) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3486) (fg_km5 hn hn1_14 hr1_8 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3488 rfl (le_of_ble rfl) s_K5_p_3480)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3478) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3478) (fg_km3 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3478) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3483)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3478) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3478) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3485) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3478)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3478) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3478) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3486) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3478)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3485) (fg_km4 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3485) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3483) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3483)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3486) (fg_km5 hn hn1_14 hr0_12 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3491 rfl (le_of_ble rfl) s_K5_p_3483) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3483) (fg_km1_d2 hn hn1_14 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3483)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3485) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3485) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3486) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3485)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_3493 : FcLB (evalCNF [[1, 11], [12, 14], [0, 6, 8], [6, 12, 13], [8, 11, 13, 14]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3492

theorem s_K5_p_3494 : FcLB (evalCNF [[1, 11], [6, 8], [6, 12, 13], [8, 11, 13, 14]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_450

theorem s_K5_p_3495 : FcLB (evalCNF [[1, 11], [0, 6, 8], [6, 12, 13], [8, 11, 13, 14]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3494

theorem s_K5_p_3496 : FcLB (evalCNF [[0, 6, 8], [3, 12, 14], [6, 12, 13], [8, 11, 13, 14]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3473

theorem s_K5_p_3497 : FcLB (evalCNF [[0, 6, 8], [3, 12, 14], [6, 12, 13], [8, 13, 14]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3467

theorem s_K5_p_3498 : FcLB (evalCNF [[1], [0, 6, 8], [3, 12, 14], [6, 12, 13], [8, 13, 14]]) 10 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3497

theorem s_K5_p_3499 : FcLB (evalCNF [[3, 14], [6, 8], [6, 13], [8, 11, 13, 14]]) 7 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_92

end FcKernel.Certs
