import FcKernel.CertHelpers
import FcKernel.Certs.K5_p_c0
import FcKernel.Certs.K5_p_c1
import FcKernel.Certs.K5_p_c2
import FcKernel.Certs.K5_p_c3
import FcKernel.Certs.K5_p_c4
import FcKernel.Certs.K5_p_c7
import FcKernel.Certs.K5_p_c8
import FcKernel.Certs.K5_p_c10
import FcKernel.Certs.K5_p_c12
import FcKernel.Certs.K5_p_c13
import FcKernel.Certs.K5_p_c14
import FcKernel.Certs.K5_p_c16

namespace FcKernel.Certs

theorem s_K5_p_4250 : FcLB (evalCNF [[1, 10], [6, 7], [6, 12, 13], [7, 10, 12, 14]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_626

theorem s_K5_p_4251 : FcLB (evalCNF [[1, 10], [0, 6, 7], [6, 12, 13], [7, 10, 12, 14]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4250

theorem s_K5_p_4252 : FcLB (evalCNF [[0, 6, 7], [4, 13, 14], [6, 12, 13], [7, 10, 12, 14]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4229

theorem s_K5_p_4253 : FcLB (evalCNF [[0, 6, 7], [4, 13, 14], [6, 12, 13], [7, 12, 14]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4179

theorem s_K5_p_4254 : FcLB (evalCNF [[1], [0, 6, 7], [4, 13, 14], [6, 12, 13], [7, 12, 14]]) 10 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4253

theorem s_K5_p_4255 : FcLB (evalCNF [[6, 7], [6, 13], [7, 10, 14]]) 5 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_133

theorem s_K5_p_4256 : FcLB (evalCNF [[6, 7], [6, 13], [4, 13, 14], [7, 10, 14]]) 7 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_4238 s_K5_p_4255

theorem s_K5_p_4257 : FcLB (evalCNF [[1, 10], [6, 7], [6, 13], [4, 13, 14], [7, 10, 14]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4256

theorem s_K5_p_4258 : FcLB (evalCNF [[1, 10], [6, 13], [0, 6, 7], [4, 13, 14], [7, 10, 14]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4257

theorem s_K5_p_4259 : FcLB (evalCNF [[4, 14], [6, 7], [6, 12], [7, 10, 12, 14]]) 7 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_632

theorem s_K5_p_4260 : FcLB (evalCNF [[1, 10], [6, 7], [6, 12], [7, 10, 12, 14]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_632

theorem s_K5_p_4261 : FcLB (evalCNF [[1, 10], [4, 14], [7, 10, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_4262 : FcLB (evalCNF [[1, 10], [4, 14], [7, 10, 12, 14]]) 6 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4261

theorem s_K5_p_4263 : FcLB (evalCNF [[6], [1, 10], [4, 14], [10, 12, 14]]) 6 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3077

theorem s_K5_p_4264 : FcLB (evalCNF [[4, 14], [6, 7], [6, 12], [7, 12, 14]]) 6 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_621

theorem s_K5_p_4265 : FcLB (evalCNF [[1], [4, 14], [6, 7], [6, 12], [7, 12, 14]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4264

theorem s_K5_p_4266 : FcLB (evalCNF [[6], [1, 10], [4, 14], [7, 10, 14]]) 6 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4261

theorem s_K5_p_4267 : FcLB (evalCNF [[1, 10], [6, 7], [6, 12], [7, 10, 12]]) 6 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_631

theorem s_K5_p_4268 : FcLB (evalCNF [[4], [1, 10], [6, 7], [6, 12], [7, 10, 12]]) 7 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4267

theorem s_K5_p_4269 : FcLB (evalCNF [[1], [4, 14]]) 2 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1984

theorem s_K5_p_4270 : FcLB (evalCNF [[1, 10], [4, 14]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4269

theorem s_K5_p_4271 : FcLB (evalCNF [[12], [1, 10], [4, 14]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4270

theorem s_K5_p_4272 : FcLB (evalCNF [[7], [12], [1, 10], [4, 14]]) 5 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4271

theorem s_K5_p_4273 : FcLB (evalCNF [[1], [4, 14], [6, 12]]) 4 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3098

theorem s_K5_p_4274 : FcLB (evalCNF [[1, 10], [4, 14], [6, 12]]) 5 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4273

theorem s_K5_p_4275 : FcLB (evalCNF [[1, 10], [4, 14], [6, 7], [6, 12], [7, 10, 12, 14]]) 9 :=
  have hn : isNormCNF [[1, 10], [4, 14], [6, 7], [6, 12], [7, 10, 12, 14]] = true := rfl
  have hr0_1 : restrictCNF [[1, 10], [4, 14], [6, 7], [6, 12], [7, 10, 12, 14]] 1 false = [[10], [4, 14], [6, 7], [6, 12]] := rfl
  have hn0_1 : isNormCNF [[10], [4, 14], [6, 7], [6, 12]] = true := rfl
  have hr1_1 : restrictCNF [[1, 10], [4, 14], [6, 7], [6, 12], [7, 10, 12, 14]] 1 true = [[4, 14], [6, 7], [6, 12], [7, 10, 12, 14]] := rfl
  have hr0_4 : restrictCNF [[1, 10], [4, 14], [6, 7], [6, 12], [7, 10, 12, 14]] 4 false = [[14], [1, 10], [6, 7], [6, 12]] := rfl
  have hn0_4 : isNormCNF [[14], [1, 10], [6, 7], [6, 12]] = true := rfl
  have hr1_4 : restrictCNF [[1, 10], [4, 14], [6, 7], [6, 12], [7, 10, 12, 14]] 4 true = [[1, 10], [6, 7], [6, 12], [7, 10, 12, 14]] := rfl
  have hn1_4 : isNormCNF [[1, 10], [6, 7], [6, 12], [7, 10, 12, 14]] = true := rfl
  have hr0_6 : restrictCNF [[1, 10], [4, 14], [6, 7], [6, 12], [7, 10, 12, 14]] 6 false = [[7], [12], [1, 10], [4, 14]] := rfl
  have hn0_6 : isNormCNF [[7], [12], [1, 10], [4, 14]] = true := rfl
  have hr1_6 : restrictCNF [[1, 10], [4, 14], [6, 7], [6, 12], [7, 10, 12, 14]] 6 true = [[1, 10], [4, 14], [7, 10, 12, 14]] := rfl
  have hn1_6 : isNormCNF [[1, 10], [4, 14], [7, 10, 12, 14]] = true := rfl
  have hr0_7 : restrictCNF [[1, 10], [4, 14], [6, 7], [6, 12], [7, 10, 12, 14]] 7 false = [[6], [1, 10], [4, 14], [10, 12, 14]] := rfl
  have hn0_7 : isNormCNF [[6], [1, 10], [4, 14], [10, 12, 14]] = true := rfl
  have hr1_7 : restrictCNF [[1, 10], [4, 14], [6, 7], [6, 12], [7, 10, 12, 14]] 7 true = [[1, 10], [4, 14], [6, 12]] := rfl
  have hn1_7 : isNormCNF [[1, 10], [4, 14], [6, 12]] = true := rfl
  have hr0_10 : restrictCNF [[1, 10], [4, 14], [6, 7], [6, 12], [7, 10, 12, 14]] 10 false = [[1], [4, 14], [6, 7], [6, 12], [7, 12, 14]] := rfl
  have hn0_10 : isNormCNF [[1], [4, 14], [6, 7], [6, 12], [7, 12, 14]] = true := rfl
  have hr1_10 : restrictCNF [[1, 10], [4, 14], [6, 7], [6, 12], [7, 10, 12, 14]] 10 true = [[4, 14], [6, 7], [6, 12]] := rfl
  have hn1_10 : isNormCNF [[4, 14], [6, 7], [6, 12]] = true := rfl
  have hr0_12 : restrictCNF [[1, 10], [4, 14], [6, 7], [6, 12], [7, 10, 12, 14]] 12 false = [[6], [1, 10], [4, 14], [7, 10, 14]] := rfl
  have hn0_12 : isNormCNF [[6], [1, 10], [4, 14], [7, 10, 14]] = true := rfl
  have hr1_12 : restrictCNF [[1, 10], [4, 14], [6, 7], [6, 12], [7, 10, 12, 14]] 12 true = [[1, 10], [4, 14], [6, 7]] := rfl
  have hn1_12 : isNormCNF [[1, 10], [4, 14], [6, 7]] = true := rfl
  have hr0_14 : restrictCNF [[1, 10], [4, 14], [6, 7], [6, 12], [7, 10, 12, 14]] 14 false = [[4], [1, 10], [6, 7], [6, 12], [7, 10, 12]] := rfl
  have hn0_14 : isNormCNF [[4], [1, 10], [6, 7], [6, 12], [7, 10, 12]] = true := rfl
  have hr1_14 : restrictCNF [[1, 10], [4, 14], [6, 7], [6, 12], [7, 10, 12, 14]] 14 true = [[1, 10], [6, 7], [6, 12]] := rfl
  have hn1_14 : isNormCNF [[1, 10], [6, 7], [6, 12]] = true := rfl
  cnf_first_gate (vs := [1, 4, 6, 7, 10, 12, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km3 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_4259) (fg_km2_d2 hn hn0_1 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_4260) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_4259) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_4259)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4259) (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_4262) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4259) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_4259)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4263) (fg_km3 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_4259) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4259) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_4259)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4265) (fg_km4 hn hn0_1 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4265) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4259) (fg_km1_d1 hn hr1_1 rfl (le_of_ble rfl) s_K5_p_4259)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4266) (fg_km3 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4259) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4259) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4259)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4268) (fg_km3 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4259) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4259) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4259)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km3 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4260) (fg_km2_d2 hn hn0_4 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_4262) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4260) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_4260)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4263) (fg_km3 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_4260) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4260) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_4260)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4265) (fg_km3 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_4260) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4260) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_4260)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4266) (fg_km3 hn hn1_12 hr1_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4260) (fg_km1_d2 hn hn0_12 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4260) (fg_km1_d2 hn hn1_12 hr1_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4260)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4268) (fg_km4 hn hn0_4 hr0_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4268) (fg_km1_d2 hn hn0_14 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4260) (fg_km1_d1 hn hr1_4 rfl (le_of_ble rfl) s_K5_p_4260)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4263) (fg_km5 hn hn1_7 hr0_6 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_4272 rfl (le_of_ble rfl) s_K5_p_4262) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4262) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_4262)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4265) (fg_km4 hn hn0_6 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4265) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4262) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_4262)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4266) (fg_km5 hn hn1_12 hr0_6 hr1_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4272 rfl (le_of_ble rfl) s_K5_p_4262) (fg_km1_d2 hn hn0_12 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4262) (fg_km1_d2 hn hn1_12 hr1_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4262)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4268) (fg_km4 hn hn0_6 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4268) (fg_km1_d2 hn hn0_14 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4262) (fg_km1_d2 hn hn1_14 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4262)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4263) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_4263) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4265) (fg_km4 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4265)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4263) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4263) (fg_km2_d2 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4266) (fg_km5 hn hn1_12 hr1_7 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4274 rfl (le_of_ble rfl) s_K5_p_4263)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4263) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4263) (fg_km2_d2 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4268) (fg_km4 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4268)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4265) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4265) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4266) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4265)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4265) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4265) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4268) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4265)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4266) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4266) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4268) (fg_km4 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4268)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_4276 : FcLB (evalCNF [[1, 10], [4, 14], [6, 12], [0, 6, 7], [7, 10, 12, 14]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4275

theorem s_K5_p_4277 : FcLB (evalCNF [[4, 13], [6, 7], [6, 12, 13], [7, 10, 12]]) 7 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_625

theorem s_K5_p_4278 : FcLB (evalCNF [[1, 10], [4, 13], [6, 7], [6, 12, 13], [7, 10, 12]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4277

theorem s_K5_p_4279 : FcLB (evalCNF [[1, 10], [4, 13], [6, 12, 13], [7, 10, 12]]) 7 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_4280 : FcLB (evalCNF [[4, 13], [0, 6, 7], [6, 12, 13]]) 6 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3086

theorem s_K5_p_4281 : FcLB (evalCNF [[10], [4, 13], [0, 6, 7], [6, 12, 13]]) 7 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4280

theorem s_K5_p_4282 : FcLB (evalCNF [[4, 13], [0, 6, 7], [6, 12, 13], [7, 10, 12]]) 8 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4277

theorem s_K5_p_4283 : FcLB (evalCNF [[4, 13], [6, 7], [7, 12], [6, 12, 13]]) 6 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_624

theorem s_K5_p_4284 : FcLB (evalCNF [[4, 13], [7, 12], [0, 6, 7], [6, 12, 13]]) 7 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4283

theorem s_K5_p_4285 : FcLB (evalCNF [[1], [4, 13], [7, 12], [0, 6, 7], [6, 12, 13]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4284

theorem s_K5_p_4286 : FcLB (evalCNF [[1, 10], [0, 6, 7], [7, 10, 12]]) 6 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1876

theorem s_K5_p_4287 : FcLB (evalCNF [[13], [1, 10], [0, 6, 7], [7, 10, 12]]) 7 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4286

theorem s_K5_p_4288 : FcLB (evalCNF [[1, 10], [6, 7], [6, 12, 13], [7, 10, 12]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_625

theorem s_K5_p_4289 : FcLB (evalCNF [[1, 10], [0, 6, 7], [6, 12, 13], [7, 10, 12]]) 8 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4288

theorem s_K5_p_4290 : FcLB (evalCNF [[1, 10], [6, 12], [0, 6, 7], [7, 10, 12]]) 7 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4267

theorem s_K5_p_4291 : FcLB (evalCNF [[4], [1, 10], [6, 12], [0, 6, 7], [7, 10, 12]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4290

theorem s_K5_p_4292 : FcLB (evalCNF [[4, 13], [6, 7], [6, 13]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_4293 : FcLB (evalCNF [[10], [4, 13], [6, 7], [6, 13]]) 5 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4292

theorem s_K5_p_4294 : FcLB (evalCNF [[4, 13], [6, 7], [6, 13], [7, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_4295 : FcLB (evalCNF [[1, 10], [4, 13], [6, 7], [6, 13], [7, 10]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_4293 s_K5_p_4294

theorem s_K5_p_4296 : FcLB (evalCNF [[1, 10], [4, 13], [6, 13], [7, 10], [0, 6, 7]]) 8 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4295

theorem s_K5_p_4297 : FcLB (evalCNF [[1, 10], [4, 13], [0, 6, 7], [6, 12, 13], [7, 10, 12]]) 10 :=
  have hn : isNormCNF [[1, 10], [4, 13], [0, 6, 7], [6, 12, 13], [7, 10, 12]] = true := rfl
  have hr0_0 : restrictCNF [[1, 10], [4, 13], [0, 6, 7], [6, 12, 13], [7, 10, 12]] 0 false = [[1, 10], [4, 13], [6, 7], [6, 12, 13], [7, 10, 12]] := rfl
  have hr1_0 : restrictCNF [[1, 10], [4, 13], [0, 6, 7], [6, 12, 13], [7, 10, 12]] 0 true = [[1, 10], [4, 13], [6, 12, 13], [7, 10, 12]] := rfl
  have hn1_0 : isNormCNF [[1, 10], [4, 13], [6, 12, 13], [7, 10, 12]] = true := rfl
  have hr0_1 : restrictCNF [[1, 10], [4, 13], [0, 6, 7], [6, 12, 13], [7, 10, 12]] 1 false = [[10], [4, 13], [0, 6, 7], [6, 12, 13]] := rfl
  have hn0_1 : isNormCNF [[10], [4, 13], [0, 6, 7], [6, 12, 13]] = true := rfl
  have hr1_1 : restrictCNF [[1, 10], [4, 13], [0, 6, 7], [6, 12, 13], [7, 10, 12]] 1 true = [[4, 13], [0, 6, 7], [6, 12, 13], [7, 10, 12]] := rfl
  have hn1_1 : isNormCNF [[4, 13], [0, 6, 7], [6, 12, 13], [7, 10, 12]] = true := rfl
  have hr0_4 : restrictCNF [[1, 10], [4, 13], [0, 6, 7], [6, 12, 13], [7, 10, 12]] 4 false = [[13], [1, 10], [0, 6, 7], [7, 10, 12]] := rfl
  have hn0_4 : isNormCNF [[13], [1, 10], [0, 6, 7], [7, 10, 12]] = true := rfl
  have hr1_4 : restrictCNF [[1, 10], [4, 13], [0, 6, 7], [6, 12, 13], [7, 10, 12]] 4 true = [[1, 10], [0, 6, 7], [6, 12, 13], [7, 10, 12]] := rfl
  have hn1_4 : isNormCNF [[1, 10], [0, 6, 7], [6, 12, 13], [7, 10, 12]] = true := rfl
  have hr0_6 : restrictCNF [[1, 10], [4, 13], [0, 6, 7], [6, 12, 13], [7, 10, 12]] 6 false = [[0, 7], [1, 10], [4, 13], [12, 13], [7, 10, 12]] := rfl
  have hn0_6 : isNormCNF [[0, 7], [1, 10], [4, 13], [12, 13], [7, 10, 12]] = true := rfl
  have hr1_6 : restrictCNF [[1, 10], [4, 13], [0, 6, 7], [6, 12, 13], [7, 10, 12]] 6 true = [[1, 10], [4, 13], [7, 10, 12]] := rfl
  have hn1_6 : isNormCNF [[1, 10], [4, 13], [7, 10, 12]] = true := rfl
  have hr0_7 : restrictCNF [[1, 10], [4, 13], [0, 6, 7], [6, 12, 13], [7, 10, 12]] 7 false = [[0, 6], [1, 10], [4, 13], [10, 12], [6, 12, 13]] := rfl
  have hn0_7 : isNormCNF [[0, 6], [1, 10], [4, 13], [10, 12], [6, 12, 13]] = true := rfl
  have hr1_7 : restrictCNF [[1, 10], [4, 13], [0, 6, 7], [6, 12, 13], [7, 10, 12]] 7 true = [[1, 10], [4, 13], [6, 12, 13]] := rfl
  have hn1_7 : isNormCNF [[1, 10], [4, 13], [6, 12, 13]] = true := rfl
  have hr0_10 : restrictCNF [[1, 10], [4, 13], [0, 6, 7], [6, 12, 13], [7, 10, 12]] 10 false = [[1], [4, 13], [7, 12], [0, 6, 7], [6, 12, 13]] := rfl
  have hn0_10 : isNormCNF [[1], [4, 13], [7, 12], [0, 6, 7], [6, 12, 13]] = true := rfl
  have hr1_10 : restrictCNF [[1, 10], [4, 13], [0, 6, 7], [6, 12, 13], [7, 10, 12]] 10 true = [[4, 13], [0, 6, 7], [6, 12, 13]] := rfl
  have hn1_10 : isNormCNF [[4, 13], [0, 6, 7], [6, 12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[1, 10], [4, 13], [0, 6, 7], [6, 12, 13], [7, 10, 12]] 12 false = [[1, 10], [4, 13], [6, 13], [7, 10], [0, 6, 7]] := rfl
  have hn0_12 : isNormCNF [[1, 10], [4, 13], [6, 13], [7, 10], [0, 6, 7]] = true := rfl
  have hr1_12 : restrictCNF [[1, 10], [4, 13], [0, 6, 7], [6, 12, 13], [7, 10, 12]] 12 true = [[1, 10], [4, 13], [0, 6, 7]] := rfl
  have hn1_12 : isNormCNF [[1, 10], [4, 13], [0, 6, 7]] = true := rfl
  have hr0_13 : restrictCNF [[1, 10], [4, 13], [0, 6, 7], [6, 12, 13], [7, 10, 12]] 13 false = [[4], [1, 10], [6, 12], [0, 6, 7], [7, 10, 12]] := rfl
  have hn0_13 : isNormCNF [[4], [1, 10], [6, 12], [0, 6, 7], [7, 10, 12]] = true := rfl
  have hr1_13 : restrictCNF [[1, 10], [4, 13], [0, 6, 7], [6, 12, 13], [7, 10, 12]] 13 true = [[1, 10], [0, 6, 7], [7, 10, 12]] := rfl
  have hn1_13 : isNormCNF [[1, 10], [0, 6, 7], [7, 10, 12]] = true := rfl
  cnf_first_gate (vs := [0, 1, 4, 6, 7, 10, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_4278) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_4278) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_4279) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_4279)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_4278) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_4278) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_4279) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_4279)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4278) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_4278) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4279) (fg_km4 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_2088)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4278) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_4278) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4279) (fg_km4 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_3116)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4278) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_4278) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4279) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_4279)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4278) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4278) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4279) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4279)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4278) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4278) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4279) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4279)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_4281) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_4281) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_4282) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_4282)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4281) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_4281) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4282) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_4282)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4281) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_4281) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4282) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_4282)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4281) (fg_km4 hn hn0_1 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4285) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4282) (fg_km1_d1 hn hr1_1 rfl (le_of_ble rfl) s_K5_p_4282)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4281) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4281) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4282) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4282)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4281) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4281) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4282) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4282)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4287) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_4287) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4289) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_4289)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4287) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_4287) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4289) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_4289)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4287) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_4287) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4289) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_4289)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4287) (fg_km1_d2 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4287) (fg_km1_d2 hn hn0_12 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4289) (fg_km1_d2 hn hn1_12 hr1_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4289)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4287) (fg_km4 hn hn0_4 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4291) (fg_km1_d2 hn hn0_13 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4289) (fg_km1_d1 hn hr1_4 rfl (le_of_ble rfl) s_K5_p_4289)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2088) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2088) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_3116) (fg_km3 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2088)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2088) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2088) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4285) (fg_km3 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2088)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2088) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2088) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4296) (fg_km3 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2088)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2088) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2088) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4291) (fg_km3 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2088)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3116) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3116) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4285) (fg_km3 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3116)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3116) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3116) (fg_km2_d2 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4296) (fg_km3 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3116)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3116) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3116) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4291) (fg_km3 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3116)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4285) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4285) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4296) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4285)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4285) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4285) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4291) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4285)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4296) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4296) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4291) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4296)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
theorem s_K5_p_4298 : FcLB (evalCNF [[1, 10], [0, 6, 7], [4, 13, 14], [6, 12, 13], [7, 10, 12, 14]]) 12 :=
  have hn : isNormCNF [[1, 10], [0, 6, 7], [4, 13, 14], [6, 12, 13], [7, 10, 12, 14]] = true := rfl
  have hr0_0 : restrictCNF [[1, 10], [0, 6, 7], [4, 13, 14], [6, 12, 13], [7, 10, 12, 14]] 0 false = [[1, 10], [6, 7], [4, 13, 14], [6, 12, 13], [7, 10, 12, 14]] := rfl
  have hr1_0 : restrictCNF [[1, 10], [0, 6, 7], [4, 13, 14], [6, 12, 13], [7, 10, 12, 14]] 0 true = [[1, 10], [4, 13, 14], [6, 12, 13], [7, 10, 12, 14]] := rfl
  have hn1_0 : isNormCNF [[1, 10], [4, 13, 14], [6, 12, 13], [7, 10, 12, 14]] = true := rfl
  have hr0_1 : restrictCNF [[1, 10], [0, 6, 7], [4, 13, 14], [6, 12, 13], [7, 10, 12, 14]] 1 false = [[10], [0, 6, 7], [4, 13, 14], [6, 12, 13]] := rfl
  have hn0_1 : isNormCNF [[10], [0, 6, 7], [4, 13, 14], [6, 12, 13]] = true := rfl
  have hr1_1 : restrictCNF [[1, 10], [0, 6, 7], [4, 13, 14], [6, 12, 13], [7, 10, 12, 14]] 1 true = [[0, 6, 7], [4, 13, 14], [6, 12, 13], [7, 10, 12, 14]] := rfl
  have hn1_1 : isNormCNF [[0, 6, 7], [4, 13, 14], [6, 12, 13], [7, 10, 12, 14]] = true := rfl
  have hr0_4 : restrictCNF [[1, 10], [0, 6, 7], [4, 13, 14], [6, 12, 13], [7, 10, 12, 14]] 4 false = [[1, 10], [13, 14], [0, 6, 7], [6, 12, 13], [7, 10, 12, 14]] := rfl
  have hn0_4 : isNormCNF [[1, 10], [13, 14], [0, 6, 7], [6, 12, 13], [7, 10, 12, 14]] = true := rfl
  have hr1_4 : restrictCNF [[1, 10], [0, 6, 7], [4, 13, 14], [6, 12, 13], [7, 10, 12, 14]] 4 true = [[1, 10], [0, 6, 7], [6, 12, 13], [7, 10, 12, 14]] := rfl
  have hn1_4 : isNormCNF [[1, 10], [0, 6, 7], [6, 12, 13], [7, 10, 12, 14]] = true := rfl
  have hr0_6 : restrictCNF [[1, 10], [0, 6, 7], [4, 13, 14], [6, 12, 13], [7, 10, 12, 14]] 6 false = [[0, 7], [1, 10], [12, 13], [4, 13, 14], [7, 10, 12, 14]] := rfl
  have hn0_6 : isNormCNF [[0, 7], [1, 10], [12, 13], [4, 13, 14], [7, 10, 12, 14]] = true := rfl
  have hr1_6 : restrictCNF [[1, 10], [0, 6, 7], [4, 13, 14], [6, 12, 13], [7, 10, 12, 14]] 6 true = [[1, 10], [4, 13, 14], [7, 10, 12, 14]] := rfl
  have hn1_6 : isNormCNF [[1, 10], [4, 13, 14], [7, 10, 12, 14]] = true := rfl
  have hr0_7 : restrictCNF [[1, 10], [0, 6, 7], [4, 13, 14], [6, 12, 13], [7, 10, 12, 14]] 7 false = [[0, 6], [1, 10], [4, 13, 14], [6, 12, 13], [10, 12, 14]] := rfl
  have hn0_7 : isNormCNF [[0, 6], [1, 10], [4, 13, 14], [6, 12, 13], [10, 12, 14]] = true := rfl
  have hr1_7 : restrictCNF [[1, 10], [0, 6, 7], [4, 13, 14], [6, 12, 13], [7, 10, 12, 14]] 7 true = [[1, 10], [4, 13, 14], [6, 12, 13]] := rfl
  have hn1_7 : isNormCNF [[1, 10], [4, 13, 14], [6, 12, 13]] = true := rfl
  have hr0_10 : restrictCNF [[1, 10], [0, 6, 7], [4, 13, 14], [6, 12, 13], [7, 10, 12, 14]] 10 false = [[1], [0, 6, 7], [4, 13, 14], [6, 12, 13], [7, 12, 14]] := rfl
  have hn0_10 : isNormCNF [[1], [0, 6, 7], [4, 13, 14], [6, 12, 13], [7, 12, 14]] = true := rfl
  have hr1_10 : restrictCNF [[1, 10], [0, 6, 7], [4, 13, 14], [6, 12, 13], [7, 10, 12, 14]] 10 true = [[0, 6, 7], [4, 13, 14], [6, 12, 13]] := rfl
  have hn1_10 : isNormCNF [[0, 6, 7], [4, 13, 14], [6, 12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[1, 10], [0, 6, 7], [4, 13, 14], [6, 12, 13], [7, 10, 12, 14]] 12 false = [[1, 10], [6, 13], [0, 6, 7], [4, 13, 14], [7, 10, 14]] := rfl
  have hn0_12 : isNormCNF [[1, 10], [6, 13], [0, 6, 7], [4, 13, 14], [7, 10, 14]] = true := rfl
  have hr1_12 : restrictCNF [[1, 10], [0, 6, 7], [4, 13, 14], [6, 12, 13], [7, 10, 12, 14]] 12 true = [[1, 10], [0, 6, 7], [4, 13, 14]] := rfl
  have hn1_12 : isNormCNF [[1, 10], [0, 6, 7], [4, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[1, 10], [0, 6, 7], [4, 13, 14], [6, 12, 13], [7, 10, 12, 14]] 13 false = [[1, 10], [4, 14], [6, 12], [0, 6, 7], [7, 10, 12, 14]] := rfl
  have hn0_13 : isNormCNF [[1, 10], [4, 14], [6, 12], [0, 6, 7], [7, 10, 12, 14]] = true := rfl
  have hr1_13 : restrictCNF [[1, 10], [0, 6, 7], [4, 13, 14], [6, 12, 13], [7, 10, 12, 14]] 13 true = [[1, 10], [0, 6, 7], [7, 10, 12, 14]] := rfl
  have hn1_13 : isNormCNF [[1, 10], [0, 6, 7], [7, 10, 12, 14]] = true := rfl
  have hr0_14 : restrictCNF [[1, 10], [0, 6, 7], [4, 13, 14], [6, 12, 13], [7, 10, 12, 14]] 14 false = [[1, 10], [4, 13], [0, 6, 7], [6, 12, 13], [7, 10, 12]] := rfl
  have hn0_14 : isNormCNF [[1, 10], [4, 13], [0, 6, 7], [6, 12, 13], [7, 10, 12]] = true := rfl
  have hr1_14 : restrictCNF [[1, 10], [0, 6, 7], [4, 13, 14], [6, 12, 13], [7, 10, 12, 14]] 14 true = [[1, 10], [0, 6, 7], [6, 12, 13]] := rfl
  have hn1_14 : isNormCNF [[1, 10], [0, 6, 7], [6, 12, 13]] = true := rfl
  cnf_first_gate (vs := [0, 1, 4, 6, 7, 10, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_4230) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_4230) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_4233) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_4233)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_4230) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_4230) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_4233) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_4233)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4230) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_4230) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4233) (fg_km4 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_2047)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4230) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_4230) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4233) (fg_km4 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_3122)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4230) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_4230) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4233) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_4233)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4230) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4230) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4233) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4233)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4230) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4230) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4233) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4233)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4230) (fg_km1_d2 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4230) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4233) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4233)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_4249) (fg_km2_d2 hn hn0_1 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_4251) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_4252) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_4252)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_2047) (fg_km3 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_4252) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4252) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_4252)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_3122) (fg_km3 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_4252) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4252) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_4252)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4254) (fg_km4 hn hn0_1 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4254) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4252) (fg_km1_d1 hn hr1_1 rfl (le_of_ble rfl) s_K5_p_4252)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4258) (fg_km3 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4252) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4252) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4252)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4276) (fg_km3 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4252) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4252) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4252)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4297) (fg_km3 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4252) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4252) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4252)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4249) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_4249) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4251) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_4251)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4249) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_4249) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4251) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_4251)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4249) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_4249) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4251) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_4251)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4249) (fg_km1_d2 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4249) (fg_km1_d2 hn hn0_12 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4251) (fg_km1_d2 hn hn1_12 hr1_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4251)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4249) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_4249) (fg_km1_d2 hn hn0_13 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4251) (fg_km4 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4276)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4249) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_4249) (fg_km1_d2 hn hn0_14 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4251) (fg_km4 hn hn1_4 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4297)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2047) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2047) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_3122) (fg_km3 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2047)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2047) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2047) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4254) (fg_km3 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2047)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2047) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2047) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4258) (fg_km3 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2047)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2047) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2047) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4276) (fg_km3 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2047)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2047) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2047) (fg_km2_d2 hn hn1_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4297) (fg_km3 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2047)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3122) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3122) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4254) (fg_km3 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3122)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3122) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3122) (fg_km2_d2 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4258) (fg_km3 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3122)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3122) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3122) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4276) (fg_km3 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3122)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3122) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3122) (fg_km2_d2 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4297) (fg_km3 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3122)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4254) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4254) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4258) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4254)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4254) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4254) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4276) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4254)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4254) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4254) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4297) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4254)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4258) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4258) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4276) (fg_km4 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4276)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4258) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4258) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4297) (fg_km4 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4297)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4276) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4276) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4297) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4276)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_4299 : FcLB (evalCNF [[1, 10], [0, 6, 7], [4, 13, 14], [6, 12, 13], [3, 7, 10, 12, 14]]) 13 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4298

theorem s_K5_p_4300 : FcLB (evalCNF [[1, 10], [0, 6, 7], [4, 13, 14], [2, 6, 12, 13], [3, 7, 10, 12, 14]]) 14 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4299

theorem s_K5_p_4301 : FcLB (evalCNF [[6, 7], [1, 10, 11], [6, 12, 13], [4, 11, 13, 14], [3, 7, 10, 12, 14]]) 13 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4172

theorem s_K5_p_4302 : FcLB (evalCNF [[0, 6, 7], [1, 10, 11], [6, 12, 13], [4, 11, 13, 14], [3, 7, 10, 12, 14]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4301

theorem s_K5_p_4303 : FcLB (evalCNF [[6, 7], [10, 11], [2, 6, 12, 13], [4, 11, 13, 14], [7, 10, 12, 14]]) 12 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4171

theorem s_K5_p_4304 : FcLB (evalCNF [[6, 7], [1, 10, 11], [2, 6, 12, 13], [4, 11, 13, 14], [7, 10, 12, 14]]) 13 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4303

theorem s_K5_p_4305 : FcLB (evalCNF [[0, 6, 7], [1, 10, 11], [2, 6, 12, 13], [4, 11, 13, 14], [7, 10, 12, 14]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4304

theorem s_K5_p_4306 : FcLB (evalCNF [[6, 7], [10, 11], [6, 12, 13], [11, 13, 14], [3, 7, 10, 12, 14]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_641

theorem s_K5_p_4307 : FcLB (evalCNF [[6, 7], [10, 11], [11, 13, 14], [2, 6, 12, 13], [3, 7, 10, 12, 14]]) 12 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4306

theorem s_K5_p_4308 : FcLB (evalCNF [[6, 7], [1, 10, 11], [11, 13, 14], [2, 6, 12, 13], [3, 7, 10, 12, 14]]) 13 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4307

theorem s_K5_p_4309 : FcLB (evalCNF [[0, 6, 7], [1, 10, 11], [11, 13, 14], [2, 6, 12, 13], [3, 7, 10, 12, 14]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4308

theorem s_K5_p_4310 : FcLB (evalCNF [[6, 7], [10, 11], [2, 6, 13], [7, 10, 14], [11, 13, 14]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_144

theorem s_K5_p_4311 : FcLB (evalCNF [[6, 7], [1, 10, 11], [2, 6, 13], [7, 10, 14], [11, 13, 14]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4310

theorem s_K5_p_4312 : FcLB (evalCNF [[1, 10, 11], [2, 6, 13], [7, 10, 14], [11, 13, 14]]) 9 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1894

theorem s_K5_p_4313 : FcLB (evalCNF [[0, 6], [10, 11], [10, 14], [2, 6, 13], [11, 13, 14]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3129

theorem s_K5_p_4314 : FcLB (evalCNF [[0, 6], [10, 14], [1, 10, 11], [2, 6, 13], [11, 13, 14]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4313

theorem s_K5_p_4315 : FcLB (evalCNF [[10, 11], [0, 6, 7], [2, 6, 13], [7, 10, 14], [11, 13, 14]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4310

theorem s_K5_p_4316 : FcLB (evalCNF [[6, 7], [6, 13], [11, 13, 14]]) 5 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_132

theorem s_K5_p_4317 : FcLB (evalCNF [[6, 7], [6, 13], [7, 10, 14], [11, 13, 14]]) 7 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_4210 s_K5_p_4316

theorem s_K5_p_4318 : FcLB (evalCNF [[6, 7], [2, 6, 13], [7, 10, 14], [11, 13, 14]]) 8 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4317

theorem s_K5_p_4319 : FcLB (evalCNF [[0, 6, 7], [2, 6, 13], [7, 10, 14], [11, 13, 14]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4318

theorem s_K5_p_4320 : FcLB (evalCNF [[1, 11], [7, 14], [0, 6, 7], [2, 6, 13], [11, 13, 14]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4214

theorem s_K5_p_4321 : FcLB (evalCNF [[10], [6, 7], [13, 14]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1189

theorem s_K5_p_4322 : FcLB (evalCNF [[1, 10], [6, 7], [13, 14], [7, 10, 14]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 6) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_K5_p_170 s_K5_p_1899 s_K5_p_4321 s_K5_p_1901 s_K5_p_1905

theorem s_K5_p_4323 : FcLB (evalCNF [[1, 10], [6, 7], [13, 14], [2, 6, 13], [7, 10, 14]]) 9 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_4239 s_K5_p_4322

theorem s_K5_p_4324 : FcLB (evalCNF [[1, 10], [13, 14], [0, 6, 7], [2, 6, 13], [7, 10, 14]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4323

theorem s_K5_p_4325 : FcLB (evalCNF [[6, 7], [6, 13], [1, 10, 11], [7, 10, 14], [11, 13, 14]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_144

theorem s_K5_p_4326 : FcLB (evalCNF [[6, 13], [0, 6, 7], [1, 10, 11], [7, 10, 14], [11, 13, 14]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4325

theorem s_K5_p_4327 : FcLB (evalCNF [[0, 6, 7], [1, 10, 11], [7, 10, 14], [11, 13, 14]]) 9 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1910

theorem s_K5_p_4328 : FcLB (evalCNF [[6, 7], [10, 11], [11, 14], [7, 10, 14]]) 6 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_628

theorem s_K5_p_4329 : FcLB (evalCNF [[2, 6], [6, 7], [10, 11], [11, 14], [7, 10, 14]]) 8 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_633 s_K5_p_4328

theorem s_K5_p_4330 : FcLB (evalCNF [[2, 6], [6, 7], [11, 14], [1, 10, 11], [7, 10, 14]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4329

theorem s_K5_p_4331 : FcLB (evalCNF [[2, 6], [11, 14], [0, 6, 7], [1, 10, 11], [7, 10, 14]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4330

theorem s_K5_p_4332 : FcLB (evalCNF [[6, 7], [7, 10], [10, 11], [11, 13], [2, 6, 13]]) 8 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_143

theorem s_K5_p_4333 : FcLB (evalCNF [[6, 7], [7, 10], [11, 13], [1, 10, 11], [2, 6, 13]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4332

theorem s_K5_p_4334 : FcLB (evalCNF [[7, 10], [11, 13], [0, 6, 7], [1, 10, 11], [2, 6, 13]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4333

set_option maxHeartbeats 4000000 in
theorem s_K5_p_4335 : FcLB (evalCNF [[0, 6, 7], [1, 10, 11], [2, 6, 13], [7, 10, 14], [11, 13, 14]]) 12 :=
  have hn : isNormCNF [[0, 6, 7], [1, 10, 11], [2, 6, 13], [7, 10, 14], [11, 13, 14]] = true := rfl
  have hr0_0 : restrictCNF [[0, 6, 7], [1, 10, 11], [2, 6, 13], [7, 10, 14], [11, 13, 14]] 0 false = [[6, 7], [1, 10, 11], [2, 6, 13], [7, 10, 14], [11, 13, 14]] := rfl
  have hr1_0 : restrictCNF [[0, 6, 7], [1, 10, 11], [2, 6, 13], [7, 10, 14], [11, 13, 14]] 0 true = [[1, 10, 11], [2, 6, 13], [7, 10, 14], [11, 13, 14]] := rfl
  have hn1_0 : isNormCNF [[1, 10, 11], [2, 6, 13], [7, 10, 14], [11, 13, 14]] = true := rfl
  have hr0_1 : restrictCNF [[0, 6, 7], [1, 10, 11], [2, 6, 13], [7, 10, 14], [11, 13, 14]] 1 false = [[10, 11], [0, 6, 7], [2, 6, 13], [7, 10, 14], [11, 13, 14]] := rfl
  have hn0_1 : isNormCNF [[10, 11], [0, 6, 7], [2, 6, 13], [7, 10, 14], [11, 13, 14]] = true := rfl
  have hr1_1 : restrictCNF [[0, 6, 7], [1, 10, 11], [2, 6, 13], [7, 10, 14], [11, 13, 14]] 1 true = [[0, 6, 7], [2, 6, 13], [7, 10, 14], [11, 13, 14]] := rfl
  have hn1_1 : isNormCNF [[0, 6, 7], [2, 6, 13], [7, 10, 14], [11, 13, 14]] = true := rfl
  have hr0_2 : restrictCNF [[0, 6, 7], [1, 10, 11], [2, 6, 13], [7, 10, 14], [11, 13, 14]] 2 false = [[6, 13], [0, 6, 7], [1, 10, 11], [7, 10, 14], [11, 13, 14]] := rfl
  have hn0_2 : isNormCNF [[6, 13], [0, 6, 7], [1, 10, 11], [7, 10, 14], [11, 13, 14]] = true := rfl
  have hr1_2 : restrictCNF [[0, 6, 7], [1, 10, 11], [2, 6, 13], [7, 10, 14], [11, 13, 14]] 2 true = [[0, 6, 7], [1, 10, 11], [7, 10, 14], [11, 13, 14]] := rfl
  have hn1_2 : isNormCNF [[0, 6, 7], [1, 10, 11], [7, 10, 14], [11, 13, 14]] = true := rfl
  have hr0_6 : restrictCNF [[0, 6, 7], [1, 10, 11], [2, 6, 13], [7, 10, 14], [11, 13, 14]] 6 false = [[0, 7], [2, 13], [1, 10, 11], [7, 10, 14], [11, 13, 14]] := rfl
  have hn0_6 : isNormCNF [[0, 7], [2, 13], [1, 10, 11], [7, 10, 14], [11, 13, 14]] = true := rfl
  have hr1_6 : restrictCNF [[0, 6, 7], [1, 10, 11], [2, 6, 13], [7, 10, 14], [11, 13, 14]] 6 true = [[1, 10, 11], [7, 10, 14], [11, 13, 14]] := rfl
  have hn1_6 : isNormCNF [[1, 10, 11], [7, 10, 14], [11, 13, 14]] = true := rfl
  have hr0_7 : restrictCNF [[0, 6, 7], [1, 10, 11], [2, 6, 13], [7, 10, 14], [11, 13, 14]] 7 false = [[0, 6], [10, 14], [1, 10, 11], [2, 6, 13], [11, 13, 14]] := rfl
  have hn0_7 : isNormCNF [[0, 6], [10, 14], [1, 10, 11], [2, 6, 13], [11, 13, 14]] = true := rfl
  have hr1_7 : restrictCNF [[0, 6, 7], [1, 10, 11], [2, 6, 13], [7, 10, 14], [11, 13, 14]] 7 true = [[1, 10, 11], [2, 6, 13], [11, 13, 14]] := rfl
  have hn1_7 : isNormCNF [[1, 10, 11], [2, 6, 13], [11, 13, 14]] = true := rfl
  have hr0_10 : restrictCNF [[0, 6, 7], [1, 10, 11], [2, 6, 13], [7, 10, 14], [11, 13, 14]] 10 false = [[1, 11], [7, 14], [0, 6, 7], [2, 6, 13], [11, 13, 14]] := rfl
  have hn0_10 : isNormCNF [[1, 11], [7, 14], [0, 6, 7], [2, 6, 13], [11, 13, 14]] = true := rfl
  have hr1_10 : restrictCNF [[0, 6, 7], [1, 10, 11], [2, 6, 13], [7, 10, 14], [11, 13, 14]] 10 true = [[0, 6, 7], [2, 6, 13], [11, 13, 14]] := rfl
  have hn1_10 : isNormCNF [[0, 6, 7], [2, 6, 13], [11, 13, 14]] = true := rfl
  have hr0_11 : restrictCNF [[0, 6, 7], [1, 10, 11], [2, 6, 13], [7, 10, 14], [11, 13, 14]] 11 false = [[1, 10], [13, 14], [0, 6, 7], [2, 6, 13], [7, 10, 14]] := rfl
  have hn0_11 : isNormCNF [[1, 10], [13, 14], [0, 6, 7], [2, 6, 13], [7, 10, 14]] = true := rfl
  have hr1_11 : restrictCNF [[0, 6, 7], [1, 10, 11], [2, 6, 13], [7, 10, 14], [11, 13, 14]] 11 true = [[0, 6, 7], [2, 6, 13], [7, 10, 14]] := rfl
  have hn1_11 : isNormCNF [[0, 6, 7], [2, 6, 13], [7, 10, 14]] = true := rfl
  have hr0_13 : restrictCNF [[0, 6, 7], [1, 10, 11], [2, 6, 13], [7, 10, 14], [11, 13, 14]] 13 false = [[2, 6], [11, 14], [0, 6, 7], [1, 10, 11], [7, 10, 14]] := rfl
  have hn0_13 : isNormCNF [[2, 6], [11, 14], [0, 6, 7], [1, 10, 11], [7, 10, 14]] = true := rfl
  have hr1_13 : restrictCNF [[0, 6, 7], [1, 10, 11], [2, 6, 13], [7, 10, 14], [11, 13, 14]] 13 true = [[0, 6, 7], [1, 10, 11], [7, 10, 14]] := rfl
  have hn1_13 : isNormCNF [[0, 6, 7], [1, 10, 11], [7, 10, 14]] = true := rfl
  have hr0_14 : restrictCNF [[0, 6, 7], [1, 10, 11], [2, 6, 13], [7, 10, 14], [11, 13, 14]] 14 false = [[7, 10], [11, 13], [0, 6, 7], [1, 10, 11], [2, 6, 13]] := rfl
  have hn0_14 : isNormCNF [[7, 10], [11, 13], [0, 6, 7], [1, 10, 11], [2, 6, 13]] = true := rfl
  have hr1_14 : restrictCNF [[0, 6, 7], [1, 10, 11], [2, 6, 13], [7, 10, 14], [11, 13, 14]] 14 true = [[0, 6, 7], [1, 10, 11], [2, 6, 13]] := rfl
  have hn1_14 : isNormCNF [[0, 6, 7], [1, 10, 11], [2, 6, 13]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 6, 7, 10, 11, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_4311) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_4311) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_4312) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_4312)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_4311) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_4311) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_4312) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_4312)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4311) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_4311) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4312) (fg_km4 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_1919)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4311) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_4311) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4312) (fg_km4 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4314)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4311) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_4311) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4312) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_4312)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4311) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_4311) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4312) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_4312)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4311) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4311) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4312) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4312)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4311) (fg_km1_d2 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4311) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4312) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4312)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_4315) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_4315) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_4319) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_4319)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4315) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_4315) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4319) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_4319)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4315) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_4315) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4319) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_4319)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4315) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_4315) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4319) (fg_km4 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4320)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4315) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_4315) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4319) (fg_km4 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4324)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4315) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4315) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4319) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4319)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4315) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4315) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4319) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4319)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4326) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_4326) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4327) (fg_km4 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_1919)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4326) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_4326) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4327) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_4327)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4326) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_4326) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4327) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_4327)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4326) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_4326) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4327) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_4327)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4326) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_4326) (fg_km1_d2 hn hn0_13 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4327) (fg_km4 hn hn1_2 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4331)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4326) (fg_km1_d2 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4326) (fg_km1_d2 hn hn0_14 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4327) (fg_km1_d2 hn hn1_14 hr1_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4327)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_1919) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_1919) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4314) (fg_km3 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_1919)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1919) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1919) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4320) (fg_km3 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1919)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1919) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1919) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4324) (fg_km3 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1919)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1919) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1919) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4331) (fg_km3 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1919)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1919) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1919) (fg_km2_d2 hn hn1_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4334) (fg_km3 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1919)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4314) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_4314) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4320) (fg_km3 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_4314)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4314) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_4314) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4324) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_4314)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4314) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4314) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4331) (fg_km3 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4314)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4314) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4314) (fg_km2_d2 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4334) (fg_km3 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4314)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4320) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_4320) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4324) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_4320)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4320) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4320) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4331) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4320)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4320) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4320) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4334) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4320)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4324) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4324) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4331) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4324)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4324) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4324) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4334) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4324)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4331) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4331) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4334) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4331)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_4336 : FcLB (evalCNF [[0, 6, 7], [1, 10, 11], [2, 6, 13], [7, 10, 14], [4, 11, 13, 14]]) 13 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4335

theorem s_K5_p_4337 : FcLB (evalCNF [[0, 6, 7], [1, 10, 11], [2, 6, 13], [3, 7, 10, 14], [4, 11, 13, 14]]) 14 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4336

theorem s_K5_p_4338 : FcLB (evalCNF [[6, 7], [6, 12], [10, 11], [4, 11, 14], [7, 10, 12, 14]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_635

theorem s_K5_p_4339 : FcLB (evalCNF [[6, 7], [6, 12], [4, 11, 14], [7, 10, 12, 14]]) 8 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4259

theorem s_K5_p_4340 : FcLB (evalCNF [[1, 11], [6, 7], [6, 12], [4, 11, 14], [7, 12, 14]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4218

theorem s_K5_p_4341 : FcLB (evalCNF [[6, 7], [6, 12], [11, 14], [1, 10, 11], [7, 10, 12, 14]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_635

theorem s_K5_p_4342 : FcLB (evalCNF [[6, 7], [6, 12], [1, 10, 11], [7, 10, 12, 14]]) 8 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4260

theorem s_K5_p_4343 : FcLB (evalCNF [[11], [6, 7], [6, 12], [7, 12]]) 5 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_620

theorem s_K5_p_4344 : FcLB (evalCNF [[6, 7], [6, 12], [10, 11], [7, 10, 12]]) 6 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4343

theorem s_K5_p_4345 : FcLB (evalCNF [[4, 11], [6, 7], [6, 12], [10, 11], [7, 10, 12]]) 8 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_634 s_K5_p_4344

theorem s_K5_p_4346 : FcLB (evalCNF [[4, 11], [6, 7], [6, 12], [1, 10, 11], [7, 10, 12]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4345

theorem s_K5_p_4347 : FcLB (evalCNF [[10, 11], [4, 11, 14], [10, 12, 14]]) 6 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_445

theorem s_K5_p_4348 : FcLB (evalCNF [[1, 10, 11], [4, 11, 14], [10, 12, 14]]) 7 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4347

theorem s_K5_p_4349 : FcLB (evalCNF [[6], [1, 10, 11], [4, 11, 14], [10, 12, 14]]) 8 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4348

theorem s_K5_p_4350 : FcLB (evalCNF [[1, 10, 11], [4, 11, 14], [7, 10, 12, 14]]) 8 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2113

theorem s_K5_p_4351 : FcLB (evalCNF [[6], [1, 10, 11], [4, 11, 14], [7, 10, 14]]) 8 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2113

theorem s_K5_p_4352 : FcLB (evalCNF [[10, 14], [1, 10, 11], [4, 11, 14]]) 6 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3011

theorem s_K5_p_4353 : FcLB (evalCNF [[6], [10, 14], [1, 10, 11], [4, 11, 14]]) 7 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4352

theorem s_K5_p_4354 : FcLB (evalCNF [[6, 7], [6, 12], [1, 10, 11], [4, 11, 14], [7, 10, 12, 14]]) 11 :=
  have hn : isNormCNF [[6, 7], [6, 12], [1, 10, 11], [4, 11, 14], [7, 10, 12, 14]] = true := rfl
  have hr0_1 : restrictCNF [[6, 7], [6, 12], [1, 10, 11], [4, 11, 14], [7, 10, 12, 14]] 1 false = [[6, 7], [6, 12], [10, 11], [4, 11, 14], [7, 10, 12, 14]] := rfl
  have hr1_1 : restrictCNF [[6, 7], [6, 12], [1, 10, 11], [4, 11, 14], [7, 10, 12, 14]] 1 true = [[6, 7], [6, 12], [4, 11, 14], [7, 10, 12, 14]] := rfl
  have hn1_1 : isNormCNF [[6, 7], [6, 12], [4, 11, 14], [7, 10, 12, 14]] = true := rfl
  have hr0_4 : restrictCNF [[6, 7], [6, 12], [1, 10, 11], [4, 11, 14], [7, 10, 12, 14]] 4 false = [[6, 7], [6, 12], [11, 14], [1, 10, 11], [7, 10, 12, 14]] := rfl
  have hn0_4 : isNormCNF [[6, 7], [6, 12], [11, 14], [1, 10, 11], [7, 10, 12, 14]] = true := rfl
  have hr1_4 : restrictCNF [[6, 7], [6, 12], [1, 10, 11], [4, 11, 14], [7, 10, 12, 14]] 4 true = [[6, 7], [6, 12], [1, 10, 11], [7, 10, 12, 14]] := rfl
  have hn1_4 : isNormCNF [[6, 7], [6, 12], [1, 10, 11], [7, 10, 12, 14]] = true := rfl
  have hr0_6 : restrictCNF [[6, 7], [6, 12], [1, 10, 11], [4, 11, 14], [7, 10, 12, 14]] 6 false = [[7], [12], [1, 10, 11], [4, 11, 14]] := rfl
  have hn0_6 : isNormCNF [[7], [12], [1, 10, 11], [4, 11, 14]] = true := rfl
  have hr1_6 : restrictCNF [[6, 7], [6, 12], [1, 10, 11], [4, 11, 14], [7, 10, 12, 14]] 6 true = [[1, 10, 11], [4, 11, 14], [7, 10, 12, 14]] := rfl
  have hn1_6 : isNormCNF [[1, 10, 11], [4, 11, 14], [7, 10, 12, 14]] = true := rfl
  have hr0_7 : restrictCNF [[6, 7], [6, 12], [1, 10, 11], [4, 11, 14], [7, 10, 12, 14]] 7 false = [[6], [1, 10, 11], [4, 11, 14], [10, 12, 14]] := rfl
  have hn0_7 : isNormCNF [[6], [1, 10, 11], [4, 11, 14], [10, 12, 14]] = true := rfl
  have hr1_7 : restrictCNF [[6, 7], [6, 12], [1, 10, 11], [4, 11, 14], [7, 10, 12, 14]] 7 true = [[6, 12], [1, 10, 11], [4, 11, 14]] := rfl
  have hn1_7 : isNormCNF [[6, 12], [1, 10, 11], [4, 11, 14]] = true := rfl
  have hr0_10 : restrictCNF [[6, 7], [6, 12], [1, 10, 11], [4, 11, 14], [7, 10, 12, 14]] 10 false = [[1, 11], [6, 7], [6, 12], [4, 11, 14], [7, 12, 14]] := rfl
  have hn0_10 : isNormCNF [[1, 11], [6, 7], [6, 12], [4, 11, 14], [7, 12, 14]] = true := rfl
  have hr1_10 : restrictCNF [[6, 7], [6, 12], [1, 10, 11], [4, 11, 14], [7, 10, 12, 14]] 10 true = [[6, 7], [6, 12], [4, 11, 14]] := rfl
  have hn1_10 : isNormCNF [[6, 7], [6, 12], [4, 11, 14]] = true := rfl
  have hr0_11 : restrictCNF [[6, 7], [6, 12], [1, 10, 11], [4, 11, 14], [7, 10, 12, 14]] 11 false = [[1, 10], [4, 14], [6, 7], [6, 12], [7, 10, 12, 14]] := rfl
  have hn0_11 : isNormCNF [[1, 10], [4, 14], [6, 7], [6, 12], [7, 10, 12, 14]] = true := rfl
  have hr1_11 : restrictCNF [[6, 7], [6, 12], [1, 10, 11], [4, 11, 14], [7, 10, 12, 14]] 11 true = [[6, 7], [6, 12], [7, 10, 12, 14]] := rfl
  have hn1_11 : isNormCNF [[6, 7], [6, 12], [7, 10, 12, 14]] = true := rfl
  have hr0_12 : restrictCNF [[6, 7], [6, 12], [1, 10, 11], [4, 11, 14], [7, 10, 12, 14]] 12 false = [[6], [1, 10, 11], [4, 11, 14], [7, 10, 14]] := rfl
  have hn0_12 : isNormCNF [[6], [1, 10, 11], [4, 11, 14], [7, 10, 14]] = true := rfl
  have hr1_12 : restrictCNF [[6, 7], [6, 12], [1, 10, 11], [4, 11, 14], [7, 10, 12, 14]] 12 true = [[6, 7], [1, 10, 11], [4, 11, 14]] := rfl
  have hn1_12 : isNormCNF [[6, 7], [1, 10, 11], [4, 11, 14]] = true := rfl
  have hr0_14 : restrictCNF [[6, 7], [6, 12], [1, 10, 11], [4, 11, 14], [7, 10, 12, 14]] 14 false = [[4, 11], [6, 7], [6, 12], [1, 10, 11], [7, 10, 12]] := rfl
  have hn0_14 : isNormCNF [[4, 11], [6, 7], [6, 12], [1, 10, 11], [7, 10, 12]] = true := rfl
  have hr1_14 : restrictCNF [[6, 7], [6, 12], [1, 10, 11], [4, 11, 14], [7, 10, 12, 14]] 14 true = [[6, 7], [6, 12], [1, 10, 11]] := rfl
  have hn1_14 : isNormCNF [[6, 7], [6, 12], [1, 10, 11]] = true := rfl
  cnf_first_gate (vs := [1, 4, 6, 7, 10, 11, 12, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_4338) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_4338) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_4339) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_4339)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4338) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_4338) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4339) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_4339)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4338) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_4338) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4339) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_4339)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4338) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_4338) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4339) (fg_km4 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4340)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4338) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_4338) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4339) (fg_km4 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4275)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4338) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4338) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4339) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4339)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4338) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4338) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4339) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4339)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4341) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_4341) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4342) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_4342)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4341) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_4341) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4342) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_4342)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4341) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_4341) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4342) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_4342)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4341) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_4341) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4342) (fg_km4 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4275)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4341) (fg_km1_d2 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4341) (fg_km1_d2 hn hn0_12 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4342) (fg_km1_d2 hn hn1_12 hr1_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4342)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4341) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_4341) (fg_km1_d2 hn hn0_14 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4342) (fg_km4 hn hn1_4 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4346)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4349) (fg_km9' (dx := 2) (dy := 2) (cv := true) (dv := false) hn hn1_6 hr0_6 hr1_7 hr1_6 rfl (Or.inr ⟨rfl, hn1_7, rfl⟩) (Or.inr ⟨rfl, hn0_6, rfl⟩) rfl (le_of_ble rfl) s_K5_p_4348) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4350) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_4350)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4340) (fg_km4 hn hn0_6 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4340) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4350) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_4350)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4275) (fg_km4 hn hn0_6 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4275) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4350) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_4350)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4351) (fg_km9' (dx := 2) (dy := 2) (cv := true) (dv := false) hn hn1_6 hr0_6 hr1_12 hr1_6 rfl (Or.inr ⟨rfl, hn1_12, rfl⟩) (Or.inr ⟨rfl, hn0_6, rfl⟩) rfl (le_of_ble rfl) s_K5_p_2113) (fg_km1_d2 hn hn0_12 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4350) (fg_km1_d2 hn hn1_12 hr1_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4350)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4346) (fg_km4 hn hn0_6 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4346) (fg_km1_d2 hn hn0_14 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4350) (fg_km1_d2 hn hn1_14 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4350)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4349) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_4349) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4340) (fg_km4 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4340)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4349) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_4349) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4275) (fg_km4 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4275)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4349) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4349) (fg_km2_d2 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4351) (fg_km9' (dx := 2) (dy := 2) (cv := false) (dv := false) hn hn0_7 hr1_7 hr1_12 hr0_7 rfl (Or.inr ⟨rfl, hn1_12, rfl⟩) (Or.inr ⟨rfl, hn1_7, rfl⟩) rfl (le_of_ble rfl) s_K5_p_4353)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4349) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4349) (fg_km2_d2 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4346) (fg_km4 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4346)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4340) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_4340) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4275) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_4340)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4340) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4340) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4351) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4340)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4340) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4340) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4346) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4340)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4275) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4275) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4351) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4275)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4275) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4275) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4346) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4275)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4351) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4351) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4346) (fg_km4 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4346)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_4355 : FcLB (evalCNF [[6, 7], [6, 12], [1, 10, 11], [4, 11, 14], [3, 7, 10, 12, 14]]) 12 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4354

theorem s_K5_p_4356 : FcLB (evalCNF [[6, 7], [1, 10, 11], [2, 6, 12], [4, 11, 14], [3, 7, 10, 12, 14]]) 13 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4355

theorem s_K5_p_4357 : FcLB (evalCNF [[0, 6, 7], [1, 10, 11], [2, 6, 12], [4, 11, 14], [3, 7, 10, 12, 14]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4356

theorem s_K5_p_4358 : FcLB (evalCNF [[6, 7], [10, 11], [4, 11, 13], [6, 12, 13], [7, 10, 12]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_636

theorem s_K5_p_4359 : FcLB (evalCNF [[6, 7], [1, 10, 11], [4, 11, 13], [6, 12, 13], [7, 10, 12]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4358

theorem s_K5_p_4360 : FcLB (evalCNF [[10, 11], [11, 13], [6, 12, 13], [7, 10, 12]]) 7 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_1939 s_K5_p_1940

theorem s_K5_p_4361 : FcLB (evalCNF [[10, 11], [4, 11, 13], [6, 12, 13], [7, 10, 12]]) 8 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4360

theorem s_K5_p_4362 : FcLB (evalCNF [[1, 10, 11], [4, 11, 13], [6, 12, 13], [7, 10, 12]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4361

theorem s_K5_p_4363 : FcLB (evalCNF [[0, 7], [12, 13], [1, 10, 11], [4, 11, 13], [7, 10, 12]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2247

theorem s_K5_p_4364 : FcLB (evalCNF [[10, 11], [0, 6, 7], [4, 11, 13], [6, 12, 13], [7, 10, 12]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4358

theorem s_K5_p_4365 : FcLB (evalCNF [[0, 6, 7], [4, 11, 13], [6, 12, 13], [7, 10, 12]]) 9 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4282

theorem s_K5_p_4366 : FcLB (evalCNF [[1, 11], [6, 7], [7, 12], [4, 11, 13], [6, 12, 13]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4223

theorem s_K5_p_4367 : FcLB (evalCNF [[1, 11], [7, 12], [0, 6, 7], [4, 11, 13], [6, 12, 13]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4366

theorem s_K5_p_4368 : FcLB (evalCNF [[6, 7], [11, 13], [1, 10, 11], [6, 12, 13], [7, 10, 12]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_636

theorem s_K5_p_4369 : FcLB (evalCNF [[11, 13], [0, 6, 7], [1, 10, 11], [6, 12, 13], [7, 10, 12]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4368

theorem s_K5_p_4370 : FcLB (evalCNF [[0, 6, 7], [1, 10, 11], [6, 12, 13], [7, 10, 12]]) 9 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4289

theorem s_K5_p_4371 : FcLB (evalCNF [[4, 11], [6, 12], [0, 6, 7], [1, 10, 11], [7, 10, 12]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4346

theorem s_K5_p_4372 : FcLB (evalCNF [[6, 7], [6, 13], [7, 10], [10, 11], [4, 11, 13]]) 8 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_143

theorem s_K5_p_4373 : FcLB (evalCNF [[6, 7], [6, 13], [7, 10], [1, 10, 11], [4, 11, 13]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4372

theorem s_K5_p_4374 : FcLB (evalCNF [[6, 13], [7, 10], [0, 6, 7], [1, 10, 11], [4, 11, 13]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4373

set_option maxHeartbeats 4000000 in
theorem s_K5_p_4375 : FcLB (evalCNF [[0, 6, 7], [1, 10, 11], [4, 11, 13], [6, 12, 13], [7, 10, 12]]) 12 :=
  have hn : isNormCNF [[0, 6, 7], [1, 10, 11], [4, 11, 13], [6, 12, 13], [7, 10, 12]] = true := rfl
  have hr0_0 : restrictCNF [[0, 6, 7], [1, 10, 11], [4, 11, 13], [6, 12, 13], [7, 10, 12]] 0 false = [[6, 7], [1, 10, 11], [4, 11, 13], [6, 12, 13], [7, 10, 12]] := rfl
  have hr1_0 : restrictCNF [[0, 6, 7], [1, 10, 11], [4, 11, 13], [6, 12, 13], [7, 10, 12]] 0 true = [[1, 10, 11], [4, 11, 13], [6, 12, 13], [7, 10, 12]] := rfl
  have hn1_0 : isNormCNF [[1, 10, 11], [4, 11, 13], [6, 12, 13], [7, 10, 12]] = true := rfl
  have hr0_1 : restrictCNF [[0, 6, 7], [1, 10, 11], [4, 11, 13], [6, 12, 13], [7, 10, 12]] 1 false = [[10, 11], [0, 6, 7], [4, 11, 13], [6, 12, 13], [7, 10, 12]] := rfl
  have hn0_1 : isNormCNF [[10, 11], [0, 6, 7], [4, 11, 13], [6, 12, 13], [7, 10, 12]] = true := rfl
  have hr1_1 : restrictCNF [[0, 6, 7], [1, 10, 11], [4, 11, 13], [6, 12, 13], [7, 10, 12]] 1 true = [[0, 6, 7], [4, 11, 13], [6, 12, 13], [7, 10, 12]] := rfl
  have hn1_1 : isNormCNF [[0, 6, 7], [4, 11, 13], [6, 12, 13], [7, 10, 12]] = true := rfl
  have hr0_4 : restrictCNF [[0, 6, 7], [1, 10, 11], [4, 11, 13], [6, 12, 13], [7, 10, 12]] 4 false = [[11, 13], [0, 6, 7], [1, 10, 11], [6, 12, 13], [7, 10, 12]] := rfl
  have hn0_4 : isNormCNF [[11, 13], [0, 6, 7], [1, 10, 11], [6, 12, 13], [7, 10, 12]] = true := rfl
  have hr1_4 : restrictCNF [[0, 6, 7], [1, 10, 11], [4, 11, 13], [6, 12, 13], [7, 10, 12]] 4 true = [[0, 6, 7], [1, 10, 11], [6, 12, 13], [7, 10, 12]] := rfl
  have hn1_4 : isNormCNF [[0, 6, 7], [1, 10, 11], [6, 12, 13], [7, 10, 12]] = true := rfl
  have hr0_6 : restrictCNF [[0, 6, 7], [1, 10, 11], [4, 11, 13], [6, 12, 13], [7, 10, 12]] 6 false = [[0, 7], [12, 13], [1, 10, 11], [4, 11, 13], [7, 10, 12]] := rfl
  have hn0_6 : isNormCNF [[0, 7], [12, 13], [1, 10, 11], [4, 11, 13], [7, 10, 12]] = true := rfl
  have hr1_6 : restrictCNF [[0, 6, 7], [1, 10, 11], [4, 11, 13], [6, 12, 13], [7, 10, 12]] 6 true = [[1, 10, 11], [4, 11, 13], [7, 10, 12]] := rfl
  have hn1_6 : isNormCNF [[1, 10, 11], [4, 11, 13], [7, 10, 12]] = true := rfl
  have hr0_7 : restrictCNF [[0, 6, 7], [1, 10, 11], [4, 11, 13], [6, 12, 13], [7, 10, 12]] 7 false = [[0, 6], [10, 12], [1, 10, 11], [4, 11, 13], [6, 12, 13]] := rfl
  have hn0_7 : isNormCNF [[0, 6], [10, 12], [1, 10, 11], [4, 11, 13], [6, 12, 13]] = true := rfl
  have hr1_7 : restrictCNF [[0, 6, 7], [1, 10, 11], [4, 11, 13], [6, 12, 13], [7, 10, 12]] 7 true = [[1, 10, 11], [4, 11, 13], [6, 12, 13]] := rfl
  have hn1_7 : isNormCNF [[1, 10, 11], [4, 11, 13], [6, 12, 13]] = true := rfl
  have hr0_10 : restrictCNF [[0, 6, 7], [1, 10, 11], [4, 11, 13], [6, 12, 13], [7, 10, 12]] 10 false = [[1, 11], [7, 12], [0, 6, 7], [4, 11, 13], [6, 12, 13]] := rfl
  have hn0_10 : isNormCNF [[1, 11], [7, 12], [0, 6, 7], [4, 11, 13], [6, 12, 13]] = true := rfl
  have hr1_10 : restrictCNF [[0, 6, 7], [1, 10, 11], [4, 11, 13], [6, 12, 13], [7, 10, 12]] 10 true = [[0, 6, 7], [4, 11, 13], [6, 12, 13]] := rfl
  have hn1_10 : isNormCNF [[0, 6, 7], [4, 11, 13], [6, 12, 13]] = true := rfl
  have hr0_11 : restrictCNF [[0, 6, 7], [1, 10, 11], [4, 11, 13], [6, 12, 13], [7, 10, 12]] 11 false = [[1, 10], [4, 13], [0, 6, 7], [6, 12, 13], [7, 10, 12]] := rfl
  have hn0_11 : isNormCNF [[1, 10], [4, 13], [0, 6, 7], [6, 12, 13], [7, 10, 12]] = true := rfl
  have hr1_11 : restrictCNF [[0, 6, 7], [1, 10, 11], [4, 11, 13], [6, 12, 13], [7, 10, 12]] 11 true = [[0, 6, 7], [6, 12, 13], [7, 10, 12]] := rfl
  have hn1_11 : isNormCNF [[0, 6, 7], [6, 12, 13], [7, 10, 12]] = true := rfl
  have hr0_12 : restrictCNF [[0, 6, 7], [1, 10, 11], [4, 11, 13], [6, 12, 13], [7, 10, 12]] 12 false = [[6, 13], [7, 10], [0, 6, 7], [1, 10, 11], [4, 11, 13]] := rfl
  have hn0_12 : isNormCNF [[6, 13], [7, 10], [0, 6, 7], [1, 10, 11], [4, 11, 13]] = true := rfl
  have hr1_12 : restrictCNF [[0, 6, 7], [1, 10, 11], [4, 11, 13], [6, 12, 13], [7, 10, 12]] 12 true = [[0, 6, 7], [1, 10, 11], [4, 11, 13]] := rfl
  have hn1_12 : isNormCNF [[0, 6, 7], [1, 10, 11], [4, 11, 13]] = true := rfl
  have hr0_13 : restrictCNF [[0, 6, 7], [1, 10, 11], [4, 11, 13], [6, 12, 13], [7, 10, 12]] 13 false = [[4, 11], [6, 12], [0, 6, 7], [1, 10, 11], [7, 10, 12]] := rfl
  have hn0_13 : isNormCNF [[4, 11], [6, 12], [0, 6, 7], [1, 10, 11], [7, 10, 12]] = true := rfl
  have hr1_13 : restrictCNF [[0, 6, 7], [1, 10, 11], [4, 11, 13], [6, 12, 13], [7, 10, 12]] 13 true = [[0, 6, 7], [1, 10, 11], [7, 10, 12]] := rfl
  have hn1_13 : isNormCNF [[0, 6, 7], [1, 10, 11], [7, 10, 12]] = true := rfl
  cnf_first_gate (vs := [0, 1, 4, 6, 7, 10, 11, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_4359) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_4359) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_4362) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_4362)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_4359) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_4359) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_4362) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_4362)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4359) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_4359) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4362) (fg_km4 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4363)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4359) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_4359) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4362) (fg_km4 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_3143)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4359) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_4359) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4362) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_4362)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4359) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_4359) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4362) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_4362)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4359) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4359) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4362) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4362)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4359) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4359) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4362) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4362)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_4364) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_4364) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_4365) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_4365)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4364) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_4364) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4365) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_4365)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4364) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_4364) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4365) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_4365)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4364) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_4364) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4365) (fg_km4 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4367)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4364) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_4364) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4365) (fg_km4 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4297)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4364) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4364) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4365) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4365)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4364) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4364) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4365) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4365)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4369) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_4369) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4370) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_4370)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4369) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_4369) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4370) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_4370)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4369) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_4369) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4370) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_4370)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4369) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_4369) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4370) (fg_km4 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4297)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4369) (fg_km1_d2 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4369) (fg_km1_d2 hn hn0_12 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4370) (fg_km1_d2 hn hn1_12 hr1_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4370)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4369) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_4369) (fg_km1_d2 hn hn0_13 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4370) (fg_km4 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4371)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4363) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_4363) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_3143) (fg_km3 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_4363)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4363) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_4363) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4367) (fg_km3 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_4363)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4363) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_4363) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4297) (fg_km3 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_4363)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4363) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4363) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4374) (fg_km3 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4363)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4363) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4363) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4371) (fg_km3 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4363)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3143) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3143) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4367) (fg_km3 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3143)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3143) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3143) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4297) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3143)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3143) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3143) (fg_km2_d2 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4374) (fg_km3 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3143)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3143) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3143) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4371) (fg_km3 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3143)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4367) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_4367) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4297) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_4367)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4367) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4367) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4374) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4367)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4367) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4367) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4371) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4367)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4297) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4297) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4374) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4297)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4297) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4297) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4371) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4297)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4374) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4374) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4371) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4374)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_4376 : FcLB (evalCNF [[0, 6, 7], [1, 10, 11], [4, 11, 13], [6, 12, 13], [3, 7, 10, 12]]) 13 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4375

theorem s_K5_p_4377 : FcLB (evalCNF [[0, 6, 7], [1, 10, 11], [4, 11, 13], [2, 6, 12, 13], [3, 7, 10, 12]]) 14 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4376

set_option maxHeartbeats 4000000 in
theorem s_K5_p_4378 : FcLB (evalCNF [[0, 6, 7], [1, 10, 11], [2, 6, 12, 13], [4, 11, 13, 14], [3, 7, 10, 12, 14]]) 16 :=
  have hn : isNormCNF [[0, 6, 7], [1, 10, 11], [2, 6, 12, 13], [4, 11, 13, 14], [3, 7, 10, 12, 14]] = true := rfl
  have hr0_0 : restrictCNF [[0, 6, 7], [1, 10, 11], [2, 6, 12, 13], [4, 11, 13, 14], [3, 7, 10, 12, 14]] 0 false = [[6, 7], [1, 10, 11], [2, 6, 12, 13], [4, 11, 13, 14], [3, 7, 10, 12, 14]] := rfl
  have hr1_0 : restrictCNF [[0, 6, 7], [1, 10, 11], [2, 6, 12, 13], [4, 11, 13, 14], [3, 7, 10, 12, 14]] 0 true = [[1, 10, 11], [2, 6, 12, 13], [4, 11, 13, 14], [3, 7, 10, 12, 14]] := rfl
  have hn1_0 : isNormCNF [[1, 10, 11], [2, 6, 12, 13], [4, 11, 13, 14], [3, 7, 10, 12, 14]] = true := rfl
  have hr0_1 : restrictCNF [[0, 6, 7], [1, 10, 11], [2, 6, 12, 13], [4, 11, 13, 14], [3, 7, 10, 12, 14]] 1 false = [[10, 11], [0, 6, 7], [2, 6, 12, 13], [4, 11, 13, 14], [3, 7, 10, 12, 14]] := rfl
  have hn0_1 : isNormCNF [[10, 11], [0, 6, 7], [2, 6, 12, 13], [4, 11, 13, 14], [3, 7, 10, 12, 14]] = true := rfl
  have hr1_1 : restrictCNF [[0, 6, 7], [1, 10, 11], [2, 6, 12, 13], [4, 11, 13, 14], [3, 7, 10, 12, 14]] 1 true = [[0, 6, 7], [2, 6, 12, 13], [4, 11, 13, 14], [3, 7, 10, 12, 14]] := rfl
  have hn1_1 : isNormCNF [[0, 6, 7], [2, 6, 12, 13], [4, 11, 13, 14], [3, 7, 10, 12, 14]] = true := rfl
  have hr0_2 : restrictCNF [[0, 6, 7], [1, 10, 11], [2, 6, 12, 13], [4, 11, 13, 14], [3, 7, 10, 12, 14]] 2 false = [[0, 6, 7], [1, 10, 11], [6, 12, 13], [4, 11, 13, 14], [3, 7, 10, 12, 14]] := rfl
  have hn0_2 : isNormCNF [[0, 6, 7], [1, 10, 11], [6, 12, 13], [4, 11, 13, 14], [3, 7, 10, 12, 14]] = true := rfl
  have hr1_2 : restrictCNF [[0, 6, 7], [1, 10, 11], [2, 6, 12, 13], [4, 11, 13, 14], [3, 7, 10, 12, 14]] 2 true = [[0, 6, 7], [1, 10, 11], [4, 11, 13, 14], [3, 7, 10, 12, 14]] := rfl
  have hn1_2 : isNormCNF [[0, 6, 7], [1, 10, 11], [4, 11, 13, 14], [3, 7, 10, 12, 14]] = true := rfl
  have hr0_3 : restrictCNF [[0, 6, 7], [1, 10, 11], [2, 6, 12, 13], [4, 11, 13, 14], [3, 7, 10, 12, 14]] 3 false = [[0, 6, 7], [1, 10, 11], [2, 6, 12, 13], [4, 11, 13, 14], [7, 10, 12, 14]] := rfl
  have hn0_3 : isNormCNF [[0, 6, 7], [1, 10, 11], [2, 6, 12, 13], [4, 11, 13, 14], [7, 10, 12, 14]] = true := rfl
  have hr1_3 : restrictCNF [[0, 6, 7], [1, 10, 11], [2, 6, 12, 13], [4, 11, 13, 14], [3, 7, 10, 12, 14]] 3 true = [[0, 6, 7], [1, 10, 11], [2, 6, 12, 13], [4, 11, 13, 14]] := rfl
  have hn1_3 : isNormCNF [[0, 6, 7], [1, 10, 11], [2, 6, 12, 13], [4, 11, 13, 14]] = true := rfl
  have hr0_4 : restrictCNF [[0, 6, 7], [1, 10, 11], [2, 6, 12, 13], [4, 11, 13, 14], [3, 7, 10, 12, 14]] 4 false = [[0, 6, 7], [1, 10, 11], [11, 13, 14], [2, 6, 12, 13], [3, 7, 10, 12, 14]] := rfl
  have hn0_4 : isNormCNF [[0, 6, 7], [1, 10, 11], [11, 13, 14], [2, 6, 12, 13], [3, 7, 10, 12, 14]] = true := rfl
  have hr1_4 : restrictCNF [[0, 6, 7], [1, 10, 11], [2, 6, 12, 13], [4, 11, 13, 14], [3, 7, 10, 12, 14]] 4 true = [[0, 6, 7], [1, 10, 11], [2, 6, 12, 13], [3, 7, 10, 12, 14]] := rfl
  have hn1_4 : isNormCNF [[0, 6, 7], [1, 10, 11], [2, 6, 12, 13], [3, 7, 10, 12, 14]] = true := rfl
  have hr0_6 : restrictCNF [[0, 6, 7], [1, 10, 11], [2, 6, 12, 13], [4, 11, 13, 14], [3, 7, 10, 12, 14]] 6 false = [[0, 7], [1, 10, 11], [2, 12, 13], [4, 11, 13, 14], [3, 7, 10, 12, 14]] := rfl
  have hn0_6 : isNormCNF [[0, 7], [1, 10, 11], [2, 12, 13], [4, 11, 13, 14], [3, 7, 10, 12, 14]] = true := rfl
  have hr1_6 : restrictCNF [[0, 6, 7], [1, 10, 11], [2, 6, 12, 13], [4, 11, 13, 14], [3, 7, 10, 12, 14]] 6 true = [[1, 10, 11], [4, 11, 13, 14], [3, 7, 10, 12, 14]] := rfl
  have hn1_6 : isNormCNF [[1, 10, 11], [4, 11, 13, 14], [3, 7, 10, 12, 14]] = true := rfl
  have hr0_7 : restrictCNF [[0, 6, 7], [1, 10, 11], [2, 6, 12, 13], [4, 11, 13, 14], [3, 7, 10, 12, 14]] 7 false = [[0, 6], [1, 10, 11], [2, 6, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]] := rfl
  have hn0_7 : isNormCNF [[0, 6], [1, 10, 11], [2, 6, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]] = true := rfl
  have hr1_7 : restrictCNF [[0, 6, 7], [1, 10, 11], [2, 6, 12, 13], [4, 11, 13, 14], [3, 7, 10, 12, 14]] 7 true = [[1, 10, 11], [2, 6, 12, 13], [4, 11, 13, 14]] := rfl
  have hn1_7 : isNormCNF [[1, 10, 11], [2, 6, 12, 13], [4, 11, 13, 14]] = true := rfl
  have hr0_10 : restrictCNF [[0, 6, 7], [1, 10, 11], [2, 6, 12, 13], [4, 11, 13, 14], [3, 7, 10, 12, 14]] 10 false = [[1, 11], [0, 6, 7], [2, 6, 12, 13], [3, 7, 12, 14], [4, 11, 13, 14]] := rfl
  have hn0_10 : isNormCNF [[1, 11], [0, 6, 7], [2, 6, 12, 13], [3, 7, 12, 14], [4, 11, 13, 14]] = true := rfl
  have hr1_10 : restrictCNF [[0, 6, 7], [1, 10, 11], [2, 6, 12, 13], [4, 11, 13, 14], [3, 7, 10, 12, 14]] 10 true = [[0, 6, 7], [2, 6, 12, 13], [4, 11, 13, 14]] := rfl
  have hn1_10 : isNormCNF [[0, 6, 7], [2, 6, 12, 13], [4, 11, 13, 14]] = true := rfl
  have hr0_11 : restrictCNF [[0, 6, 7], [1, 10, 11], [2, 6, 12, 13], [4, 11, 13, 14], [3, 7, 10, 12, 14]] 11 false = [[1, 10], [0, 6, 7], [4, 13, 14], [2, 6, 12, 13], [3, 7, 10, 12, 14]] := rfl
  have hn0_11 : isNormCNF [[1, 10], [0, 6, 7], [4, 13, 14], [2, 6, 12, 13], [3, 7, 10, 12, 14]] = true := rfl
  have hr1_11 : restrictCNF [[0, 6, 7], [1, 10, 11], [2, 6, 12, 13], [4, 11, 13, 14], [3, 7, 10, 12, 14]] 11 true = [[0, 6, 7], [2, 6, 12, 13], [3, 7, 10, 12, 14]] := rfl
  have hn1_11 : isNormCNF [[0, 6, 7], [2, 6, 12, 13], [3, 7, 10, 12, 14]] = true := rfl
  have hr0_12 : restrictCNF [[0, 6, 7], [1, 10, 11], [2, 6, 12, 13], [4, 11, 13, 14], [3, 7, 10, 12, 14]] 12 false = [[0, 6, 7], [1, 10, 11], [2, 6, 13], [3, 7, 10, 14], [4, 11, 13, 14]] := rfl
  have hn0_12 : isNormCNF [[0, 6, 7], [1, 10, 11], [2, 6, 13], [3, 7, 10, 14], [4, 11, 13, 14]] = true := rfl
  have hr1_12 : restrictCNF [[0, 6, 7], [1, 10, 11], [2, 6, 12, 13], [4, 11, 13, 14], [3, 7, 10, 12, 14]] 12 true = [[0, 6, 7], [1, 10, 11], [4, 11, 13, 14]] := rfl
  have hn1_12 : isNormCNF [[0, 6, 7], [1, 10, 11], [4, 11, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[0, 6, 7], [1, 10, 11], [2, 6, 12, 13], [4, 11, 13, 14], [3, 7, 10, 12, 14]] 13 false = [[0, 6, 7], [1, 10, 11], [2, 6, 12], [4, 11, 14], [3, 7, 10, 12, 14]] := rfl
  have hn0_13 : isNormCNF [[0, 6, 7], [1, 10, 11], [2, 6, 12], [4, 11, 14], [3, 7, 10, 12, 14]] = true := rfl
  have hr1_13 : restrictCNF [[0, 6, 7], [1, 10, 11], [2, 6, 12, 13], [4, 11, 13, 14], [3, 7, 10, 12, 14]] 13 true = [[0, 6, 7], [1, 10, 11], [3, 7, 10, 12, 14]] := rfl
  have hn1_13 : isNormCNF [[0, 6, 7], [1, 10, 11], [3, 7, 10, 12, 14]] = true := rfl
  have hr0_14 : restrictCNF [[0, 6, 7], [1, 10, 11], [2, 6, 12, 13], [4, 11, 13, 14], [3, 7, 10, 12, 14]] 14 false = [[0, 6, 7], [1, 10, 11], [4, 11, 13], [2, 6, 12, 13], [3, 7, 10, 12]] := rfl
  have hn0_14 : isNormCNF [[0, 6, 7], [1, 10, 11], [4, 11, 13], [2, 6, 12, 13], [3, 7, 10, 12]] = true := rfl
  have hr1_14 : restrictCNF [[0, 6, 7], [1, 10, 11], [2, 6, 12, 13], [4, 11, 13, 14], [3, 7, 10, 12, 14]] 14 true = [[0, 6, 7], [1, 10, 11], [2, 6, 12, 13]] := rfl
  have hn1_14 : isNormCNF [[0, 6, 7], [1, 10, 11], [2, 6, 12, 13]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 4, 6, 7, 10, 11, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_4174) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_4174) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_4176) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_4176)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_4174) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_4174) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_4176) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_4176)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_4174) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_4174) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_4176) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_4176)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_4174) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_4174) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_4176) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_4176)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4174) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_4174) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4176) (fg_km4 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4177)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4174) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_4174) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4176) (fg_km4 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_3465)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4174) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_4174) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4176) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_4176)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4174) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_4174) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4176) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_4176)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4174) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4174) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4176) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4176)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4174) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4174) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4176) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4176)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4174) (fg_km1_d2 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4174) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4176) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4176)) forall_mem_nil))))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_4178) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_4178) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_4184) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_4184)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_4178) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_4178) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_4184) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_4184)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_4178) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_4178) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_4184) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_4184)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4178) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_4178) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4184) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_4184)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4178) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_4178) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4184) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_4184)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4178) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_4178) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4184) (fg_km4 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4228)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4178) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_4178) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4184) (fg_km4 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4300)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4178) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4178) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4184) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4184)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4178) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4178) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4184) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4184)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4178) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4178) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4184) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4184)) forall_mem_nil)))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_4302) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_4302) (fg_km2_d2 hn hn1_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_4305) (fg_km3 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_4302)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_4302) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_4302) (fg_km2_d2 hn hn1_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_4309) (fg_km3 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_4302)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4302) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_4302) (fg_km2_d2 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4177) (fg_km4 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4177)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4302) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_4302) (fg_km2_d2 hn hn1_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_3465) (fg_km3 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_4302)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4302) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_4302) (fg_km2_d2 hn hn1_2 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4228) (fg_km3 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_4302)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4302) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_4302) (fg_km2_d2 hn hn1_2 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4300) (fg_km3 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_4302)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4302) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_4302) (fg_km2_d2 hn hn1_2 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4337) (fg_km4 hn hn1_2 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4337)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4302) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_4302) (fg_km2_d2 hn hn1_2 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4357) (fg_km4 hn hn1_2 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4357)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4302) (fg_km1_d2 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4302) (fg_km2_d2 hn hn1_2 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4377) (fg_km3 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4302)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_4305) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_4305) (fg_km2_d2 hn hn1_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_4309) (fg_km3 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_4305)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4305) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_4305) (fg_km2_d2 hn hn1_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4177) (fg_km3 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_4305)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4305) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_4305) (fg_km2_d2 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_3465) (fg_km4 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_3465)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4305) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_4305) (fg_km2_d2 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4228) (fg_km4 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4228)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4305) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_4305) (fg_km2_d2 hn hn1_3 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4300) (fg_km3 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_4305)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4305) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_4305) (fg_km2_d2 hn hn1_3 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4337) (fg_km4 hn hn1_3 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4337)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4305) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4305) (fg_km2_d2 hn hn1_3 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4357) (fg_km3 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4305)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4305) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_4305) (fg_km2_d2 hn hn1_3 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4377) (fg_km4 hn hn1_3 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4377)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4309) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_4309) (fg_km2_d2 hn hn1_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4177) (fg_km3 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_4309)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4309) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_4309) (fg_km2_d2 hn hn1_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_3465) (fg_km3 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_4309)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4309) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_4309) (fg_km2_d2 hn hn1_4 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4228) (fg_km3 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_4309)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4309) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_4309) (fg_km2_d2 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4300) (fg_km4 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4300)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4309) (fg_km1_d2 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4309) (fg_km2_d2 hn hn1_4 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4337) (fg_km3 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4309)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4309) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_4309) (fg_km2_d2 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4357) (fg_km4 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4357)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4309) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_4309) (fg_km2_d2 hn hn1_4 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4377) (fg_km4 hn hn1_4 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4377)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4177) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_4177) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_3465) (fg_km3 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_4177)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4177) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_4177) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4228) (fg_km3 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_4177)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4177) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_4177) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4300) (fg_km3 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_4177)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4177) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4177) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4337) (fg_km3 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4177)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4177) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4177) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4357) (fg_km3 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4177)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4177) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4177) (fg_km2_d2 hn hn1_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4377) (fg_km3 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4177)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3465) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3465) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_4228) (fg_km3 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3465)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3465) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3465) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4300) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3465)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3465) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3465) (fg_km2_d2 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4337) (fg_km3 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3465)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3465) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3465) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4357) (fg_km3 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3465)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3465) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3465) (fg_km2_d2 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4377) (fg_km3 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3465)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4228) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_4228) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4300) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_4228)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4228) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4228) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4337) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4228)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4228) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4228) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4357) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4228)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4228) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4228) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4377) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4228)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4300) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4300) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4337) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4300)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4300) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4300) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4357) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4300)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4300) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4300) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4377) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4300)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4337) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4337) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4357) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4337)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4337) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4337) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4377) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4337)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4357) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4357) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4377) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4357)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_4379 : FcLB (evalCNF [[7, 14], [9, 11], [11, 13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_4380 : FcLB (evalCNF [[9, 11], [7, 12, 14], [11, 13, 14]]) 6 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4379

theorem s_K5_p_4381 : FcLB (evalCNF [[9, 11], [11, 13, 14], [6, 9, 12, 13]]) 7 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3152

theorem s_K5_p_4382 : FcLB (evalCNF [[6, 7], [7, 12, 14], [6, 9, 12, 13]]) 7 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_886

theorem s_K5_p_4383 : FcLB (evalCNF [[9, 11], [12, 14], [11, 13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_4384 : FcLB (evalCNF [[6], [9, 11], [12, 14], [11, 13, 14]]) 6 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4383

theorem s_K5_p_4385 : FcLB (evalCNF [[6, 7], [11, 14], [7, 12, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_4386 : FcLB (evalCNF [[6, 7], [7, 12, 14], [11, 13, 14]]) 6 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4385

theorem s_K5_p_4387 : FcLB (evalCNF [[6, 7], [9, 11], [7, 12, 14], [11, 13, 14], [6, 9, 12, 13]]) 10 :=
  have hn : isNormCNF [[6, 7], [9, 11], [7, 12, 14], [11, 13, 14], [6, 9, 12, 13]] = true := rfl
  have hr0_6 : restrictCNF [[6, 7], [9, 11], [7, 12, 14], [11, 13, 14], [6, 9, 12, 13]] 6 false = [[7], [9, 11], [9, 12, 13], [11, 13, 14]] := rfl
  have hr1_6 : restrictCNF [[6, 7], [9, 11], [7, 12, 14], [11, 13, 14], [6, 9, 12, 13]] 6 true = [[9, 11], [7, 12, 14], [11, 13, 14]] := rfl
  have hn1_6 : isNormCNF [[9, 11], [7, 12, 14], [11, 13, 14]] = true := rfl
  have hr0_7 : restrictCNF [[6, 7], [9, 11], [7, 12, 14], [11, 13, 14], [6, 9, 12, 13]] 7 false = [[6], [9, 11], [12, 14], [11, 13, 14]] := rfl
  have hn0_7 : isNormCNF [[6], [9, 11], [12, 14], [11, 13, 14]] = true := rfl
  have hr1_7 : restrictCNF [[6, 7], [9, 11], [7, 12, 14], [11, 13, 14], [6, 9, 12, 13]] 7 true = [[9, 11], [11, 13, 14], [6, 9, 12, 13]] := rfl
  have hn1_7 : isNormCNF [[9, 11], [11, 13, 14], [6, 9, 12, 13]] = true := rfl
  have hr0_9 : restrictCNF [[6, 7], [9, 11], [7, 12, 14], [11, 13, 14], [6, 9, 12, 13]] 9 false = [[11], [6, 7], [6, 12, 13], [7, 12, 14]] := rfl
  have hn0_9 : isNormCNF [[11], [6, 7], [6, 12, 13], [7, 12, 14]] = true := rfl
  have hr1_9 : restrictCNF [[6, 7], [9, 11], [7, 12, 14], [11, 13, 14], [6, 9, 12, 13]] 9 true = [[6, 7], [7, 12, 14], [11, 13, 14]] := rfl
  have hn1_9 : isNormCNF [[6, 7], [7, 12, 14], [11, 13, 14]] = true := rfl
  have hr0_11 : restrictCNF [[6, 7], [9, 11], [7, 12, 14], [11, 13, 14], [6, 9, 12, 13]] 11 false = [[9], [6, 7], [13, 14], [7, 12, 14]] := rfl
  have hn0_11 : isNormCNF [[9], [6, 7], [13, 14], [7, 12, 14]] = true := rfl
  have hr1_11 : restrictCNF [[6, 7], [9, 11], [7, 12, 14], [11, 13, 14], [6, 9, 12, 13]] 11 true = [[6, 7], [7, 12, 14], [6, 9, 12, 13]] := rfl
  have hn1_11 : isNormCNF [[6, 7], [7, 12, 14], [6, 9, 12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[6, 7], [9, 11], [7, 12, 14], [11, 13, 14], [6, 9, 12, 13]] 12 false = [[6, 7], [7, 14], [9, 11], [6, 9, 13], [11, 13, 14]] := rfl
  have hn0_12 : isNormCNF [[6, 7], [7, 14], [9, 11], [6, 9, 13], [11, 13, 14]] = true := rfl
  have hr1_12 : restrictCNF [[6, 7], [9, 11], [7, 12, 14], [11, 13, 14], [6, 9, 12, 13]] 12 true = [[6, 7], [9, 11], [11, 13, 14]] := rfl
  have hn1_12 : isNormCNF [[6, 7], [9, 11], [11, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[6, 7], [9, 11], [7, 12, 14], [11, 13, 14], [6, 9, 12, 13]] 13 false = [[6, 7], [9, 11], [11, 14], [6, 9, 12], [7, 12, 14]] := rfl
  have hn0_13 : isNormCNF [[6, 7], [9, 11], [11, 14], [6, 9, 12], [7, 12, 14]] = true := rfl
  have hr1_13 : restrictCNF [[6, 7], [9, 11], [7, 12, 14], [11, 13, 14], [6, 9, 12, 13]] 13 true = [[6, 7], [9, 11], [7, 12, 14]] := rfl
  have hn1_13 : isNormCNF [[6, 7], [9, 11], [7, 12, 14]] = true := rfl
  have hr0_14 : restrictCNF [[6, 7], [9, 11], [7, 12, 14], [11, 13, 14], [6, 9, 12, 13]] 14 false = [[6, 7], [7, 12], [9, 11], [11, 13], [6, 9, 12, 13]] := rfl
  have hn0_14 : isNormCNF [[6, 7], [7, 12], [9, 11], [11, 13], [6, 9, 12, 13]] = true := rfl
  have hr1_14 : restrictCNF [[6, 7], [9, 11], [7, 12, 14], [11, 13, 14], [6, 9, 12, 13]] 14 true = [[6, 7], [9, 11], [6, 9, 12, 13]] := rfl
  have hn1_14 : isNormCNF [[6, 7], [9, 11], [6, 9, 12, 13]] = true := rfl
  cnf_first_gate (vs := [6, 7, 9, 11, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_237) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_237) (fg_km5 hn hn0_7 hr1_6 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4380 rfl (le_of_ble rfl) s_K5_p_237) (fg_km2_d2 hn hn1_6 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_4381)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_237) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_237) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_623) (fg_km5 hn hn1_9 hr1_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_4380 rfl (le_of_ble rfl) s_K5_p_237)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_237) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_237) (fg_km5 hn hn0_11 hr1_6 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4380 rfl (le_of_ble rfl) s_K5_p_237) (fg_km2_d2 hn hn1_6 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_4382)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_237) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_237) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_161) (fg_km4 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_161)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_237) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_237) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_863) (fg_km4 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_863)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_237) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_237) (fg_km2_d2 hn hn1_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_957) (fg_km4 hn hn1_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_957)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_623) (fg_km5 hn hn1_9 hr0_7 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_4384 rfl (le_of_ble rfl) s_K5_p_4381) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4381) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_4381)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4384 rfl (le_of_ble rfl) s_K5_p_4381) (fg_km2_d2 hn hn0_7 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_4382) (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4381) (fg_km1_d2 hn hn1_11 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_4381)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_161) (fg_km4 hn hn0_7 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_161) (fg_km1_d2 hn hn0_12 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4381) (fg_km1_d2 hn hn1_12 hr1_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4381)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_863) (fg_km4 hn hn0_7 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_863) (fg_km1_d2 hn hn0_13 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4381) (fg_km1_d2 hn hn1_13 hr1_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4381)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_957) (fg_km4 hn hn0_7 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_957) (fg_km1_d2 hn hn0_14 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4381) (fg_km1_d2 hn hn1_14 hr1_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4381)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_623) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_623) (fg_km5 hn hn0_11 hr1_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4386 rfl (le_of_ble rfl) s_K5_p_623) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_4382)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_623) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_623) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_161) (fg_km4 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_161)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_623) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_623) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_863) (fg_km4 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_863)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_623) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_623) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_957) (fg_km4 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_957)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_161) (fg_km4 hn hn0_11 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_161) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4382) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4382)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_863) (fg_km4 hn hn0_11 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_863) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4382) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4382)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_957) (fg_km4 hn hn0_11 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_957) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4382) (fg_km1_d2 hn hn1_14 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4382)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_161) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_161) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_863) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_161)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_161) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_161) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_957) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_161)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_863) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_863) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_957) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_863)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_4388 : FcLB (evalCNF [[6, 7], [9, 11], [7, 12, 14], [4, 11, 13, 14], [6, 9, 12, 13]]) 11 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4387

theorem s_K5_p_4389 : FcLB (evalCNF [[6, 7], [9, 11], [3, 7, 12, 14], [4, 11, 13, 14], [6, 9, 12, 13]]) 12 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4388

theorem s_K5_p_4390 : FcLB (evalCNF [[6, 7], [9, 11], [3, 7, 12, 14], [4, 11, 13, 14], [2, 6, 9, 12, 13]]) 13 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4389

theorem s_K5_p_4391 : FcLB (evalCNF [[6, 7], [1, 9, 11], [3, 7, 12, 14], [4, 11, 13, 14], [2, 6, 9, 12, 13]]) 14 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4390

theorem s_K5_p_4392 : FcLB (evalCNF [[1, 9, 11], [2, 9, 12, 13], [3, 7, 12, 14], [4, 11, 13, 14]]) 12 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2509

theorem s_K5_p_4393 : FcLB (evalCNF [[1, 9, 11], [3, 7, 12, 14], [4, 11, 13, 14], [2, 6, 9, 12, 13]]) 13 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4392

theorem s_K5_p_4394 : FcLB (evalCNF [[0, 6], [1, 9, 11], [3, 12, 14], [4, 11, 13, 14], [2, 6, 9, 12, 13]]) 14 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3229

theorem s_K5_p_4395 : FcLB (evalCNF [[9, 11], [0, 6, 7], [3, 7, 12, 14], [4, 11, 13, 14], [2, 6, 9, 12, 13]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4390

theorem s_K5_p_4396 : FcLB (evalCNF [[0, 6, 7], [3, 7, 12, 14], [4, 11, 13, 14], [2, 6, 9, 12, 13]]) 13 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4183

theorem s_K5_p_4397 : FcLB (evalCNF [[6, 7], [4, 13, 14], [7, 12, 14], [6, 9, 12, 13]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4179

theorem s_K5_p_4398 : FcLB (evalCNF [[1, 9], [6, 7], [4, 13, 14], [7, 12, 14], [6, 9, 12, 13]]) 10 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4397

theorem s_K5_p_4399 : FcLB (evalCNF [[4, 13, 14], [7, 12, 14], [6, 9, 12, 13]]) 8 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4231

theorem s_K5_p_4400 : FcLB (evalCNF [[1, 9], [4, 13, 14], [7, 12, 14], [6, 9, 12, 13]]) 9 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4399

theorem s_K5_p_4401 : FcLB (evalCNF [[6, 7], [13, 14], [7, 12, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_4402 : FcLB (evalCNF [[9], [6, 7], [13, 14], [7, 12, 14]]) 6 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4401

theorem s_K5_p_4403 : FcLB (evalCNF [[6, 7], [13, 14], [7, 12, 14], [6, 9, 12, 13]]) 7 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1194

theorem s_K5_p_4404 : FcLB (evalCNF [[1, 9], [13, 14], [9, 12, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_4405 : FcLB (evalCNF [[7], [1, 9], [13, 14], [9, 12, 13]]) 6 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4404

theorem s_K5_p_4406 : FcLB (evalCNF [[1], [13, 14], [7, 12, 14]]) 4 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1184

theorem s_K5_p_4407 : FcLB (evalCNF [[1, 9], [13, 14], [7, 12, 14]]) 5 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4406

theorem s_K5_p_4408 : FcLB (evalCNF [[1, 9], [13, 14], [6, 9, 12, 13]]) 6 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3184

theorem s_K5_p_4409 : FcLB (evalCNF [[6, 7], [7, 14], [13, 14], [6, 9, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_4410 : FcLB (evalCNF [[1, 9], [6, 7], [7, 14], [13, 14], [6, 9, 13]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_172 s_K5_p_4409

theorem s_K5_p_4411 : FcLB (evalCNF [[1, 9], [6, 7], [6, 9, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_4412 : FcLB (evalCNF [[14], [1, 9], [6, 7], [6, 9, 12]]) 6 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4411

theorem s_K5_p_4413 : FcLB (evalCNF [[1, 9], [6, 7], [6, 9, 12, 13]]) 6 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4411

theorem s_K5_p_4414 : FcLB (evalCNF [[1], [6, 7], [7, 12, 14]]) 4 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1193

theorem s_K5_p_4415 : FcLB (evalCNF [[1, 9], [6, 7], [7, 12, 14]]) 5 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4414

theorem s_K5_p_4416 : FcLB (evalCNF [[1, 9], [6, 7], [13, 14], [7, 12, 14], [6, 9, 12, 13]]) 9 :=
  have hn : isNormCNF [[1, 9], [6, 7], [13, 14], [7, 12, 14], [6, 9, 12, 13]] = true := rfl
  have hr0_1 : restrictCNF [[1, 9], [6, 7], [13, 14], [7, 12, 14], [6, 9, 12, 13]] 1 false = [[9], [6, 7], [13, 14], [7, 12, 14]] := rfl
  have hn0_1 : isNormCNF [[9], [6, 7], [13, 14], [7, 12, 14]] = true := rfl
  have hr1_1 : restrictCNF [[1, 9], [6, 7], [13, 14], [7, 12, 14], [6, 9, 12, 13]] 1 true = [[6, 7], [13, 14], [7, 12, 14], [6, 9, 12, 13]] := rfl
  have hr0_6 : restrictCNF [[1, 9], [6, 7], [13, 14], [7, 12, 14], [6, 9, 12, 13]] 6 false = [[7], [1, 9], [13, 14], [9, 12, 13]] := rfl
  have hn0_6 : isNormCNF [[7], [1, 9], [13, 14], [9, 12, 13]] = true := rfl
  have hr1_6 : restrictCNF [[1, 9], [6, 7], [13, 14], [7, 12, 14], [6, 9, 12, 13]] 6 true = [[1, 9], [13, 14], [7, 12, 14]] := rfl
  have hn1_6 : isNormCNF [[1, 9], [13, 14], [7, 12, 14]] = true := rfl
  have hr0_7 : restrictCNF [[1, 9], [6, 7], [13, 14], [7, 12, 14], [6, 9, 12, 13]] 7 false = [[6], [1, 9], [12, 14], [13, 14]] := rfl
  have hn0_7 : isNormCNF [[6], [1, 9], [12, 14], [13, 14]] = true := rfl
  have hr1_7 : restrictCNF [[1, 9], [6, 7], [13, 14], [7, 12, 14], [6, 9, 12, 13]] 7 true = [[1, 9], [13, 14], [6, 9, 12, 13]] := rfl
  have hn1_7 : isNormCNF [[1, 9], [13, 14], [6, 9, 12, 13]] = true := rfl
  have hr0_9 : restrictCNF [[1, 9], [6, 7], [13, 14], [7, 12, 14], [6, 9, 12, 13]] 9 false = [[1], [6, 7], [13, 14], [6, 12, 13], [7, 12, 14]] := rfl
  have hn0_9 : isNormCNF [[1], [6, 7], [13, 14], [6, 12, 13], [7, 12, 14]] = true := rfl
  have hr1_9 : restrictCNF [[1, 9], [6, 7], [13, 14], [7, 12, 14], [6, 9, 12, 13]] 9 true = [[6, 7], [13, 14], [7, 12, 14]] := rfl
  have hn1_9 : isNormCNF [[6, 7], [13, 14], [7, 12, 14]] = true := rfl
  have hr0_12 : restrictCNF [[1, 9], [6, 7], [13, 14], [7, 12, 14], [6, 9, 12, 13]] 12 false = [[1, 9], [6, 7], [7, 14], [13, 14], [6, 9, 13]] := rfl
  have hn0_12 : isNormCNF [[1, 9], [6, 7], [7, 14], [13, 14], [6, 9, 13]] = true := rfl
  have hr1_12 : restrictCNF [[1, 9], [6, 7], [13, 14], [7, 12, 14], [6, 9, 12, 13]] 12 true = [[1, 9], [6, 7], [13, 14]] := rfl
  have hn1_12 : isNormCNF [[1, 9], [6, 7], [13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[1, 9], [6, 7], [13, 14], [7, 12, 14], [6, 9, 12, 13]] 13 false = [[14], [1, 9], [6, 7], [6, 9, 12]] := rfl
  have hn0_13 : isNormCNF [[14], [1, 9], [6, 7], [6, 9, 12]] = true := rfl
  have hr1_13 : restrictCNF [[1, 9], [6, 7], [13, 14], [7, 12, 14], [6, 9, 12, 13]] 13 true = [[1, 9], [6, 7], [7, 12, 14]] := rfl
  have hn1_13 : isNormCNF [[1, 9], [6, 7], [7, 12, 14]] = true := rfl
  have hr0_14 : restrictCNF [[1, 9], [6, 7], [13, 14], [7, 12, 14], [6, 9, 12, 13]] 14 false = [[13], [1, 9], [6, 7], [7, 12]] := rfl
  have hn0_14 : isNormCNF [[13], [1, 9], [6, 7], [7, 12]] = true := rfl
  have hr1_14 : restrictCNF [[1, 9], [6, 7], [13, 14], [7, 12, 14], [6, 9, 12, 13]] 14 true = [[1, 9], [6, 7], [6, 9, 12, 13]] := rfl
  have hn1_14 : isNormCNF [[1, 9], [6, 7], [6, 9, 12, 13]] = true := rfl
  cnf_first_gate (vs := [1, 6, 7, 9, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4402) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_4402) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4403) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_4403)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4402) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_4402) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4403) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_4403)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4402) (fg_km4 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4234) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4403) (fg_km1_d1 hn hr1_1 rfl (le_of_ble rfl) s_K5_p_4403)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4402) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4402) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4403) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4403)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4402) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4402) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4403) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4403)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4402) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4402) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4403) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4403)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4405) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_4405) (fg_km5 hn hn0_7 hr1_6 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4407 rfl (le_of_ble rfl) s_K5_p_4405) (fg_km2_d2 hn hn1_6 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_4408)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4405) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_4405) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4234) (fg_km4 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4234)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4405) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4405) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4410) (fg_km4 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4410)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4405) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4405) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4412) (fg_km5 hn hn1_13 hr1_6 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4407 rfl (le_of_ble rfl) s_K5_p_4405)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4405) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4405) (fg_km5 hn hn0_14 hr1_6 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4407 rfl (le_of_ble rfl) s_K5_p_4405) (fg_km2_d2 hn hn1_6 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4413)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4234) (fg_km4 hn hn0_7 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4234) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4408) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_4408)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4410) (fg_km4 hn hn0_7 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4410) (fg_km1_d2 hn hn0_12 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4408) (fg_km1_d2 hn hn1_12 hr1_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4408)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4412) (fg_km5 hn hn1_13 hr0_7 hr1_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3695 rfl (le_of_ble rfl) s_K5_p_4408) (fg_km1_d2 hn hn0_13 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4408) (fg_km1_d2 hn hn1_13 hr1_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4408)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3695 rfl (le_of_ble rfl) s_K5_p_4408) (fg_km2_d2 hn hn0_7 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4413) (fg_km1_d2 hn hn0_14 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4408) (fg_km1_d2 hn hn1_14 hr1_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4408)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4234) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4234) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4410) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4234)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4234) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4234) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4412) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4234)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4234) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4234) (fg_km3 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4234) (fg_km2_d2 hn hn1_9 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4413)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4410) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4410) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4412) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4410)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4410) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4410) (fg_km3 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4410) (fg_km2_d2 hn hn1_12 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4413)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4412) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4412) (fg_km5 hn hn0_14 hr1_13 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4415 rfl (le_of_ble rfl) s_K5_p_4412) (fg_km2_d2 hn hn1_13 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4413)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_4417 : FcLB (evalCNF [[1, 9], [13, 14], [0, 6, 7], [7, 12, 14], [6, 9, 12, 13]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4416

theorem s_K5_p_4418 : FcLB (evalCNF [[1, 9], [6, 7], [7, 12, 14], [6, 9, 12, 13]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4382

theorem s_K5_p_4419 : FcLB (evalCNF [[1, 9], [0, 6, 7], [7, 12, 14], [6, 9, 12, 13]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4418

theorem s_K5_p_4420 : FcLB (evalCNF [[0, 6, 7], [4, 13, 14], [7, 12, 14], [6, 9, 12, 13]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4397

theorem s_K5_p_4421 : FcLB (evalCNF [[6, 7], [7, 14], [6, 9, 13]]) 5 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_150

theorem s_K5_p_4422 : FcLB (evalCNF [[6, 7], [7, 14], [4, 13, 14], [6, 9, 13]]) 7 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_4409 s_K5_p_4421

theorem s_K5_p_4423 : FcLB (evalCNF [[1, 9], [6, 7], [7, 14], [4, 13, 14], [6, 9, 13]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4422

theorem s_K5_p_4424 : FcLB (evalCNF [[1, 9], [7, 14], [0, 6, 7], [4, 13, 14], [6, 9, 13]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4423

theorem s_K5_p_4425 : FcLB (evalCNF [[4, 14], [6, 7], [6, 9, 12], [7, 12, 14]]) 7 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_886

theorem s_K5_p_4426 : FcLB (evalCNF [[1, 9], [4, 14], [6, 7], [6, 9, 12], [7, 12, 14]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4425

theorem s_K5_p_4427 : FcLB (evalCNF [[1, 9], [4, 14], [6, 9, 12], [7, 12, 14]]) 7 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_4428 : FcLB (evalCNF [[4, 14], [0, 6, 7], [7, 12, 14]]) 6 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1972

theorem s_K5_p_4429 : FcLB (evalCNF [[9], [4, 14], [0, 6, 7], [7, 12, 14]]) 7 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4428

theorem s_K5_p_4430 : FcLB (evalCNF [[4, 14], [0, 6, 7], [6, 9, 12], [7, 12, 14]]) 8 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4425

theorem s_K5_p_4431 : FcLB (evalCNF [[4, 14], [6, 12], [0, 6, 7], [7, 12, 14]]) 7 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4264

theorem s_K5_p_4432 : FcLB (evalCNF [[1], [4, 14], [6, 12], [0, 6, 7], [7, 12, 14]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4431

theorem s_K5_p_4433 : FcLB (evalCNF [[1, 9], [0, 6, 7], [6, 9, 12]]) 6 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3165

theorem s_K5_p_4434 : FcLB (evalCNF [[14], [1, 9], [0, 6, 7], [6, 9, 12]]) 7 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4433

theorem s_K5_p_4435 : FcLB (evalCNF [[1, 9], [6, 7], [6, 9, 12], [7, 12, 14]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_886

theorem s_K5_p_4436 : FcLB (evalCNF [[1, 9], [0, 6, 7], [6, 9, 12], [7, 12, 14]]) 8 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4435

theorem s_K5_p_4437 : FcLB (evalCNF [[1, 9], [6, 7], [7, 12], [6, 9, 12]]) 6 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_953

theorem s_K5_p_4438 : FcLB (evalCNF [[1, 9], [7, 12], [0, 6, 7], [6, 9, 12]]) 7 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4437

theorem s_K5_p_4439 : FcLB (evalCNF [[4], [1, 9], [7, 12], [0, 6, 7], [6, 9, 12]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4438

theorem s_K5_p_4440 : FcLB (evalCNF [[4, 14], [6, 7], [7, 14]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_4441 : FcLB (evalCNF [[9], [4, 14], [6, 7], [7, 14]]) 5 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4440

theorem s_K5_p_4442 : FcLB (evalCNF [[4, 14], [6, 7], [6, 9], [7, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_4443 : FcLB (evalCNF [[1, 9], [4, 14], [6, 7], [6, 9], [7, 14]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_4441 s_K5_p_4442

theorem s_K5_p_4444 : FcLB (evalCNF [[1, 9], [4, 14], [6, 9], [7, 14], [0, 6, 7]]) 8 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4443

theorem s_K5_p_4445 : FcLB (evalCNF [[1, 9], [4, 14], [0, 6, 7], [6, 9, 12], [7, 12, 14]]) 10 :=
  have hn : isNormCNF [[1, 9], [4, 14], [0, 6, 7], [6, 9, 12], [7, 12, 14]] = true := rfl
  have hr0_0 : restrictCNF [[1, 9], [4, 14], [0, 6, 7], [6, 9, 12], [7, 12, 14]] 0 false = [[1, 9], [4, 14], [6, 7], [6, 9, 12], [7, 12, 14]] := rfl
  have hr1_0 : restrictCNF [[1, 9], [4, 14], [0, 6, 7], [6, 9, 12], [7, 12, 14]] 0 true = [[1, 9], [4, 14], [6, 9, 12], [7, 12, 14]] := rfl
  have hn1_0 : isNormCNF [[1, 9], [4, 14], [6, 9, 12], [7, 12, 14]] = true := rfl
  have hr0_1 : restrictCNF [[1, 9], [4, 14], [0, 6, 7], [6, 9, 12], [7, 12, 14]] 1 false = [[9], [4, 14], [0, 6, 7], [7, 12, 14]] := rfl
  have hn0_1 : isNormCNF [[9], [4, 14], [0, 6, 7], [7, 12, 14]] = true := rfl
  have hr1_1 : restrictCNF [[1, 9], [4, 14], [0, 6, 7], [6, 9, 12], [7, 12, 14]] 1 true = [[4, 14], [0, 6, 7], [6, 9, 12], [7, 12, 14]] := rfl
  have hn1_1 : isNormCNF [[4, 14], [0, 6, 7], [6, 9, 12], [7, 12, 14]] = true := rfl
  have hr0_4 : restrictCNF [[1, 9], [4, 14], [0, 6, 7], [6, 9, 12], [7, 12, 14]] 4 false = [[14], [1, 9], [0, 6, 7], [6, 9, 12]] := rfl
  have hn0_4 : isNormCNF [[14], [1, 9], [0, 6, 7], [6, 9, 12]] = true := rfl
  have hr1_4 : restrictCNF [[1, 9], [4, 14], [0, 6, 7], [6, 9, 12], [7, 12, 14]] 4 true = [[1, 9], [0, 6, 7], [6, 9, 12], [7, 12, 14]] := rfl
  have hn1_4 : isNormCNF [[1, 9], [0, 6, 7], [6, 9, 12], [7, 12, 14]] = true := rfl
  have hr0_6 : restrictCNF [[1, 9], [4, 14], [0, 6, 7], [6, 9, 12], [7, 12, 14]] 6 false = [[0, 7], [1, 9], [4, 14], [9, 12], [7, 12, 14]] := rfl
  have hn0_6 : isNormCNF [[0, 7], [1, 9], [4, 14], [9, 12], [7, 12, 14]] = true := rfl
  have hr1_6 : restrictCNF [[1, 9], [4, 14], [0, 6, 7], [6, 9, 12], [7, 12, 14]] 6 true = [[1, 9], [4, 14], [7, 12, 14]] := rfl
  have hn1_6 : isNormCNF [[1, 9], [4, 14], [7, 12, 14]] = true := rfl
  have hr0_7 : restrictCNF [[1, 9], [4, 14], [0, 6, 7], [6, 9, 12], [7, 12, 14]] 7 false = [[0, 6], [1, 9], [4, 14], [12, 14], [6, 9, 12]] := rfl
  have hn0_7 : isNormCNF [[0, 6], [1, 9], [4, 14], [12, 14], [6, 9, 12]] = true := rfl
  have hr1_7 : restrictCNF [[1, 9], [4, 14], [0, 6, 7], [6, 9, 12], [7, 12, 14]] 7 true = [[1, 9], [4, 14], [6, 9, 12]] := rfl
  have hn1_7 : isNormCNF [[1, 9], [4, 14], [6, 9, 12]] = true := rfl
  have hr0_9 : restrictCNF [[1, 9], [4, 14], [0, 6, 7], [6, 9, 12], [7, 12, 14]] 9 false = [[1], [4, 14], [6, 12], [0, 6, 7], [7, 12, 14]] := rfl
  have hn0_9 : isNormCNF [[1], [4, 14], [6, 12], [0, 6, 7], [7, 12, 14]] = true := rfl
  have hr1_9 : restrictCNF [[1, 9], [4, 14], [0, 6, 7], [6, 9, 12], [7, 12, 14]] 9 true = [[4, 14], [0, 6, 7], [7, 12, 14]] := rfl
  have hn1_9 : isNormCNF [[4, 14], [0, 6, 7], [7, 12, 14]] = true := rfl
  have hr0_12 : restrictCNF [[1, 9], [4, 14], [0, 6, 7], [6, 9, 12], [7, 12, 14]] 12 false = [[1, 9], [4, 14], [6, 9], [7, 14], [0, 6, 7]] := rfl
  have hn0_12 : isNormCNF [[1, 9], [4, 14], [6, 9], [7, 14], [0, 6, 7]] = true := rfl
  have hr1_12 : restrictCNF [[1, 9], [4, 14], [0, 6, 7], [6, 9, 12], [7, 12, 14]] 12 true = [[1, 9], [4, 14], [0, 6, 7]] := rfl
  have hn1_12 : isNormCNF [[1, 9], [4, 14], [0, 6, 7]] = true := rfl
  have hr0_14 : restrictCNF [[1, 9], [4, 14], [0, 6, 7], [6, 9, 12], [7, 12, 14]] 14 false = [[4], [1, 9], [7, 12], [0, 6, 7], [6, 9, 12]] := rfl
  have hn0_14 : isNormCNF [[4], [1, 9], [7, 12], [0, 6, 7], [6, 9, 12]] = true := rfl
  have hr1_14 : restrictCNF [[1, 9], [4, 14], [0, 6, 7], [6, 9, 12], [7, 12, 14]] 14 true = [[1, 9], [0, 6, 7], [6, 9, 12]] := rfl
  have hn1_14 : isNormCNF [[1, 9], [0, 6, 7], [6, 9, 12]] = true := rfl
  cnf_first_gate (vs := [0, 1, 4, 6, 7, 9, 12, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_4426) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_4426) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_4427) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_4427)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_4426) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_4426) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_4427) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_4427)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4426) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_4426) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4427) (fg_km4 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_1993)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4426) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_4426) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4427) (fg_km4 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_3261)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4426) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_4426) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4427) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_4427)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4426) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4426) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4427) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4427)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4426) (fg_km1_d2 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4426) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4427) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4427)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_4429) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_4429) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_4430) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_4430)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4429) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_4429) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4430) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_4430)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4429) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_4429) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4430) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_4430)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4429) (fg_km4 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4432) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4430) (fg_km1_d1 hn hr1_1 rfl (le_of_ble rfl) s_K5_p_4430)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4429) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4429) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4430) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4430)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4429) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4429) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4430) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4430)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4434) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_4434) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4436) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_4436)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4434) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_4434) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4436) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_4436)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4434) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_4434) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4436) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_4436)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4434) (fg_km1_d2 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4434) (fg_km1_d2 hn hn0_12 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4436) (fg_km1_d2 hn hn1_12 hr1_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4436)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4434) (fg_km4 hn hn0_4 hr0_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4439) (fg_km1_d2 hn hn0_14 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4436) (fg_km1_d1 hn hr1_4 rfl (le_of_ble rfl) s_K5_p_4436)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_1993) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_1993) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_3261) (fg_km3 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_1993)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1993) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1993) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4432) (fg_km3 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1993)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1993) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1993) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4444) (fg_km3 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1993)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1993) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1993) (fg_km2_d2 hn hn1_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4439) (fg_km3 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1993)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3261) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3261) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4432) (fg_km3 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3261)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3261) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3261) (fg_km2_d2 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4444) (fg_km3 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3261)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3261) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3261) (fg_km2_d2 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4439) (fg_km3 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3261)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4432) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4432) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4444) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4432)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4432) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4432) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4439) (fg_km3 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4432)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4444) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4444) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4439) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4444)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_4446 : FcLB (evalCNF [[4, 13], [6, 7], [7, 12], [6, 9, 12, 13]]) 7 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_954

theorem s_K5_p_4447 : FcLB (evalCNF [[1, 9], [6, 7], [7, 12], [6, 9, 12, 13]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_954

theorem s_K5_p_4448 : FcLB (evalCNF [[7], [1, 9], [4, 13], [9, 12, 13]]) 6 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1964

theorem s_K5_p_4449 : FcLB (evalCNF [[1, 9], [4, 13], [6, 9, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_4450 : FcLB (evalCNF [[1, 9], [4, 13], [6, 9, 12, 13]]) 6 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4449

theorem s_K5_p_4451 : FcLB (evalCNF [[1], [4, 13], [6, 7], [7, 12], [6, 12, 13]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4283

theorem s_K5_p_4452 : FcLB (evalCNF [[7], [1, 9], [4, 13], [6, 9, 13]]) 6 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4449

theorem s_K5_p_4453 : FcLB (evalCNF [[4], [1, 9], [6, 7], [7, 12], [6, 9, 12]]) 7 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4437

theorem s_K5_p_4454 : FcLB (evalCNF [[1], [4, 13], [7, 12]]) 4 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1999

theorem s_K5_p_4455 : FcLB (evalCNF [[1, 9], [4, 13], [7, 12]]) 5 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4454

theorem s_K5_p_4456 : FcLB (evalCNF [[1], [4, 13]]) 2 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1997

theorem s_K5_p_4457 : FcLB (evalCNF [[1, 9], [4, 13]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4456

theorem s_K5_p_4458 : FcLB (evalCNF [[12], [1, 9], [4, 13]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4457

theorem s_K5_p_4459 : FcLB (evalCNF [[6], [12], [1, 9], [4, 13]]) 5 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4458

theorem s_K5_p_4460 : FcLB (evalCNF [[1, 9], [4, 13], [6, 7], [7, 12], [6, 9, 12, 13]]) 9 :=
  have hn : isNormCNF [[1, 9], [4, 13], [6, 7], [7, 12], [6, 9, 12, 13]] = true := rfl
  have hr0_1 : restrictCNF [[1, 9], [4, 13], [6, 7], [7, 12], [6, 9, 12, 13]] 1 false = [[9], [4, 13], [6, 7], [7, 12]] := rfl
  have hn0_1 : isNormCNF [[9], [4, 13], [6, 7], [7, 12]] = true := rfl
  have hr1_1 : restrictCNF [[1, 9], [4, 13], [6, 7], [7, 12], [6, 9, 12, 13]] 1 true = [[4, 13], [6, 7], [7, 12], [6, 9, 12, 13]] := rfl
  have hr0_4 : restrictCNF [[1, 9], [4, 13], [6, 7], [7, 12], [6, 9, 12, 13]] 4 false = [[13], [1, 9], [6, 7], [7, 12]] := rfl
  have hn0_4 : isNormCNF [[13], [1, 9], [6, 7], [7, 12]] = true := rfl
  have hr1_4 : restrictCNF [[1, 9], [4, 13], [6, 7], [7, 12], [6, 9, 12, 13]] 4 true = [[1, 9], [6, 7], [7, 12], [6, 9, 12, 13]] := rfl
  have hn1_4 : isNormCNF [[1, 9], [6, 7], [7, 12], [6, 9, 12, 13]] = true := rfl
  have hr0_6 : restrictCNF [[1, 9], [4, 13], [6, 7], [7, 12], [6, 9, 12, 13]] 6 false = [[7], [1, 9], [4, 13], [9, 12, 13]] := rfl
  have hn0_6 : isNormCNF [[7], [1, 9], [4, 13], [9, 12, 13]] = true := rfl
  have hr1_6 : restrictCNF [[1, 9], [4, 13], [6, 7], [7, 12], [6, 9, 12, 13]] 6 true = [[1, 9], [4, 13], [7, 12]] := rfl
  have hn1_6 : isNormCNF [[1, 9], [4, 13], [7, 12]] = true := rfl
  have hr0_7 : restrictCNF [[1, 9], [4, 13], [6, 7], [7, 12], [6, 9, 12, 13]] 7 false = [[6], [12], [1, 9], [4, 13]] := rfl
  have hn0_7 : isNormCNF [[6], [12], [1, 9], [4, 13]] = true := rfl
  have hr1_7 : restrictCNF [[1, 9], [4, 13], [6, 7], [7, 12], [6, 9, 12, 13]] 7 true = [[1, 9], [4, 13], [6, 9, 12, 13]] := rfl
  have hn1_7 : isNormCNF [[1, 9], [4, 13], [6, 9, 12, 13]] = true := rfl
  have hr0_9 : restrictCNF [[1, 9], [4, 13], [6, 7], [7, 12], [6, 9, 12, 13]] 9 false = [[1], [4, 13], [6, 7], [7, 12], [6, 12, 13]] := rfl
  have hn0_9 : isNormCNF [[1], [4, 13], [6, 7], [7, 12], [6, 12, 13]] = true := rfl
  have hr1_9 : restrictCNF [[1, 9], [4, 13], [6, 7], [7, 12], [6, 9, 12, 13]] 9 true = [[4, 13], [6, 7], [7, 12]] := rfl
  have hn1_9 : isNormCNF [[4, 13], [6, 7], [7, 12]] = true := rfl
  have hr0_12 : restrictCNF [[1, 9], [4, 13], [6, 7], [7, 12], [6, 9, 12, 13]] 12 false = [[7], [1, 9], [4, 13], [6, 9, 13]] := rfl
  have hn0_12 : isNormCNF [[7], [1, 9], [4, 13], [6, 9, 13]] = true := rfl
  have hr1_12 : restrictCNF [[1, 9], [4, 13], [6, 7], [7, 12], [6, 9, 12, 13]] 12 true = [[1, 9], [4, 13], [6, 7]] := rfl
  have hn1_12 : isNormCNF [[1, 9], [4, 13], [6, 7]] = true := rfl
  have hr0_13 : restrictCNF [[1, 9], [4, 13], [6, 7], [7, 12], [6, 9, 12, 13]] 13 false = [[4], [1, 9], [6, 7], [7, 12], [6, 9, 12]] := rfl
  have hn0_13 : isNormCNF [[4], [1, 9], [6, 7], [7, 12], [6, 9, 12]] = true := rfl
  have hr1_13 : restrictCNF [[1, 9], [4, 13], [6, 7], [7, 12], [6, 9, 12, 13]] 13 true = [[1, 9], [6, 7], [7, 12]] := rfl
  have hn1_13 : isNormCNF [[1, 9], [6, 7], [7, 12]] = true := rfl
  cnf_first_gate (vs := [1, 4, 6, 7, 9, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km3 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_4446) (fg_km2_d2 hn hn0_1 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_4447) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_4446) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_4446)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4448) (fg_km3 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_4446) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4446) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_4446)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4446) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_4450) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4446) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_4446)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4451) (fg_km4 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4451) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4446) (fg_km1_d1 hn hr1_1 rfl (le_of_ble rfl) s_K5_p_4446)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4452) (fg_km3 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4446) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4446) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4446)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4453) (fg_km3 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4446) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4446) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4446)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4448) (fg_km3 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_4447) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4447) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_4447)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4447) (fg_km2_d2 hn hn0_4 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_4450) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4447) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_4447)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4451) (fg_km3 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_4447) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4447) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_4447)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4452) (fg_km3 hn hn1_12 hr1_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4447) (fg_km1_d2 hn hn0_12 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4447) (fg_km1_d2 hn hn1_12 hr1_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4447)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4453) (fg_km4 hn hn0_4 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4453) (fg_km1_d2 hn hn0_13 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4447) (fg_km1_d1 hn hr1_4 rfl (le_of_ble rfl) s_K5_p_4447)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4448) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_4448) (fg_km5 hn hn0_7 hr1_6 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4455 rfl (le_of_ble rfl) s_K5_p_4448) (fg_km2_d2 hn hn1_6 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_4450)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4448) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_4448) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4451) (fg_km4 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4451)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4448) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4448) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4452) (fg_km5 hn hn1_12 hr1_6 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4455 rfl (le_of_ble rfl) s_K5_p_4448)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4448) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4448) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4453) (fg_km4 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4453)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4451) (fg_km4 hn hn0_7 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4451) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4450) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_4450)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4452) (fg_km5 hn hn1_12 hr0_7 hr1_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4459 rfl (le_of_ble rfl) s_K5_p_4450) (fg_km1_d2 hn hn0_12 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4450) (fg_km1_d2 hn hn1_12 hr1_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4450)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4453) (fg_km4 hn hn0_7 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4453) (fg_km1_d2 hn hn0_13 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4450) (fg_km1_d2 hn hn1_13 hr1_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4450)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4451) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4451) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4452) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4451)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4451) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4451) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4453) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4451)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4452) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4452) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4453) (fg_km4 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4453)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_4461 : FcLB (evalCNF [[1, 9], [4, 13], [7, 12], [0, 6, 7], [6, 9, 12, 13]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4460

set_option maxHeartbeats 4000000 in
theorem s_K5_p_4462 : FcLB (evalCNF [[1, 9], [0, 6, 7], [4, 13, 14], [7, 12, 14], [6, 9, 12, 13]]) 12 :=
  have hn : isNormCNF [[1, 9], [0, 6, 7], [4, 13, 14], [7, 12, 14], [6, 9, 12, 13]] = true := rfl
  have hr0_0 : restrictCNF [[1, 9], [0, 6, 7], [4, 13, 14], [7, 12, 14], [6, 9, 12, 13]] 0 false = [[1, 9], [6, 7], [4, 13, 14], [7, 12, 14], [6, 9, 12, 13]] := rfl
  have hr1_0 : restrictCNF [[1, 9], [0, 6, 7], [4, 13, 14], [7, 12, 14], [6, 9, 12, 13]] 0 true = [[1, 9], [4, 13, 14], [7, 12, 14], [6, 9, 12, 13]] := rfl
  have hn1_0 : isNormCNF [[1, 9], [4, 13, 14], [7, 12, 14], [6, 9, 12, 13]] = true := rfl
  have hr0_1 : restrictCNF [[1, 9], [0, 6, 7], [4, 13, 14], [7, 12, 14], [6, 9, 12, 13]] 1 false = [[9], [0, 6, 7], [4, 13, 14], [7, 12, 14]] := rfl
  have hn0_1 : isNormCNF [[9], [0, 6, 7], [4, 13, 14], [7, 12, 14]] = true := rfl
  have hr1_1 : restrictCNF [[1, 9], [0, 6, 7], [4, 13, 14], [7, 12, 14], [6, 9, 12, 13]] 1 true = [[0, 6, 7], [4, 13, 14], [7, 12, 14], [6, 9, 12, 13]] := rfl
  have hn1_1 : isNormCNF [[0, 6, 7], [4, 13, 14], [7, 12, 14], [6, 9, 12, 13]] = true := rfl
  have hr0_4 : restrictCNF [[1, 9], [0, 6, 7], [4, 13, 14], [7, 12, 14], [6, 9, 12, 13]] 4 false = [[1, 9], [13, 14], [0, 6, 7], [7, 12, 14], [6, 9, 12, 13]] := rfl
  have hn0_4 : isNormCNF [[1, 9], [13, 14], [0, 6, 7], [7, 12, 14], [6, 9, 12, 13]] = true := rfl
  have hr1_4 : restrictCNF [[1, 9], [0, 6, 7], [4, 13, 14], [7, 12, 14], [6, 9, 12, 13]] 4 true = [[1, 9], [0, 6, 7], [7, 12, 14], [6, 9, 12, 13]] := rfl
  have hn1_4 : isNormCNF [[1, 9], [0, 6, 7], [7, 12, 14], [6, 9, 12, 13]] = true := rfl
  have hr0_6 : restrictCNF [[1, 9], [0, 6, 7], [4, 13, 14], [7, 12, 14], [6, 9, 12, 13]] 6 false = [[0, 7], [1, 9], [4, 13, 14], [7, 12, 14], [9, 12, 13]] := rfl
  have hn0_6 : isNormCNF [[0, 7], [1, 9], [4, 13, 14], [7, 12, 14], [9, 12, 13]] = true := rfl
  have hr1_6 : restrictCNF [[1, 9], [0, 6, 7], [4, 13, 14], [7, 12, 14], [6, 9, 12, 13]] 6 true = [[1, 9], [4, 13, 14], [7, 12, 14]] := rfl
  have hn1_6 : isNormCNF [[1, 9], [4, 13, 14], [7, 12, 14]] = true := rfl
  have hr0_7 : restrictCNF [[1, 9], [0, 6, 7], [4, 13, 14], [7, 12, 14], [6, 9, 12, 13]] 7 false = [[0, 6], [1, 9], [12, 14], [4, 13, 14], [6, 9, 12, 13]] := rfl
  have hn0_7 : isNormCNF [[0, 6], [1, 9], [12, 14], [4, 13, 14], [6, 9, 12, 13]] = true := rfl
  have hr1_7 : restrictCNF [[1, 9], [0, 6, 7], [4, 13, 14], [7, 12, 14], [6, 9, 12, 13]] 7 true = [[1, 9], [4, 13, 14], [6, 9, 12, 13]] := rfl
  have hn1_7 : isNormCNF [[1, 9], [4, 13, 14], [6, 9, 12, 13]] = true := rfl
  have hr0_9 : restrictCNF [[1, 9], [0, 6, 7], [4, 13, 14], [7, 12, 14], [6, 9, 12, 13]] 9 false = [[1], [0, 6, 7], [4, 13, 14], [6, 12, 13], [7, 12, 14]] := rfl
  have hn0_9 : isNormCNF [[1], [0, 6, 7], [4, 13, 14], [6, 12, 13], [7, 12, 14]] = true := rfl
  have hr1_9 : restrictCNF [[1, 9], [0, 6, 7], [4, 13, 14], [7, 12, 14], [6, 9, 12, 13]] 9 true = [[0, 6, 7], [4, 13, 14], [7, 12, 14]] := rfl
  have hn1_9 : isNormCNF [[0, 6, 7], [4, 13, 14], [7, 12, 14]] = true := rfl
  have hr0_12 : restrictCNF [[1, 9], [0, 6, 7], [4, 13, 14], [7, 12, 14], [6, 9, 12, 13]] 12 false = [[1, 9], [7, 14], [0, 6, 7], [4, 13, 14], [6, 9, 13]] := rfl
  have hn0_12 : isNormCNF [[1, 9], [7, 14], [0, 6, 7], [4, 13, 14], [6, 9, 13]] = true := rfl
  have hr1_12 : restrictCNF [[1, 9], [0, 6, 7], [4, 13, 14], [7, 12, 14], [6, 9, 12, 13]] 12 true = [[1, 9], [0, 6, 7], [4, 13, 14]] := rfl
  have hn1_12 : isNormCNF [[1, 9], [0, 6, 7], [4, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[1, 9], [0, 6, 7], [4, 13, 14], [7, 12, 14], [6, 9, 12, 13]] 13 false = [[1, 9], [4, 14], [0, 6, 7], [6, 9, 12], [7, 12, 14]] := rfl
  have hn0_13 : isNormCNF [[1, 9], [4, 14], [0, 6, 7], [6, 9, 12], [7, 12, 14]] = true := rfl
  have hr1_13 : restrictCNF [[1, 9], [0, 6, 7], [4, 13, 14], [7, 12, 14], [6, 9, 12, 13]] 13 true = [[1, 9], [0, 6, 7], [7, 12, 14]] := rfl
  have hn1_13 : isNormCNF [[1, 9], [0, 6, 7], [7, 12, 14]] = true := rfl
  have hr0_14 : restrictCNF [[1, 9], [0, 6, 7], [4, 13, 14], [7, 12, 14], [6, 9, 12, 13]] 14 false = [[1, 9], [4, 13], [7, 12], [0, 6, 7], [6, 9, 12, 13]] := rfl
  have hn0_14 : isNormCNF [[1, 9], [4, 13], [7, 12], [0, 6, 7], [6, 9, 12, 13]] = true := rfl
  have hr1_14 : restrictCNF [[1, 9], [0, 6, 7], [4, 13, 14], [7, 12, 14], [6, 9, 12, 13]] 14 true = [[1, 9], [0, 6, 7], [6, 9, 12, 13]] := rfl
  have hn1_14 : isNormCNF [[1, 9], [0, 6, 7], [6, 9, 12, 13]] = true := rfl
  cnf_first_gate (vs := [0, 1, 4, 6, 7, 9, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_4398) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_4398) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_4400) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_4400)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_4398) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_4398) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_4400) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_4400)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4398) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_4398) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4400) (fg_km4 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_2012)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4398) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_4398) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4400) (fg_km4 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_3240)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4398) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_4398) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4400) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_4400)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4398) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4398) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4400) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4400)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4398) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4398) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4400) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4400)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4398) (fg_km1_d2 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4398) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4400) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4400)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_4417) (fg_km2_d2 hn hn0_1 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_4419) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_4420) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_4420)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_2012) (fg_km3 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_4420) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4420) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_4420)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_3240) (fg_km3 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_4420) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4420) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_4420)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4254) (fg_km4 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4254) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4420) (fg_km1_d1 hn hr1_1 rfl (le_of_ble rfl) s_K5_p_4420)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4424) (fg_km3 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4420) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4420) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4420)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4445) (fg_km3 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4420) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4420) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4420)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4461) (fg_km3 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4420) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4420) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4420)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4417) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_4417) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4419) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_4419)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4417) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_4417) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4419) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_4419)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4417) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_4417) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4419) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_4419)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4417) (fg_km1_d2 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4417) (fg_km1_d2 hn hn0_12 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4419) (fg_km1_d2 hn hn1_12 hr1_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4419)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4417) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_4417) (fg_km1_d2 hn hn0_13 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4419) (fg_km4 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4445)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4417) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_4417) (fg_km1_d2 hn hn0_14 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4419) (fg_km4 hn hn1_4 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4461)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2012) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2012) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_3240) (fg_km3 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2012)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2012) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2012) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4254) (fg_km3 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2012)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2012) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2012) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4424) (fg_km3 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2012)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2012) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2012) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4445) (fg_km3 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2012)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2012) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2012) (fg_km2_d2 hn hn1_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4461) (fg_km3 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2012)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3240) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3240) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4254) (fg_km3 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3240)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3240) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3240) (fg_km2_d2 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4424) (fg_km3 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3240)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3240) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3240) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4445) (fg_km3 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3240)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3240) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3240) (fg_km2_d2 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4461) (fg_km3 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3240)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4254) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4254) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4424) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4254)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4254) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4254) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4445) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4254)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4254) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4254) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4461) (fg_km3 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4254)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4424) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4424) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4445) (fg_km4 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4445)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4424) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4424) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4461) (fg_km4 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4461)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4445) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4445) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4461) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4445)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_4463 : FcLB (evalCNF [[1, 9], [0, 6, 7], [4, 13, 14], [3, 7, 12, 14], [6, 9, 12, 13]]) 13 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4462

theorem s_K5_p_4464 : FcLB (evalCNF [[1, 9], [0, 6, 7], [4, 13, 14], [3, 7, 12, 14], [2, 6, 9, 12, 13]]) 14 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4463

theorem s_K5_p_4465 : FcLB (evalCNF [[6, 7], [1, 9, 11], [3, 7, 12, 14], [4, 11, 13, 14], [6, 9, 12, 13]]) 13 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4389

theorem s_K5_p_4466 : FcLB (evalCNF [[0, 6, 7], [1, 9, 11], [3, 7, 12, 14], [4, 11, 13, 14], [6, 9, 12, 13]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4465

theorem s_K5_p_4467 : FcLB (evalCNF [[6, 7], [9, 11], [7, 12, 14], [4, 11, 13, 14], [2, 6, 9, 12, 13]]) 12 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4388

theorem s_K5_p_4468 : FcLB (evalCNF [[6, 7], [1, 9, 11], [7, 12, 14], [4, 11, 13, 14], [2, 6, 9, 12, 13]]) 13 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4467

theorem s_K5_p_4469 : FcLB (evalCNF [[0, 6, 7], [1, 9, 11], [7, 12, 14], [4, 11, 13, 14], [2, 6, 9, 12, 13]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4468

theorem s_K5_p_4470 : FcLB (evalCNF [[6, 7], [9, 11], [11, 13, 14], [3, 7, 12, 14], [6, 9, 12, 13]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4387

theorem s_K5_p_4471 : FcLB (evalCNF [[6, 7], [9, 11], [11, 13, 14], [3, 7, 12, 14], [2, 6, 9, 12, 13]]) 12 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4470

theorem s_K5_p_4472 : FcLB (evalCNF [[6, 7], [1, 9, 11], [11, 13, 14], [3, 7, 12, 14], [2, 6, 9, 12, 13]]) 13 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4471

theorem s_K5_p_4473 : FcLB (evalCNF [[0, 6, 7], [1, 9, 11], [11, 13, 14], [3, 7, 12, 14], [2, 6, 9, 12, 13]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4472

theorem s_K5_p_4474 : FcLB (evalCNF [[6, 7], [9, 11], [3, 7, 14], [6, 9, 13], [11, 13, 14]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_161

theorem s_K5_p_4475 : FcLB (evalCNF [[6, 7], [1, 9, 11], [3, 7, 14], [6, 9, 13], [11, 13, 14]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4474

theorem s_K5_p_4476 : FcLB (evalCNF [[1, 9, 11], [3, 7, 14], [6, 9, 13], [11, 13, 14]]) 9 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3179

theorem s_K5_p_4477 : FcLB (evalCNF [[0, 7], [9, 11], [9, 13], [3, 7, 14], [11, 13, 14]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2019

theorem s_K5_p_4478 : FcLB (evalCNF [[0, 7], [9, 13], [1, 9, 11], [3, 7, 14], [11, 13, 14]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4477

theorem s_K5_p_4479 : FcLB (evalCNF [[9, 11], [0, 6, 7], [3, 7, 14], [6, 9, 13], [11, 13, 14]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4474

theorem s_K5_p_4480 : FcLB (evalCNF [[6, 7], [7, 14], [11, 13, 14]]) 5 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_149

theorem s_K5_p_4481 : FcLB (evalCNF [[6, 7], [7, 14], [6, 9, 13], [11, 13, 14]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_4210 s_K5_p_4480

theorem s_K5_p_4482 : FcLB (evalCNF [[6, 7], [3, 7, 14], [6, 9, 13], [11, 13, 14]]) 8 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4481

theorem s_K5_p_4483 : FcLB (evalCNF [[0, 6, 7], [3, 7, 14], [6, 9, 13], [11, 13, 14]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4482

theorem s_K5_p_4484 : FcLB (evalCNF [[9], [6, 7], [13, 14]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1189

theorem s_K5_p_4485 : FcLB (evalCNF [[1, 9], [6, 7], [13, 14], [6, 9, 13]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 7) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_K5_p_173 s_K5_p_3184 s_K5_p_4484 s_K5_p_3186 s_K5_p_3189

theorem s_K5_p_4486 : FcLB (evalCNF [[1, 9], [6, 7], [13, 14], [3, 7, 14], [6, 9, 13]]) 9 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_4410 s_K5_p_4485

theorem s_K5_p_4487 : FcLB (evalCNF [[1, 9], [13, 14], [0, 6, 7], [3, 7, 14], [6, 9, 13]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4486

theorem s_K5_p_4488 : FcLB (evalCNF [[6, 7], [7, 14], [1, 9, 11], [6, 9, 13], [11, 13, 14]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_161

theorem s_K5_p_4489 : FcLB (evalCNF [[7, 14], [0, 6, 7], [1, 9, 11], [6, 9, 13], [11, 13, 14]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4488

theorem s_K5_p_4490 : FcLB (evalCNF [[0, 6, 7], [1, 9, 11], [6, 9, 13], [11, 13, 14]]) 9 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3194

theorem s_K5_p_4491 : FcLB (evalCNF [[7], [9, 11], [9, 13], [11, 13]]) 5 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8

theorem s_K5_p_4492 : FcLB (evalCNF [[6, 7], [9, 11], [11, 13], [6, 9, 13]]) 6 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4491

theorem s_K5_p_4493 : FcLB (evalCNF [[3, 7], [6, 7], [9, 11], [11, 13], [6, 9, 13]]) 8 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_955 s_K5_p_4492

theorem s_K5_p_4494 : FcLB (evalCNF [[3, 7], [6, 7], [11, 13], [1, 9, 11], [6, 9, 13]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4493

theorem s_K5_p_4495 : FcLB (evalCNF [[3, 7], [11, 13], [0, 6, 7], [1, 9, 11], [6, 9, 13]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4494

theorem s_K5_p_4496 : FcLB (evalCNF [[6, 7], [6, 9], [9, 11], [11, 14], [3, 7, 14]]) 8 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_160

theorem s_K5_p_4497 : FcLB (evalCNF [[6, 7], [6, 9], [11, 14], [1, 9, 11], [3, 7, 14]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4496

theorem s_K5_p_4498 : FcLB (evalCNF [[6, 9], [11, 14], [0, 6, 7], [1, 9, 11], [3, 7, 14]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4497

set_option maxHeartbeats 4000000 in
theorem s_K5_p_4499 : FcLB (evalCNF [[0, 6, 7], [1, 9, 11], [3, 7, 14], [6, 9, 13], [11, 13, 14]]) 12 :=
  have hn : isNormCNF [[0, 6, 7], [1, 9, 11], [3, 7, 14], [6, 9, 13], [11, 13, 14]] = true := rfl
  have hr0_0 : restrictCNF [[0, 6, 7], [1, 9, 11], [3, 7, 14], [6, 9, 13], [11, 13, 14]] 0 false = [[6, 7], [1, 9, 11], [3, 7, 14], [6, 9, 13], [11, 13, 14]] := rfl
  have hr1_0 : restrictCNF [[0, 6, 7], [1, 9, 11], [3, 7, 14], [6, 9, 13], [11, 13, 14]] 0 true = [[1, 9, 11], [3, 7, 14], [6, 9, 13], [11, 13, 14]] := rfl
  have hn1_0 : isNormCNF [[1, 9, 11], [3, 7, 14], [6, 9, 13], [11, 13, 14]] = true := rfl
  have hr0_1 : restrictCNF [[0, 6, 7], [1, 9, 11], [3, 7, 14], [6, 9, 13], [11, 13, 14]] 1 false = [[9, 11], [0, 6, 7], [3, 7, 14], [6, 9, 13], [11, 13, 14]] := rfl
  have hn0_1 : isNormCNF [[9, 11], [0, 6, 7], [3, 7, 14], [6, 9, 13], [11, 13, 14]] = true := rfl
  have hr1_1 : restrictCNF [[0, 6, 7], [1, 9, 11], [3, 7, 14], [6, 9, 13], [11, 13, 14]] 1 true = [[0, 6, 7], [3, 7, 14], [6, 9, 13], [11, 13, 14]] := rfl
  have hn1_1 : isNormCNF [[0, 6, 7], [3, 7, 14], [6, 9, 13], [11, 13, 14]] = true := rfl
  have hr0_3 : restrictCNF [[0, 6, 7], [1, 9, 11], [3, 7, 14], [6, 9, 13], [11, 13, 14]] 3 false = [[7, 14], [0, 6, 7], [1, 9, 11], [6, 9, 13], [11, 13, 14]] := rfl
  have hn0_3 : isNormCNF [[7, 14], [0, 6, 7], [1, 9, 11], [6, 9, 13], [11, 13, 14]] = true := rfl
  have hr1_3 : restrictCNF [[0, 6, 7], [1, 9, 11], [3, 7, 14], [6, 9, 13], [11, 13, 14]] 3 true = [[0, 6, 7], [1, 9, 11], [6, 9, 13], [11, 13, 14]] := rfl
  have hn1_3 : isNormCNF [[0, 6, 7], [1, 9, 11], [6, 9, 13], [11, 13, 14]] = true := rfl
  have hr0_6 : restrictCNF [[0, 6, 7], [1, 9, 11], [3, 7, 14], [6, 9, 13], [11, 13, 14]] 6 false = [[0, 7], [9, 13], [1, 9, 11], [3, 7, 14], [11, 13, 14]] := rfl
  have hn0_6 : isNormCNF [[0, 7], [9, 13], [1, 9, 11], [3, 7, 14], [11, 13, 14]] = true := rfl
  have hr1_6 : restrictCNF [[0, 6, 7], [1, 9, 11], [3, 7, 14], [6, 9, 13], [11, 13, 14]] 6 true = [[1, 9, 11], [3, 7, 14], [11, 13, 14]] := rfl
  have hn1_6 : isNormCNF [[1, 9, 11], [3, 7, 14], [11, 13, 14]] = true := rfl
  have hr0_7 : restrictCNF [[0, 6, 7], [1, 9, 11], [3, 7, 14], [6, 9, 13], [11, 13, 14]] 7 false = [[0, 6], [3, 14], [1, 9, 11], [6, 9, 13], [11, 13, 14]] := rfl
  have hn0_7 : isNormCNF [[0, 6], [3, 14], [1, 9, 11], [6, 9, 13], [11, 13, 14]] = true := rfl
  have hr1_7 : restrictCNF [[0, 6, 7], [1, 9, 11], [3, 7, 14], [6, 9, 13], [11, 13, 14]] 7 true = [[1, 9, 11], [6, 9, 13], [11, 13, 14]] := rfl
  have hn1_7 : isNormCNF [[1, 9, 11], [6, 9, 13], [11, 13, 14]] = true := rfl
  have hr0_9 : restrictCNF [[0, 6, 7], [1, 9, 11], [3, 7, 14], [6, 9, 13], [11, 13, 14]] 9 false = [[1, 11], [6, 13], [0, 6, 7], [3, 7, 14], [11, 13, 14]] := rfl
  have hn0_9 : isNormCNF [[1, 11], [6, 13], [0, 6, 7], [3, 7, 14], [11, 13, 14]] = true := rfl
  have hr1_9 : restrictCNF [[0, 6, 7], [1, 9, 11], [3, 7, 14], [6, 9, 13], [11, 13, 14]] 9 true = [[0, 6, 7], [3, 7, 14], [11, 13, 14]] := rfl
  have hn1_9 : isNormCNF [[0, 6, 7], [3, 7, 14], [11, 13, 14]] = true := rfl
  have hr0_11 : restrictCNF [[0, 6, 7], [1, 9, 11], [3, 7, 14], [6, 9, 13], [11, 13, 14]] 11 false = [[1, 9], [13, 14], [0, 6, 7], [3, 7, 14], [6, 9, 13]] := rfl
  have hn0_11 : isNormCNF [[1, 9], [13, 14], [0, 6, 7], [3, 7, 14], [6, 9, 13]] = true := rfl
  have hr1_11 : restrictCNF [[0, 6, 7], [1, 9, 11], [3, 7, 14], [6, 9, 13], [11, 13, 14]] 11 true = [[0, 6, 7], [3, 7, 14], [6, 9, 13]] := rfl
  have hn1_11 : isNormCNF [[0, 6, 7], [3, 7, 14], [6, 9, 13]] = true := rfl
  have hr0_13 : restrictCNF [[0, 6, 7], [1, 9, 11], [3, 7, 14], [6, 9, 13], [11, 13, 14]] 13 false = [[6, 9], [11, 14], [0, 6, 7], [1, 9, 11], [3, 7, 14]] := rfl
  have hn0_13 : isNormCNF [[6, 9], [11, 14], [0, 6, 7], [1, 9, 11], [3, 7, 14]] = true := rfl
  have hr1_13 : restrictCNF [[0, 6, 7], [1, 9, 11], [3, 7, 14], [6, 9, 13], [11, 13, 14]] 13 true = [[0, 6, 7], [1, 9, 11], [3, 7, 14]] := rfl
  have hn1_13 : isNormCNF [[0, 6, 7], [1, 9, 11], [3, 7, 14]] = true := rfl
  have hr0_14 : restrictCNF [[0, 6, 7], [1, 9, 11], [3, 7, 14], [6, 9, 13], [11, 13, 14]] 14 false = [[3, 7], [11, 13], [0, 6, 7], [1, 9, 11], [6, 9, 13]] := rfl
  have hn0_14 : isNormCNF [[3, 7], [11, 13], [0, 6, 7], [1, 9, 11], [6, 9, 13]] = true := rfl
  have hr1_14 : restrictCNF [[0, 6, 7], [1, 9, 11], [3, 7, 14], [6, 9, 13], [11, 13, 14]] 14 true = [[0, 6, 7], [1, 9, 11], [6, 9, 13]] := rfl
  have hn1_14 : isNormCNF [[0, 6, 7], [1, 9, 11], [6, 9, 13]] = true := rfl
  cnf_first_gate (vs := [0, 1, 3, 6, 7, 9, 11, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_4475) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_4475) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_4476) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_4476)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_4475) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_4475) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_4476) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_4476)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4475) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_4475) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4476) (fg_km4 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4478)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4475) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_4475) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4476) (fg_km4 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_3203)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4475) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_4475) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4476) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_4476)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4475) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_4475) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4476) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_4476)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4475) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4475) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4476) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4476)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4475) (fg_km1_d2 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4475) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4476) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4476)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_4479) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_4479) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_4483) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_4483)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4479) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_4479) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4483) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_4483)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4479) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_4479) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4483) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_4483)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4479) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_4479) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4483) (fg_km4 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4215)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4479) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_4479) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4483) (fg_km4 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4487)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4479) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4479) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4483) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4483)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4479) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4479) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4483) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4483)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4489) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_4489) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4490) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_4490)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4489) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_4489) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4490) (fg_km4 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_3203)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4489) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_4489) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4490) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_4490)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4489) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_4489) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4490) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_4490)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4489) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4489) (fg_km1_d2 hn hn0_13 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4490) (fg_km1_d2 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4490)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4489) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_4489) (fg_km1_d2 hn hn0_14 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4490) (fg_km4 hn hn1_3 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4495)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4478) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_4478) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_3203) (fg_km3 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_4478)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4478) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_4478) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4215) (fg_km3 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_4478)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4478) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_4478) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4487) (fg_km3 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_4478)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4478) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4478) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4498) (fg_km3 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4478)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4478) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4478) (fg_km2_d2 hn hn1_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4495) (fg_km3 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4478)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3203) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3203) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_4215) (fg_km3 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3203)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3203) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3203) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4487) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3203)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3203) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3203) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4498) (fg_km3 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3203)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3203) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3203) (fg_km2_d2 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4495) (fg_km3 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3203)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4215) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_4215) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4487) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_4215)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4215) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4215) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4498) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4215)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4215) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4215) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4495) (fg_km3 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4215)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4487) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4487) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4498) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4487)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4487) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4487) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4495) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4487)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4498) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4498) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4495) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4498)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

end FcKernel.Certs
