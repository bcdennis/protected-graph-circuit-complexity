import FcKernel.CertHelpers
import FcKernel.Certs.M8_rim_p_c0
import FcKernel.Certs.M8_rim_p_c1
import FcKernel.Certs.M8_rim_p_c2
import FcKernel.Certs.M8_rim_p_c3
import FcKernel.Certs.M8_rim_p_c4
import FcKernel.Certs.M8_rim_p_c5
import FcKernel.Certs.M8_rim_p_c7
import FcKernel.Certs.M8_rim_p_c8
import FcKernel.Certs.M8_rim_p_c9
import FcKernel.Certs.M8_rim_p_c10
import FcKernel.Certs.M8_rim_p_c11
import FcKernel.Certs.M8_rim_p_c12
import FcKernel.Certs.M8_rim_p_c13
import FcKernel.Certs.M8_rim_p_c14
import FcKernel.Certs.M8_rim_p_c15
import FcKernel.Certs.M8_rim_p_c16

namespace FcKernel.Certs

theorem s_M8_rim_p_4250 : FcLB (evalCNF [[9, 10], [10, 15], [12, 16], [12, 17], [1, 8, 16], [2, 8, 9, 17]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4249

theorem s_M8_rim_p_4251 : FcLB (evalCNF [[9, 10], [10, 15], [12, 16], [1, 8, 16], [6, 12, 17], [2, 8, 9, 17]]) 12 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4250

theorem s_M8_rim_p_4252 : FcLB (evalCNF [[10, 15], [12, 16], [1, 8, 16], [3, 9, 10], [6, 12, 17], [2, 8, 9, 17]]) 13 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4251

theorem s_M8_rim_p_4253 : FcLB (evalCNF [[10, 15], [12, 16], [14, 15], [1, 8, 16], [3, 9, 10], [6, 12, 17], [2, 8, 9, 17]]) 14 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4252

theorem s_M8_rim_p_4254 : FcLB (evalCNF [[8, 16], [10, 11], [12, 17], [3, 9, 10], [8, 9, 17], [11, 12, 16]]) 11 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_514 s_M8_rim_p_526

theorem s_M8_rim_p_4255 : FcLB (evalCNF [[8, 16], [12, 17], [3, 9, 10], [8, 9, 17], [10, 11, 15], [11, 12, 16]]) 12 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4254

theorem s_M8_rim_p_4256 : FcLB (evalCNF [[12, 17], [1, 8, 16], [3, 9, 10], [8, 9, 17], [10, 11, 15], [11, 12, 16]]) 13 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4255

theorem s_M8_rim_p_4257 : FcLB (evalCNF [[1, 8, 16], [3, 9, 10], [6, 12, 17], [8, 9, 17], [10, 11, 15], [11, 12, 16]]) 14 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4256

theorem s_M8_rim_p_4258 : FcLB (evalCNF [[14, 15], [1, 8, 16], [3, 9, 10], [6, 12, 17], [8, 9, 17], [10, 11, 15], [11, 12, 16]]) 15 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4257

theorem s_M8_rim_p_4259 : FcLB (evalCNF [[8, 16], [9, 10], [12, 17], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17]]) 12 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3361

theorem s_M8_rim_p_4260 : FcLB (evalCNF [[9, 10], [12, 17], [1, 8, 16], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17]]) 13 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4259

theorem s_M8_rim_p_4261 : FcLB (evalCNF [[9, 10], [1, 8, 16], [6, 12, 17], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17]]) 14 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4260

theorem s_M8_rim_p_4262 : FcLB (evalCNF [[9, 10], [14, 15], [1, 8, 16], [6, 12, 17], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17]]) 15 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4261

theorem s_M8_rim_p_4263 : FcLB (evalCNF [[10, 11], [12, 17], [1, 8, 16], [3, 9, 10], [11, 12, 16], [2, 8, 9, 17]]) 13 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3283

theorem s_M8_rim_p_4264 : FcLB (evalCNF [[12, 17], [1, 8, 16], [3, 9, 10], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17]]) 14 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4263

theorem s_M8_rim_p_4265 : FcLB (evalCNF [[12, 17], [14, 15], [1, 8, 16], [3, 9, 10], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17]]) 15 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4264

theorem s_M8_rim_p_4266 : FcLB (evalCNF [[8, 16], [10, 11], [3, 9, 10], [6, 12, 17], [11, 12, 16], [2, 8, 9, 17]]) 13 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3386

theorem s_M8_rim_p_4267 : FcLB (evalCNF [[8, 16], [3, 9, 10], [6, 12, 17], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17]]) 14 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4266

theorem s_M8_rim_p_4268 : FcLB (evalCNF [[8, 16], [14, 15], [3, 9, 10], [6, 12, 17], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17]]) 15 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4267

theorem s_M8_rim_p_4269 : FcLB (evalCNF [[3, 9], [8, 16], [12, 17], [11, 12, 16], [2, 8, 9, 17]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4155

theorem s_M8_rim_p_4270 : FcLB (evalCNF [[3, 9], [8, 16], [6, 12, 17], [11, 12, 16], [2, 8, 9, 17]]) 11 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4269

theorem s_M8_rim_p_4271 : FcLB (evalCNF [[3, 9], [1, 8, 16], [6, 12, 17], [11, 12, 16], [2, 8, 9, 17]]) 12 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4270

theorem s_M8_rim_p_4272 : FcLB (evalCNF [[1, 8, 16], [3, 9, 10], [6, 12, 17], [11, 12, 16], [2, 8, 9, 17]]) 13 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4271

theorem s_M8_rim_p_4273 : FcLB (evalCNF [[15], [1, 8, 16], [3, 9, 10], [6, 12, 17], [11, 12, 16], [2, 8, 9, 17]]) 14 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4272

set_option maxHeartbeats 4000000 in
theorem s_M8_rim_p_4274 : FcLB (evalCNF [[14, 15], [1, 8, 16], [3, 9, 10], [6, 12, 17], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17]]) 17 :=
  have hn : isNormCNF [[14, 15], [1, 8, 16], [3, 9, 10], [6, 12, 17], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17]] = true := rfl
  have hr0_1 : restrictCNF [[14, 15], [1, 8, 16], [3, 9, 10], [6, 12, 17], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17]] 1 false = [[8, 16], [14, 15], [3, 9, 10], [6, 12, 17], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17]] := rfl
  have hr1_1 : restrictCNF [[14, 15], [1, 8, 16], [3, 9, 10], [6, 12, 17], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17]] 1 true = [[14, 15], [3, 9, 10], [6, 12, 17], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17]] := rfl
  have hn1_1 : isNormCNF [[14, 15], [3, 9, 10], [6, 12, 17], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17]] = true := rfl
  have hr0_2 : restrictCNF [[14, 15], [1, 8, 16], [3, 9, 10], [6, 12, 17], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17]] 2 false = [[14, 15], [1, 8, 16], [3, 9, 10], [6, 12, 17], [8, 9, 17], [10, 11, 15], [11, 12, 16]] := rfl
  have hn0_2 : isNormCNF [[14, 15], [1, 8, 16], [3, 9, 10], [6, 12, 17], [8, 9, 17], [10, 11, 15], [11, 12, 16]] = true := rfl
  have hr1_2 : restrictCNF [[14, 15], [1, 8, 16], [3, 9, 10], [6, 12, 17], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17]] 2 true = [[14, 15], [1, 8, 16], [3, 9, 10], [6, 12, 17], [10, 11, 15], [11, 12, 16]] := rfl
  have hn1_2 : isNormCNF [[14, 15], [1, 8, 16], [3, 9, 10], [6, 12, 17], [10, 11, 15], [11, 12, 16]] = true := rfl
  have hr0_3 : restrictCNF [[14, 15], [1, 8, 16], [3, 9, 10], [6, 12, 17], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17]] 3 false = [[9, 10], [14, 15], [1, 8, 16], [6, 12, 17], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17]] := rfl
  have hn0_3 : isNormCNF [[9, 10], [14, 15], [1, 8, 16], [6, 12, 17], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17]] = true := rfl
  have hr1_3 : restrictCNF [[14, 15], [1, 8, 16], [3, 9, 10], [6, 12, 17], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17]] 3 true = [[14, 15], [1, 8, 16], [6, 12, 17], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17]] := rfl
  have hn1_3 : isNormCNF [[14, 15], [1, 8, 16], [6, 12, 17], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17]] = true := rfl
  have hr0_6 : restrictCNF [[14, 15], [1, 8, 16], [3, 9, 10], [6, 12, 17], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17]] 6 false = [[12, 17], [14, 15], [1, 8, 16], [3, 9, 10], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17]] := rfl
  have hn0_6 : isNormCNF [[12, 17], [14, 15], [1, 8, 16], [3, 9, 10], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17]] = true := rfl
  have hr1_6 : restrictCNF [[14, 15], [1, 8, 16], [3, 9, 10], [6, 12, 17], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17]] 6 true = [[14, 15], [1, 8, 16], [3, 9, 10], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17]] := rfl
  have hn1_6 : isNormCNF [[14, 15], [1, 8, 16], [3, 9, 10], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17]] = true := rfl
  have hr0_8 : restrictCNF [[14, 15], [1, 8, 16], [3, 9, 10], [6, 12, 17], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17]] 8 false = [[1, 16], [14, 15], [2, 9, 17], [3, 9, 10], [6, 12, 17], [10, 11, 15], [11, 12, 16]] := rfl
  have hn0_8 : isNormCNF [[1, 16], [14, 15], [2, 9, 17], [3, 9, 10], [6, 12, 17], [10, 11, 15], [11, 12, 16]] = true := rfl
  have hr1_8 : restrictCNF [[14, 15], [1, 8, 16], [3, 9, 10], [6, 12, 17], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17]] 8 true = [[14, 15], [3, 9, 10], [6, 12, 17], [10, 11, 15], [11, 12, 16]] := rfl
  have hn1_8 : isNormCNF [[14, 15], [3, 9, 10], [6, 12, 17], [10, 11, 15], [11, 12, 16]] = true := rfl
  have hr0_9 : restrictCNF [[14, 15], [1, 8, 16], [3, 9, 10], [6, 12, 17], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17]] 9 false = [[3, 10], [14, 15], [1, 8, 16], [2, 8, 17], [6, 12, 17], [10, 11, 15], [11, 12, 16]] := rfl
  have hn0_9 : isNormCNF [[3, 10], [14, 15], [1, 8, 16], [2, 8, 17], [6, 12, 17], [10, 11, 15], [11, 12, 16]] = true := rfl
  have hr1_9 : restrictCNF [[14, 15], [1, 8, 16], [3, 9, 10], [6, 12, 17], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17]] 9 true = [[14, 15], [1, 8, 16], [6, 12, 17], [10, 11, 15], [11, 12, 16]] := rfl
  have hn1_9 : isNormCNF [[14, 15], [1, 8, 16], [6, 12, 17], [10, 11, 15], [11, 12, 16]] = true := rfl
  have hr0_10 : restrictCNF [[14, 15], [1, 8, 16], [3, 9, 10], [6, 12, 17], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17]] 10 false = [[3, 9], [11, 15], [14, 15], [1, 8, 16], [6, 12, 17], [11, 12, 16], [2, 8, 9, 17]] := rfl
  have hn0_10 : isNormCNF [[3, 9], [11, 15], [14, 15], [1, 8, 16], [6, 12, 17], [11, 12, 16], [2, 8, 9, 17]] = true := rfl
  have hr1_10 : restrictCNF [[14, 15], [1, 8, 16], [3, 9, 10], [6, 12, 17], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17]] 10 true = [[14, 15], [1, 8, 16], [6, 12, 17], [11, 12, 16], [2, 8, 9, 17]] := rfl
  have hn1_10 : isNormCNF [[14, 15], [1, 8, 16], [6, 12, 17], [11, 12, 16], [2, 8, 9, 17]] = true := rfl
  have hr0_11 : restrictCNF [[14, 15], [1, 8, 16], [3, 9, 10], [6, 12, 17], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17]] 11 false = [[10, 15], [12, 16], [14, 15], [1, 8, 16], [3, 9, 10], [6, 12, 17], [2, 8, 9, 17]] := rfl
  have hn0_11 : isNormCNF [[10, 15], [12, 16], [14, 15], [1, 8, 16], [3, 9, 10], [6, 12, 17], [2, 8, 9, 17]] = true := rfl
  have hr1_11 : restrictCNF [[14, 15], [1, 8, 16], [3, 9, 10], [6, 12, 17], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17]] 11 true = [[14, 15], [1, 8, 16], [3, 9, 10], [6, 12, 17], [2, 8, 9, 17]] := rfl
  have hn1_11 : isNormCNF [[14, 15], [1, 8, 16], [3, 9, 10], [6, 12, 17], [2, 8, 9, 17]] = true := rfl
  have hr0_12 : restrictCNF [[14, 15], [1, 8, 16], [3, 9, 10], [6, 12, 17], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17]] 12 false = [[6, 17], [11, 16], [14, 15], [1, 8, 16], [3, 9, 10], [10, 11, 15], [2, 8, 9, 17]] := rfl
  have hn0_12 : isNormCNF [[6, 17], [11, 16], [14, 15], [1, 8, 16], [3, 9, 10], [10, 11, 15], [2, 8, 9, 17]] = true := rfl
  have hr1_12 : restrictCNF [[14, 15], [1, 8, 16], [3, 9, 10], [6, 12, 17], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17]] 12 true = [[14, 15], [1, 8, 16], [3, 9, 10], [10, 11, 15], [2, 8, 9, 17]] := rfl
  have hn1_12 : isNormCNF [[14, 15], [1, 8, 16], [3, 9, 10], [10, 11, 15], [2, 8, 9, 17]] = true := rfl
  have hr0_14 : restrictCNF [[14, 15], [1, 8, 16], [3, 9, 10], [6, 12, 17], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17]] 14 false = [[15], [1, 8, 16], [3, 9, 10], [6, 12, 17], [11, 12, 16], [2, 8, 9, 17]] := rfl
  have hn0_14 : isNormCNF [[15], [1, 8, 16], [3, 9, 10], [6, 12, 17], [11, 12, 16], [2, 8, 9, 17]] = true := rfl
  have hr1_14 : restrictCNF [[14, 15], [1, 8, 16], [3, 9, 10], [6, 12, 17], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17]] 14 true = [[1, 8, 16], [3, 9, 10], [6, 12, 17], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17]] := rfl
  have hn1_14 : isNormCNF [[1, 8, 16], [3, 9, 10], [6, 12, 17], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17]] = true := rfl
  have hr0_15 : restrictCNF [[14, 15], [1, 8, 16], [3, 9, 10], [6, 12, 17], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17]] 15 false = [[14], [10, 11], [1, 8, 16], [3, 9, 10], [6, 12, 17], [11, 12, 16], [2, 8, 9, 17]] := rfl
  have hn0_15 : isNormCNF [[14], [10, 11], [1, 8, 16], [3, 9, 10], [6, 12, 17], [11, 12, 16], [2, 8, 9, 17]] = true := rfl
  have hr1_15 : restrictCNF [[14, 15], [1, 8, 16], [3, 9, 10], [6, 12, 17], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17]] 15 true = [[1, 8, 16], [3, 9, 10], [6, 12, 17], [11, 12, 16], [2, 8, 9, 17]] := rfl
  have hn1_15 : isNormCNF [[1, 8, 16], [3, 9, 10], [6, 12, 17], [11, 12, 16], [2, 8, 9, 17]] = true := rfl
  have hr0_16 : restrictCNF [[14, 15], [1, 8, 16], [3, 9, 10], [6, 12, 17], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17]] 16 false = [[1, 8], [11, 12], [14, 15], [3, 9, 10], [6, 12, 17], [10, 11, 15], [2, 8, 9, 17]] := rfl
  have hn0_16 : isNormCNF [[1, 8], [11, 12], [14, 15], [3, 9, 10], [6, 12, 17], [10, 11, 15], [2, 8, 9, 17]] = true := rfl
  have hr1_16 : restrictCNF [[14, 15], [1, 8, 16], [3, 9, 10], [6, 12, 17], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17]] 16 true = [[14, 15], [3, 9, 10], [6, 12, 17], [10, 11, 15], [2, 8, 9, 17]] := rfl
  have hn1_16 : isNormCNF [[14, 15], [3, 9, 10], [6, 12, 17], [10, 11, 15], [2, 8, 9, 17]] = true := rfl
  have hr0_17 : restrictCNF [[14, 15], [1, 8, 16], [3, 9, 10], [6, 12, 17], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17]] 17 false = [[6, 12], [14, 15], [1, 8, 16], [2, 8, 9], [3, 9, 10], [10, 11, 15], [11, 12, 16]] := rfl
  have hn0_17 : isNormCNF [[6, 12], [14, 15], [1, 8, 16], [2, 8, 9], [3, 9, 10], [10, 11, 15], [11, 12, 16]] = true := rfl
  have hr1_17 : restrictCNF [[14, 15], [1, 8, 16], [3, 9, 10], [6, 12, 17], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17]] 17 true = [[14, 15], [1, 8, 16], [3, 9, 10], [10, 11, 15], [11, 12, 16]] := rfl
  have hn1_17 : isNormCNF [[14, 15], [1, 8, 16], [3, 9, 10], [10, 11, 15], [11, 12, 16]] = true := rfl
  cnf_first_gate (vs := [1, 2, 3, 6, 8, 9, 10, 11, 12, 14, 15, 16, 17]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_M8_rim_p_4268) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_M8_rim_p_4268) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_M8_rim_p_4235) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_M8_rim_p_4235)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_M8_rim_p_4268) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_M8_rim_p_4268) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_M8_rim_p_4235) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_M8_rim_p_4235)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_M8_rim_p_4268) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_M8_rim_p_4268) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_M8_rim_p_4235) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_M8_rim_p_4235)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_4268) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_M8_rim_p_4268) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_4235) (fg_km4 hn hn1_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_4195)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_4268) (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_4268) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_4235) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_4235)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_4268) (fg_km1_d2 hn hn1_10 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_4268) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_4235) (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_4235)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4268) (fg_km1_d2 hn hn1_11 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4268) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4235) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4235)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4268) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4268) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4235) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4235)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4268) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4268) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4235) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4235)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_1 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4268) (fg_km1_d2 hn hn1_15 hr0_1 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4268) (fg_km1_d2 hn hn0_15 hr1_1 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4235) (fg_km1_d2 hn hn1_15 hr1_1 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4235)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_1 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4268) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_M8_rim_p_4268) (fg_km1_d2 hn hn0_16 hr1_1 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4235) (fg_km4 hn hn1_1 hr1_1 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4068)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_1 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4268) (fg_km1_d2 hn hn1_17 hr0_1 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4268) (fg_km1_d2 hn hn0_17 hr1_1 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4235) (fg_km1_d2 hn hn1_17 hr1_1 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4235)) forall_mem_nil)))))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_M8_rim_p_4262) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_M8_rim_p_4229) (fg_km2_d2 hn hn1_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_M8_rim_p_4262) (fg_km2_d2 hn hn1_2 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_M8_rim_p_4229)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_M8_rim_p_4265) (fg_km2_d2 hn hn0_2 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_M8_rim_p_4241) (fg_km2_d2 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_M8_rim_p_4265) (fg_km2_d2 hn hn1_2 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_M8_rim_p_4241)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_4258) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_M8_rim_p_4258) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_4221) (fg_km4 hn hn1_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_4195)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_4258) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_M8_rim_p_4258) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_4221) (fg_km4 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_4214)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_4160) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_4258) (fg_km2_d2 hn hn1_2 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_4160) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_4221)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4258) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4258) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4221) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4221)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4069) (fg_km1_d2 hn hn1_12 hr0_2 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4258) (fg_km2_d2 hn hn1_2 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4069) (fg_km1_d2 hn hn1_12 hr1_2 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4221)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4273) (fg_km2_d2 hn hn0_2 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4223) (fg_km2_d2 hn hn1_2 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4273) (fg_km2_d2 hn hn1_2 hr1_2 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4223)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_2 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4258) (fg_km1_d2 hn hn1_15 hr0_2 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4258) (fg_km1_d2 hn hn0_15 hr1_2 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4221) (fg_km1_d2 hn hn1_15 hr1_2 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4221)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_2 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4258) (fg_km1_d2 hn hn1_16 hr0_2 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4258) (fg_km1_d2 hn hn0_16 hr1_2 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4221) (fg_km1_d2 hn hn1_16 hr1_2 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4221)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4175) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_M8_rim_p_4258) (fg_km2_d2 hn hn1_2 hr1_2 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4175) (fg_km4 hn hn1_2 hr1_2 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4175)) forall_mem_nil))))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_M8_rim_p_4262) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_M8_rim_p_4262) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_M8_rim_p_4229) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_M8_rim_p_4229)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_4262) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_4262) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_4229) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_4229)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_4262) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_M8_rim_p_4262) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_4229) (fg_km4 hn hn1_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_4214)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_4160) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_M8_rim_p_4262) (fg_km2_d2 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_4160) (fg_km4 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_4160)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4262) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4262) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4229) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4229)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4069) (fg_km1_d2 hn hn1_12 hr0_3 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4262) (fg_km2_d2 hn hn1_3 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4069) (fg_km1_d2 hn hn1_12 hr1_3 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4229)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4273) (fg_km2_d2 hn hn0_3 hr0_3 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4223) (fg_km2_d2 hn hn1_3 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4273) (fg_km2_d2 hn hn1_3 hr1_3 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4223)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_3 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4262) (fg_km1_d2 hn hn1_15 hr0_3 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4262) (fg_km1_d2 hn hn0_15 hr1_3 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4229) (fg_km1_d2 hn hn1_15 hr1_3 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4229)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_3 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4262) (fg_km1_d2 hn hn1_16 hr0_3 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4262) (fg_km1_d2 hn hn0_16 hr1_3 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4229) (fg_km1_d2 hn hn1_16 hr1_3 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4229)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_3 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4262) (fg_km1_d2 hn hn1_17 hr0_3 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4262) (fg_km1_d2 hn hn0_17 hr1_3 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4229) (fg_km1_d2 hn hn1_17 hr1_3 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4229)) forall_mem_nil)))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_4265) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_4265) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_4241) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_4241)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_4265) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_4265) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_4241) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_4241)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_4160) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_4265) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_4160) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_4241)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4265) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4265) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4241) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4241)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4069) (fg_km1_d1 hn hr0_6 rfl (le_of_ble rfl) s_M8_rim_p_4265) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4069) (fg_km4 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4069)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4273) (fg_km2_d2 hn hn0_6 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4223) (fg_km2_d2 hn hn1_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4273) (fg_km2_d2 hn hn1_6 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4223)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_6 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4265) (fg_km1_d2 hn hn1_15 hr0_6 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4265) (fg_km1_d2 hn hn0_15 hr1_6 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4241) (fg_km1_d2 hn hn1_15 hr1_6 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4241)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_6 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4265) (fg_km1_d2 hn hn1_16 hr0_6 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4265) (fg_km1_d2 hn hn0_16 hr1_6 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4241) (fg_km1_d2 hn hn1_16 hr1_6 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4241)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4175) (fg_km1_d1 hn hr0_6 rfl (le_of_ble rfl) s_M8_rim_p_4265) (fg_km2_d2 hn hn1_6 hr1_6 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4175) (fg_km4 hn hn1_6 hr1_6 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4175)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_4214) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_4195) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_4214) (fg_km4 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_4214)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_4160) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_4195) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_4160) (fg_km4 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_4160)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4195) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4195) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4253) (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4195)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4069) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4195) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4069) (fg_km4 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4069)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4273) (fg_km2_d2 hn hn0_8 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4223) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4273) (fg_km2_d2 hn hn1_8 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4223)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4071) (fg_km1_d2 hn hn1_15 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4195) (fg_km2_d2 hn hn1_8 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4071) (fg_km4 hn hn1_8 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4071)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4068) (fg_km1_d2 hn hn1_16 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4195) (fg_km2_d2 hn hn1_8 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4068) (fg_km4 hn hn1_8 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4068)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4175) (fg_km1_d2 hn hn1_17 hr0_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4195) (fg_km2_d2 hn hn1_8 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4175) (fg_km4 hn hn1_8 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4175)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_4160) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_4214) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_4160) (fg_km4 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_4160)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4214) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4214) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4253) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4214)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4069) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4214) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4069) (fg_km4 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4069)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4273) (fg_km2_d2 hn hn0_9 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4223) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4273) (fg_km2_d2 hn hn1_9 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4223)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4071) (fg_km1_d2 hn hn1_15 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4214) (fg_km2_d2 hn hn1_9 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4071) (fg_km4 hn hn1_9 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4071)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4068) (fg_km1_d2 hn hn1_16 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4214) (fg_km2_d2 hn hn1_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4068) (fg_km4 hn hn1_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4068)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4175) (fg_km1_d2 hn hn1_17 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4214) (fg_km2_d2 hn hn1_9 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4175) (fg_km4 hn hn1_9 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4175)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4160) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4160) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4253) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4160)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4160) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4160) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4069) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4160)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4160) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4160) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4273) (fg_km2_d2 hn hn1_10 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4223)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4160) (fg_km1_d2 hn hn1_15 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4160) (fg_km2_d2 hn hn1_10 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4071) (fg_km3 hn hn1_15 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4160)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4160) (fg_km1_d2 hn hn1_16 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4160) (fg_km2_d2 hn hn1_10 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4068) (fg_km3 hn hn1_16 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4160)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4160) (fg_km1_d2 hn hn1_17 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4160) (fg_km2_d2 hn hn1_10 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4175) (fg_km3 hn hn1_17 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4160)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4069) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4253) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4069) (fg_km4 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4069)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4273) (fg_km2_d2 hn hn0_11 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4223) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4273) (fg_km2_d2 hn hn1_11 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4223)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4071) (fg_km1_d2 hn hn1_15 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4253) (fg_km2_d2 hn hn1_11 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4071) (fg_km4 hn hn1_11 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4071)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4068) (fg_km1_d2 hn hn1_16 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4253) (fg_km2_d2 hn hn1_11 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4068) (fg_km4 hn hn1_11 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4068)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4175) (fg_km1_d2 hn hn1_17 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4253) (fg_km2_d2 hn hn1_11 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4175) (fg_km4 hn hn1_11 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4175)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4273) (fg_km2_d2 hn hn0_12 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4223) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4273) (fg_km2_d2 hn hn1_12 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4223)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4069) (fg_km1_d2 hn hn1_15 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4069) (fg_km2_d2 hn hn1_12 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4071) (fg_km3 hn hn1_15 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4069)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4069) (fg_km1_d2 hn hn1_16 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4069) (fg_km2_d2 hn hn1_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4068) (fg_km3 hn hn1_16 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4069)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4069) (fg_km1_d2 hn hn1_17 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4069) (fg_km2_d2 hn hn1_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4175) (fg_km3 hn hn1_17 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4069)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4273) (fg_km4 hn hn0_14 hr0_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4071) (fg_km1_d2 hn hn0_15 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4223) (fg_km1_d1 hn hr1_14 rfl (le_of_ble rfl) s_M8_rim_p_4223)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4273) (fg_km1_d2 hn hn1_16 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4273) (fg_km1_d2 hn hn0_16 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4223) (fg_km1_d2 hn hn1_16 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4223)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4273) (fg_km1_d2 hn hn1_17 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4273) (fg_km1_d2 hn hn0_17 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4223) (fg_km1_d2 hn hn1_17 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4223)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4068) (fg_km1_d2 hn hn1_16 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4071) (fg_km2_d2 hn hn1_15 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4068) (fg_km4 hn hn1_15 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4068)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4175) (fg_km1_d2 hn hn1_17 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4071) (fg_km2_d2 hn hn1_15 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4175) (fg_km4 hn hn1_15 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4175)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_16 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4175) (fg_km1_d2 hn hn1_17 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4068) (fg_km2_d2 hn hn1_16 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4175) (fg_km4 hn hn1_16 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4175)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rim_p_4275 : FcLB (evalCNF [[14, 15], [1, 8, 16], [3, 9, 10], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17], [6, 12, 13, 17]]) 18 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4274

theorem s_M8_rim_p_4276 : FcLB (evalCNF [[0, 14, 15], [1, 8, 16], [3, 9, 10], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17], [6, 12, 13, 17]]) 19 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4275

theorem s_M8_rim_p_4277 : FcLB (evalCNF [[0, 14, 15], [1, 8, 16], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17], [3, 9, 10, 18], [6, 12, 13, 17]]) 20 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4276

theorem s_M8_rim_p_4278 : FcLB (evalCNF [[9, 17], [11, 12], [0, 14, 15], [9, 10, 18], [10, 11, 15], [13, 14, 18], [6, 12, 13, 17]]) 15 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_982

theorem s_M8_rim_p_4279 : FcLB (evalCNF [[9, 17], [11, 12], [0, 14, 15], [9, 10, 18], [10, 11, 15], [6, 12, 13, 17], [7, 13, 14, 18]]) 16 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4278

theorem s_M8_rim_p_4280 : FcLB (evalCNF [[9, 17], [11, 12], [0, 14, 15], [10, 11, 15], [3, 9, 10, 18], [6, 12, 13, 17], [7, 13, 14, 18]]) 17 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4279

theorem s_M8_rim_p_4281 : FcLB (evalCNF [[9, 17], [0, 14, 15], [10, 11, 15], [11, 12, 16], [3, 9, 10, 18], [6, 12, 13, 17], [7, 13, 14, 18]]) 18 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4280

theorem s_M8_rim_p_4282 : FcLB (evalCNF [[0, 14, 15], [8, 9, 17], [10, 11, 15], [11, 12, 16], [3, 9, 10, 18], [6, 12, 13, 17], [7, 13, 14, 18]]) 19 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4281

theorem s_M8_rim_p_4283 : FcLB (evalCNF [[0, 14, 15], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17], [3, 9, 10, 18], [6, 12, 13, 17], [7, 13, 14, 18]]) 20 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4282

theorem s_M8_rim_p_4284 : FcLB (evalCNF [[9], [10, 15], [14, 15], [14, 18]]) 5 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_242

theorem s_M8_rim_p_4285 : FcLB (evalCNF [[2, 9], [10, 15], [14, 15], [14, 18], [9, 10, 18]]) 7 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_4284 s_M8_rim_p_3299

theorem s_M8_rim_p_4286 : FcLB (evalCNF [[2, 9]]) 1 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_92

theorem s_M8_rim_p_4287 : FcLB (evalCNF [[10], [2, 9]]) 2 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4286

theorem s_M8_rim_p_4288 : FcLB (evalCNF [[2, 9], [10, 15]]) 3 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4287

theorem s_M8_rim_p_4289 : FcLB (evalCNF [[18], [2, 9], [10, 15]]) 4 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4288

theorem s_M8_rim_p_4290 : FcLB (evalCNF [[2, 9], [10, 15], [14, 18], [9, 10, 18]]) 7 :=
  cnf_f1_pair_cc (v1 := 14) (v2 := 2) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_1885 s_M8_rim_p_312 s_M8_rim_p_4289 s_M8_rim_p_319 s_M8_rim_p_320

theorem s_M8_rim_p_4291 : FcLB (evalCNF [[2, 9], [10, 15], [14, 18], [0, 14, 15], [9, 10, 18]]) 9 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_4285 s_M8_rim_p_4290

theorem s_M8_rim_p_4292 : FcLB (evalCNF [[2, 9], [14, 18], [0, 14, 15], [9, 10, 18], [10, 11, 15]]) 10 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4291

theorem s_M8_rim_p_4293 : FcLB (evalCNF [[16], [2, 9], [14, 18], [0, 14, 15], [9, 10, 18], [10, 11, 15]]) 11 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4292

theorem s_M8_rim_p_4294 : FcLB (evalCNF [[2, 9], [11, 16], [14, 18], [0, 14, 15], [9, 10, 18], [10, 11, 15]]) 11 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4292

theorem s_M8_rim_p_4295 : FcLB (evalCNF [[1, 16], [2, 9], [11, 16], [14, 18], [0, 14, 15], [9, 10, 18], [10, 11, 15]]) 13 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_4293 s_M8_rim_p_4294

theorem s_M8_rim_p_4296 : FcLB (evalCNF [[1, 16], [2, 9], [14, 18], [0, 14, 15], [9, 10, 18], [10, 11, 15], [11, 12, 16]]) 14 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4295

theorem s_M8_rim_p_4297 : FcLB (evalCNF [[1, 16], [2, 9], [0, 14, 15], [7, 14, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16]]) 15 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4296

theorem s_M8_rim_p_4298 : FcLB (evalCNF [[8, 9], [10, 15], [14, 15], [14, 18], [9, 10, 18]]) 7 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_4284 s_M8_rim_p_3299

theorem s_M8_rim_p_4299 : FcLB (evalCNF [[8, 9], [10, 15], [14, 18], [0, 14, 15], [9, 10, 18]]) 9 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_4298 s_M8_rim_p_4023

theorem s_M8_rim_p_4300 : FcLB (evalCNF [[16], [8, 9], [10, 15], [14, 18], [0, 14, 15], [9, 10, 18]]) 10 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4299

theorem s_M8_rim_p_4301 : FcLB (evalCNF [[8, 9], [8, 16], [10, 15], [14, 18], [0, 14, 15], [9, 10, 18]]) 10 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4299

theorem s_M8_rim_p_4302 : FcLB (evalCNF [[8, 9], [8, 16], [10, 15], [12, 16], [14, 18], [0, 14, 15], [9, 10, 18]]) 12 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_4300 s_M8_rim_p_4301

theorem s_M8_rim_p_4303 : FcLB (evalCNF [[8, 16], [10, 15], [12, 16], [14, 18], [0, 14, 15], [2, 8, 9], [9, 10, 18]]) 13 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4302

theorem s_M8_rim_p_4304 : FcLB (evalCNF [[8, 16], [10, 15], [12, 16], [0, 14, 15], [2, 8, 9], [7, 14, 18], [9, 10, 18]]) 14 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4303

theorem s_M8_rim_p_4305 : FcLB (evalCNF [[10, 15], [12, 16], [0, 14, 15], [1, 8, 16], [2, 8, 9], [7, 14, 18], [9, 10, 18]]) 15 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4304

theorem s_M8_rim_p_4306 : FcLB (evalCNF [[8, 9], [8, 16], [10, 11], [11, 16], [14, 18], [9, 10, 18]]) 9 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2945

theorem s_M8_rim_p_4307 : FcLB (evalCNF [[0, 14], [8, 9], [8, 16], [10, 11], [11, 16], [14, 18], [9, 10, 18]]) 11 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_2946 s_M8_rim_p_4306

theorem s_M8_rim_p_4308 : FcLB (evalCNF [[0, 14], [8, 9], [8, 16], [10, 11], [11, 16], [7, 14, 18], [9, 10, 18]]) 12 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4307

theorem s_M8_rim_p_4309 : FcLB (evalCNF [[0, 14], [8, 9], [10, 11], [11, 16], [1, 8, 16], [7, 14, 18], [9, 10, 18]]) 13 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4308

theorem s_M8_rim_p_4310 : FcLB (evalCNF [[0, 14], [10, 11], [11, 16], [1, 8, 16], [2, 8, 9], [7, 14, 18], [9, 10, 18]]) 14 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4309

theorem s_M8_rim_p_4311 : FcLB (evalCNF [[0, 14], [10, 11], [1, 8, 16], [2, 8, 9], [7, 14, 18], [9, 10, 18], [11, 12, 16]]) 15 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4310

theorem s_M8_rim_p_4312 : FcLB (evalCNF [[8, 9], [8, 16], [9, 18]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_4313 : FcLB (evalCNF [[14], [8, 9], [8, 16], [9, 18]]) 5 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4312

theorem s_M8_rim_p_4314 : FcLB (evalCNF [[8, 9], [8, 16], [9, 18], [14, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_4315 : FcLB (evalCNF [[8, 9], [8, 16], [9, 18], [14, 15], [14, 18]]) 7 :=
  cnf_split2 (v := 15) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_4313 s_M8_rim_p_4314

theorem s_M8_rim_p_4316 : FcLB (evalCNF [[18], [8, 9], [8, 16], [11, 16]]) 5 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2966

theorem s_M8_rim_p_4317 : FcLB (evalCNF [[8, 9], [8, 16], [9, 18], [11, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_4318 : FcLB (evalCNF [[8, 9], [8, 16], [9, 18], [11, 16], [14, 18]]) 7 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_4316 s_M8_rim_p_4317

theorem s_M8_rim_p_4319 : FcLB (evalCNF [[9], [8, 16], [11, 15], [11, 16]]) 5 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2742

theorem s_M8_rim_p_4320 : FcLB (evalCNF [[9], [14], [8, 16], [11, 15], [11, 16]]) 6 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4319

theorem s_M8_rim_p_4321 : FcLB (evalCNF [[18], [11, 15], [11, 16], [14, 15]]) 5 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2725

theorem s_M8_rim_p_4322 : FcLB (evalCNF [[8], [18], [11, 15], [11, 16], [14, 15]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4321

theorem s_M8_rim_p_4323 : FcLB (evalCNF [[8], [11], [9, 18], [14, 15], [14, 18]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_992

theorem s_M8_rim_p_4324 : FcLB (evalCNF [[11], [14], [8, 9], [8, 16], [9, 18]]) 6 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2828

theorem s_M8_rim_p_4325 : FcLB (evalCNF [[9], [16], [11, 15], [14, 15], [14, 18]]) 6 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_956

theorem s_M8_rim_p_4326 : FcLB (evalCNF [[8, 9], [9, 18], [14, 18]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_4327 : FcLB (evalCNF [[15], [8, 9], [9, 18], [14, 18]]) 5 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4326

theorem s_M8_rim_p_4328 : FcLB (evalCNF [[15], [16], [8, 9], [9, 18], [14, 18]]) 6 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4327

theorem s_M8_rim_p_4329 : FcLB (evalCNF [[8, 9], [8, 16], [9, 18], [11, 15], [11, 16], [14, 15], [14, 18]]) 10 :=
  have hn : isNormCNF [[8, 9], [8, 16], [9, 18], [11, 15], [11, 16], [14, 15], [14, 18]] = true := rfl
  have hr0_8 : restrictCNF [[8, 9], [8, 16], [9, 18], [11, 15], [11, 16], [14, 15], [14, 18]] 8 false = [[9], [16], [11, 15], [14, 15], [14, 18]] := rfl
  have hn0_8 : isNormCNF [[9], [16], [11, 15], [14, 15], [14, 18]] = true := rfl
  have hr1_8 : restrictCNF [[8, 9], [8, 16], [9, 18], [11, 15], [11, 16], [14, 15], [14, 18]] 8 true = [[9, 18], [11, 15], [11, 16], [14, 15], [14, 18]] := rfl
  have hn1_8 : isNormCNF [[9, 18], [11, 15], [11, 16], [14, 15], [14, 18]] = true := rfl
  have hr0_9 : restrictCNF [[8, 9], [8, 16], [9, 18], [11, 15], [11, 16], [14, 15], [14, 18]] 9 false = [[8], [18], [11, 15], [11, 16], [14, 15]] := rfl
  have hn0_9 : isNormCNF [[8], [18], [11, 15], [11, 16], [14, 15]] = true := rfl
  have hr1_9 : restrictCNF [[8, 9], [8, 16], [9, 18], [11, 15], [11, 16], [14, 15], [14, 18]] 9 true = [[8, 16], [11, 15], [11, 16], [14, 15], [14, 18]] := rfl
  have hn1_9 : isNormCNF [[8, 16], [11, 15], [11, 16], [14, 15], [14, 18]] = true := rfl
  have hr0_11 : restrictCNF [[8, 9], [8, 16], [9, 18], [11, 15], [11, 16], [14, 15], [14, 18]] 11 false = [[15], [16], [8, 9], [9, 18], [14, 18]] := rfl
  have hn0_11 : isNormCNF [[15], [16], [8, 9], [9, 18], [14, 18]] = true := rfl
  have hr1_11 : restrictCNF [[8, 9], [8, 16], [9, 18], [11, 15], [11, 16], [14, 15], [14, 18]] 11 true = [[8, 9], [8, 16], [9, 18], [14, 15], [14, 18]] := rfl
  have hn1_11 : isNormCNF [[8, 9], [8, 16], [9, 18], [14, 15], [14, 18]] = true := rfl
  have hr0_14 : restrictCNF [[8, 9], [8, 16], [9, 18], [11, 15], [11, 16], [14, 15], [14, 18]] 14 false = [[15], [18], [8, 9], [8, 16], [11, 16]] := rfl
  have hn0_14 : isNormCNF [[15], [18], [8, 9], [8, 16], [11, 16]] = true := rfl
  have hr1_14 : restrictCNF [[8, 9], [8, 16], [9, 18], [11, 15], [11, 16], [14, 15], [14, 18]] 14 true = [[8, 9], [8, 16], [9, 18], [11, 15], [11, 16]] := rfl
  have hn1_14 : isNormCNF [[8, 9], [8, 16], [9, 18], [11, 15], [11, 16]] = true := rfl
  have hr0_15 : restrictCNF [[8, 9], [8, 16], [9, 18], [11, 15], [11, 16], [14, 15], [14, 18]] 15 false = [[11], [14], [8, 9], [8, 16], [9, 18]] := rfl
  have hn0_15 : isNormCNF [[11], [14], [8, 9], [8, 16], [9, 18]] = true := rfl
  have hr1_15 : restrictCNF [[8, 9], [8, 16], [9, 18], [11, 15], [11, 16], [14, 15], [14, 18]] 15 true = [[8, 9], [8, 16], [9, 18], [11, 16], [14, 18]] := rfl
  have hr0_16 : restrictCNF [[8, 9], [8, 16], [9, 18], [11, 15], [11, 16], [14, 15], [14, 18]] 16 false = [[8], [11], [9, 18], [14, 15], [14, 18]] := rfl
  have hn0_16 : isNormCNF [[8], [11], [9, 18], [14, 15], [14, 18]] = true := rfl
  have hr1_16 : restrictCNF [[8, 9], [8, 16], [9, 18], [11, 15], [11, 16], [14, 15], [14, 18]] 16 true = [[8, 9], [9, 18], [11, 15], [14, 15], [14, 18]] := rfl
  have hn1_16 : isNormCNF [[8, 9], [9, 18], [11, 15], [14, 15], [14, 18]] = true := rfl
  have hr0_18 : restrictCNF [[8, 9], [8, 16], [9, 18], [11, 15], [11, 16], [14, 15], [14, 18]] 18 false = [[9], [14], [8, 16], [11, 15], [11, 16]] := rfl
  have hn0_18 : isNormCNF [[9], [14], [8, 16], [11, 15], [11, 16]] = true := rfl
  have hr1_18 : restrictCNF [[8, 9], [8, 16], [9, 18], [11, 15], [11, 16], [14, 15], [14, 18]] 18 true = [[8, 9], [8, 16], [11, 15], [11, 16], [14, 15]] := rfl
  have hn1_18 : isNormCNF [[8, 9], [8, 16], [11, 15], [11, 16], [14, 15]] = true := rfl
  cnf_first_gate (vs := [8, 9, 11, 14, 15, 16, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_4322 rfl (le_of_ble rfl) s_M8_rim_p_2745) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_2745) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_2715) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_2745)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4328 rfl (le_of_ble rfl) s_M8_rim_p_4315) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4315) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2715) (fg_km2_d2 hn hn1_8 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4315)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4325 rfl (le_of_ble rfl) s_M8_rim_p_2715) (fg_km2_d2 hn hn0_8 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2830) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2715) (fg_km1_d2 hn hn1_14 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2715)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4324 rfl (le_of_ble rfl) s_M8_rim_p_4318) (fg_km2_d2 hn hn0_8 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4318) (fg_km1_d2 hn hn0_15 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2715) (fg_km2_d2 hn hn1_8 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4318)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4323 rfl (le_of_ble rfl) s_M8_rim_p_2666) (fg_km2_d2 hn hn0_8 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2666) (fg_km1_d2 hn hn0_16 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2715) (fg_km2_d2 hn hn1_8 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2666)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4320 rfl (le_of_ble rfl) s_M8_rim_p_2728) (fg_km2_d2 hn hn0_8 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2728) (fg_km1_d2 hn hn0_18 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2715) (fg_km2_d2 hn hn1_8 hr1_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2728)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4322 rfl (le_of_ble rfl) s_M8_rim_p_2745) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4315) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2745) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2745)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4322 rfl (le_of_ble rfl) s_M8_rim_p_2745) (fg_km2_d2 hn hn0_9 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2830) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2745) (fg_km1_d2 hn hn1_14 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2745)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4324 rfl (le_of_ble rfl) s_M8_rim_p_4318) (fg_km2_d2 hn hn0_9 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4318) (fg_km1_d2 hn hn0_15 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2745) (fg_km2_d2 hn hn1_9 hr1_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4318)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4322 rfl (le_of_ble rfl) s_M8_rim_p_2745) (fg_km2_d2 hn hn0_9 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2666) (fg_km1_d2 hn hn0_16 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2745) (fg_km1_d2 hn hn1_16 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2745)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_9 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4322 rfl (le_of_ble rfl) s_M8_rim_p_2745) (fg_km2_d2 hn hn0_9 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2728) (fg_km1_d2 hn hn0_18 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2745) (fg_km1_d2 hn hn1_18 hr1_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2745)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4328 rfl (le_of_ble rfl) s_M8_rim_p_4315) (fg_km2_d2 hn hn0_11 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2830) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4315) (fg_km1_d2 hn hn1_14 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4315)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4324 rfl (le_of_ble rfl) s_M8_rim_p_4318) (fg_km2_d2 hn hn0_11 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4318) (fg_km1_d2 hn hn0_15 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4315) (fg_km2_d2 hn hn1_11 hr1_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4318)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4323 rfl (le_of_ble rfl) s_M8_rim_p_2666) (fg_km2_d2 hn hn0_11 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2666) (fg_km1_d2 hn hn0_16 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4315) (fg_km2_d2 hn hn1_11 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2666)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_11 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4328 rfl (le_of_ble rfl) s_M8_rim_p_4315) (fg_km2_d2 hn hn0_11 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2728) (fg_km1_d2 hn hn0_18 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4315) (fg_km1_d2 hn hn1_18 hr1_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4315)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_14 hr0_14 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4324 rfl (le_of_ble rfl) s_M8_rim_p_4318) (fg_km2_d2 hn hn0_14 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4318) (fg_km1_d2 hn hn0_15 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2830) (fg_km2_d2 hn hn1_14 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4318)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_14 hr0_14 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4323 rfl (le_of_ble rfl) s_M8_rim_p_2666) (fg_km2_d2 hn hn0_14 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2666) (fg_km1_d2 hn hn0_16 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2830) (fg_km2_d2 hn hn1_14 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2666)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_14 hr0_14 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4320 rfl (le_of_ble rfl) s_M8_rim_p_2728) (fg_km2_d2 hn hn0_14 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2728) (fg_km1_d2 hn hn0_18 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2830) (fg_km2_d2 hn hn1_14 hr1_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2728)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_15 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4324 rfl (le_of_ble rfl) s_M8_rim_p_4318) (fg_km2_d2 hn hn0_15 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2666) (fg_km1_d2 hn hn0_16 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4318) (fg_km1_d2 hn hn1_16 hr1_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4318)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_15 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4324 rfl (le_of_ble rfl) s_M8_rim_p_4318) (fg_km2_d2 hn hn0_15 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2728) (fg_km1_d2 hn hn0_18 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4318) (fg_km1_d2 hn hn1_18 hr1_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4318)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_16 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4323 rfl (le_of_ble rfl) s_M8_rim_p_2666) (fg_km2_d2 hn hn0_16 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2728) (fg_km1_d2 hn hn0_18 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2666) (fg_km1_d2 hn hn1_18 hr1_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2666)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rim_p_4330 : FcLB (evalCNF [[8, 9], [8, 16], [9, 18], [11, 15], [14, 15], [14, 18], [11, 12, 16]]) 11 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4329

theorem s_M8_rim_p_4331 : FcLB (evalCNF [[8, 9], [9, 18], [11, 15], [14, 15], [14, 18], [1, 8, 16], [11, 12, 16]]) 12 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4330

theorem s_M8_rim_p_4332 : FcLB (evalCNF [[8, 9], [9, 18], [11, 15], [14, 18], [0, 14, 15], [1, 8, 16], [11, 12, 16]]) 13 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4331

theorem s_M8_rim_p_4333 : FcLB (evalCNF [[8, 9], [9, 18], [11, 15], [0, 14, 15], [1, 8, 16], [7, 14, 18], [11, 12, 16]]) 14 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4332

theorem s_M8_rim_p_4334 : FcLB (evalCNF [[9, 18], [11, 15], [0, 14, 15], [1, 8, 16], [2, 8, 9], [7, 14, 18], [11, 12, 16]]) 15 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4333

theorem s_M8_rim_p_4335 : FcLB (evalCNF [[10, 18], [11, 16], [14, 15], [7, 14, 18], [10, 11, 15]]) 9 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_2186 s_M8_rim_p_2119

theorem s_M8_rim_p_4336 : FcLB (evalCNF [[8], [10, 18], [11, 16], [14, 15], [7, 14, 18], [10, 11, 15]]) 10 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4335

theorem s_M8_rim_p_4337 : FcLB (evalCNF [[8, 16], [10, 18], [11, 16], [14, 15], [7, 14, 18], [10, 11, 15]]) 10 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4335

theorem s_M8_rim_p_4338 : FcLB (evalCNF [[2, 8], [8, 16], [10, 18], [11, 16], [14, 15], [7, 14, 18], [10, 11, 15]]) 12 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_4336 s_M8_rim_p_4337

theorem s_M8_rim_p_4339 : FcLB (evalCNF [[2, 8], [8, 16], [10, 18], [14, 15], [7, 14, 18], [10, 11, 15], [11, 12, 16]]) 13 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4338

theorem s_M8_rim_p_4340 : FcLB (evalCNF [[2, 8], [8, 16], [10, 18], [0, 14, 15], [7, 14, 18], [10, 11, 15], [11, 12, 16]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4339

theorem s_M8_rim_p_4341 : FcLB (evalCNF [[2, 8], [10, 18], [0, 14, 15], [1, 8, 16], [7, 14, 18], [10, 11, 15], [11, 12, 16]]) 15 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4340

theorem s_M8_rim_p_4342 : FcLB (evalCNF [[7, 18], [8, 9], [8, 16], [11, 16], [9, 10, 18], [10, 11, 15]]) 10 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3958

theorem s_M8_rim_p_4343 : FcLB (evalCNF [[0, 15], [7, 18], [8, 9], [8, 16], [11, 16], [9, 10, 18], [10, 11, 15]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4342

theorem s_M8_rim_p_4344 : FcLB (evalCNF [[7, 18], [8, 9], [9, 10, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_4345 : FcLB (evalCNF [[7, 18], [10, 11], [9, 10, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_4346 : FcLB (evalCNF [[7, 18], [8, 9]]) 3 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_304

theorem s_M8_rim_p_4347 : FcLB (evalCNF [[10], [7, 18], [8, 9]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4346

theorem s_M8_rim_p_4348 : FcLB (evalCNF [[7, 18], [10, 11]]) 3 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4055

theorem s_M8_rim_p_4349 : FcLB (evalCNF [[9], [7, 18], [10, 11]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4348

theorem s_M8_rim_p_4350 : FcLB (evalCNF [[7, 18], [8, 9], [10, 11], [9, 10, 18]]) 7 :=
  cnf_f1_pair_cc (v1 := 11) (v2 := 8) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_4344 s_M8_rim_p_4345 s_M8_rim_p_4347 s_M8_rim_p_4349 s_M8_rim_p_650

theorem s_M8_rim_p_4351 : FcLB (evalCNF [[7, 18], [8, 9], [9, 10, 18], [10, 11, 15]]) 8 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4350

theorem s_M8_rim_p_4352 : FcLB (evalCNF [[0, 15], [7, 18], [8, 9], [9, 10, 18], [10, 11, 15]]) 9 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4351

theorem s_M8_rim_p_4353 : FcLB (evalCNF [[7, 18], [8, 9], [10, 15], [9, 10, 18]]) 7 :=
  cnf_f1_pair_cc (v1 := 15) (v2 := 8) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_4344 s_M8_rim_p_641 s_M8_rim_p_4347 s_M8_rim_p_647 s_M8_rim_p_650

theorem s_M8_rim_p_4354 : FcLB (evalCNF [[7, 18], [8, 9], [9, 10, 18], [10, 11, 15]]) 8 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4353

theorem s_M8_rim_p_4355 : FcLB (evalCNF [[7, 18], [8, 9], [11, 16], [9, 10, 18], [10, 11, 15]]) 9 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4354

theorem s_M8_rim_p_4356 : FcLB (evalCNF [[15], [7, 18], [8, 9], [9, 10, 18]]) 6 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4344

theorem s_M8_rim_p_4357 : FcLB (evalCNF [[0, 15], [7, 18], [8, 9], [9, 10, 18]]) 7 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4356

theorem s_M8_rim_p_4358 : FcLB (evalCNF [[11], [0, 15], [7, 18], [8, 9], [9, 10, 18]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4357

theorem s_M8_rim_p_4359 : FcLB (evalCNF [[16], [7, 18], [8, 9], [9, 10, 18]]) 6 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4344

theorem s_M8_rim_p_4360 : FcLB (evalCNF [[7, 18], [8, 9], [11, 16], [9, 10, 18]]) 7 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4359

theorem s_M8_rim_p_4361 : FcLB (evalCNF [[15], [7, 18], [8, 9], [11, 16], [9, 10, 18]]) 8 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4360

theorem s_M8_rim_p_4362 : FcLB (evalCNF [[7, 18], [8, 9], [9, 10, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_4363 : FcLB (evalCNF [[11], [7, 18], [8, 9], [9, 10, 18]]) 6 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4362

theorem s_M8_rim_p_4364 : FcLB (evalCNF [[11], [15], [7, 18], [8, 9], [9, 10, 18]]) 7 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4363

theorem s_M8_rim_p_4365 : FcLB (evalCNF [[0, 15], [7, 18], [8, 9], [11, 16], [9, 10, 18], [10, 11, 15]]) 11 :=
  cnf_f1_pair_cc (v1 := 16) (v2 := 0) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_4352 s_M8_rim_p_4355 s_M8_rim_p_4358 s_M8_rim_p_4361 s_M8_rim_p_4364

theorem s_M8_rim_p_4366 : FcLB (evalCNF [[0, 15], [7, 18], [8, 9], [11, 16], [1, 8, 16], [9, 10, 18], [10, 11, 15]]) 13 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_4343 s_M8_rim_p_4365

theorem s_M8_rim_p_4367 : FcLB (evalCNF [[0, 15], [7, 18], [8, 9], [1, 8, 16], [9, 10, 18], [10, 11, 15], [11, 12, 16]]) 14 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4366

theorem s_M8_rim_p_4368 : FcLB (evalCNF [[0, 15], [7, 18], [1, 8, 16], [2, 8, 9], [9, 10, 18], [10, 11, 15], [11, 12, 16]]) 15 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4367

theorem s_M8_rim_p_4369 : FcLB (evalCNF [[10, 18], [11, 12], [14, 15], [7, 14, 18], [10, 11, 15]]) 9 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_1795 s_M8_rim_p_1803

theorem s_M8_rim_p_4370 : FcLB (evalCNF [[11, 12], [14, 15], [7, 14, 18], [9, 10, 18], [10, 11, 15]]) 10 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4369

theorem s_M8_rim_p_4371 : FcLB (evalCNF [[8], [11, 12], [14, 15], [7, 14, 18], [9, 10, 18], [10, 11, 15]]) 11 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4370

theorem s_M8_rim_p_4372 : FcLB (evalCNF [[8, 9], [11, 12], [14, 15], [7, 14, 18], [9, 10, 18], [10, 11, 15]]) 11 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4370

theorem s_M8_rim_p_4373 : FcLB (evalCNF [[1, 8], [8, 9], [11, 12], [14, 15], [7, 14, 18], [9, 10, 18], [10, 11, 15]]) 13 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_4371 s_M8_rim_p_4372

theorem s_M8_rim_p_4374 : FcLB (evalCNF [[1, 8], [11, 12], [14, 15], [2, 8, 9], [7, 14, 18], [9, 10, 18], [10, 11, 15]]) 14 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4373

theorem s_M8_rim_p_4375 : FcLB (evalCNF [[1, 8], [11, 12], [0, 14, 15], [2, 8, 9], [7, 14, 18], [9, 10, 18], [10, 11, 15]]) 15 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4374

theorem s_M8_rim_p_4376 : FcLB (evalCNF [[8, 9], [10, 15], [14, 18], [0, 14, 15], [9, 10, 18]]) 9 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_3343 s_M8_rim_p_3951

theorem s_M8_rim_p_4377 : FcLB (evalCNF [[8, 9], [10, 15], [0, 14, 15], [7, 14, 18], [9, 10, 18]]) 10 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4376

theorem s_M8_rim_p_4378 : FcLB (evalCNF [[8, 9], [0, 14, 15], [7, 14, 18], [9, 10, 18], [10, 11, 15]]) 11 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4377

theorem s_M8_rim_p_4379 : FcLB (evalCNF [[0, 14, 15], [2, 8, 9], [7, 14, 18], [9, 10, 18], [10, 11, 15]]) 12 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4378

theorem s_M8_rim_p_4380 : FcLB (evalCNF [[1, 8], [0, 14, 15], [2, 8, 9], [7, 14, 18], [9, 10, 18], [10, 11, 15]]) 13 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4379

theorem s_M8_rim_p_4381 : FcLB (evalCNF [[0, 14, 15], [1, 8, 16], [2, 8, 9], [7, 14, 18], [9, 10, 18], [10, 11, 15]]) 14 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4380

theorem s_M8_rim_p_4382 : FcLB (evalCNF [[11, 16], [0, 14, 15], [7, 14, 18], [9, 10, 18], [10, 11, 15]]) 11 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2510

theorem s_M8_rim_p_4383 : FcLB (evalCNF [[0, 14, 15], [7, 14, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16]]) 12 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4382

theorem s_M8_rim_p_4384 : FcLB (evalCNF [[8, 16], [0, 14, 15], [7, 14, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16]]) 13 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4383

theorem s_M8_rim_p_4385 : FcLB (evalCNF [[0, 14, 15], [1, 8, 16], [7, 14, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16]]) 14 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4384

theorem s_M8_rim_p_4386 : FcLB (evalCNF [[8, 9], [11, 16], [0, 14, 15], [7, 14, 18], [9, 10, 18], [10, 11, 15]]) 12 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4378

theorem s_M8_rim_p_4387 : FcLB (evalCNF [[11, 16], [0, 14, 15], [2, 8, 9], [7, 14, 18], [9, 10, 18], [10, 11, 15]]) 13 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4386

theorem s_M8_rim_p_4388 : FcLB (evalCNF [[0, 14, 15], [2, 8, 9], [7, 14, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16]]) 14 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4387

theorem s_M8_rim_p_4389 : FcLB (evalCNF [[8, 9], [8, 16], [9, 10], [10, 11], [11, 16]]) 7 :=
  have hn : isNormCNF [[8, 9], [8, 16], [9, 10], [10, 11], [11, 16]] = true := rfl
  have hr0_8 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 11], [11, 16]] 8 false = [[9], [16], [10, 11]] := rfl
  have hn0_8 : isNormCNF [[9], [16], [10, 11]] = true := rfl
  have hr1_8 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 11], [11, 16]] 8 true = [[9, 10], [10, 11], [11, 16]] := rfl
  have hn1_8 : isNormCNF [[9, 10], [10, 11], [11, 16]] = true := rfl
  have hr0_9 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 11], [11, 16]] 9 false = [[8], [10], [11, 16]] := rfl
  have hn0_9 : isNormCNF [[8], [10], [11, 16]] = true := rfl
  have hr1_9 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 11], [11, 16]] 9 true = [[8, 16], [10, 11], [11, 16]] := rfl
  have hn1_9 : isNormCNF [[8, 16], [10, 11], [11, 16]] = true := rfl
  have hr0_10 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 11], [11, 16]] 10 false = [[9], [11], [8, 16]] := rfl
  have hn0_10 : isNormCNF [[9], [11], [8, 16]] = true := rfl
  have hr1_10 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 11], [11, 16]] 10 true = [[8, 9], [8, 16], [11, 16]] := rfl
  have hn1_10 : isNormCNF [[8, 9], [8, 16], [11, 16]] = true := rfl
  have hr0_11 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 11], [11, 16]] 11 false = [[10], [16], [8, 9]] := rfl
  have hn0_11 : isNormCNF [[10], [16], [8, 9]] = true := rfl
  have hr1_11 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 11], [11, 16]] 11 true = [[8, 9], [8, 16], [9, 10]] := rfl
  have hn1_11 : isNormCNF [[8, 9], [8, 16], [9, 10]] = true := rfl
  have hr0_16 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 11], [11, 16]] 16 false = [[8], [11], [9, 10]] := rfl
  have hn0_16 : isNormCNF [[8], [11], [9, 10]] = true := rfl
  have hr1_16 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 11], [11, 16]] 16 true = [[8, 9], [9, 10], [10, 11]] := rfl
  cnf_first_gate (vs := [8, 9, 10, 11, 16]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_2969 rfl (le_of_ble rfl) s_M8_rim_p_449) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_449) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3019) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_449)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2970 rfl (le_of_ble rfl) s_M8_rim_p_2966) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2966) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3019) (fg_km2_d2 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2966)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3572 rfl (le_of_ble rfl) s_M8_rim_p_2967) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2967) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3019) (fg_km2_d2 hn hn1_8 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2967)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3571 rfl (le_of_ble rfl) s_M8_rim_p_3020) (fg_km2_d2 hn hn0_8 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3020) (fg_km1_d2 hn hn0_16 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3019) (fg_km2_d2 hn hn1_8 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3020)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2969 rfl (le_of_ble rfl) s_M8_rim_p_449) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2966) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_449) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_449)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2969 rfl (le_of_ble rfl) s_M8_rim_p_449) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2967) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_449) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_449)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3571 rfl (le_of_ble rfl) s_M8_rim_p_3020) (fg_km2_d2 hn hn0_9 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3020) (fg_km1_d2 hn hn0_16 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_449) (fg_km2_d2 hn hn1_9 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3020)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3572 rfl (le_of_ble rfl) s_M8_rim_p_2967) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2967) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2966) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2967)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3571 rfl (le_of_ble rfl) s_M8_rim_p_3020) (fg_km2_d2 hn hn0_10 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3020) (fg_km1_d2 hn hn0_16 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2966) (fg_km2_d2 hn hn1_10 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3020)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3571 rfl (le_of_ble rfl) s_M8_rim_p_3020) (fg_km2_d2 hn hn0_11 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3020) (fg_km1_d2 hn hn0_16 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2967) (fg_km2_d2 hn hn1_11 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3020)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_M8_rim_p_4390 : FcLB (evalCNF [[8, 16], [9, 10], [10, 11], [11, 16], [2, 8, 9]]) 8 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4389

theorem s_M8_rim_p_4391 : FcLB (evalCNF [[9, 10], [10, 11], [11, 16], [1, 8, 16], [2, 8, 9]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4390

theorem s_M8_rim_p_4392 : FcLB (evalCNF [[9, 10], [11, 16], [1, 8, 16], [2, 8, 9], [10, 11, 15]]) 10 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4391

theorem s_M8_rim_p_4393 : FcLB (evalCNF [[9, 10], [1, 8, 16], [2, 8, 9], [10, 11, 15], [11, 12, 16]]) 11 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4392

theorem s_M8_rim_p_4394 : FcLB (evalCNF [[1, 8, 16], [2, 8, 9], [9, 10, 18], [10, 11, 15], [11, 12, 16]]) 12 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4393

theorem s_M8_rim_p_4395 : FcLB (evalCNF [[0, 15], [1, 8, 16], [2, 8, 9], [9, 10, 18], [10, 11, 15], [11, 12, 16]]) 13 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4394

theorem s_M8_rim_p_4396 : FcLB (evalCNF [[0, 14, 15], [1, 8, 16], [2, 8, 9], [9, 10, 18], [10, 11, 15], [11, 12, 16]]) 14 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4395

theorem s_M8_rim_p_4397 : FcLB (evalCNF [[8, 9], [8, 16], [9, 10], [10, 11], [11, 16]]) 7 :=
  have hn : isNormCNF [[8, 9], [8, 16], [9, 10], [10, 11], [11, 16]] = true := rfl
  have hr0_8 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 11], [11, 16]] 8 false = [[9], [16], [10, 11]] := rfl
  have hn0_8 : isNormCNF [[9], [16], [10, 11]] = true := rfl
  have hr1_8 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 11], [11, 16]] 8 true = [[9, 10], [10, 11], [11, 16]] := rfl
  have hn1_8 : isNormCNF [[9, 10], [10, 11], [11, 16]] = true := rfl
  have hr0_9 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 11], [11, 16]] 9 false = [[8], [10], [11, 16]] := rfl
  have hn0_9 : isNormCNF [[8], [10], [11, 16]] = true := rfl
  have hr1_9 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 11], [11, 16]] 9 true = [[8, 16], [10, 11], [11, 16]] := rfl
  have hn1_9 : isNormCNF [[8, 16], [10, 11], [11, 16]] = true := rfl
  have hr0_10 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 11], [11, 16]] 10 false = [[9], [11], [8, 16]] := rfl
  have hn0_10 : isNormCNF [[9], [11], [8, 16]] = true := rfl
  have hr1_10 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 11], [11, 16]] 10 true = [[8, 9], [8, 16], [11, 16]] := rfl
  have hn1_10 : isNormCNF [[8, 9], [8, 16], [11, 16]] = true := rfl
  have hr0_11 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 11], [11, 16]] 11 false = [[10], [16], [8, 9]] := rfl
  have hn0_11 : isNormCNF [[10], [16], [8, 9]] = true := rfl
  have hr1_11 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 11], [11, 16]] 11 true = [[8, 9], [8, 16], [9, 10]] := rfl
  have hr0_16 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 11], [11, 16]] 16 false = [[8], [11], [9, 10]] := rfl
  have hn0_16 : isNormCNF [[8], [11], [9, 10]] = true := rfl
  have hr1_16 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 11], [11, 16]] 16 true = [[8, 9], [9, 10], [10, 11]] := rfl
  have hn1_16 : isNormCNF [[8, 9], [9, 10], [10, 11]] = true := rfl
  cnf_first_gate (vs := [8, 9, 10, 11, 16]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3022 rfl (le_of_ble rfl) s_M8_rim_p_3019) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_425) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3019) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3019)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3022 rfl (le_of_ble rfl) s_M8_rim_p_3019) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2901) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3019) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3019)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2905 rfl (le_of_ble rfl) s_M8_rim_p_2903) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2903) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3019) (fg_km2_d2 hn hn1_8 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2903)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_8 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3022 rfl (le_of_ble rfl) s_M8_rim_p_3019) (fg_km2_d2 hn hn0_8 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2900) (fg_km1_d2 hn hn0_16 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3019) (fg_km1_d2 hn hn1_16 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3019)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2906 rfl (le_of_ble rfl) s_M8_rim_p_2901) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2901) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_425) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2901)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2905 rfl (le_of_ble rfl) s_M8_rim_p_2903) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2903) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_425) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2903)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3021 rfl (le_of_ble rfl) s_M8_rim_p_425) (fg_km2_d2 hn hn0_9 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2900) (fg_km1_d2 hn hn0_16 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_425) (fg_km1_d2 hn hn1_16 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_425)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2905 rfl (le_of_ble rfl) s_M8_rim_p_2903) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2903) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2901) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2903)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_10 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2906 rfl (le_of_ble rfl) s_M8_rim_p_2901) (fg_km2_d2 hn hn0_10 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2900) (fg_km1_d2 hn hn0_16 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2901) (fg_km1_d2 hn hn1_16 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2901)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_11 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2905 rfl (le_of_ble rfl) s_M8_rim_p_2903) (fg_km2_d2 hn hn0_11 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2900) (fg_km1_d2 hn hn0_16 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2903) (fg_km1_d2 hn hn1_16 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2903)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_M8_rim_p_4398 : FcLB (evalCNF [[8, 9], [9, 10], [10, 11], [11, 16], [1, 8, 16]]) 8 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4397

theorem s_M8_rim_p_4399 : FcLB (evalCNF [[8, 9], [9, 10], [10, 11], [1, 8, 16], [11, 12, 16]]) 9 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4398

theorem s_M8_rim_p_4400 : FcLB (evalCNF [[8, 9], [10, 11], [1, 8, 16], [9, 10, 18], [11, 12, 16]]) 10 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4399

theorem s_M8_rim_p_4401 : FcLB (evalCNF [[8, 9], [1, 8, 16], [9, 10, 18], [10, 11, 15], [11, 12, 16]]) 11 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4400

theorem s_M8_rim_p_4402 : FcLB (evalCNF [[1, 8, 16], [2, 8, 9], [9, 10, 18], [10, 11, 15], [11, 12, 16]]) 12 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4401

theorem s_M8_rim_p_4403 : FcLB (evalCNF [[7, 18], [1, 8, 16], [2, 8, 9], [9, 10, 18], [10, 11, 15], [11, 12, 16]]) 13 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4402

theorem s_M8_rim_p_4404 : FcLB (evalCNF [[1, 8, 16], [2, 8, 9], [7, 14, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16]]) 14 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4403

theorem s_M8_rim_p_4405 : FcLB (evalCNF [[14], [8, 9], [8, 16], [9, 10], [11, 16], [10, 11, 15]]) 9 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3368

theorem s_M8_rim_p_4406 : FcLB (evalCNF [[8, 9], [8, 16], [9, 10], [11, 16], [14, 15], [10, 11, 15]]) 9 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3368

theorem s_M8_rim_p_4407 : FcLB (evalCNF [[7, 14], [8, 9], [8, 16], [9, 10], [11, 16], [14, 15], [10, 11, 15]]) 11 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_4405 s_M8_rim_p_4406

theorem s_M8_rim_p_4408 : FcLB (evalCNF [[7, 14], [8, 9], [8, 16], [9, 10], [11, 16], [0, 14, 15], [10, 11, 15]]) 12 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4407

theorem s_M8_rim_p_4409 : FcLB (evalCNF [[7, 14], [8, 9], [9, 10], [11, 16], [0, 14, 15], [1, 8, 16], [10, 11, 15]]) 13 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4408

theorem s_M8_rim_p_4410 : FcLB (evalCNF [[7, 14], [8, 9], [9, 10], [0, 14, 15], [1, 8, 16], [10, 11, 15], [11, 12, 16]]) 14 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4409

theorem s_M8_rim_p_4411 : FcLB (evalCNF [[7, 14], [9, 10], [0, 14, 15], [1, 8, 16], [2, 8, 9], [10, 11, 15], [11, 12, 16]]) 15 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4410

theorem s_M8_rim_p_4412 : FcLB (evalCNF [[8, 9], [9, 18], [14, 15], [14, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_4413 : FcLB (evalCNF [[8, 9], [9, 18], [11, 15], [14, 15], [14, 18]]) 7 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_4327 s_M8_rim_p_4412

theorem s_M8_rim_p_4414 : FcLB (evalCNF [[15], [8, 9], [8, 16], [11, 16]]) 5 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2966

theorem s_M8_rim_p_4415 : FcLB (evalCNF [[15], [18], [8, 9], [8, 16], [11, 16]]) 6 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4414

theorem s_M8_rim_p_4416 : FcLB (evalCNF [[14], [8, 9], [8, 16], [9, 18]]) 5 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2827

theorem s_M8_rim_p_4417 : FcLB (evalCNF [[11], [14], [8, 9], [8, 16], [9, 18]]) 6 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4416

theorem s_M8_rim_p_4418 : FcLB (evalCNF [[8], [11], [9, 18], [14, 15], [14, 18]]) 6 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1399

theorem s_M8_rim_p_4419 : FcLB (evalCNF [[8], [18], [11, 15], [11, 16], [14, 15]]) 6 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2726

theorem s_M8_rim_p_4420 : FcLB (evalCNF [[8, 9], [8, 16], [9, 18], [11, 15], [11, 16], [14, 15], [14, 18]]) 10 :=
  have hn : isNormCNF [[8, 9], [8, 16], [9, 18], [11, 15], [11, 16], [14, 15], [14, 18]] = true := rfl
  have hr0_8 : restrictCNF [[8, 9], [8, 16], [9, 18], [11, 15], [11, 16], [14, 15], [14, 18]] 8 false = [[9], [16], [11, 15], [14, 15], [14, 18]] := rfl
  have hn0_8 : isNormCNF [[9], [16], [11, 15], [14, 15], [14, 18]] = true := rfl
  have hr1_8 : restrictCNF [[8, 9], [8, 16], [9, 18], [11, 15], [11, 16], [14, 15], [14, 18]] 8 true = [[9, 18], [11, 15], [11, 16], [14, 15], [14, 18]] := rfl
  have hn1_8 : isNormCNF [[9, 18], [11, 15], [11, 16], [14, 15], [14, 18]] = true := rfl
  have hr0_9 : restrictCNF [[8, 9], [8, 16], [9, 18], [11, 15], [11, 16], [14, 15], [14, 18]] 9 false = [[8], [18], [11, 15], [11, 16], [14, 15]] := rfl
  have hn0_9 : isNormCNF [[8], [18], [11, 15], [11, 16], [14, 15]] = true := rfl
  have hr1_9 : restrictCNF [[8, 9], [8, 16], [9, 18], [11, 15], [11, 16], [14, 15], [14, 18]] 9 true = [[8, 16], [11, 15], [11, 16], [14, 15], [14, 18]] := rfl
  have hr0_11 : restrictCNF [[8, 9], [8, 16], [9, 18], [11, 15], [11, 16], [14, 15], [14, 18]] 11 false = [[15], [16], [8, 9], [9, 18], [14, 18]] := rfl
  have hn0_11 : isNormCNF [[15], [16], [8, 9], [9, 18], [14, 18]] = true := rfl
  have hr1_11 : restrictCNF [[8, 9], [8, 16], [9, 18], [11, 15], [11, 16], [14, 15], [14, 18]] 11 true = [[8, 9], [8, 16], [9, 18], [14, 15], [14, 18]] := rfl
  have hn1_11 : isNormCNF [[8, 9], [8, 16], [9, 18], [14, 15], [14, 18]] = true := rfl
  have hr0_14 : restrictCNF [[8, 9], [8, 16], [9, 18], [11, 15], [11, 16], [14, 15], [14, 18]] 14 false = [[15], [18], [8, 9], [8, 16], [11, 16]] := rfl
  have hn0_14 : isNormCNF [[15], [18], [8, 9], [8, 16], [11, 16]] = true := rfl
  have hr1_14 : restrictCNF [[8, 9], [8, 16], [9, 18], [11, 15], [11, 16], [14, 15], [14, 18]] 14 true = [[8, 9], [8, 16], [9, 18], [11, 15], [11, 16]] := rfl
  have hn1_14 : isNormCNF [[8, 9], [8, 16], [9, 18], [11, 15], [11, 16]] = true := rfl
  have hr0_15 : restrictCNF [[8, 9], [8, 16], [9, 18], [11, 15], [11, 16], [14, 15], [14, 18]] 15 false = [[11], [14], [8, 9], [8, 16], [9, 18]] := rfl
  have hn0_15 : isNormCNF [[11], [14], [8, 9], [8, 16], [9, 18]] = true := rfl
  have hr1_15 : restrictCNF [[8, 9], [8, 16], [9, 18], [11, 15], [11, 16], [14, 15], [14, 18]] 15 true = [[8, 9], [8, 16], [9, 18], [11, 16], [14, 18]] := rfl
  have hn1_15 : isNormCNF [[8, 9], [8, 16], [9, 18], [11, 16], [14, 18]] = true := rfl
  have hr0_16 : restrictCNF [[8, 9], [8, 16], [9, 18], [11, 15], [11, 16], [14, 15], [14, 18]] 16 false = [[8], [11], [9, 18], [14, 15], [14, 18]] := rfl
  have hn0_16 : isNormCNF [[8], [11], [9, 18], [14, 15], [14, 18]] = true := rfl
  have hr1_16 : restrictCNF [[8, 9], [8, 16], [9, 18], [11, 15], [11, 16], [14, 15], [14, 18]] 16 true = [[8, 9], [9, 18], [11, 15], [14, 15], [14, 18]] := rfl
  have hn1_16 : isNormCNF [[8, 9], [9, 18], [11, 15], [14, 15], [14, 18]] = true := rfl
  have hr0_18 : restrictCNF [[8, 9], [8, 16], [9, 18], [11, 15], [11, 16], [14, 15], [14, 18]] 18 false = [[9], [14], [8, 16], [11, 15], [11, 16]] := rfl
  have hn0_18 : isNormCNF [[9], [14], [8, 16], [11, 15], [11, 16]] = true := rfl
  have hr1_18 : restrictCNF [[8, 9], [8, 16], [9, 18], [11, 15], [11, 16], [14, 15], [14, 18]] 18 true = [[8, 9], [8, 16], [11, 15], [11, 16], [14, 15]] := rfl
  have hn1_18 : isNormCNF [[8, 9], [8, 16], [11, 15], [11, 16], [14, 15]] = true := rfl
  cnf_first_gate (vs := [8, 9, 11, 14, 15, 16, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_4419 rfl (le_of_ble rfl) s_M8_rim_p_2745) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_2745) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_2715) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_2745)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4325 rfl (le_of_ble rfl) s_M8_rim_p_2715) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4315) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2715) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2715)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4325 rfl (le_of_ble rfl) s_M8_rim_p_2715) (fg_km2_d2 hn hn0_8 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2830) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2715) (fg_km1_d2 hn hn1_14 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2715)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4417 rfl (le_of_ble rfl) s_M8_rim_p_4318) (fg_km2_d2 hn hn0_8 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4318) (fg_km1_d2 hn hn0_15 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2715) (fg_km2_d2 hn hn1_8 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4318)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4418 rfl (le_of_ble rfl) s_M8_rim_p_4413) (fg_km2_d2 hn hn0_8 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4413) (fg_km1_d2 hn hn0_16 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2715) (fg_km2_d2 hn hn1_8 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4413)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_8 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4325 rfl (le_of_ble rfl) s_M8_rim_p_2715) (fg_km2_d2 hn hn0_8 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2728) (fg_km1_d2 hn hn0_18 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2715) (fg_km1_d2 hn hn1_18 hr1_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2715)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4419 rfl (le_of_ble rfl) s_M8_rim_p_2745) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4315) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2745) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2745)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4419 rfl (le_of_ble rfl) s_M8_rim_p_2745) (fg_km2_d2 hn hn0_9 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2830) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2745) (fg_km1_d2 hn hn1_14 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2745)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_9 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4419 rfl (le_of_ble rfl) s_M8_rim_p_2745) (fg_km2_d2 hn hn0_9 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4318) (fg_km1_d2 hn hn0_15 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2745) (fg_km1_d2 hn hn1_15 hr1_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2745)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4419 rfl (le_of_ble rfl) s_M8_rim_p_2745) (fg_km2_d2 hn hn0_9 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4413) (fg_km1_d2 hn hn0_16 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2745) (fg_km1_d2 hn hn1_16 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2745)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_9 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4419 rfl (le_of_ble rfl) s_M8_rim_p_2745) (fg_km2_d2 hn hn0_9 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2728) (fg_km1_d2 hn hn0_18 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2745) (fg_km1_d2 hn hn1_18 hr1_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2745)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4415 rfl (le_of_ble rfl) s_M8_rim_p_2830) (fg_km2_d2 hn hn0_11 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2830) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4315) (fg_km2_d2 hn hn1_11 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2830)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4417 rfl (le_of_ble rfl) s_M8_rim_p_4318) (fg_km2_d2 hn hn0_11 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4318) (fg_km1_d2 hn hn0_15 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4315) (fg_km2_d2 hn hn1_11 hr1_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4318)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4418 rfl (le_of_ble rfl) s_M8_rim_p_4413) (fg_km2_d2 hn hn0_11 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4413) (fg_km1_d2 hn hn0_16 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4315) (fg_km2_d2 hn hn1_11 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4413)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_11 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4328 rfl (le_of_ble rfl) s_M8_rim_p_4315) (fg_km2_d2 hn hn0_11 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2728) (fg_km1_d2 hn hn0_18 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4315) (fg_km1_d2 hn hn1_18 hr1_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4315)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_14 hr0_14 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4417 rfl (le_of_ble rfl) s_M8_rim_p_4318) (fg_km2_d2 hn hn0_14 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4318) (fg_km1_d2 hn hn0_15 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2830) (fg_km2_d2 hn hn1_14 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4318)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_14 hr0_14 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4418 rfl (le_of_ble rfl) s_M8_rim_p_4413) (fg_km2_d2 hn hn0_14 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4413) (fg_km1_d2 hn hn0_16 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2830) (fg_km2_d2 hn hn1_14 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4413)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_14 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4415 rfl (le_of_ble rfl) s_M8_rim_p_2830) (fg_km2_d2 hn hn0_14 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2728) (fg_km1_d2 hn hn0_18 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2830) (fg_km1_d2 hn hn1_18 hr1_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2830)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_15 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4417 rfl (le_of_ble rfl) s_M8_rim_p_4318) (fg_km2_d2 hn hn0_15 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4413) (fg_km1_d2 hn hn0_16 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4318) (fg_km1_d2 hn hn1_16 hr1_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4318)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_15 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4417 rfl (le_of_ble rfl) s_M8_rim_p_4318) (fg_km2_d2 hn hn0_15 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2728) (fg_km1_d2 hn hn0_18 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4318) (fg_km1_d2 hn hn1_18 hr1_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4318)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_16 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4418 rfl (le_of_ble rfl) s_M8_rim_p_4413) (fg_km2_d2 hn hn0_16 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2728) (fg_km1_d2 hn hn0_18 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4413) (fg_km1_d2 hn hn1_18 hr1_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4413)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rim_p_4421 : FcLB (evalCNF [[8, 9], [8, 16], [11, 16], [14, 15], [14, 18], [9, 10, 18], [10, 11, 15]]) 11 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4420

theorem s_M8_rim_p_4422 : FcLB (evalCNF [[8, 9], [11, 16], [14, 15], [14, 18], [1, 8, 16], [9, 10, 18], [10, 11, 15]]) 12 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4421

theorem s_M8_rim_p_4423 : FcLB (evalCNF [[8, 9], [11, 16], [14, 18], [0, 14, 15], [1, 8, 16], [9, 10, 18], [10, 11, 15]]) 13 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4422

theorem s_M8_rim_p_4424 : FcLB (evalCNF [[8, 9], [14, 18], [0, 14, 15], [1, 8, 16], [9, 10, 18], [10, 11, 15], [11, 12, 16]]) 14 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4423

theorem s_M8_rim_p_4425 : FcLB (evalCNF [[8, 9], [0, 14, 15], [1, 8, 16], [7, 14, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16]]) 15 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4424

theorem s_M8_rim_p_4426 : FcLB (evalCNF [[15], [8, 9], [8, 16], [11, 16]]) 5 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2901

theorem s_M8_rim_p_4427 : FcLB (evalCNF [[8, 9], [8, 16], [11, 15], [11, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_4428 : FcLB (evalCNF [[8, 9], [8, 16], [11, 15], [11, 16], [14, 15]]) 7 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_4426 s_M8_rim_p_4427

theorem s_M8_rim_p_4429 : FcLB (evalCNF [[8, 9], [9, 18], [14, 18]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_4430 : FcLB (evalCNF [[16], [8, 9], [9, 18], [14, 18]]) 5 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4429

theorem s_M8_rim_p_4431 : FcLB (evalCNF [[8, 9], [8, 16], [9, 18], [14, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_4432 : FcLB (evalCNF [[8, 9], [8, 16], [9, 18], [11, 16], [14, 18]]) 7 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_4430 s_M8_rim_p_4431

theorem s_M8_rim_p_4433 : FcLB (evalCNF [[18], [8, 9], [8, 16], [11, 16]]) 5 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2901

theorem s_M8_rim_p_4434 : FcLB (evalCNF [[15], [18], [8, 9], [8, 16], [11, 16]]) 6 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4433

theorem s_M8_rim_p_4435 : FcLB (evalCNF [[14], [8, 16], [11, 15], [11, 16]]) 5 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2699

theorem s_M8_rim_p_4436 : FcLB (evalCNF [[9], [14], [8, 16], [11, 15], [11, 16]]) 6 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4435

theorem s_M8_rim_p_4437 : FcLB (evalCNF [[9], [16], [11, 15], [14, 15], [14, 18]]) 6 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2624

theorem s_M8_rim_p_4438 : FcLB (evalCNF [[15], [16], [8, 9], [9, 18], [14, 18]]) 6 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4430

theorem s_M8_rim_p_4439 : FcLB (evalCNF [[8], [18], [11, 15], [11, 16], [14, 15]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2713

theorem s_M8_rim_p_4440 : FcLB (evalCNF [[8, 9], [8, 16], [9, 18], [11, 15], [11, 16], [14, 15], [14, 18]]) 10 :=
  have hn : isNormCNF [[8, 9], [8, 16], [9, 18], [11, 15], [11, 16], [14, 15], [14, 18]] = true := rfl
  have hr0_8 : restrictCNF [[8, 9], [8, 16], [9, 18], [11, 15], [11, 16], [14, 15], [14, 18]] 8 false = [[9], [16], [11, 15], [14, 15], [14, 18]] := rfl
  have hn0_8 : isNormCNF [[9], [16], [11, 15], [14, 15], [14, 18]] = true := rfl
  have hr1_8 : restrictCNF [[8, 9], [8, 16], [9, 18], [11, 15], [11, 16], [14, 15], [14, 18]] 8 true = [[9, 18], [11, 15], [11, 16], [14, 15], [14, 18]] := rfl
  have hn1_8 : isNormCNF [[9, 18], [11, 15], [11, 16], [14, 15], [14, 18]] = true := rfl
  have hr0_9 : restrictCNF [[8, 9], [8, 16], [9, 18], [11, 15], [11, 16], [14, 15], [14, 18]] 9 false = [[8], [18], [11, 15], [11, 16], [14, 15]] := rfl
  have hn0_9 : isNormCNF [[8], [18], [11, 15], [11, 16], [14, 15]] = true := rfl
  have hr1_9 : restrictCNF [[8, 9], [8, 16], [9, 18], [11, 15], [11, 16], [14, 15], [14, 18]] 9 true = [[8, 16], [11, 15], [11, 16], [14, 15], [14, 18]] := rfl
  have hn1_9 : isNormCNF [[8, 16], [11, 15], [11, 16], [14, 15], [14, 18]] = true := rfl
  have hr0_11 : restrictCNF [[8, 9], [8, 16], [9, 18], [11, 15], [11, 16], [14, 15], [14, 18]] 11 false = [[15], [16], [8, 9], [9, 18], [14, 18]] := rfl
  have hn0_11 : isNormCNF [[15], [16], [8, 9], [9, 18], [14, 18]] = true := rfl
  have hr1_11 : restrictCNF [[8, 9], [8, 16], [9, 18], [11, 15], [11, 16], [14, 15], [14, 18]] 11 true = [[8, 9], [8, 16], [9, 18], [14, 15], [14, 18]] := rfl
  have hr0_14 : restrictCNF [[8, 9], [8, 16], [9, 18], [11, 15], [11, 16], [14, 15], [14, 18]] 14 false = [[15], [18], [8, 9], [8, 16], [11, 16]] := rfl
  have hn0_14 : isNormCNF [[15], [18], [8, 9], [8, 16], [11, 16]] = true := rfl
  have hr1_14 : restrictCNF [[8, 9], [8, 16], [9, 18], [11, 15], [11, 16], [14, 15], [14, 18]] 14 true = [[8, 9], [8, 16], [9, 18], [11, 15], [11, 16]] := rfl
  have hn1_14 : isNormCNF [[8, 9], [8, 16], [9, 18], [11, 15], [11, 16]] = true := rfl
  have hr0_15 : restrictCNF [[8, 9], [8, 16], [9, 18], [11, 15], [11, 16], [14, 15], [14, 18]] 15 false = [[11], [14], [8, 9], [8, 16], [9, 18]] := rfl
  have hn0_15 : isNormCNF [[11], [14], [8, 9], [8, 16], [9, 18]] = true := rfl
  have hr1_15 : restrictCNF [[8, 9], [8, 16], [9, 18], [11, 15], [11, 16], [14, 15], [14, 18]] 15 true = [[8, 9], [8, 16], [9, 18], [11, 16], [14, 18]] := rfl
  have hn1_15 : isNormCNF [[8, 9], [8, 16], [9, 18], [11, 16], [14, 18]] = true := rfl
  have hr0_16 : restrictCNF [[8, 9], [8, 16], [9, 18], [11, 15], [11, 16], [14, 15], [14, 18]] 16 false = [[8], [11], [9, 18], [14, 15], [14, 18]] := rfl
  have hn0_16 : isNormCNF [[8], [11], [9, 18], [14, 15], [14, 18]] = true := rfl
  have hr1_16 : restrictCNF [[8, 9], [8, 16], [9, 18], [11, 15], [11, 16], [14, 15], [14, 18]] 16 true = [[8, 9], [9, 18], [11, 15], [14, 15], [14, 18]] := rfl
  have hn1_16 : isNormCNF [[8, 9], [9, 18], [11, 15], [14, 15], [14, 18]] = true := rfl
  have hr0_18 : restrictCNF [[8, 9], [8, 16], [9, 18], [11, 15], [11, 16], [14, 15], [14, 18]] 18 false = [[9], [14], [8, 16], [11, 15], [11, 16]] := rfl
  have hn0_18 : isNormCNF [[9], [14], [8, 16], [11, 15], [11, 16]] = true := rfl
  have hr1_18 : restrictCNF [[8, 9], [8, 16], [9, 18], [11, 15], [11, 16], [14, 15], [14, 18]] 18 true = [[8, 9], [8, 16], [11, 15], [11, 16], [14, 15]] := rfl
  have hn1_18 : isNormCNF [[8, 9], [8, 16], [11, 15], [11, 16], [14, 15]] = true := rfl
  cnf_first_gate (vs := [8, 9, 11, 14, 15, 16, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_4437 rfl (le_of_ble rfl) s_M8_rim_p_2715) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_2745) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_2715) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_2715)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4438 rfl (le_of_ble rfl) s_M8_rim_p_4315) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4315) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2715) (fg_km2_d2 hn hn1_8 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4315)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4437 rfl (le_of_ble rfl) s_M8_rim_p_2715) (fg_km2_d2 hn hn0_8 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2702) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2715) (fg_km1_d2 hn hn1_14 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2715)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_8 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4437 rfl (le_of_ble rfl) s_M8_rim_p_2715) (fg_km2_d2 hn hn0_8 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4432) (fg_km1_d2 hn hn0_15 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2715) (fg_km1_d2 hn hn1_15 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2715)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_8 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4437 rfl (le_of_ble rfl) s_M8_rim_p_2715) (fg_km2_d2 hn hn0_8 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4413) (fg_km1_d2 hn hn0_16 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2715) (fg_km1_d2 hn hn1_16 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2715)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4436 rfl (le_of_ble rfl) s_M8_rim_p_4428) (fg_km2_d2 hn hn0_8 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4428) (fg_km1_d2 hn hn0_18 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2715) (fg_km2_d2 hn hn1_8 hr1_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4428)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4438 rfl (le_of_ble rfl) s_M8_rim_p_4315) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4315) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2745) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4315)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4434 rfl (le_of_ble rfl) s_M8_rim_p_2702) (fg_km2_d2 hn hn0_9 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2702) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2745) (fg_km2_d2 hn hn1_9 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2702)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_9 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4439 rfl (le_of_ble rfl) s_M8_rim_p_2745) (fg_km2_d2 hn hn0_9 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4432) (fg_km1_d2 hn hn0_15 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2745) (fg_km1_d2 hn hn1_15 hr1_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2745)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4323 rfl (le_of_ble rfl) s_M8_rim_p_4413) (fg_km2_d2 hn hn0_9 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4413) (fg_km1_d2 hn hn0_16 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2745) (fg_km2_d2 hn hn1_9 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4413)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4436 rfl (le_of_ble rfl) s_M8_rim_p_4428) (fg_km2_d2 hn hn0_9 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4428) (fg_km1_d2 hn hn0_18 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2745) (fg_km2_d2 hn hn1_9 hr1_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4428)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4438 rfl (le_of_ble rfl) s_M8_rim_p_4315) (fg_km2_d2 hn hn0_11 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2702) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4315) (fg_km1_d2 hn hn1_14 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4315)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_11 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4438 rfl (le_of_ble rfl) s_M8_rim_p_4315) (fg_km2_d2 hn hn0_11 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4432) (fg_km1_d2 hn hn0_15 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4315) (fg_km1_d2 hn hn1_15 hr1_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4315)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_11 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4438 rfl (le_of_ble rfl) s_M8_rim_p_4315) (fg_km2_d2 hn hn0_11 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4413) (fg_km1_d2 hn hn0_16 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4315) (fg_km1_d2 hn hn1_16 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4315)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_11 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4438 rfl (le_of_ble rfl) s_M8_rim_p_4315) (fg_km2_d2 hn hn0_11 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4428) (fg_km1_d2 hn hn0_18 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4315) (fg_km1_d2 hn hn1_18 hr1_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4315)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_14 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4434 rfl (le_of_ble rfl) s_M8_rim_p_2702) (fg_km2_d2 hn hn0_14 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4432) (fg_km1_d2 hn hn0_15 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2702) (fg_km1_d2 hn hn1_15 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2702)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_14 hr0_14 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4323 rfl (le_of_ble rfl) s_M8_rim_p_4413) (fg_km2_d2 hn hn0_14 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4413) (fg_km1_d2 hn hn0_16 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2702) (fg_km2_d2 hn hn1_14 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4413)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_14 hr0_14 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4436 rfl (le_of_ble rfl) s_M8_rim_p_4428) (fg_km2_d2 hn hn0_14 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4428) (fg_km1_d2 hn hn0_18 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2702) (fg_km2_d2 hn hn1_14 hr1_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4428)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_15 hr0_15 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4323 rfl (le_of_ble rfl) s_M8_rim_p_4413) (fg_km2_d2 hn hn0_15 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4413) (fg_km1_d2 hn hn0_16 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4432) (fg_km2_d2 hn hn1_15 hr1_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4413)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_15 hr0_15 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4436 rfl (le_of_ble rfl) s_M8_rim_p_4428) (fg_km2_d2 hn hn0_15 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4428) (fg_km1_d2 hn hn0_18 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4432) (fg_km2_d2 hn hn1_15 hr1_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4428)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_16 hr0_16 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4436 rfl (le_of_ble rfl) s_M8_rim_p_4428) (fg_km2_d2 hn hn0_16 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4428) (fg_km1_d2 hn hn0_18 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4413) (fg_km2_d2 hn hn1_16 hr1_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4428)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rim_p_4441 : FcLB (evalCNF [[8, 9], [8, 16], [11, 16], [14, 15], [14, 18], [9, 10, 18], [10, 11, 15]]) 11 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4440

theorem s_M8_rim_p_4442 : FcLB (evalCNF [[8, 9], [11, 16], [14, 15], [14, 18], [1, 8, 16], [9, 10, 18], [10, 11, 15]]) 12 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4441

theorem s_M8_rim_p_4443 : FcLB (evalCNF [[8, 9], [11, 16], [14, 15], [1, 8, 16], [7, 14, 18], [9, 10, 18], [10, 11, 15]]) 13 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4442

theorem s_M8_rim_p_4444 : FcLB (evalCNF [[11, 16], [14, 15], [1, 8, 16], [2, 8, 9], [7, 14, 18], [9, 10, 18], [10, 11, 15]]) 14 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4443

theorem s_M8_rim_p_4445 : FcLB (evalCNF [[11, 16], [0, 14, 15], [1, 8, 16], [2, 8, 9], [7, 14, 18], [9, 10, 18], [10, 11, 15]]) 15 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4444

theorem s_M8_rim_p_4446 : FcLB (evalCNF [[8, 9], [8, 16], [14, 15], [14, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16]]) 12 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4441

theorem s_M8_rim_p_4447 : FcLB (evalCNF [[8, 16], [14, 15], [14, 18], [2, 8, 9], [9, 10, 18], [10, 11, 15], [11, 12, 16]]) 13 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4446

theorem s_M8_rim_p_4448 : FcLB (evalCNF [[14, 15], [14, 18], [1, 8, 16], [2, 8, 9], [9, 10, 18], [10, 11, 15], [11, 12, 16]]) 14 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4447

theorem s_M8_rim_p_4449 : FcLB (evalCNF [[14, 15], [1, 8, 16], [2, 8, 9], [7, 14, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16]]) 15 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4448

theorem s_M8_rim_p_4450 : FcLB (evalCNF [[8, 9], [8, 16], [11, 16], [14, 15], [7, 14, 18], [9, 10, 18], [10, 11, 15]]) 12 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4421

theorem s_M8_rim_p_4451 : FcLB (evalCNF [[8, 9], [8, 16], [11, 16], [0, 14, 15], [7, 14, 18], [9, 10, 18], [10, 11, 15]]) 13 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4450

theorem s_M8_rim_p_4452 : FcLB (evalCNF [[8, 16], [11, 16], [0, 14, 15], [2, 8, 9], [7, 14, 18], [9, 10, 18], [10, 11, 15]]) 14 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4451

theorem s_M8_rim_p_4453 : FcLB (evalCNF [[8, 16], [0, 14, 15], [2, 8, 9], [7, 14, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16]]) 15 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4452

theorem s_M8_rim_p_4454 : FcLB (evalCNF [[8, 16], [11, 16], [14, 15], [14, 18], [2, 8, 9], [9, 10, 18], [10, 11, 15]]) 12 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4421

theorem s_M8_rim_p_4455 : FcLB (evalCNF [[8, 16], [14, 15], [14, 18], [2, 8, 9], [9, 10, 18], [10, 11, 15], [11, 12, 16]]) 13 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4454

theorem s_M8_rim_p_4456 : FcLB (evalCNF [[14, 15], [14, 18], [1, 8, 16], [2, 8, 9], [9, 10, 18], [10, 11, 15], [11, 12, 16]]) 14 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4455

theorem s_M8_rim_p_4457 : FcLB (evalCNF [[14, 18], [0, 14, 15], [1, 8, 16], [2, 8, 9], [9, 10, 18], [10, 11, 15], [11, 12, 16]]) 15 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4456

set_option maxHeartbeats 4000000 in
theorem s_M8_rim_p_4458 : FcLB (evalCNF [[0, 14, 15], [1, 8, 16], [2, 8, 9], [7, 14, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16]]) 17 :=
  have hn : isNormCNF [[0, 14, 15], [1, 8, 16], [2, 8, 9], [7, 14, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16]] = true := rfl
  have hr0_0 : restrictCNF [[0, 14, 15], [1, 8, 16], [2, 8, 9], [7, 14, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16]] 0 false = [[14, 15], [1, 8, 16], [2, 8, 9], [7, 14, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16]] := rfl
  have hn0_0 : isNormCNF [[14, 15], [1, 8, 16], [2, 8, 9], [7, 14, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16]] = true := rfl
  have hr1_0 : restrictCNF [[0, 14, 15], [1, 8, 16], [2, 8, 9], [7, 14, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16]] 0 true = [[1, 8, 16], [2, 8, 9], [7, 14, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16]] := rfl
  have hn1_0 : isNormCNF [[1, 8, 16], [2, 8, 9], [7, 14, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16]] = true := rfl
  have hr0_1 : restrictCNF [[0, 14, 15], [1, 8, 16], [2, 8, 9], [7, 14, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16]] 1 false = [[8, 16], [0, 14, 15], [2, 8, 9], [7, 14, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16]] := rfl
  have hn0_1 : isNormCNF [[8, 16], [0, 14, 15], [2, 8, 9], [7, 14, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16]] = true := rfl
  have hr1_1 : restrictCNF [[0, 14, 15], [1, 8, 16], [2, 8, 9], [7, 14, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16]] 1 true = [[0, 14, 15], [2, 8, 9], [7, 14, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16]] := rfl
  have hn1_1 : isNormCNF [[0, 14, 15], [2, 8, 9], [7, 14, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16]] = true := rfl
  have hr0_2 : restrictCNF [[0, 14, 15], [1, 8, 16], [2, 8, 9], [7, 14, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16]] 2 false = [[8, 9], [0, 14, 15], [1, 8, 16], [7, 14, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16]] := rfl
  have hn0_2 : isNormCNF [[8, 9], [0, 14, 15], [1, 8, 16], [7, 14, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16]] = true := rfl
  have hr1_2 : restrictCNF [[0, 14, 15], [1, 8, 16], [2, 8, 9], [7, 14, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16]] 2 true = [[0, 14, 15], [1, 8, 16], [7, 14, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16]] := rfl
  have hn1_2 : isNormCNF [[0, 14, 15], [1, 8, 16], [7, 14, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16]] = true := rfl
  have hr0_7 : restrictCNF [[0, 14, 15], [1, 8, 16], [2, 8, 9], [7, 14, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16]] 7 false = [[14, 18], [0, 14, 15], [1, 8, 16], [2, 8, 9], [9, 10, 18], [10, 11, 15], [11, 12, 16]] := rfl
  have hn0_7 : isNormCNF [[14, 18], [0, 14, 15], [1, 8, 16], [2, 8, 9], [9, 10, 18], [10, 11, 15], [11, 12, 16]] = true := rfl
  have hr1_7 : restrictCNF [[0, 14, 15], [1, 8, 16], [2, 8, 9], [7, 14, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16]] 7 true = [[0, 14, 15], [1, 8, 16], [2, 8, 9], [9, 10, 18], [10, 11, 15], [11, 12, 16]] := rfl
  have hn1_7 : isNormCNF [[0, 14, 15], [1, 8, 16], [2, 8, 9], [9, 10, 18], [10, 11, 15], [11, 12, 16]] = true := rfl
  have hr0_8 : restrictCNF [[0, 14, 15], [1, 8, 16], [2, 8, 9], [7, 14, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16]] 8 false = [[1, 16], [2, 9], [0, 14, 15], [7, 14, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16]] := rfl
  have hr1_8 : restrictCNF [[0, 14, 15], [1, 8, 16], [2, 8, 9], [7, 14, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16]] 8 true = [[0, 14, 15], [7, 14, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16]] := rfl
  have hn1_8 : isNormCNF [[0, 14, 15], [7, 14, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16]] = true := rfl
  have hr0_9 : restrictCNF [[0, 14, 15], [1, 8, 16], [2, 8, 9], [7, 14, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16]] 9 false = [[2, 8], [10, 18], [0, 14, 15], [1, 8, 16], [7, 14, 18], [10, 11, 15], [11, 12, 16]] := rfl
  have hn0_9 : isNormCNF [[2, 8], [10, 18], [0, 14, 15], [1, 8, 16], [7, 14, 18], [10, 11, 15], [11, 12, 16]] = true := rfl
  have hr1_9 : restrictCNF [[0, 14, 15], [1, 8, 16], [2, 8, 9], [7, 14, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16]] 9 true = [[0, 14, 15], [1, 8, 16], [7, 14, 18], [10, 11, 15], [11, 12, 16]] := rfl
  have hn1_9 : isNormCNF [[0, 14, 15], [1, 8, 16], [7, 14, 18], [10, 11, 15], [11, 12, 16]] = true := rfl
  have hr0_10 : restrictCNF [[0, 14, 15], [1, 8, 16], [2, 8, 9], [7, 14, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16]] 10 false = [[9, 18], [11, 15], [0, 14, 15], [1, 8, 16], [2, 8, 9], [7, 14, 18], [11, 12, 16]] := rfl
  have hn0_10 : isNormCNF [[9, 18], [11, 15], [0, 14, 15], [1, 8, 16], [2, 8, 9], [7, 14, 18], [11, 12, 16]] = true := rfl
  have hr1_10 : restrictCNF [[0, 14, 15], [1, 8, 16], [2, 8, 9], [7, 14, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16]] 10 true = [[0, 14, 15], [1, 8, 16], [2, 8, 9], [7, 14, 18], [11, 12, 16]] := rfl
  have hn1_10 : isNormCNF [[0, 14, 15], [1, 8, 16], [2, 8, 9], [7, 14, 18], [11, 12, 16]] = true := rfl
  have hr0_11 : restrictCNF [[0, 14, 15], [1, 8, 16], [2, 8, 9], [7, 14, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16]] 11 false = [[10, 15], [12, 16], [0, 14, 15], [1, 8, 16], [2, 8, 9], [7, 14, 18], [9, 10, 18]] := rfl
  have hn0_11 : isNormCNF [[10, 15], [12, 16], [0, 14, 15], [1, 8, 16], [2, 8, 9], [7, 14, 18], [9, 10, 18]] = true := rfl
  have hr1_11 : restrictCNF [[0, 14, 15], [1, 8, 16], [2, 8, 9], [7, 14, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16]] 11 true = [[0, 14, 15], [1, 8, 16], [2, 8, 9], [7, 14, 18], [9, 10, 18]] := rfl
  have hn1_11 : isNormCNF [[0, 14, 15], [1, 8, 16], [2, 8, 9], [7, 14, 18], [9, 10, 18]] = true := rfl
  have hr0_12 : restrictCNF [[0, 14, 15], [1, 8, 16], [2, 8, 9], [7, 14, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16]] 12 false = [[11, 16], [0, 14, 15], [1, 8, 16], [2, 8, 9], [7, 14, 18], [9, 10, 18], [10, 11, 15]] := rfl
  have hn0_12 : isNormCNF [[11, 16], [0, 14, 15], [1, 8, 16], [2, 8, 9], [7, 14, 18], [9, 10, 18], [10, 11, 15]] = true := rfl
  have hr1_12 : restrictCNF [[0, 14, 15], [1, 8, 16], [2, 8, 9], [7, 14, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16]] 12 true = [[0, 14, 15], [1, 8, 16], [2, 8, 9], [7, 14, 18], [9, 10, 18], [10, 11, 15]] := rfl
  have hn1_12 : isNormCNF [[0, 14, 15], [1, 8, 16], [2, 8, 9], [7, 14, 18], [9, 10, 18], [10, 11, 15]] = true := rfl
  have hr0_14 : restrictCNF [[0, 14, 15], [1, 8, 16], [2, 8, 9], [7, 14, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16]] 14 false = [[0, 15], [7, 18], [1, 8, 16], [2, 8, 9], [9, 10, 18], [10, 11, 15], [11, 12, 16]] := rfl
  have hn0_14 : isNormCNF [[0, 15], [7, 18], [1, 8, 16], [2, 8, 9], [9, 10, 18], [10, 11, 15], [11, 12, 16]] = true := rfl
  have hr1_14 : restrictCNF [[0, 14, 15], [1, 8, 16], [2, 8, 9], [7, 14, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16]] 14 true = [[1, 8, 16], [2, 8, 9], [9, 10, 18], [10, 11, 15], [11, 12, 16]] := rfl
  have hn1_14 : isNormCNF [[1, 8, 16], [2, 8, 9], [9, 10, 18], [10, 11, 15], [11, 12, 16]] = true := rfl
  have hr0_15 : restrictCNF [[0, 14, 15], [1, 8, 16], [2, 8, 9], [7, 14, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16]] 15 false = [[0, 14], [10, 11], [1, 8, 16], [2, 8, 9], [7, 14, 18], [9, 10, 18], [11, 12, 16]] := rfl
  have hn0_15 : isNormCNF [[0, 14], [10, 11], [1, 8, 16], [2, 8, 9], [7, 14, 18], [9, 10, 18], [11, 12, 16]] = true := rfl
  have hr1_15 : restrictCNF [[0, 14, 15], [1, 8, 16], [2, 8, 9], [7, 14, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16]] 15 true = [[1, 8, 16], [2, 8, 9], [7, 14, 18], [9, 10, 18], [11, 12, 16]] := rfl
  have hn1_15 : isNormCNF [[1, 8, 16], [2, 8, 9], [7, 14, 18], [9, 10, 18], [11, 12, 16]] = true := rfl
  have hr0_16 : restrictCNF [[0, 14, 15], [1, 8, 16], [2, 8, 9], [7, 14, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16]] 16 false = [[1, 8], [11, 12], [0, 14, 15], [2, 8, 9], [7, 14, 18], [9, 10, 18], [10, 11, 15]] := rfl
  have hn0_16 : isNormCNF [[1, 8], [11, 12], [0, 14, 15], [2, 8, 9], [7, 14, 18], [9, 10, 18], [10, 11, 15]] = true := rfl
  have hr1_16 : restrictCNF [[0, 14, 15], [1, 8, 16], [2, 8, 9], [7, 14, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16]] 16 true = [[0, 14, 15], [2, 8, 9], [7, 14, 18], [9, 10, 18], [10, 11, 15]] := rfl
  have hn1_16 : isNormCNF [[0, 14, 15], [2, 8, 9], [7, 14, 18], [9, 10, 18], [10, 11, 15]] = true := rfl
  have hr0_18 : restrictCNF [[0, 14, 15], [1, 8, 16], [2, 8, 9], [7, 14, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16]] 18 false = [[7, 14], [9, 10], [0, 14, 15], [1, 8, 16], [2, 8, 9], [10, 11, 15], [11, 12, 16]] := rfl
  have hn0_18 : isNormCNF [[7, 14], [9, 10], [0, 14, 15], [1, 8, 16], [2, 8, 9], [10, 11, 15], [11, 12, 16]] = true := rfl
  have hr1_18 : restrictCNF [[0, 14, 15], [1, 8, 16], [2, 8, 9], [7, 14, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16]] 18 true = [[0, 14, 15], [1, 8, 16], [2, 8, 9], [10, 11, 15], [11, 12, 16]] := rfl
  have hn1_18 : isNormCNF [[0, 14, 15], [1, 8, 16], [2, 8, 9], [10, 11, 15], [11, 12, 16]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 7, 8, 9, 10, 11, 12, 14, 15, 16, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_M8_rim_p_4453) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_M8_rim_p_4388) (fg_km2_d2 hn hn1_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_M8_rim_p_4453) (fg_km2_d2 hn hn1_0 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_M8_rim_p_4388)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_M8_rim_p_4425) (fg_km2_d2 hn hn0_0 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_M8_rim_p_4385) (fg_km2_d2 hn hn1_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_M8_rim_p_4425) (fg_km2_d2 hn hn1_0 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_M8_rim_p_4385)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_M8_rim_p_4449) (fg_km1_d2 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_M8_rim_p_4449) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_M8_rim_p_4404) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_M8_rim_p_4404)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_4297) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_4449) (fg_km2_d2 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_4297) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_4404)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_4341) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_4449) (fg_km2_d2 hn hn1_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_4341) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_4404)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_4334) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_4449) (fg_km2_d2 hn hn1_0 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_4334) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_4404)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4305) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4449) (fg_km2_d2 hn hn1_0 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4305) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4404)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4445) (fg_km2_d2 hn hn0_0 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4381) (fg_km2_d2 hn hn1_0 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4445) (fg_km2_d2 hn hn1_0 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4381)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4368) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_M8_rim_p_4449) (fg_km2_d2 hn hn1_0 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4368) (fg_km4 hn hn1_0 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4368)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4311) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_M8_rim_p_4449) (fg_km2_d2 hn hn1_0 hr1_0 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4311) (fg_km4 hn hn1_0 hr1_0 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4311)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4375) (fg_km1_d2 hn hn1_16 hr0_0 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4449) (fg_km2_d2 hn hn1_0 hr1_0 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4375) (fg_km1_d2 hn hn1_16 hr1_0 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4404)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_0 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4449) (fg_km1_d2 hn hn1_18 hr0_0 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4449) (fg_km1_d2 hn hn0_18 hr1_0 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4404) (fg_km1_d2 hn hn1_18 hr1_0 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4404)) forall_mem_nil)))))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_M8_rim_p_4425) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_M8_rim_p_4385) (fg_km2_d2 hn hn1_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_M8_rim_p_4425) (fg_km2_d2 hn hn1_1 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_M8_rim_p_4385)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_M8_rim_p_4453) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_M8_rim_p_4453) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_M8_rim_p_4388) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_M8_rim_p_4388)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_4297) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_M8_rim_p_4453) (fg_km2_d2 hn hn1_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_4297) (fg_km4 hn hn1_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_4297)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_4341) (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_4453) (fg_km2_d2 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_4341) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_4388)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_4334) (fg_km1_d2 hn hn1_10 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_4453) (fg_km2_d2 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_4334) (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_4388)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4305) (fg_km1_d2 hn hn1_11 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4453) (fg_km2_d2 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4305) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4388)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4445) (fg_km2_d2 hn hn0_1 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4381) (fg_km2_d2 hn hn1_1 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4445) (fg_km2_d2 hn hn1_1 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4381)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4368) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4453) (fg_km2_d2 hn hn1_1 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4368) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4388)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4311) (fg_km1_d2 hn hn1_15 hr0_1 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4453) (fg_km2_d2 hn hn1_1 hr1_1 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4311) (fg_km1_d2 hn hn1_15 hr1_1 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4388)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_1 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4453) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_M8_rim_p_4453) (fg_km1_d2 hn hn0_16 hr1_1 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4388) (fg_km4 hn hn1_1 hr1_1 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4375)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_1 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4453) (fg_km1_d2 hn hn1_18 hr0_1 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4453) (fg_km1_d2 hn hn0_18 hr1_1 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4388) (fg_km1_d2 hn hn1_18 hr1_1 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4388)) forall_mem_nil))))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_M8_rim_p_4425) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_M8_rim_p_4425) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_M8_rim_p_4385) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_M8_rim_p_4385)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_4297) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_M8_rim_p_4425) (fg_km2_d2 hn hn1_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_4297) (fg_km4 hn hn1_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_4297)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_4341) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_M8_rim_p_4425) (fg_km2_d2 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_4341) (fg_km4 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_4341)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_4334) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_4425) (fg_km2_d2 hn hn1_2 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_4334) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_4385)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4425) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4425) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4385) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4385)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4445) (fg_km2_d2 hn hn0_2 hr0_2 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4381) (fg_km2_d2 hn hn1_2 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4445) (fg_km2_d2 hn hn1_2 hr1_2 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4381)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4368) (fg_km1_d2 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4425) (fg_km2_d2 hn hn1_2 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4368) (fg_km1_d2 hn hn1_14 hr1_2 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4385)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4311) (fg_km1_d2 hn hn1_15 hr0_2 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4425) (fg_km2_d2 hn hn1_2 hr1_2 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4311) (fg_km1_d2 hn hn1_15 hr1_2 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4385)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_2 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4425) (fg_km1_d2 hn hn1_16 hr0_2 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4425) (fg_km1_d2 hn hn0_16 hr1_2 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4385) (fg_km1_d2 hn hn1_16 hr1_2 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4385)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_2 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4425) (fg_km1_d2 hn hn1_18 hr0_2 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4425) (fg_km1_d2 hn hn0_18 hr1_2 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4385) (fg_km1_d2 hn hn1_18 hr1_2 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4385)) forall_mem_nil)))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_4297) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_4457) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_4297) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_4396)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_4341) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_4457) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_4341) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_4396)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_4334) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_4457) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_4334) (fg_km1_d2 hn hn1_10 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_4396)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4305) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4457) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4305) (fg_km1_d2 hn hn1_11 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4396)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4445) (fg_km2_d2 hn hn0_7 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4381) (fg_km2_d2 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4445) (fg_km2_d2 hn hn1_7 hr1_7 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4381)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4368) (fg_km1_d1 hn hr0_7 rfl (le_of_ble rfl) s_M8_rim_p_4457) (fg_km2_d2 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4368) (fg_km4 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4368)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4311) (fg_km1_d2 hn hn1_15 hr0_7 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4457) (fg_km2_d2 hn hn1_7 hr1_7 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4311) (fg_km1_d2 hn hn1_15 hr1_7 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4396)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4375) (fg_km1_d2 hn hn1_16 hr0_7 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4457) (fg_km2_d2 hn hn1_7 hr1_7 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4375) (fg_km1_d2 hn hn1_16 hr1_7 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4396)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4411) (fg_km1_d1 hn hr0_7 rfl (le_of_ble rfl) s_M8_rim_p_4457) (fg_km2_d2 hn hn1_7 hr1_7 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4411) (fg_km4 hn hn1_7 hr1_7 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4411)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_4297) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_4297) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_4341) (fg_km3 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_4297)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_4297) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_4297) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_4334) (fg_km3 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_4297)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4297) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4297) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4305) (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4297)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4297) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4297) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4445) (fg_km2_d2 hn hn1_8 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4381)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4297) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4297) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4368) (fg_km3 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4297)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4297) (fg_km1_d2 hn hn1_15 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4297) (fg_km2_d2 hn hn1_8 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4311) (fg_km3 hn hn1_15 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4297)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4297) (fg_km1_d2 hn hn1_16 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4297) (fg_km2_d2 hn hn1_8 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4375) (fg_km3 hn hn1_16 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4297)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4297) (fg_km1_d2 hn hn1_18 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4297) (fg_km2_d2 hn hn1_8 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4411) (fg_km3 hn hn1_18 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4297)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_4334) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_4341) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_4334) (fg_km4 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_4334)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4341) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4341) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4305) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4341)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4341) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4341) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4445) (fg_km2_d2 hn hn1_9 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4381)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4368) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4341) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4368) (fg_km4 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4368)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4311) (fg_km1_d2 hn hn1_15 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4341) (fg_km2_d2 hn hn1_9 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4311) (fg_km4 hn hn1_9 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4311)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4341) (fg_km1_d2 hn hn1_16 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4341) (fg_km2_d2 hn hn1_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4375) (fg_km3 hn hn1_16 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4341)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4341) (fg_km1_d2 hn hn1_18 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4341) (fg_km2_d2 hn hn1_9 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4411) (fg_km3 hn hn1_18 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4341)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4334) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4334) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4305) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4334)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4334) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4334) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4445) (fg_km2_d2 hn hn1_10 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4381)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4334) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4334) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4368) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4334)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4334) (fg_km1_d2 hn hn1_15 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4334) (fg_km2_d2 hn hn1_10 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4311) (fg_km3 hn hn1_15 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4334)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4334) (fg_km1_d2 hn hn1_16 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4334) (fg_km2_d2 hn hn1_10 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4375) (fg_km3 hn hn1_16 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4334)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4334) (fg_km1_d2 hn hn1_18 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4334) (fg_km2_d2 hn hn1_10 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4411) (fg_km3 hn hn1_18 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4334)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4445) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4381) (fg_km2_d1 hn hr0_12 rfl (le_of_ble rfl) s_M8_rim_p_4445) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4305)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4368) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4305) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4368) (fg_km4 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4368)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4311) (fg_km1_d2 hn hn1_15 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4305) (fg_km2_d2 hn hn1_11 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4311) (fg_km4 hn hn1_11 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4311)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4305) (fg_km1_d2 hn hn1_16 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4305) (fg_km2_d2 hn hn1_11 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4375) (fg_km3 hn hn1_16 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4305)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4305) (fg_km1_d2 hn hn1_18 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4305) (fg_km2_d2 hn hn1_11 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4411) (fg_km3 hn hn1_18 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4305)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4368) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4445) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4368) (fg_km1_d2 hn hn1_14 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4381)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4311) (fg_km1_d2 hn hn1_15 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4445) (fg_km2_d2 hn hn1_12 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4311) (fg_km1_d2 hn hn1_15 hr1_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4381)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4445) (fg_km1_d1 hn hr0_12 rfl (le_of_ble rfl) s_M8_rim_p_4445) (fg_km1_d2 hn hn0_16 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4381) (fg_km4 hn hn1_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4375)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4445) (fg_km1_d2 hn hn1_18 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4445) (fg_km1_d2 hn hn0_18 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4381) (fg_km1_d2 hn hn1_18 hr1_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4381)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4368) (fg_km1_d2 hn hn1_15 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4368) (fg_km2_d2 hn hn1_14 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4311) (fg_km3 hn hn1_15 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4368)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4368) (fg_km1_d2 hn hn1_16 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4368) (fg_km2_d2 hn hn1_14 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4375) (fg_km3 hn hn1_16 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4368)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4368) (fg_km1_d2 hn hn1_18 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4368) (fg_km2_d2 hn hn1_14 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4411) (fg_km3 hn hn1_18 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4368)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4311) (fg_km1_d2 hn hn1_16 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4311) (fg_km2_d2 hn hn1_15 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4375) (fg_km3 hn hn1_16 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4311)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4311) (fg_km1_d2 hn hn1_18 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4311) (fg_km2_d2 hn hn1_15 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4411) (fg_km3 hn hn1_18 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4311)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4375) (fg_km1_d2 hn hn1_18 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4375) (fg_km2_d2 hn hn1_16 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4411) (fg_km3 hn hn1_18 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4375)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rim_p_4459 : FcLB (evalCNF [[0, 14, 15], [1, 8, 16], [2, 8, 9], [7, 14, 18], [10, 11, 15], [11, 12, 16], [3, 9, 10, 18]]) 18 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4458

theorem s_M8_rim_p_4460 : FcLB (evalCNF [[0, 14, 15], [1, 8, 16], [2, 8, 9], [10, 11, 15], [11, 12, 16], [3, 9, 10, 18], [7, 13, 14, 18]]) 19 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4459

theorem s_M8_rim_p_4461 : FcLB (evalCNF [[0, 14, 15], [1, 8, 16], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17], [3, 9, 10, 18], [7, 13, 14, 18]]) 20 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4460

theorem s_M8_rim_p_4462 : FcLB (evalCNF [[0, 14], [8, 16], [10, 11], [12, 13], [9, 10, 18], [11, 12, 16], [7, 13, 14, 18]]) 14 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3261

theorem s_M8_rim_p_4463 : FcLB (evalCNF [[0, 14], [8, 16], [10, 11], [9, 10, 18], [11, 12, 16], [12, 13, 17], [7, 13, 14, 18]]) 15 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4462

theorem s_M8_rim_p_4464 : FcLB (evalCNF [[8, 16], [9, 18], [11, 15], [12, 13], [14, 15], [11, 12, 16], [13, 14, 18]]) 11 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2252

theorem s_M8_rim_p_4465 : FcLB (evalCNF [[8, 16], [9, 18], [11, 15], [12, 13], [13, 18], [11, 12, 16]]) 10 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_2266 s_M8_rim_p_2267

theorem s_M8_rim_p_4466 : FcLB (evalCNF [[8, 16], [9, 18], [11, 15], [12, 13], [11, 12, 16], [13, 14, 18]]) 11 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4465

theorem s_M8_rim_p_4467 : FcLB (evalCNF [[8, 16], [9, 18], [11, 15], [12, 13], [0, 14, 15], [11, 12, 16], [13, 14, 18]]) 13 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_4464 s_M8_rim_p_4466

theorem s_M8_rim_p_4468 : FcLB (evalCNF [[8, 16], [9, 18], [11, 15], [12, 13], [0, 14, 15], [11, 12, 16], [7, 13, 14, 18]]) 14 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4467

theorem s_M8_rim_p_4469 : FcLB (evalCNF [[8, 16], [9, 18], [11, 15], [0, 14, 15], [11, 12, 16], [12, 13, 17], [7, 13, 14, 18]]) 15 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4468

theorem s_M8_rim_p_4470 : FcLB (evalCNF [[9, 10], [11, 16], [13, 14], [13, 17], [0, 14, 15], [10, 11, 15]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3797

theorem s_M8_rim_p_4471 : FcLB (evalCNF [[13], [0, 15], [10, 18], [11, 16], [10, 11, 15]]) 8 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2381

theorem s_M8_rim_p_4472 : FcLB (evalCNF [[0, 15], [10, 18], [11, 16], [13, 18], [10, 11, 15]]) 8 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2381

theorem s_M8_rim_p_4473 : FcLB (evalCNF [[0, 15], [10, 18], [11, 16], [13, 17], [13, 18], [10, 11, 15]]) 10 :=
  cnf_split2 (v := 17) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_4471 s_M8_rim_p_4472

theorem s_M8_rim_p_4474 : FcLB (evalCNF [[0, 15], [11, 16], [13, 17], [13, 18], [9, 10, 18], [10, 11, 15]]) 11 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4473

theorem s_M8_rim_p_4475 : FcLB (evalCNF [[0, 14], [10, 11], [11, 16], [13, 17], [9, 10, 18], [13, 14, 18]]) 11 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2342

theorem s_M8_rim_p_4476 : FcLB (evalCNF [[11], [9, 18], [13, 17], [14, 15], [13, 14, 18]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1083

theorem s_M8_rim_p_4477 : FcLB (evalCNF [[9, 18], [11, 15], [13, 17], [14, 15], [13, 14, 18]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1083

theorem s_M8_rim_p_4478 : FcLB (evalCNF [[9, 18], [11, 15], [11, 16], [13, 17], [14, 15], [13, 14, 18]]) 10 :=
  cnf_split2 (v := 16) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_4476 s_M8_rim_p_4477

theorem s_M8_rim_p_4479 : FcLB (evalCNF [[9, 18], [11, 15], [11, 16], [13, 17], [0, 14, 15], [13, 14, 18]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4478

theorem s_M8_rim_p_4480 : FcLB (evalCNF [[13, 17], [0, 14, 15], [9, 10, 18], [13, 14, 18]]) 9 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2953

theorem s_M8_rim_p_4481 : FcLB (evalCNF [[10, 15], [10, 18], [14, 18], [0, 14, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_4482 : FcLB (evalCNF [[10, 15], [14, 18], [0, 14, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_4483 : FcLB (evalCNF [[10, 15], [14, 18], [0, 14, 15], [9, 10, 18]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_4481 s_M8_rim_p_4482

theorem s_M8_rim_p_4484 : FcLB (evalCNF [[10, 15], [0, 14, 15], [9, 10, 18], [13, 14, 18]]) 8 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4483

theorem s_M8_rim_p_4485 : FcLB (evalCNF [[10, 15], [13, 17], [0, 14, 15], [9, 10, 18], [13, 14, 18]]) 9 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4484

theorem s_M8_rim_p_4486 : FcLB (evalCNF [[16], [10, 15], [13, 17], [0, 14, 15], [9, 10, 18], [13, 14, 18]]) 10 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4485

theorem s_M8_rim_p_4487 : FcLB (evalCNF [[10, 11], [10, 18], [11, 16], [13, 17], [13, 14, 18]]) 8 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2865

theorem s_M8_rim_p_4488 : FcLB (evalCNF [[10, 18], [11, 16], [13, 17], [10, 11, 15], [13, 14, 18]]) 9 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4487

theorem s_M8_rim_p_4489 : FcLB (evalCNF [[11, 16], [13, 17], [9, 10, 18], [10, 11, 15], [13, 14, 18]]) 10 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4488

theorem s_M8_rim_p_4490 : FcLB (evalCNF [[13, 17], [14, 15], [9, 10, 18], [10, 11, 15], [13, 14, 18]]) 10 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2393

theorem s_M8_rim_p_4491 : FcLB (evalCNF [[13, 17], [0, 14, 15], [9, 10, 18], [10, 11, 15], [13, 14, 18]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4490

theorem s_M8_rim_p_4492 : FcLB (evalCNF [[13, 14], [13, 17], [14, 15]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_4493 : FcLB (evalCNF [[11], [13, 14], [13, 17], [14, 15]]) 5 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4492

theorem s_M8_rim_p_4494 : FcLB (evalCNF [[11, 15], [13, 14], [13, 17], [14, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_4495 : FcLB (evalCNF [[11, 15], [11, 16], [13, 14], [13, 17], [14, 15]]) 7 :=
  cnf_split2 (v := 16) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_4493 s_M8_rim_p_4494

theorem s_M8_rim_p_4496 : FcLB (evalCNF [[11, 16], [13, 14], [13, 17], [14, 15], [10, 11, 15]]) 8 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4495

theorem s_M8_rim_p_4497 : FcLB (evalCNF [[11, 16], [13, 17], [14, 15], [10, 11, 15], [13, 14, 18]]) 9 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4496

theorem s_M8_rim_p_4498 : FcLB (evalCNF [[11, 16], [13, 17], [0, 14, 15], [10, 11, 15], [13, 14, 18]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4497

theorem s_M8_rim_p_4499 : FcLB (evalCNF [[10, 18], [11, 16], [14, 15], [10, 11, 15], [13, 14, 18]]) 9 :=
  cnf_split2 (v := 13) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_2186 s_M8_rim_p_2119

end FcKernel.Certs
