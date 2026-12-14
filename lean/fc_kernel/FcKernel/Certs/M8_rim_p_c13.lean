import FcKernel.CertHelpers
import FcKernel.Certs.M8_rim_p_c0
import FcKernel.Certs.M8_rim_p_c1
import FcKernel.Certs.M8_rim_p_c2
import FcKernel.Certs.M8_rim_p_c3
import FcKernel.Certs.M8_rim_p_c4
import FcKernel.Certs.M8_rim_p_c5
import FcKernel.Certs.M8_rim_p_c6
import FcKernel.Certs.M8_rim_p_c7
import FcKernel.Certs.M8_rim_p_c8
import FcKernel.Certs.M8_rim_p_c9
import FcKernel.Certs.M8_rim_p_c10
import FcKernel.Certs.M8_rim_p_c11
import FcKernel.Certs.M8_rim_p_c12

namespace FcKernel.Certs

theorem s_M8_rim_p_3250 : FcLB (evalCNF [[1, 16], [10, 11], [12, 13], [11, 12, 16]]) 7 :=
  cnf_f1_pair_cc (v1 := 10) (v2 := 13) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_1850 s_M8_rim_p_1825 s_M8_rim_p_3245 s_M8_rim_p_3247 s_M8_rim_p_3249

theorem s_M8_rim_p_3251 : FcLB (evalCNF [[14], [1, 16], [10, 11], [12, 13], [11, 12, 16]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3250

theorem s_M8_rim_p_3252 : FcLB (evalCNF [[1, 16], [10, 11], [12, 13], [13, 14], [11, 12, 16]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3250

theorem s_M8_rim_p_3253 : FcLB (evalCNF [[0, 14], [1, 16], [10, 11], [12, 13], [13, 14], [11, 12, 16]]) 10 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_3251 s_M8_rim_p_3252

theorem s_M8_rim_p_3254 : FcLB (evalCNF [[0, 14], [1, 16], [10, 11], [12, 13], [11, 12, 16], [13, 14, 18]]) 11 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3253

theorem s_M8_rim_p_3255 : FcLB (evalCNF [[0, 14], [1, 16], [10, 11], [12, 13], [9, 10, 18], [11, 12, 16], [13, 14, 18]]) 13 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_3243 s_M8_rim_p_3254

theorem s_M8_rim_p_3256 : FcLB (evalCNF [[0, 14], [1, 16], [10, 11], [9, 10, 18], [11, 12, 16], [12, 13, 17], [13, 14, 18]]) 14 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3255

theorem s_M8_rim_p_3257 : FcLB (evalCNF [[0, 14], [1, 16], [10, 11], [2, 9, 17], [9, 10, 18], [11, 12, 16], [12, 13, 17], [13, 14, 18]]) 16 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_3241 s_M8_rim_p_3256

theorem s_M8_rim_p_3258 : FcLB (evalCNF [[10, 11], [8, 9, 17], [9, 10, 18], [11, 12, 16], [12, 13, 17], [13, 14, 18]]) 13 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1639

theorem s_M8_rim_p_3259 : FcLB (evalCNF [[0, 14], [10, 11], [8, 9, 17], [9, 10, 18], [11, 12, 16], [12, 13, 17], [13, 14, 18]]) 14 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3258

theorem s_M8_rim_p_3260 : FcLB (evalCNF [[0, 14], [10, 11], [9, 10, 18], [11, 12, 16], [12, 13, 17], [13, 14, 18], [2, 8, 9, 17]]) 15 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3259

theorem s_M8_rim_p_3261 : FcLB (evalCNF [[0, 14], [8, 16], [10, 11], [12, 13], [9, 10, 18], [11, 12, 16], [13, 14, 18]]) 13 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_2277 s_M8_rim_p_2286

theorem s_M8_rim_p_3262 : FcLB (evalCNF [[0, 14], [8, 16], [10, 11], [9, 10, 18], [11, 12, 16], [12, 13, 17], [13, 14, 18]]) 14 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3261

theorem s_M8_rim_p_3263 : FcLB (evalCNF [[0, 14], [10, 11], [1, 8, 16], [9, 10, 18], [11, 12, 16], [12, 13, 17], [13, 14, 18]]) 15 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3262

theorem s_M8_rim_p_3264 : FcLB (evalCNF [[10, 11], [1, 8, 16], [9, 10, 18], [11, 12, 16], [12, 13, 17], [13, 14, 18], [2, 8, 9, 17]]) 16 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2884

theorem s_M8_rim_p_3265 : FcLB (evalCNF [[8, 17], [13, 18], [12, 13, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_3266 : FcLB (evalCNF [[8, 17], [13, 18]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1868

theorem s_M8_rim_p_3267 : FcLB (evalCNF [[12], [8, 17], [13, 18]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3266

theorem s_M8_rim_p_3268 : FcLB (evalCNF [[8, 17], [12, 16]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1872

theorem s_M8_rim_p_3269 : FcLB (evalCNF [[13], [8, 17], [12, 16]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3268

theorem s_M8_rim_p_3270 : FcLB (evalCNF [[13], [8, 17]]) 2 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_672

theorem s_M8_rim_p_3271 : FcLB (evalCNF [[12], [13], [8, 17]]) 3 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3270

theorem s_M8_rim_p_3272 : FcLB (evalCNF [[8, 17], [12, 16], [13, 18], [12, 13, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 16) (v2 := 18) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_3265 s_M8_rim_p_2822 s_M8_rim_p_3267 s_M8_rim_p_3269 s_M8_rim_p_3271

theorem s_M8_rim_p_3273 : FcLB (evalCNF [[8, 17], [12, 16], [13, 18], [1, 8, 16], [12, 13, 17]]) 9 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_140 s_M8_rim_p_3272

theorem s_M8_rim_p_3274 : FcLB (evalCNF [[12, 16], [13, 18], [1, 8, 16], [2, 8, 17], [12, 13, 17]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3273

theorem s_M8_rim_p_3275 : FcLB (evalCNF [[12, 16], [1, 8, 16], [2, 8, 17], [12, 13, 17], [13, 14, 18]]) 11 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3274

theorem s_M8_rim_p_3276 : FcLB (evalCNF [[0, 14], [12, 16], [1, 8, 16], [2, 8, 17], [12, 13, 17], [13, 14, 18]]) 12 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3275

theorem s_M8_rim_p_3277 : FcLB (evalCNF [[0, 14], [12, 16], [1, 8, 16], [12, 13, 17], [13, 14, 18], [2, 8, 9, 17]]) 13 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3276

theorem s_M8_rim_p_3278 : FcLB (evalCNF [[10], [0, 14], [12, 16], [1, 8, 16], [12, 13, 17], [13, 14, 18], [2, 8, 9, 17]]) 14 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3277

theorem s_M8_rim_p_3279 : FcLB (evalCNF [[9, 10], [9, 17], [10, 11], [11, 12], [12, 17]]) 7 :=
  have hn : isNormCNF [[9, 10], [9, 17], [10, 11], [11, 12], [12, 17]] = true := rfl
  have hr0_9 : restrictCNF [[9, 10], [9, 17], [10, 11], [11, 12], [12, 17]] 9 false = [[10], [17], [11, 12]] := rfl
  have hn0_9 : isNormCNF [[10], [17], [11, 12]] = true := rfl
  have hr1_9 : restrictCNF [[9, 10], [9, 17], [10, 11], [11, 12], [12, 17]] 9 true = [[10, 11], [11, 12], [12, 17]] := rfl
  have hn1_9 : isNormCNF [[10, 11], [11, 12], [12, 17]] = true := rfl
  have hr0_10 : restrictCNF [[9, 10], [9, 17], [10, 11], [11, 12], [12, 17]] 10 false = [[9], [11], [12, 17]] := rfl
  have hn0_10 : isNormCNF [[9], [11], [12, 17]] = true := rfl
  have hr1_10 : restrictCNF [[9, 10], [9, 17], [10, 11], [11, 12], [12, 17]] 10 true = [[9, 17], [11, 12], [12, 17]] := rfl
  have hr0_11 : restrictCNF [[9, 10], [9, 17], [10, 11], [11, 12], [12, 17]] 11 false = [[10], [12], [9, 17]] := rfl
  have hn0_11 : isNormCNF [[10], [12], [9, 17]] = true := rfl
  have hr1_11 : restrictCNF [[9, 10], [9, 17], [10, 11], [11, 12], [12, 17]] 11 true = [[9, 10], [9, 17], [12, 17]] := rfl
  have hn1_11 : isNormCNF [[9, 10], [9, 17], [12, 17]] = true := rfl
  have hr0_12 : restrictCNF [[9, 10], [9, 17], [10, 11], [11, 12], [12, 17]] 12 false = [[11], [17], [9, 10]] := rfl
  have hn0_12 : isNormCNF [[11], [17], [9, 10]] = true := rfl
  have hr1_12 : restrictCNF [[9, 10], [9, 17], [10, 11], [11, 12], [12, 17]] 12 true = [[9, 10], [9, 17], [10, 11]] := rfl
  have hn1_12 : isNormCNF [[9, 10], [9, 17], [10, 11]] = true := rfl
  have hr0_17 : restrictCNF [[9, 10], [9, 17], [10, 11], [11, 12], [12, 17]] 17 false = [[9], [12], [10, 11]] := rfl
  have hn0_17 : isNormCNF [[9], [12], [10, 11]] = true := rfl
  have hr1_17 : restrictCNF [[9, 10], [9, 17], [10, 11], [11, 12], [12, 17]] 17 true = [[9, 10], [10, 11], [11, 12]] := rfl
  have hn1_17 : isNormCNF [[9, 10], [10, 11], [11, 12]] = true := rfl
  cnf_first_gate (vs := [9, 10, 11, 12, 17]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_870 rfl (le_of_ble rfl) s_M8_rim_p_840) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_840) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_868) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_840)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_869 rfl (le_of_ble rfl) s_M8_rim_p_868) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_572) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_868) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_868)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1583 rfl (le_of_ble rfl) s_M8_rim_p_1574) (fg_km2_d2 hn hn0_9 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1574) (fg_km1_d2 hn hn0_12 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_868) (fg_km2_d2 hn hn1_9 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1574)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_9 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_869 rfl (le_of_ble rfl) s_M8_rim_p_868) (fg_km2_d2 hn hn0_9 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1235) (fg_km1_d2 hn hn0_17 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_868) (fg_km1_d2 hn hn1_17 hr1_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_868)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_870 rfl (le_of_ble rfl) s_M8_rim_p_840) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_572) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_840) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_840)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_870 rfl (le_of_ble rfl) s_M8_rim_p_840) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1574) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_840) (fg_km1_d2 hn hn1_12 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_840)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_10 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_870 rfl (le_of_ble rfl) s_M8_rim_p_840) (fg_km2_d2 hn hn0_10 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1235) (fg_km1_d2 hn hn0_17 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_840) (fg_km1_d2 hn hn1_17 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_840)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1583 rfl (le_of_ble rfl) s_M8_rim_p_1574) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1574) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_572) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1574)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1584 rfl (le_of_ble rfl) s_M8_rim_p_1235) (fg_km2_d2 hn hn0_11 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1235) (fg_km1_d2 hn hn0_17 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_572) (fg_km2_d2 hn hn1_11 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1235)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1583 rfl (le_of_ble rfl) s_M8_rim_p_1574) (fg_km2_d2 hn hn0_12 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1235) (fg_km1_d2 hn hn0_17 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1574) (fg_km1_d2 hn hn1_17 hr1_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1574)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_M8_rim_p_3280 : FcLB (evalCNF [[9, 10], [9, 17], [10, 11], [12, 17], [11, 12, 16]]) 8 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3279

theorem s_M8_rim_p_3281 : FcLB (evalCNF [[9, 10], [10, 11], [12, 17], [8, 9, 17], [11, 12, 16]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3280

theorem s_M8_rim_p_3282 : FcLB (evalCNF [[9, 10], [10, 11], [12, 17], [1, 8, 16], [8, 9, 17], [11, 12, 16]]) 11 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_3149 s_M8_rim_p_3281

theorem s_M8_rim_p_3283 : FcLB (evalCNF [[9, 10], [10, 11], [12, 17], [1, 8, 16], [11, 12, 16], [2, 8, 9, 17]]) 12 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3282

theorem s_M8_rim_p_3284 : FcLB (evalCNF [[9, 10], [10, 11], [1, 8, 16], [11, 12, 16], [12, 13, 17], [2, 8, 9, 17]]) 13 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3283

theorem s_M8_rim_p_3285 : FcLB (evalCNF [[10, 11], [1, 8, 16], [9, 10, 18], [11, 12, 16], [12, 13, 17], [2, 8, 9, 17]]) 14 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3284

theorem s_M8_rim_p_3286 : FcLB (evalCNF [[14], [10, 11], [1, 8, 16], [9, 10, 18], [11, 12, 16], [12, 13, 17], [2, 8, 9, 17]]) 15 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3285

theorem s_M8_rim_p_3287 : FcLB (evalCNF [[8, 16], [10, 11], [8, 9, 17], [9, 10, 18], [11, 12, 16], [12, 13, 17], [13, 14, 18]]) 14 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_467 s_M8_rim_p_528

theorem s_M8_rim_p_3288 : FcLB (evalCNF [[10, 11], [1, 8, 16], [8, 9, 17], [9, 10, 18], [11, 12, 16], [12, 13, 17], [13, 14, 18]]) 15 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3287

theorem s_M8_rim_p_3289 : FcLB (evalCNF [[0, 14], [10, 11], [1, 8, 16], [8, 9, 17], [9, 10, 18], [11, 12, 16], [12, 13, 17], [13, 14, 18]]) 16 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3288

theorem s_M8_rim_p_3290 : FcLB (evalCNF [[8, 16], [10, 11], [9, 10, 18], [11, 12, 16], [12, 13, 17], [13, 14, 18], [2, 8, 9, 17]]) 15 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3287

theorem s_M8_rim_p_3291 : FcLB (evalCNF [[0, 14], [8, 16], [10, 11], [9, 10, 18], [11, 12, 16], [12, 13, 17], [13, 14, 18], [2, 8, 9, 17]]) 16 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3290

set_option maxHeartbeats 4000000 in
theorem s_M8_rim_p_3292 : FcLB (evalCNF [[0, 14], [10, 11], [1, 8, 16], [9, 10, 18], [11, 12, 16], [12, 13, 17], [13, 14, 18], [2, 8, 9, 17]]) 18 :=
  have hn : isNormCNF [[0, 14], [10, 11], [1, 8, 16], [9, 10, 18], [11, 12, 16], [12, 13, 17], [13, 14, 18], [2, 8, 9, 17]] = true := rfl
  have hr0_0 : restrictCNF [[0, 14], [10, 11], [1, 8, 16], [9, 10, 18], [11, 12, 16], [12, 13, 17], [13, 14, 18], [2, 8, 9, 17]] 0 false = [[14], [10, 11], [1, 8, 16], [9, 10, 18], [11, 12, 16], [12, 13, 17], [2, 8, 9, 17]] := rfl
  have hn0_0 : isNormCNF [[14], [10, 11], [1, 8, 16], [9, 10, 18], [11, 12, 16], [12, 13, 17], [2, 8, 9, 17]] = true := rfl
  have hr1_0 : restrictCNF [[0, 14], [10, 11], [1, 8, 16], [9, 10, 18], [11, 12, 16], [12, 13, 17], [13, 14, 18], [2, 8, 9, 17]] 0 true = [[10, 11], [1, 8, 16], [9, 10, 18], [11, 12, 16], [12, 13, 17], [13, 14, 18], [2, 8, 9, 17]] := rfl
  have hn1_0 : isNormCNF [[10, 11], [1, 8, 16], [9, 10, 18], [11, 12, 16], [12, 13, 17], [13, 14, 18], [2, 8, 9, 17]] = true := rfl
  have hr0_1 : restrictCNF [[0, 14], [10, 11], [1, 8, 16], [9, 10, 18], [11, 12, 16], [12, 13, 17], [13, 14, 18], [2, 8, 9, 17]] 1 false = [[0, 14], [8, 16], [10, 11], [9, 10, 18], [11, 12, 16], [12, 13, 17], [13, 14, 18], [2, 8, 9, 17]] := rfl
  have hn0_1 : isNormCNF [[0, 14], [8, 16], [10, 11], [9, 10, 18], [11, 12, 16], [12, 13, 17], [13, 14, 18], [2, 8, 9, 17]] = true := rfl
  have hr1_1 : restrictCNF [[0, 14], [10, 11], [1, 8, 16], [9, 10, 18], [11, 12, 16], [12, 13, 17], [13, 14, 18], [2, 8, 9, 17]] 1 true = [[0, 14], [10, 11], [9, 10, 18], [11, 12, 16], [12, 13, 17], [13, 14, 18], [2, 8, 9, 17]] := rfl
  have hn1_1 : isNormCNF [[0, 14], [10, 11], [9, 10, 18], [11, 12, 16], [12, 13, 17], [13, 14, 18], [2, 8, 9, 17]] = true := rfl
  have hr0_2 : restrictCNF [[0, 14], [10, 11], [1, 8, 16], [9, 10, 18], [11, 12, 16], [12, 13, 17], [13, 14, 18], [2, 8, 9, 17]] 2 false = [[0, 14], [10, 11], [1, 8, 16], [8, 9, 17], [9, 10, 18], [11, 12, 16], [12, 13, 17], [13, 14, 18]] := rfl
  have hn0_2 : isNormCNF [[0, 14], [10, 11], [1, 8, 16], [8, 9, 17], [9, 10, 18], [11, 12, 16], [12, 13, 17], [13, 14, 18]] = true := rfl
  have hr1_2 : restrictCNF [[0, 14], [10, 11], [1, 8, 16], [9, 10, 18], [11, 12, 16], [12, 13, 17], [13, 14, 18], [2, 8, 9, 17]] 2 true = [[0, 14], [10, 11], [1, 8, 16], [9, 10, 18], [11, 12, 16], [12, 13, 17], [13, 14, 18]] := rfl
  have hn1_2 : isNormCNF [[0, 14], [10, 11], [1, 8, 16], [9, 10, 18], [11, 12, 16], [12, 13, 17], [13, 14, 18]] = true := rfl
  have hr0_8 : restrictCNF [[0, 14], [10, 11], [1, 8, 16], [9, 10, 18], [11, 12, 16], [12, 13, 17], [13, 14, 18], [2, 8, 9, 17]] 8 false = [[0, 14], [1, 16], [10, 11], [2, 9, 17], [9, 10, 18], [11, 12, 16], [12, 13, 17], [13, 14, 18]] := rfl
  have hn0_8 : isNormCNF [[0, 14], [1, 16], [10, 11], [2, 9, 17], [9, 10, 18], [11, 12, 16], [12, 13, 17], [13, 14, 18]] = true := rfl
  have hr1_8 : restrictCNF [[0, 14], [10, 11], [1, 8, 16], [9, 10, 18], [11, 12, 16], [12, 13, 17], [13, 14, 18], [2, 8, 9, 17]] 8 true = [[0, 14], [10, 11], [9, 10, 18], [11, 12, 16], [12, 13, 17], [13, 14, 18]] := rfl
  have hn1_8 : isNormCNF [[0, 14], [10, 11], [9, 10, 18], [11, 12, 16], [12, 13, 17], [13, 14, 18]] = true := rfl
  have hr0_9 : restrictCNF [[0, 14], [10, 11], [1, 8, 16], [9, 10, 18], [11, 12, 16], [12, 13, 17], [13, 14, 18], [2, 8, 9, 17]] 9 false = [[0, 14], [10, 11], [10, 18], [1, 8, 16], [2, 8, 17], [11, 12, 16], [12, 13, 17], [13, 14, 18]] := rfl
  have hn0_9 : isNormCNF [[0, 14], [10, 11], [10, 18], [1, 8, 16], [2, 8, 17], [11, 12, 16], [12, 13, 17], [13, 14, 18]] = true := rfl
  have hr1_9 : restrictCNF [[0, 14], [10, 11], [1, 8, 16], [9, 10, 18], [11, 12, 16], [12, 13, 17], [13, 14, 18], [2, 8, 9, 17]] 9 true = [[0, 14], [10, 11], [1, 8, 16], [11, 12, 16], [12, 13, 17], [13, 14, 18]] := rfl
  have hn1_9 : isNormCNF [[0, 14], [10, 11], [1, 8, 16], [11, 12, 16], [12, 13, 17], [13, 14, 18]] = true := rfl
  have hr0_10 : restrictCNF [[0, 14], [10, 11], [1, 8, 16], [9, 10, 18], [11, 12, 16], [12, 13, 17], [13, 14, 18], [2, 8, 9, 17]] 10 false = [[11], [0, 14], [9, 18], [1, 8, 16], [12, 13, 17], [13, 14, 18], [2, 8, 9, 17]] := rfl
  have hn0_10 : isNormCNF [[11], [0, 14], [9, 18], [1, 8, 16], [12, 13, 17], [13, 14, 18], [2, 8, 9, 17]] = true := rfl
  have hr1_10 : restrictCNF [[0, 14], [10, 11], [1, 8, 16], [9, 10, 18], [11, 12, 16], [12, 13, 17], [13, 14, 18], [2, 8, 9, 17]] 10 true = [[0, 14], [1, 8, 16], [11, 12, 16], [12, 13, 17], [13, 14, 18], [2, 8, 9, 17]] := rfl
  have hn1_10 : isNormCNF [[0, 14], [1, 8, 16], [11, 12, 16], [12, 13, 17], [13, 14, 18], [2, 8, 9, 17]] = true := rfl
  have hr0_11 : restrictCNF [[0, 14], [10, 11], [1, 8, 16], [9, 10, 18], [11, 12, 16], [12, 13, 17], [13, 14, 18], [2, 8, 9, 17]] 11 false = [[10], [0, 14], [12, 16], [1, 8, 16], [12, 13, 17], [13, 14, 18], [2, 8, 9, 17]] := rfl
  have hn0_11 : isNormCNF [[10], [0, 14], [12, 16], [1, 8, 16], [12, 13, 17], [13, 14, 18], [2, 8, 9, 17]] = true := rfl
  have hr1_11 : restrictCNF [[0, 14], [10, 11], [1, 8, 16], [9, 10, 18], [11, 12, 16], [12, 13, 17], [13, 14, 18], [2, 8, 9, 17]] 11 true = [[0, 14], [1, 8, 16], [9, 10, 18], [12, 13, 17], [13, 14, 18], [2, 8, 9, 17]] := rfl
  have hn1_11 : isNormCNF [[0, 14], [1, 8, 16], [9, 10, 18], [12, 13, 17], [13, 14, 18], [2, 8, 9, 17]] = true := rfl
  have hr0_12 : restrictCNF [[0, 14], [10, 11], [1, 8, 16], [9, 10, 18], [11, 12, 16], [12, 13, 17], [13, 14, 18], [2, 8, 9, 17]] 12 false = [[0, 14], [10, 11], [11, 16], [13, 17], [1, 8, 16], [9, 10, 18], [13, 14, 18], [2, 8, 9, 17]] := rfl
  have hn0_12 : isNormCNF [[0, 14], [10, 11], [11, 16], [13, 17], [1, 8, 16], [9, 10, 18], [13, 14, 18], [2, 8, 9, 17]] = true := rfl
  have hr1_12 : restrictCNF [[0, 14], [10, 11], [1, 8, 16], [9, 10, 18], [11, 12, 16], [12, 13, 17], [13, 14, 18], [2, 8, 9, 17]] 12 true = [[0, 14], [10, 11], [1, 8, 16], [9, 10, 18], [13, 14, 18], [2, 8, 9, 17]] := rfl
  have hn1_12 : isNormCNF [[0, 14], [10, 11], [1, 8, 16], [9, 10, 18], [13, 14, 18], [2, 8, 9, 17]] = true := rfl
  have hr0_13 : restrictCNF [[0, 14], [10, 11], [1, 8, 16], [9, 10, 18], [11, 12, 16], [12, 13, 17], [13, 14, 18], [2, 8, 9, 17]] 13 false = [[0, 14], [10, 11], [12, 17], [14, 18], [1, 8, 16], [9, 10, 18], [11, 12, 16], [2, 8, 9, 17]] := rfl
  have hn0_13 : isNormCNF [[0, 14], [10, 11], [12, 17], [14, 18], [1, 8, 16], [9, 10, 18], [11, 12, 16], [2, 8, 9, 17]] = true := rfl
  have hr1_13 : restrictCNF [[0, 14], [10, 11], [1, 8, 16], [9, 10, 18], [11, 12, 16], [12, 13, 17], [13, 14, 18], [2, 8, 9, 17]] 13 true = [[0, 14], [10, 11], [1, 8, 16], [9, 10, 18], [11, 12, 16], [2, 8, 9, 17]] := rfl
  have hn1_13 : isNormCNF [[0, 14], [10, 11], [1, 8, 16], [9, 10, 18], [11, 12, 16], [2, 8, 9, 17]] = true := rfl
  have hr0_14 : restrictCNF [[0, 14], [10, 11], [1, 8, 16], [9, 10, 18], [11, 12, 16], [12, 13, 17], [13, 14, 18], [2, 8, 9, 17]] 14 false = [[0], [10, 11], [13, 18], [1, 8, 16], [9, 10, 18], [11, 12, 16], [12, 13, 17], [2, 8, 9, 17]] := rfl
  have hn0_14 : isNormCNF [[0], [10, 11], [13, 18], [1, 8, 16], [9, 10, 18], [11, 12, 16], [12, 13, 17], [2, 8, 9, 17]] = true := rfl
  have hr1_14 : restrictCNF [[0, 14], [10, 11], [1, 8, 16], [9, 10, 18], [11, 12, 16], [12, 13, 17], [13, 14, 18], [2, 8, 9, 17]] 14 true = [[10, 11], [1, 8, 16], [9, 10, 18], [11, 12, 16], [12, 13, 17], [2, 8, 9, 17]] := rfl
  have hn1_14 : isNormCNF [[10, 11], [1, 8, 16], [9, 10, 18], [11, 12, 16], [12, 13, 17], [2, 8, 9, 17]] = true := rfl
  have hr0_16 : restrictCNF [[0, 14], [10, 11], [1, 8, 16], [9, 10, 18], [11, 12, 16], [12, 13, 17], [13, 14, 18], [2, 8, 9, 17]] 16 false = [[0, 14], [1, 8], [10, 11], [11, 12], [9, 10, 18], [12, 13, 17], [13, 14, 18], [2, 8, 9, 17]] := rfl
  have hn0_16 : isNormCNF [[0, 14], [1, 8], [10, 11], [11, 12], [9, 10, 18], [12, 13, 17], [13, 14, 18], [2, 8, 9, 17]] = true := rfl
  have hr1_16 : restrictCNF [[0, 14], [10, 11], [1, 8, 16], [9, 10, 18], [11, 12, 16], [12, 13, 17], [13, 14, 18], [2, 8, 9, 17]] 16 true = [[0, 14], [10, 11], [9, 10, 18], [12, 13, 17], [13, 14, 18], [2, 8, 9, 17]] := rfl
  have hn1_16 : isNormCNF [[0, 14], [10, 11], [9, 10, 18], [12, 13, 17], [13, 14, 18], [2, 8, 9, 17]] = true := rfl
  have hr0_17 : restrictCNF [[0, 14], [10, 11], [1, 8, 16], [9, 10, 18], [11, 12, 16], [12, 13, 17], [13, 14, 18], [2, 8, 9, 17]] 17 false = [[0, 14], [10, 11], [12, 13], [1, 8, 16], [2, 8, 9], [9, 10, 18], [11, 12, 16], [13, 14, 18]] := rfl
  have hn0_17 : isNormCNF [[0, 14], [10, 11], [12, 13], [1, 8, 16], [2, 8, 9], [9, 10, 18], [11, 12, 16], [13, 14, 18]] = true := rfl
  have hr1_17 : restrictCNF [[0, 14], [10, 11], [1, 8, 16], [9, 10, 18], [11, 12, 16], [12, 13, 17], [13, 14, 18], [2, 8, 9, 17]] 17 true = [[0, 14], [10, 11], [1, 8, 16], [9, 10, 18], [11, 12, 16], [13, 14, 18]] := rfl
  have hn1_17 : isNormCNF [[0, 14], [10, 11], [1, 8, 16], [9, 10, 18], [11, 12, 16], [13, 14, 18]] = true := rfl
  have hr0_18 : restrictCNF [[0, 14], [10, 11], [1, 8, 16], [9, 10, 18], [11, 12, 16], [12, 13, 17], [13, 14, 18], [2, 8, 9, 17]] 18 false = [[0, 14], [9, 10], [10, 11], [13, 14], [1, 8, 16], [11, 12, 16], [12, 13, 17], [2, 8, 9, 17]] := rfl
  have hr1_18 : restrictCNF [[0, 14], [10, 11], [1, 8, 16], [9, 10, 18], [11, 12, 16], [12, 13, 17], [13, 14, 18], [2, 8, 9, 17]] 18 true = [[0, 14], [10, 11], [1, 8, 16], [11, 12, 16], [12, 13, 17], [2, 8, 9, 17]] := rfl
  have hn1_18 : isNormCNF [[0, 14], [10, 11], [1, 8, 16], [11, 12, 16], [12, 13, 17], [2, 8, 9, 17]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_M8_rim_p_3291) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_M8_rim_p_3260) (fg_km2_d2 hn hn1_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_M8_rim_p_3291) (fg_km2_d2 hn hn1_0 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_M8_rim_p_3260)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_M8_rim_p_3289) (fg_km2_d2 hn hn0_0 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_M8_rim_p_3263) (fg_km2_d2 hn hn1_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_M8_rim_p_3289) (fg_km2_d2 hn hn1_0 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_M8_rim_p_3263)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_3286) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_3286) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_3264) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_3264)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3238) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3286) (fg_km2_d2 hn hn1_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3238) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3264)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3286) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3286) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3264) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3264)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3286) (fg_km2_d2 hn hn0_0 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3134) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3264) (fg_km2_d2 hn hn1_0 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3134)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2965) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3286) (fg_km2_d2 hn hn1_0 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2965) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3264)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3286) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3286) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3264) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3264)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2885) (fg_km4 hn hn0_0 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2885) (fg_km2_d2 hn hn1_0 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2885) (fg_km1_d1 hn hr1_0 rfl (le_of_ble rfl) s_M8_rim_p_3264)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3194) (fg_km1_d2 hn hn1_16 hr0_0 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3286) (fg_km2_d2 hn hn1_0 hr1_0 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3194) (fg_km1_d2 hn hn1_16 hr1_0 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3264)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3077) (fg_km1_d2 hn hn1_17 hr0_0 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3286) (fg_km2_d2 hn hn1_0 hr1_0 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3077) (fg_km1_d2 hn hn1_17 hr1_0 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3264)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2979) (fg_km1_d2 hn hn1_18 hr0_0 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3286) (fg_km2_d2 hn hn1_0 hr1_0 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2979) (fg_km1_d2 hn hn1_18 hr1_0 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3264)) forall_mem_nil)))))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_M8_rim_p_3289) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_M8_rim_p_3263) (fg_km2_d2 hn hn1_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_M8_rim_p_3289) (fg_km2_d2 hn hn1_1 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_M8_rim_p_3263)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_3291) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_M8_rim_p_3291) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_3260) (fg_km4 hn hn1_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_3257)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3291) (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3291) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3260) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3260)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3291) (fg_km1_d2 hn hn1_10 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3291) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3260) (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3260)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3291) (fg_km2_d2 hn hn0_1 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3134) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3260) (fg_km2_d2 hn hn1_1 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3134)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3291) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3291) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3260) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3260)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3291) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3291) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3260) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3260)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3291) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3291) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3260) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3260)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_1 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3291) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_M8_rim_p_3291) (fg_km1_d2 hn hn0_16 hr1_1 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3260) (fg_km4 hn hn1_1 hr1_1 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3194)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_1 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3291) (fg_km1_d2 hn hn1_17 hr0_1 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3291) (fg_km1_d2 hn hn0_17 hr1_1 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3260) (fg_km1_d2 hn hn1_17 hr1_1 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3260)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2979) (fg_km1_d2 hn hn1_18 hr0_1 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3291) (fg_km2_d2 hn hn1_1 hr1_1 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2979) (fg_km1_d2 hn hn1_18 hr1_1 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3260)) forall_mem_nil))))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_3289) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_M8_rim_p_3289) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_3263) (fg_km4 hn hn1_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_3257)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3289) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_M8_rim_p_3289) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3263) (fg_km4 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3238)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3289) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3289) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3263) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3263)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3289) (fg_km2_d2 hn hn0_2 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3134) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3263) (fg_km2_d2 hn hn1_2 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3134)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3289) (fg_km1_d2 hn hn1_12 hr0_2 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3289) (fg_km1_d2 hn hn0_12 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3263) (fg_km1_d2 hn hn1_12 hr1_2 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3263)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3289) (fg_km1_d2 hn hn1_13 hr0_2 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3289) (fg_km1_d2 hn hn0_13 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3263) (fg_km1_d2 hn hn1_13 hr1_2 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3263)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3289) (fg_km1_d2 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3289) (fg_km1_d2 hn hn0_14 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3263) (fg_km1_d2 hn hn1_14 hr1_2 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3263)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_2 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3289) (fg_km1_d2 hn hn1_16 hr0_2 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3289) (fg_km1_d2 hn hn0_16 hr1_2 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3263) (fg_km1_d2 hn hn1_16 hr1_2 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3263)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_2 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3289) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_M8_rim_p_3289) (fg_km1_d2 hn hn0_17 hr1_2 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3263) (fg_km4 hn hn1_2 hr1_2 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3077)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2979) (fg_km1_d2 hn hn1_18 hr0_2 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3289) (fg_km2_d2 hn hn1_2 hr1_2 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2979) (fg_km1_d2 hn hn1_18 hr1_2 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3263)) forall_mem_nil)))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3238) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3257) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3238) (fg_km4 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3238)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3257) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3257) (fg_km3 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3257) (fg_km3 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3257)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3257) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3134) (fg_km3 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3257) (fg_km2_d2 hn hn1_8 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3134)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2965) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3257) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2965) (fg_km4 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2965)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3160) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3257) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3160) (fg_km4 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3160)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2885) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3257) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2885) (fg_km4 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2885)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3194) (fg_km1_d2 hn hn1_16 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3257) (fg_km2_d2 hn hn1_8 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3194) (fg_km4 hn hn1_8 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3194)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3077) (fg_km1_d2 hn hn1_17 hr0_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3257) (fg_km2_d2 hn hn1_8 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3077) (fg_km4 hn hn1_8 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3077)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2979) (fg_km1_d2 hn hn1_18 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3257) (fg_km2_d2 hn hn1_8 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2979) (fg_km4 hn hn1_8 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2979)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3238) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3238) (fg_km3 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3238) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3238)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3238) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3134) (fg_km3 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3238) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3134)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2965) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3238) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2965) (fg_km4 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2965)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3238) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3238) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3160) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3238)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2885) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3238) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2885) (fg_km4 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2885)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3238) (fg_km1_d2 hn hn1_16 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3238) (fg_km2_d2 hn hn1_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3194) (fg_km3 hn hn1_16 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3238)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3077) (fg_km1_d2 hn hn1_17 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3238) (fg_km2_d2 hn hn1_9 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3077) (fg_km4 hn hn1_9 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3077)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2979) (fg_km1_d2 hn hn1_18 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3238) (fg_km2_d2 hn hn1_9 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2979) (fg_km4 hn hn1_9 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2979)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3278 rfl (le_of_ble rfl) s_M8_rim_p_3134) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3134) (fg_km6 hn hn1_10 hr1_10 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3278 rfl (le_of_ble rfl) s_M8_rim_p_3134) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3134)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2965) (fg_km4 hn hn0_10 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2965) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2965) (fg_km4 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2965)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3160) (fg_km4 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3160) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3160) (fg_km4 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3160)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2885) (fg_km4 hn hn0_10 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2885) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2885) (fg_km4 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2885)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3194) (fg_km4 hn hn0_10 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3194) (fg_km2_d2 hn hn1_10 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3194) (fg_km4 hn hn1_10 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3194)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3077) (fg_km4 hn hn0_10 hr0_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3077) (fg_km2_d2 hn hn1_10 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3077) (fg_km4 hn hn1_10 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3077)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2979) (fg_km4 hn hn0_10 hr0_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2979) (fg_km2_d2 hn hn1_10 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2979) (fg_km4 hn hn1_10 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2979)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2965) (fg_km4 hn hn0_11 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2965) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3134) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3134)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3160) (fg_km4 hn hn0_11 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3160) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3134) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3134)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2885) (fg_km4 hn hn0_11 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2885) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3134) (fg_km1_d2 hn hn1_14 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3134)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3194) (fg_km4 hn hn0_11 hr0_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3194) (fg_km1_d2 hn hn0_16 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3134) (fg_km1_d2 hn hn1_16 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3134)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3077) (fg_km4 hn hn0_11 hr0_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3077) (fg_km1_d2 hn hn0_17 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3134) (fg_km1_d2 hn hn1_17 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3134)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2979) (fg_km4 hn hn0_11 hr0_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2979) (fg_km2_d2 hn hn1_11 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2979) (fg_km1_d2 hn hn1_18 hr1_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3134)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2965) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2965) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3160) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2965)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2885) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2965) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2885) (fg_km4 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2885)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2965) (fg_km1_d2 hn hn1_16 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2965) (fg_km2_d2 hn hn1_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3194) (fg_km3 hn hn1_16 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2965)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3077) (fg_km1_d2 hn hn1_17 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2965) (fg_km2_d2 hn hn1_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3077) (fg_km4 hn hn1_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3077)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2979) (fg_km1_d2 hn hn1_18 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2965) (fg_km2_d2 hn hn1_12 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2979) (fg_km4 hn hn1_12 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2979)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2885) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3160) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2885) (fg_km4 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2885)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3194) (fg_km1_d2 hn hn1_16 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3160) (fg_km2_d2 hn hn1_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3194) (fg_km4 hn hn1_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3194)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3077) (fg_km1_d2 hn hn1_17 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3160) (fg_km2_d2 hn hn1_13 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3077) (fg_km4 hn hn1_13 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3077)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2979) (fg_km1_d2 hn hn1_18 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3160) (fg_km2_d2 hn hn1_13 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2979) (fg_km4 hn hn1_13 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2979)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2885) (fg_km1_d2 hn hn1_16 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2885) (fg_km2_d2 hn hn1_14 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3194) (fg_km3 hn hn1_16 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2885)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3077) (fg_km1_d2 hn hn1_17 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2885) (fg_km2_d2 hn hn1_14 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3077) (fg_km4 hn hn1_14 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3077)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2979) (fg_km1_d2 hn hn1_18 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2885) (fg_km2_d2 hn hn1_14 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2979) (fg_km4 hn hn1_14 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2979)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_16 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3077) (fg_km1_d2 hn hn1_17 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3194) (fg_km2_d2 hn hn1_16 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3077) (fg_km4 hn hn1_16 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3077)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_16 hr0_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2979) (fg_km1_d2 hn hn1_18 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3194) (fg_km2_d2 hn hn1_16 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2979) (fg_km4 hn hn1_16 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2979)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_17 hr0_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2979) (fg_km1_d2 hn hn1_18 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3077) (fg_km2_d2 hn hn1_17 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2979) (fg_km4 hn hn1_17 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2979)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rim_p_3293 : FcLB (evalCNF [[0, 14], [10, 11], [1, 8, 16], [11, 12, 16], [12, 13, 17], [13, 14, 18], [2, 8, 9, 17], [3, 9, 10, 18]]) 19 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3292

theorem s_M8_rim_p_3294 : FcLB (evalCNF [[0, 14], [10, 11], [1, 8, 16], [11, 12, 16], [12, 13, 17], [2, 8, 9, 17], [3, 9, 10, 18], [7, 13, 14, 18]]) 20 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3293

theorem s_M8_rim_p_3295 : FcLB (evalCNF [[0, 14], [10, 11], [1, 8, 16], [11, 12, 16], [2, 8, 9, 17], [3, 9, 10, 18], [6, 12, 13, 17], [7, 13, 14, 18]]) 21 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3294

theorem s_M8_rim_p_3296 : FcLB (evalCNF [[14, 15], [14, 18], [10, 11, 15]]) 5 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_253

theorem s_M8_rim_p_3297 : FcLB (evalCNF [[14, 15], [14, 18], [9, 10, 18], [10, 11, 15]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_1161 s_M8_rim_p_3296

theorem s_M8_rim_p_3298 : FcLB (evalCNF [[16], [14, 15], [14, 18], [9, 10, 18], [10, 11, 15]]) 8 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3297

theorem s_M8_rim_p_3299 : FcLB (evalCNF [[10, 15], [14, 15], [14, 18], [9, 10, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_3300 : FcLB (evalCNF [[14, 15], [14, 18], [9, 10, 18]]) 5 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1469

theorem s_M8_rim_p_3301 : FcLB (evalCNF [[14, 15], [14, 18], [9, 10, 18], [10, 11, 15]]) 7 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_3299 s_M8_rim_p_3300

theorem s_M8_rim_p_3302 : FcLB (evalCNF [[11, 16], [14, 15], [14, 18], [9, 10, 18], [10, 11, 15]]) 8 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3301

theorem s_M8_rim_p_3303 : FcLB (evalCNF [[8, 16], [11, 16], [14, 15], [14, 18], [9, 10, 18], [10, 11, 15]]) 10 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_3298 s_M8_rim_p_3302

theorem s_M8_rim_p_3304 : FcLB (evalCNF [[8, 16], [14, 15], [14, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16]]) 11 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3303

theorem s_M8_rim_p_3305 : FcLB (evalCNF [[8, 16], [12, 17], [14, 15], [14, 18], [8, 9, 17], [9, 10, 18]]) 11 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2651

theorem s_M8_rim_p_3306 : FcLB (evalCNF [[8, 16], [9, 10], [12, 16], [12, 17], [8, 9, 17]]) 7 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_2672 s_M8_rim_p_129

theorem s_M8_rim_p_3307 : FcLB (evalCNF [[8, 16], [9, 10], [12, 17], [8, 9, 17], [11, 12, 16]]) 9 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_3306 s_M8_rim_p_3147

theorem s_M8_rim_p_3308 : FcLB (evalCNF [[8, 16], [12, 17], [8, 9, 17], [9, 10, 18], [11, 12, 16]]) 10 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3307

theorem s_M8_rim_p_3309 : FcLB (evalCNF [[8, 16], [12, 17], [14, 18], [8, 9, 17], [9, 10, 18], [11, 12, 16]]) 11 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3308

theorem s_M8_rim_p_3310 : FcLB (evalCNF [[14], [8, 16], [11, 15], [12, 17], [11, 12, 16]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2595

theorem s_M8_rim_p_3311 : FcLB (evalCNF [[8, 16], [11, 15], [12, 17], [14, 15], [11, 12, 16]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2595

theorem s_M8_rim_p_3312 : FcLB (evalCNF [[8, 16], [11, 15], [12, 17], [14, 15], [14, 18], [11, 12, 16]]) 10 :=
  cnf_split2 (v := 18) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_3310 s_M8_rim_p_3311

theorem s_M8_rim_p_3313 : FcLB (evalCNF [[8, 16], [12, 17], [14, 15], [14, 18], [10, 11, 15], [11, 12, 16]]) 11 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3312

theorem s_M8_rim_p_3314 : FcLB (evalCNF [[8, 16], [12, 17], [8, 9, 17], [10, 11, 15], [11, 12, 16]]) 10 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3154

theorem s_M8_rim_p_3315 : FcLB (evalCNF [[8, 16], [12, 17], [14, 15], [8, 9, 17], [10, 11, 15], [11, 12, 16]]) 11 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3314

theorem s_M8_rim_p_3316 : FcLB (evalCNF [[8], [14, 15], [14, 18], [9, 10, 18], [10, 11, 15]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3301

theorem s_M8_rim_p_3317 : FcLB (evalCNF [[8, 9], [14, 15], [14, 18], [9, 10, 18], [10, 11, 15]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3297

theorem s_M8_rim_p_3318 : FcLB (evalCNF [[8, 9], [8, 16], [14, 15], [14, 18], [9, 10, 18], [10, 11, 15]]) 10 :=
  cnf_split2 (v := 16) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_3316 s_M8_rim_p_3317

theorem s_M8_rim_p_3319 : FcLB (evalCNF [[8, 16], [14, 15], [14, 18], [8, 9, 17], [9, 10, 18], [10, 11, 15]]) 11 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3318

theorem s_M8_rim_p_3320 : FcLB (evalCNF [[17], [14, 15], [14, 18], [9, 10, 18], [10, 11, 15]]) 8 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3301

theorem s_M8_rim_p_3321 : FcLB (evalCNF [[9, 17], [14, 15], [14, 18], [9, 10, 18], [10, 11, 15]]) 8 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3297

theorem s_M8_rim_p_3322 : FcLB (evalCNF [[9, 17], [12, 17], [14, 15], [14, 18], [9, 10, 18], [10, 11, 15]]) 10 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_3320 s_M8_rim_p_3321

theorem s_M8_rim_p_3323 : FcLB (evalCNF [[12, 17], [14, 15], [14, 18], [8, 9, 17], [9, 10, 18], [10, 11, 15]]) 11 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3322

theorem s_M8_rim_p_3324 : FcLB (evalCNF [[12], [14, 15], [14, 18], [9, 10, 18], [10, 11, 15]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3297

theorem s_M8_rim_p_3325 : FcLB (evalCNF [[11, 12], [14, 15], [14, 18], [9, 10, 18], [10, 11, 15]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3301

theorem s_M8_rim_p_3326 : FcLB (evalCNF [[11, 12], [12, 17], [14, 15], [14, 18], [9, 10, 18], [10, 11, 15]]) 10 :=
  cnf_split2 (v := 17) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_3324 s_M8_rim_p_3325

theorem s_M8_rim_p_3327 : FcLB (evalCNF [[12, 17], [14, 15], [14, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16]]) 11 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3326

theorem s_M8_rim_p_3328 : FcLB (evalCNF [[8, 16], [12, 17], [8, 9, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16]]) 12 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3155

theorem s_M8_rim_p_3329 : FcLB (evalCNF [[12], [8, 9], [8, 16], [14, 15], [14, 18], [9, 10, 18], [10, 11, 15]]) 11 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3318

theorem s_M8_rim_p_3330 : FcLB (evalCNF [[16], [9, 17], [12, 17], [14, 15], [14, 18], [9, 10, 18], [10, 11, 15]]) 11 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3322

theorem s_M8_rim_p_3331 : FcLB (evalCNF [[8], [11, 12], [12, 17], [14, 15], [14, 18], [9, 10, 18], [10, 11, 15]]) 11 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3326

theorem s_M8_rim_p_3332 : FcLB (evalCNF [[17], [8, 16], [11, 16], [14, 15], [14, 18], [9, 10, 18], [10, 11, 15]]) 11 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3303

theorem s_M8_rim_p_3333 : FcLB (evalCNF [[8, 16], [8, 17], [11, 15], [12, 17], [14, 15], [11, 12, 16]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2630

theorem s_M8_rim_p_3334 : FcLB (evalCNF [[18], [8, 16], [8, 17], [11, 15], [12, 17], [14, 15], [11, 12, 16]]) 9 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3333

theorem s_M8_rim_p_3335 : FcLB (evalCNF [[8, 16], [8, 17], [10, 11], [10, 18], [12, 17], [11, 12, 16]]) 8 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3150

theorem s_M8_rim_p_3336 : FcLB (evalCNF [[14], [8, 16], [8, 17], [10, 11], [10, 18], [12, 17], [11, 12, 16]]) 9 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3335

theorem s_M8_rim_p_3337 : FcLB (evalCNF [[8, 16], [8, 17], [12, 17], [14, 15], [14, 18], [11, 12, 16]]) 8 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_3338 : FcLB (evalCNF [[8, 16], [8, 17], [10, 18], [12, 17], [14, 18], [11, 12, 16]]) 8 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_3339 : FcLB (evalCNF [[18], [8, 16], [8, 17], [12, 17], [11, 12, 16]]) 6 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_494

theorem s_M8_rim_p_3340 : FcLB (evalCNF [[8, 16], [8, 17], [12, 17], [14, 18], [11, 12, 16]]) 7 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3339

theorem s_M8_rim_p_3341 : FcLB (evalCNF [[8, 16], [8, 17], [10, 18], [12, 17], [14, 15], [14, 18], [10, 11, 15], [11, 12, 16]]) 11 :=
  cnf_f1_pair_cc (v1 := 10) (v2 := 15) (a1 := true) (a2 := true)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_3334 s_M8_rim_p_3336 s_M8_rim_p_3337 s_M8_rim_p_3338 s_M8_rim_p_3340

theorem s_M8_rim_p_3342 : FcLB (evalCNF [[16], [9, 17], [10, 15], [12, 17], [14, 15], [14, 18], [9, 10, 18]]) 9 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_258

theorem s_M8_rim_p_3343 : FcLB (evalCNF [[8, 9], [10, 15], [14, 15], [14, 18], [9, 10, 18]]) 7 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_254 s_M8_rim_p_255

theorem s_M8_rim_p_3344 : FcLB (evalCNF [[8, 9], [8, 16], [10, 15], [14, 15], [14, 18], [9, 10, 18]]) 8 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3343

theorem s_M8_rim_p_3345 : FcLB (evalCNF [[12], [8, 9], [8, 16], [10, 15], [14, 15], [14, 18], [9, 10, 18]]) 9 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3344

theorem s_M8_rim_p_3346 : FcLB (evalCNF [[10, 15], [12, 16], [12, 17], [14, 15], [14, 18], [9, 10, 18]]) 8 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_3347 : FcLB (evalCNF [[8, 16], [10, 15], [12, 16], [14, 15], [14, 18], [9, 10, 18]]) 8 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_3348 : FcLB (evalCNF [[16], [10, 15], [14, 15], [14, 18], [9, 10, 18]]) 6 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3299

theorem s_M8_rim_p_3349 : FcLB (evalCNF [[10, 15], [12, 16], [14, 15], [14, 18], [9, 10, 18]]) 7 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3348

theorem s_M8_rim_p_3350 : FcLB (evalCNF [[8, 16], [10, 15], [12, 16], [12, 17], [14, 15], [14, 18], [8, 9, 17], [9, 10, 18]]) 11 :=
  cnf_f1_pair_cc (v1 := 8) (v2 := 17) (a1 := true) (a2 := true)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_3342 s_M8_rim_p_3345 s_M8_rim_p_3346 s_M8_rim_p_3347 s_M8_rim_p_3349

theorem s_M8_rim_p_3351 : FcLB (evalCNF [[8, 16], [9, 10], [8, 9, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_3352 : FcLB (evalCNF [[9, 10], [12, 17]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1341

theorem s_M8_rim_p_3353 : FcLB (evalCNF [[8], [9, 10], [12, 17]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3352

theorem s_M8_rim_p_3354 : FcLB (evalCNF [[9], [8, 16]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2262

theorem s_M8_rim_p_3355 : FcLB (evalCNF [[8, 16], [9, 10]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3354

theorem s_M8_rim_p_3356 : FcLB (evalCNF [[17], [8, 16], [9, 10]]) 4 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3355

theorem s_M8_rim_p_3357 : FcLB (evalCNF [[8, 16], [9, 10], [12, 17], [8, 9, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 16) (v2 := 12) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_1208 s_M8_rim_p_3351 s_M8_rim_p_3353 s_M8_rim_p_3356 s_M8_rim_p_1284

theorem s_M8_rim_p_3358 : FcLB (evalCNF [[8, 9], [8, 16], [9, 10], [10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_3359 : FcLB (evalCNF [[12], [8, 9], [8, 16], [9, 10], [10, 11]]) 6 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3358

theorem s_M8_rim_p_3360 : FcLB (evalCNF [[8, 16], [9, 10], [10, 11], [12, 17], [8, 9, 17], [11, 12, 16]]) 9 :=
  have hn : isNormCNF [[8, 16], [9, 10], [10, 11], [12, 17], [8, 9, 17], [11, 12, 16]] = true := rfl
  have hr0_8 : restrictCNF [[8, 16], [9, 10], [10, 11], [12, 17], [8, 9, 17], [11, 12, 16]] 8 false = [[16], [9, 10], [9, 17], [10, 11], [12, 17]] := rfl
  have hr1_8 : restrictCNF [[8, 16], [9, 10], [10, 11], [12, 17], [8, 9, 17], [11, 12, 16]] 8 true = [[9, 10], [10, 11], [12, 17], [11, 12, 16]] := rfl
  have hr0_9 : restrictCNF [[8, 16], [9, 10], [10, 11], [12, 17], [8, 9, 17], [11, 12, 16]] 9 false = [[10], [8, 16], [8, 17], [12, 17], [11, 12, 16]] := rfl
  have hn0_9 : isNormCNF [[10], [8, 16], [8, 17], [12, 17], [11, 12, 16]] = true := rfl
  have hr1_9 : restrictCNF [[8, 16], [9, 10], [10, 11], [12, 17], [8, 9, 17], [11, 12, 16]] 9 true = [[8, 16], [10, 11], [12, 17], [11, 12, 16]] := rfl
  have hn1_9 : isNormCNF [[8, 16], [10, 11], [12, 17], [11, 12, 16]] = true := rfl
  have hr0_10 : restrictCNF [[8, 16], [9, 10], [10, 11], [12, 17], [8, 9, 17], [11, 12, 16]] 10 false = [[9], [11], [8, 16], [12, 17]] := rfl
  have hn0_10 : isNormCNF [[9], [11], [8, 16], [12, 17]] = true := rfl
  have hr1_10 : restrictCNF [[8, 16], [9, 10], [10, 11], [12, 17], [8, 9, 17], [11, 12, 16]] 10 true = [[8, 16], [12, 17], [8, 9, 17], [11, 12, 16]] := rfl
  have hn1_10 : isNormCNF [[8, 16], [12, 17], [8, 9, 17], [11, 12, 16]] = true := rfl
  have hr0_11 : restrictCNF [[8, 16], [9, 10], [10, 11], [12, 17], [8, 9, 17], [11, 12, 16]] 11 false = [[10], [8, 16], [12, 16], [12, 17], [8, 9, 17]] := rfl
  have hn0_11 : isNormCNF [[10], [8, 16], [12, 16], [12, 17], [8, 9, 17]] = true := rfl
  have hr1_11 : restrictCNF [[8, 16], [9, 10], [10, 11], [12, 17], [8, 9, 17], [11, 12, 16]] 11 true = [[8, 16], [9, 10], [12, 17], [8, 9, 17]] := rfl
  have hn1_11 : isNormCNF [[8, 16], [9, 10], [12, 17], [8, 9, 17]] = true := rfl
  have hr0_12 : restrictCNF [[8, 16], [9, 10], [10, 11], [12, 17], [8, 9, 17], [11, 12, 16]] 12 false = [[17], [8, 16], [9, 10], [10, 11], [11, 16]] := rfl
  have hn0_12 : isNormCNF [[17], [8, 16], [9, 10], [10, 11], [11, 16]] = true := rfl
  have hr1_12 : restrictCNF [[8, 16], [9, 10], [10, 11], [12, 17], [8, 9, 17], [11, 12, 16]] 12 true = [[8, 16], [9, 10], [10, 11], [8, 9, 17]] := rfl
  have hn1_12 : isNormCNF [[8, 16], [9, 10], [10, 11], [8, 9, 17]] = true := rfl
  have hr0_16 : restrictCNF [[8, 16], [9, 10], [10, 11], [12, 17], [8, 9, 17], [11, 12, 16]] 16 false = [[8], [9, 10], [10, 11], [11, 12], [12, 17]] := rfl
  have hn0_16 : isNormCNF [[8], [9, 10], [10, 11], [11, 12], [12, 17]] = true := rfl
  have hr1_16 : restrictCNF [[8, 16], [9, 10], [10, 11], [12, 17], [8, 9, 17], [11, 12, 16]] 16 true = [[9, 10], [10, 11], [12, 17], [8, 9, 17]] := rfl
  have hn1_16 : isNormCNF [[9, 10], [10, 11], [12, 17], [8, 9, 17]] = true := rfl
  have hr0_17 : restrictCNF [[8, 16], [9, 10], [10, 11], [12, 17], [8, 9, 17], [11, 12, 16]] 17 false = [[12], [8, 9], [8, 16], [9, 10], [10, 11]] := rfl
  have hn0_17 : isNormCNF [[12], [8, 9], [8, 16], [9, 10], [10, 11]] = true := rfl
  have hr1_17 : restrictCNF [[8, 16], [9, 10], [10, 11], [12, 17], [8, 9, 17], [11, 12, 16]] 17 true = [[8, 16], [9, 10], [10, 11], [11, 12, 16]] := rfl
  have hn1_17 : isNormCNF [[8, 16], [9, 10], [10, 11], [11, 12, 16]] = true := rfl
  cnf_first_gate (vs := [8, 9, 10, 11, 12, 16, 17]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_493) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_493) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_468) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_468)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_493) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_493) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_468) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_468)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_493) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_493) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_468) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_468)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_493) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_493) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_468) (fg_km1_d2 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_468)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_493) (fg_km1_d2 hn hn1_16 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_493) (fg_km1_d2 hn hn0_16 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_468) (fg_km1_d2 hn hn1_16 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_468)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_493) (fg_km1_d2 hn hn1_17 hr0_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_493) (fg_km1_d2 hn hn0_17 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_468) (fg_km1_d2 hn hn1_17 hr1_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_468)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3142) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2683) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3153) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2683)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3148) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3357) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3148) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3357)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3146) (fg_km2_d2 hn hn0_9 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_489) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3146) (fg_km2_d2 hn hn1_9 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_489)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_499) (fg_km2_d2 hn hn0_9 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_473) (fg_km2_d2 hn hn1_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_499) (fg_km2_d2 hn hn1_9 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_473)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3359) (fg_km2_d2 hn hn0_9 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_472) (fg_km2_d2 hn hn1_9 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3359) (fg_km2_d2 hn hn1_9 hr1_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_472)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3148) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3357) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2683) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2683)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3146) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_489) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2683) (fg_km1_d2 hn hn1_12 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2683)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_499) (fg_km2_d2 hn hn0_10 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_473) (fg_km1_d2 hn hn0_16 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2683) (fg_km1_d2 hn hn1_16 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2683)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3359) (fg_km2_d2 hn hn0_10 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_472) (fg_km1_d2 hn hn0_17 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2683) (fg_km1_d2 hn hn1_17 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2683)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3146) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_489) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3146) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_489)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_499) (fg_km2_d2 hn hn0_11 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_473) (fg_km2_d2 hn hn1_11 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_499) (fg_km2_d2 hn hn1_11 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_473)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3359) (fg_km2_d2 hn hn0_11 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_472) (fg_km2_d2 hn hn1_11 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3359) (fg_km2_d2 hn hn1_11 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_472)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3146) (fg_km1_d2 hn hn1_16 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3146) (fg_km1_d2 hn hn0_16 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_489) (fg_km1_d2 hn hn1_16 hr1_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_489)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3146) (fg_km1_d2 hn hn1_17 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3146) (fg_km1_d2 hn hn0_17 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_489) (fg_km1_d2 hn hn1_17 hr1_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_489)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_499) (fg_km1_d2 hn hn1_17 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_499) (fg_km1_d2 hn hn0_17 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_473) (fg_km1_d2 hn hn1_17 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_473)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rim_p_3361 : FcLB (evalCNF [[8, 16], [9, 10], [12, 17], [8, 9, 17], [10, 11, 15], [11, 12, 16]]) 11 :=
  cnf_split2 (v := 15) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_3360 s_M8_rim_p_3307

theorem s_M8_rim_p_3362 : FcLB (evalCNF [[14], [8, 16], [9, 10], [12, 17], [8, 9, 17], [10, 11, 15], [11, 12, 16]]) 12 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3361

set_option maxHeartbeats 4000000 in
theorem s_M8_rim_p_3363 : FcLB (evalCNF [[8, 16], [12, 17], [14, 15], [14, 18], [8, 9, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16]]) 14 :=
  have hn : isNormCNF [[8, 16], [12, 17], [14, 15], [14, 18], [8, 9, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16]] = true := rfl
  have hr0_8 : restrictCNF [[8, 16], [12, 17], [14, 15], [14, 18], [8, 9, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16]] 8 false = [[16], [9, 17], [12, 17], [14, 15], [14, 18], [9, 10, 18], [10, 11, 15]] := rfl
  have hn0_8 : isNormCNF [[16], [9, 17], [12, 17], [14, 15], [14, 18], [9, 10, 18], [10, 11, 15]] = true := rfl
  have hr1_8 : restrictCNF [[8, 16], [12, 17], [14, 15], [14, 18], [8, 9, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16]] 8 true = [[12, 17], [14, 15], [14, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16]] := rfl
  have hn1_8 : isNormCNF [[12, 17], [14, 15], [14, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16]] = true := rfl
  have hr0_9 : restrictCNF [[8, 16], [12, 17], [14, 15], [14, 18], [8, 9, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16]] 9 false = [[8, 16], [8, 17], [10, 18], [12, 17], [14, 15], [14, 18], [10, 11, 15], [11, 12, 16]] := rfl
  have hn0_9 : isNormCNF [[8, 16], [8, 17], [10, 18], [12, 17], [14, 15], [14, 18], [10, 11, 15], [11, 12, 16]] = true := rfl
  have hr1_9 : restrictCNF [[8, 16], [12, 17], [14, 15], [14, 18], [8, 9, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16]] 9 true = [[8, 16], [12, 17], [14, 15], [14, 18], [10, 11, 15], [11, 12, 16]] := rfl
  have hn1_9 : isNormCNF [[8, 16], [12, 17], [14, 15], [14, 18], [10, 11, 15], [11, 12, 16]] = true := rfl
  have hr0_10 : restrictCNF [[8, 16], [12, 17], [14, 15], [14, 18], [8, 9, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16]] 10 false = [[8, 16], [9, 18], [11, 15], [12, 17], [14, 15], [14, 18], [8, 9, 17], [11, 12, 16]] := rfl
  have hn0_10 : isNormCNF [[8, 16], [9, 18], [11, 15], [12, 17], [14, 15], [14, 18], [8, 9, 17], [11, 12, 16]] = true := rfl
  have hr1_10 : restrictCNF [[8, 16], [12, 17], [14, 15], [14, 18], [8, 9, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16]] 10 true = [[8, 16], [12, 17], [14, 15], [14, 18], [8, 9, 17], [11, 12, 16]] := rfl
  have hn1_10 : isNormCNF [[8, 16], [12, 17], [14, 15], [14, 18], [8, 9, 17], [11, 12, 16]] = true := rfl
  have hr0_11 : restrictCNF [[8, 16], [12, 17], [14, 15], [14, 18], [8, 9, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16]] 11 false = [[8, 16], [10, 15], [12, 16], [12, 17], [14, 15], [14, 18], [8, 9, 17], [9, 10, 18]] := rfl
  have hr1_11 : restrictCNF [[8, 16], [12, 17], [14, 15], [14, 18], [8, 9, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16]] 11 true = [[8, 16], [12, 17], [14, 15], [14, 18], [8, 9, 17], [9, 10, 18]] := rfl
  have hr0_12 : restrictCNF [[8, 16], [12, 17], [14, 15], [14, 18], [8, 9, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16]] 12 false = [[17], [8, 16], [11, 16], [14, 15], [14, 18], [9, 10, 18], [10, 11, 15]] := rfl
  have hn0_12 : isNormCNF [[17], [8, 16], [11, 16], [14, 15], [14, 18], [9, 10, 18], [10, 11, 15]] = true := rfl
  have hr1_12 : restrictCNF [[8, 16], [12, 17], [14, 15], [14, 18], [8, 9, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16]] 12 true = [[8, 16], [14, 15], [14, 18], [8, 9, 17], [9, 10, 18], [10, 11, 15]] := rfl
  have hn1_12 : isNormCNF [[8, 16], [14, 15], [14, 18], [8, 9, 17], [9, 10, 18], [10, 11, 15]] = true := rfl
  have hr0_14 : restrictCNF [[8, 16], [12, 17], [14, 15], [14, 18], [8, 9, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16]] 14 false = [[15], [18], [8, 16], [12, 17], [8, 9, 17], [11, 12, 16]] := rfl
  have hn0_14 : isNormCNF [[15], [18], [8, 16], [12, 17], [8, 9, 17], [11, 12, 16]] = true := rfl
  have hr1_14 : restrictCNF [[8, 16], [12, 17], [14, 15], [14, 18], [8, 9, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16]] 14 true = [[8, 16], [12, 17], [8, 9, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16]] := rfl
  have hn1_14 : isNormCNF [[8, 16], [12, 17], [8, 9, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16]] = true := rfl
  have hr0_15 : restrictCNF [[8, 16], [12, 17], [14, 15], [14, 18], [8, 9, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16]] 15 false = [[14], [8, 16], [10, 11], [12, 17], [8, 9, 17], [9, 10, 18], [11, 12, 16]] := rfl
  have hn0_15 : isNormCNF [[14], [8, 16], [10, 11], [12, 17], [8, 9, 17], [9, 10, 18], [11, 12, 16]] = true := rfl
  have hr1_15 : restrictCNF [[8, 16], [12, 17], [14, 15], [14, 18], [8, 9, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16]] 15 true = [[8, 16], [12, 17], [14, 18], [8, 9, 17], [9, 10, 18], [11, 12, 16]] := rfl
  have hn1_15 : isNormCNF [[8, 16], [12, 17], [14, 18], [8, 9, 17], [9, 10, 18], [11, 12, 16]] = true := rfl
  have hr0_16 : restrictCNF [[8, 16], [12, 17], [14, 15], [14, 18], [8, 9, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16]] 16 false = [[8], [11, 12], [12, 17], [14, 15], [14, 18], [9, 10, 18], [10, 11, 15]] := rfl
  have hn0_16 : isNormCNF [[8], [11, 12], [12, 17], [14, 15], [14, 18], [9, 10, 18], [10, 11, 15]] = true := rfl
  have hr1_16 : restrictCNF [[8, 16], [12, 17], [14, 15], [14, 18], [8, 9, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16]] 16 true = [[12, 17], [14, 15], [14, 18], [8, 9, 17], [9, 10, 18], [10, 11, 15]] := rfl
  have hn1_16 : isNormCNF [[12, 17], [14, 15], [14, 18], [8, 9, 17], [9, 10, 18], [10, 11, 15]] = true := rfl
  have hr0_17 : restrictCNF [[8, 16], [12, 17], [14, 15], [14, 18], [8, 9, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16]] 17 false = [[12], [8, 9], [8, 16], [14, 15], [14, 18], [9, 10, 18], [10, 11, 15]] := rfl
  have hn0_17 : isNormCNF [[12], [8, 9], [8, 16], [14, 15], [14, 18], [9, 10, 18], [10, 11, 15]] = true := rfl
  have hr1_17 : restrictCNF [[8, 16], [12, 17], [14, 15], [14, 18], [8, 9, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16]] 17 true = [[8, 16], [14, 15], [14, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16]] := rfl
  have hn1_17 : isNormCNF [[8, 16], [14, 15], [14, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16]] = true := rfl
  have hr0_18 : restrictCNF [[8, 16], [12, 17], [14, 15], [14, 18], [8, 9, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16]] 18 false = [[14], [8, 16], [9, 10], [12, 17], [8, 9, 17], [10, 11, 15], [11, 12, 16]] := rfl
  have hn0_18 : isNormCNF [[14], [8, 16], [9, 10], [12, 17], [8, 9, 17], [10, 11, 15], [11, 12, 16]] = true := rfl
  have hr1_18 : restrictCNF [[8, 16], [12, 17], [14, 15], [14, 18], [8, 9, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16]] 18 true = [[8, 16], [12, 17], [14, 15], [8, 9, 17], [10, 11, 15], [11, 12, 16]] := rfl
  have hn1_18 : isNormCNF [[8, 16], [12, 17], [14, 15], [8, 9, 17], [10, 11, 15], [11, 12, 16]] = true := rfl
  cnf_first_gate (vs := [8, 9, 10, 11, 12, 14, 15, 16, 17, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3341) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3313) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3341) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3313)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2686) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3330) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2686) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3327)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3350) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3305) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3350) (fg_km2_d2 hn hn1_8 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3305)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3332) (fg_km2_d2 hn hn0_8 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3319) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3332) (fg_km2_d2 hn hn1_8 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3319)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3330) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3330) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3327) (fg_km1_d2 hn hn1_14 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3327)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3156) (fg_km2_d2 hn hn0_8 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3309) (fg_km2_d2 hn hn1_8 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3156) (fg_km2_d2 hn hn1_8 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3309)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3331) (fg_km2_d2 hn hn0_8 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3323) (fg_km2_d2 hn hn1_8 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3331) (fg_km2_d2 hn hn1_8 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3323)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3329) (fg_km2_d2 hn hn0_8 hr0_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3304) (fg_km2_d2 hn hn1_8 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3329) (fg_km2_d2 hn hn1_8 hr1_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3304)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3362) (fg_km2_d2 hn hn0_8 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3315) (fg_km2_d2 hn hn1_8 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3362) (fg_km2_d2 hn hn1_8 hr1_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3315)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2686) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3341) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2686) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3313)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3350) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3305) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3350) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3305)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3332) (fg_km2_d2 hn hn0_9 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3319) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3332) (fg_km2_d2 hn hn1_9 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3319)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3341) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3341) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3313) (fg_km1_d2 hn hn1_14 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3313)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3341) (fg_km1_d2 hn hn1_15 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3341) (fg_km1_d2 hn hn0_15 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3313) (fg_km1_d2 hn hn1_15 hr1_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3313)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3331) (fg_km2_d2 hn hn0_9 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3323) (fg_km2_d2 hn hn1_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3331) (fg_km2_d2 hn hn1_9 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3323)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3329) (fg_km2_d2 hn hn0_9 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3304) (fg_km2_d2 hn hn1_9 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3329) (fg_km2_d2 hn hn1_9 hr1_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3304)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3362) (fg_km2_d2 hn hn0_9 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3315) (fg_km2_d2 hn hn1_9 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3362) (fg_km2_d2 hn hn1_9 hr1_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3315)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3350) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3305) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3350) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3305)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3332) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3319) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3332) (fg_km2_d2 hn hn1_10 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3319)) (forall_mem_cons (forall_bool2 (fg_km1_d1 hn hr0_10 rfl (le_of_ble rfl) s_M8_rim_p_2686) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2686) (fg_km4 hn hn1_10 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3328) (fg_km2_d2 hn hn1_10 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3328)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2686) (fg_km1_d2 hn hn1_15 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2686) (fg_km2_d2 hn hn1_10 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3156) (fg_km2_d2 hn hn1_10 hr1_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3309)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3331) (fg_km2_d2 hn hn0_10 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3323) (fg_km2_d2 hn hn1_10 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3331) (fg_km2_d2 hn hn1_10 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3323)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3329) (fg_km2_d2 hn hn0_10 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3304) (fg_km2_d2 hn hn1_10 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3329) (fg_km2_d2 hn hn1_10 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3304)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3362) (fg_km2_d2 hn hn0_10 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3315) (fg_km2_d2 hn hn1_10 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3362) (fg_km2_d2 hn hn1_10 hr1_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3315)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3350) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3350) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3305) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3305)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3350) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3350) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3305) (fg_km1_d2 hn hn1_14 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3305)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3350) (fg_km1_d2 hn hn1_15 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3350) (fg_km1_d2 hn hn0_15 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3305) (fg_km1_d2 hn hn1_15 hr1_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3305)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3350) (fg_km1_d2 hn hn1_16 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3350) (fg_km1_d2 hn hn0_16 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3305) (fg_km1_d2 hn hn1_16 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3305)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3350) (fg_km1_d2 hn hn1_17 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3350) (fg_km1_d2 hn hn0_17 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3305) (fg_km1_d2 hn hn1_17 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3305)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3350) (fg_km1_d2 hn hn1_18 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3350) (fg_km1_d2 hn hn0_18 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3305) (fg_km1_d2 hn hn1_18 hr1_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3305)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3332) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3332) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3319) (fg_km1_d2 hn hn1_14 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3319)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3332) (fg_km1_d2 hn hn1_15 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3332) (fg_km1_d2 hn hn0_15 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3319) (fg_km1_d2 hn hn1_15 hr1_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3319)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3331) (fg_km2_d2 hn hn0_12 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3323) (fg_km2_d2 hn hn1_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3331) (fg_km2_d2 hn hn1_12 hr1_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3323)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3329) (fg_km2_d2 hn hn0_12 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3304) (fg_km2_d2 hn hn1_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3329) (fg_km2_d2 hn hn1_12 hr1_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3304)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3362) (fg_km2_d2 hn hn0_12 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3315) (fg_km2_d2 hn hn1_12 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3362) (fg_km2_d2 hn hn1_12 hr1_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3315)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3156) (fg_km2_d2 hn hn0_14 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3309) (fg_km2_d2 hn hn1_14 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3156) (fg_km2_d2 hn hn1_14 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3309)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3331) (fg_km2_d2 hn hn0_14 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3323) (fg_km2_d2 hn hn1_14 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3331) (fg_km2_d2 hn hn1_14 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3323)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3329) (fg_km2_d2 hn hn0_14 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3304) (fg_km2_d2 hn hn1_14 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3329) (fg_km2_d2 hn hn1_14 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3304)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3362) (fg_km2_d2 hn hn0_14 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3315) (fg_km2_d2 hn hn1_14 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3362) (fg_km2_d2 hn hn1_14 hr1_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3315)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3331) (fg_km2_d2 hn hn0_15 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3323) (fg_km2_d2 hn hn1_15 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3331) (fg_km2_d2 hn hn1_15 hr1_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3323)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3329) (fg_km2_d2 hn hn0_15 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3304) (fg_km2_d2 hn hn1_15 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3329) (fg_km2_d2 hn hn1_15 hr1_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3304)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3362) (fg_km2_d2 hn hn0_15 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3315) (fg_km2_d2 hn hn1_15 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3362) (fg_km2_d2 hn hn1_15 hr1_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3315)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3331) (fg_km1_d2 hn hn1_17 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3331) (fg_km1_d2 hn hn0_17 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3323) (fg_km1_d2 hn hn1_17 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3323)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_16 hr0_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3362) (fg_km2_d2 hn hn0_16 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3315) (fg_km2_d2 hn hn1_16 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3362) (fg_km2_d2 hn hn1_16 hr1_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3315)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_17 hr0_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3362) (fg_km2_d2 hn hn0_17 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3315) (fg_km2_d2 hn hn1_17 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3362) (fg_km2_d2 hn hn1_17 hr1_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3315)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rim_p_3364 : FcLB (evalCNF [[8, 16], [12, 17], [14, 15], [14, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17]]) 15 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3363

theorem s_M8_rim_p_3365 : FcLB (evalCNF [[12, 17], [14, 15], [14, 18], [1, 8, 16], [9, 10, 18], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17]]) 16 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3364

theorem s_M8_rim_p_3366 : FcLB (evalCNF [[14, 15], [14, 18], [1, 8, 16], [6, 12, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17]]) 17 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3365

theorem s_M8_rim_p_3367 : FcLB (evalCNF [[8, 9], [8, 16], [9, 10], [10, 11], [11, 16]]) 7 :=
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
  cnf_first_gate (vs := [8, 9, 10, 11, 16]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_2907 rfl (le_of_ble rfl) s_M8_rim_p_2902) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_449) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_2902) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_2902)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2970 rfl (le_of_ble rfl) s_M8_rim_p_2966) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2966) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2902) (fg_km2_d2 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2966)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2907 rfl (le_of_ble rfl) s_M8_rim_p_2902) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2903) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2902) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2902)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2908 rfl (le_of_ble rfl) s_M8_rim_p_2900) (fg_km2_d2 hn hn0_8 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2900) (fg_km1_d2 hn hn0_16 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2902) (fg_km2_d2 hn hn1_8 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2900)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2970 rfl (le_of_ble rfl) s_M8_rim_p_2966) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2966) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_449) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2966)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2969 rfl (le_of_ble rfl) s_M8_rim_p_449) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2903) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_449) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_449)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2908 rfl (le_of_ble rfl) s_M8_rim_p_2900) (fg_km2_d2 hn hn0_9 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2900) (fg_km1_d2 hn hn0_16 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_449) (fg_km2_d2 hn hn1_9 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2900)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2970 rfl (le_of_ble rfl) s_M8_rim_p_2966) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2903) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2966) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2966)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2908 rfl (le_of_ble rfl) s_M8_rim_p_2900) (fg_km2_d2 hn hn0_10 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2900) (fg_km1_d2 hn hn0_16 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2966) (fg_km2_d2 hn hn1_10 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2900)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2908 rfl (le_of_ble rfl) s_M8_rim_p_2900) (fg_km2_d2 hn hn0_11 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2900) (fg_km1_d2 hn hn0_16 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2903) (fg_km2_d2 hn hn1_11 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2900)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_M8_rim_p_3368 : FcLB (evalCNF [[8, 9], [8, 16], [9, 10], [11, 16], [10, 11, 15]]) 8 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3367

theorem s_M8_rim_p_3369 : FcLB (evalCNF [[8, 16], [9, 10], [11, 16], [8, 9, 17], [10, 11, 15]]) 9 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3368

theorem s_M8_rim_p_3370 : FcLB (evalCNF [[8, 16], [9, 10], [11, 16], [14, 15], [8, 9, 17], [10, 11, 15]]) 10 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3369

theorem s_M8_rim_p_3371 : FcLB (evalCNF [[6, 17], [8, 16], [9, 10], [11, 16], [14, 15], [8, 9, 17], [10, 11, 15]]) 11 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3370

theorem s_M8_rim_p_3372 : FcLB (evalCNF [[11, 16], [14, 15]]) 3 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2299

theorem s_M8_rim_p_3373 : FcLB (evalCNF [[10], [11, 16], [14, 15]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3372

theorem s_M8_rim_p_3374 : FcLB (evalCNF [[9, 10], [11, 16], [14, 15], [10, 11, 15]]) 7 :=
  cnf_f1_pair_cc (v1 := 16) (v2 := 9) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_1752 s_M8_rim_p_2152 s_M8_rim_p_1754 s_M8_rim_p_3373 s_M8_rim_p_1758

theorem s_M8_rim_p_3375 : FcLB (evalCNF [[17], [9, 10], [11, 16], [14, 15], [10, 11, 15]]) 8 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3374

theorem s_M8_rim_p_3376 : FcLB (evalCNF [[9, 10], [9, 17], [11, 16], [14, 15], [10, 11, 15]]) 8 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3374

theorem s_M8_rim_p_3377 : FcLB (evalCNF [[6, 17], [9, 10], [9, 17], [11, 16], [14, 15], [10, 11, 15]]) 10 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_3375 s_M8_rim_p_3376

theorem s_M8_rim_p_3378 : FcLB (evalCNF [[6, 17], [9, 10], [11, 16], [14, 15], [8, 9, 17], [10, 11, 15]]) 11 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3377

theorem s_M8_rim_p_3379 : FcLB (evalCNF [[6, 17], [9, 10], [11, 16], [14, 15], [1, 8, 16], [8, 9, 17], [10, 11, 15]]) 13 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_3371 s_M8_rim_p_3378

theorem s_M8_rim_p_3380 : FcLB (evalCNF [[6, 17], [9, 10], [11, 16], [14, 15], [1, 8, 16], [10, 11, 15], [2, 8, 9, 17]]) 14 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3379

theorem s_M8_rim_p_3381 : FcLB (evalCNF [[6, 17], [11, 16], [14, 15], [1, 8, 16], [9, 10, 18], [10, 11, 15], [2, 8, 9, 17]]) 15 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3380

theorem s_M8_rim_p_3382 : FcLB (evalCNF [[1, 8], [9, 10], [11, 12], [14, 15], [6, 12, 17], [8, 9, 17], [10, 11, 15]]) 13 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_1751 s_M8_rim_p_1763

theorem s_M8_rim_p_3383 : FcLB (evalCNF [[1, 8], [9, 10], [11, 12], [14, 15], [6, 12, 17], [10, 11, 15], [2, 8, 9, 17]]) 14 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3382

theorem s_M8_rim_p_3384 : FcLB (evalCNF [[1, 8], [11, 12], [14, 15], [6, 12, 17], [9, 10, 18], [10, 11, 15], [2, 8, 9, 17]]) 15 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3383

theorem s_M8_rim_p_3385 : FcLB (evalCNF [[8, 16], [9, 10], [10, 11], [6, 12, 17], [8, 9, 17], [11, 12, 16]]) 11 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_514 s_M8_rim_p_2973

theorem s_M8_rim_p_3386 : FcLB (evalCNF [[8, 16], [9, 10], [10, 11], [6, 12, 17], [11, 12, 16], [2, 8, 9, 17]]) 12 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3385

theorem s_M8_rim_p_3387 : FcLB (evalCNF [[9, 10], [10, 11], [1, 8, 16], [6, 12, 17], [11, 12, 16], [2, 8, 9, 17]]) 13 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3386

theorem s_M8_rim_p_3388 : FcLB (evalCNF [[10, 11], [1, 8, 16], [6, 12, 17], [9, 10, 18], [11, 12, 16], [2, 8, 9, 17]]) 14 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3387

theorem s_M8_rim_p_3389 : FcLB (evalCNF [[14], [10, 11], [1, 8, 16], [6, 12, 17], [9, 10, 18], [11, 12, 16], [2, 8, 9, 17]]) 15 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3388

theorem s_M8_rim_p_3390 : FcLB (evalCNF [[1, 16], [12, 17]]) 3 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2474

theorem s_M8_rim_p_3391 : FcLB (evalCNF [[11], [1, 16], [12, 17]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3390

theorem s_M8_rim_p_3392 : FcLB (evalCNF [[1, 16], [11, 15]]) 3 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2259

theorem s_M8_rim_p_3393 : FcLB (evalCNF [[12], [1, 16], [11, 15]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3392

theorem s_M8_rim_p_3394 : FcLB (evalCNF [[1, 16], [11, 15], [12, 17], [11, 12, 16]]) 7 :=
  cnf_f1_pair_cc (v1 := 15) (v2 := 17) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_1826 s_M8_rim_p_2020 s_M8_rim_p_3391 s_M8_rim_p_3393 s_M8_rim_p_3249

theorem s_M8_rim_p_3395 : FcLB (evalCNF [[9], [1, 16], [11, 15], [12, 17], [11, 12, 16]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3394

theorem s_M8_rim_p_3396 : FcLB (evalCNF [[1, 16], [9, 17], [11, 15], [12, 17], [11, 12, 16]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3394

theorem s_M8_rim_p_3397 : FcLB (evalCNF [[1, 16], [9, 17], [9, 18], [11, 15], [12, 17], [11, 12, 16]]) 10 :=
  cnf_split2 (v := 18) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_3395 s_M8_rim_p_3396

theorem s_M8_rim_p_3398 : FcLB (evalCNF [[1, 16], [9, 17], [9, 18], [11, 15], [6, 12, 17], [11, 12, 16]]) 11 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3397

theorem s_M8_rim_p_3399 : FcLB (evalCNF [[6, 12], [11, 15], [11, 12, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_3400 : FcLB (evalCNF [[6]]) 0 :=
  cnf_triv [[6]]

theorem s_M8_rim_p_3401 : FcLB (evalCNF [[6, 12]]) 1 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3400

theorem s_M8_rim_p_3402 : FcLB (evalCNF [[11], [6, 12]]) 2 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3401

theorem s_M8_rim_p_3403 : FcLB (evalCNF [[6, 12], [11, 15]]) 3 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3402

theorem s_M8_rim_p_3404 : FcLB (evalCNF [[16], [6, 12], [11, 15]]) 4 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3403

theorem s_M8_rim_p_3405 : FcLB (evalCNF [[6, 12], [8, 16], [11, 15], [11, 12, 16]]) 7 :=
  cnf_f1_pair_cc (v1 := 6) (v2 := 8) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_2655 s_M8_rim_p_3399 s_M8_rim_p_2802 s_M8_rim_p_3404 s_M8_rim_p_2003

theorem s_M8_rim_p_3406 : FcLB (evalCNF [[9], [6, 12], [8, 16], [11, 15], [11, 12, 16]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3405

theorem s_M8_rim_p_3407 : FcLB (evalCNF [[6, 12], [8, 9], [8, 16], [11, 15], [11, 12, 16]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3405

theorem s_M8_rim_p_3408 : FcLB (evalCNF [[6, 12], [8, 9], [8, 16], [9, 18], [11, 15], [11, 12, 16]]) 10 :=
  cnf_split2 (v := 18) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_3406 s_M8_rim_p_3407

theorem s_M8_rim_p_3409 : FcLB (evalCNF [[6, 12], [8, 9], [9, 18], [11, 15], [1, 8, 16], [11, 12, 16]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3408

theorem s_M8_rim_p_3410 : FcLB (evalCNF [[6, 17], [9, 18], [8, 9, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_3411 : FcLB (evalCNF [[6, 17]]) 1 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3400

theorem s_M8_rim_p_3412 : FcLB (evalCNF [[9], [6, 17]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3411

theorem s_M8_rim_p_3413 : FcLB (evalCNF [[6, 17], [9, 18]]) 3 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3412

theorem s_M8_rim_p_3414 : FcLB (evalCNF [[8], [6, 17], [9, 18]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3413

theorem s_M8_rim_p_3415 : FcLB (evalCNF [[6, 17], [8, 16], [9, 18], [8, 9, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 6) (v2 := 16) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_2706 s_M8_rim_p_3410 s_M8_rim_p_2708 s_M8_rim_p_3414 s_M8_rim_p_1124

theorem s_M8_rim_p_3416 : FcLB (evalCNF [[11], [6, 17], [8, 16], [9, 18], [8, 9, 17]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3415

theorem s_M8_rim_p_3417 : FcLB (evalCNF [[6, 17], [8, 16], [9, 18], [11, 16], [8, 9, 17]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3415

theorem s_M8_rim_p_3418 : FcLB (evalCNF [[6, 17], [8, 16], [9, 18], [11, 15], [11, 16], [8, 9, 17]]) 10 :=
  cnf_split2 (v := 15) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_3416 s_M8_rim_p_3417

theorem s_M8_rim_p_3419 : FcLB (evalCNF [[6, 17], [9, 18], [11, 15], [11, 16], [1, 8, 16], [8, 9, 17]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3418

theorem s_M8_rim_p_3420 : FcLB (evalCNF [[1, 8], [9, 18], [11, 12], [11, 15], [6, 12, 17], [8, 9, 17]]) 11 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1691

theorem s_M8_rim_p_3421 : FcLB (evalCNF [[6, 17]]) 1 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_66

theorem s_M8_rim_p_3422 : FcLB (evalCNF [[9], [6, 17]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3421

theorem s_M8_rim_p_3423 : FcLB (evalCNF [[6, 17], [9, 18]]) 3 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3422

theorem s_M8_rim_p_3424 : FcLB (evalCNF [[8], [6, 17], [9, 18]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3423

theorem s_M8_rim_p_3425 : FcLB (evalCNF [[1, 8], [6, 17], [9, 18], [8, 9, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 6) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_3410 s_M8_rim_p_1116 s_M8_rim_p_3424 s_M8_rim_p_1686 s_M8_rim_p_1687

theorem s_M8_rim_p_3426 : FcLB (evalCNF [[6, 17], [9, 18], [1, 8, 16], [8, 9, 17]]) 8 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3425

theorem s_M8_rim_p_3427 : FcLB (evalCNF [[9, 18], [1, 8, 16], [6, 12, 17], [8, 9, 17]]) 9 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3426

theorem s_M8_rim_p_3428 : FcLB (evalCNF [[8, 16], [8, 17], [12, 16], [6, 12, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_3429 : FcLB (evalCNF [[8, 17], [12, 16], [6, 12, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_3430 : FcLB (evalCNF [[8, 17], [12, 16], [1, 8, 16], [6, 12, 17]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_3428 s_M8_rim_p_3429

theorem s_M8_rim_p_3431 : FcLB (evalCNF [[12, 16], [1, 8, 16], [6, 12, 17], [8, 9, 17]]) 8 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3430

theorem s_M8_rim_p_3432 : FcLB (evalCNF [[9, 18], [12, 16], [1, 8, 16], [6, 12, 17], [8, 9, 17]]) 9 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3431

theorem s_M8_rim_p_3433 : FcLB (evalCNF [[15], [9, 18], [12, 16], [1, 8, 16], [6, 12, 17], [8, 9, 17]]) 10 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3432

theorem s_M8_rim_p_3434 : FcLB (evalCNF [[9, 18], [11, 15], [1, 8, 16], [8, 9, 17], [11, 12, 16]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2775

theorem s_M8_rim_p_3435 : FcLB (evalCNF [[9, 18], [1, 8, 16], [6, 12, 17], [8, 9, 17], [11, 12, 16]]) 11 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2839

theorem s_M8_rim_p_3436 : FcLB (evalCNF [[9, 17], [9, 18], [11, 15], [12, 17], [11, 12, 16]]) 8 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1654

theorem s_M8_rim_p_3437 : FcLB (evalCNF [[9, 18], [11, 15], [12, 17], [8, 9, 17], [11, 12, 16]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3436

theorem s_M8_rim_p_3438 : FcLB (evalCNF [[9, 18], [11, 15], [6, 12, 17], [8, 9, 17], [11, 12, 16]]) 10 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3437

theorem s_M8_rim_p_3439 : FcLB (evalCNF [[11, 15], [1, 8, 16], [6, 12, 17], [8, 9, 17], [11, 12, 16]]) 11 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2834

theorem s_M8_rim_p_3440 : FcLB (evalCNF [[8, 16], [8, 17], [12, 16], [6, 12, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_3441 : FcLB (evalCNF [[8, 17], [12, 16], [6, 12, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_3442 : FcLB (evalCNF [[8, 17], [12, 16], [1, 8, 16], [6, 12, 17]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_3440 s_M8_rim_p_3441

theorem s_M8_rim_p_3443 : FcLB (evalCNF [[8, 17], [1, 8, 16], [6, 12, 17], [11, 12, 16]]) 8 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3442

theorem s_M8_rim_p_3444 : FcLB (evalCNF [[8, 17], [11, 15], [1, 8, 16], [6, 12, 17], [11, 12, 16]]) 9 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3443

theorem s_M8_rim_p_3445 : FcLB (evalCNF [[18], [8, 17], [11, 15], [1, 8, 16], [6, 12, 17], [11, 12, 16]]) 10 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3444

theorem s_M8_rim_p_3446 : FcLB (evalCNF [[11, 15], [12, 17], [1, 8, 16], [11, 12, 16]]) 8 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2812

theorem s_M8_rim_p_3447 : FcLB (evalCNF [[11, 15], [1, 8, 16], [6, 12, 17], [11, 12, 16]]) 9 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3446

theorem s_M8_rim_p_3448 : FcLB (evalCNF [[9], [11, 15], [1, 8, 16], [6, 12, 17], [11, 12, 16]]) 10 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3447

theorem s_M8_rim_p_3449 : FcLB (evalCNF [[9, 18], [12, 17]]) 3 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1211

theorem s_M8_rim_p_3450 : FcLB (evalCNF [[8], [9, 18], [12, 17]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3449

theorem s_M8_rim_p_3451 : FcLB (evalCNF [[8, 16], [9, 18], [12, 17], [8, 9, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 12) (v2 := 16) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_2706 s_M8_rim_p_1682 s_M8_rim_p_2708 s_M8_rim_p_3450 s_M8_rim_p_1124

theorem s_M8_rim_p_3452 : FcLB (evalCNF [[8, 16], [9, 18], [6, 12, 17], [8, 9, 17]]) 8 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3451

theorem s_M8_rim_p_3453 : FcLB (evalCNF [[9, 18], [1, 8, 16], [6, 12, 17], [8, 9, 17]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3452

theorem s_M8_rim_p_3454 : FcLB (evalCNF [[11], [9, 18], [1, 8, 16], [6, 12, 17], [8, 9, 17]]) 10 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3453

theorem s_M8_rim_p_3455 : FcLB (evalCNF [[9, 18], [11, 15], [12, 17], [1, 8, 16], [8, 9, 17], [11, 12, 16]]) 11 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2834

theorem s_M8_rim_p_3456 : FcLB (evalCNF [[8, 16], [9, 18], [12, 17], [8, 9, 17], [11, 12, 16]]) 9 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_2673 s_M8_rim_p_2680

theorem s_M8_rim_p_3457 : FcLB (evalCNF [[8, 16], [9, 18], [6, 12, 17], [8, 9, 17], [11, 12, 16]]) 10 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3456

theorem s_M8_rim_p_3458 : FcLB (evalCNF [[8, 16], [9, 18], [11, 15], [6, 12, 17], [8, 9, 17], [11, 12, 16]]) 11 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3457

theorem s_M8_rim_p_3459 : FcLB (evalCNF [[8, 16], [11, 15], [6, 12, 17], [11, 12, 16]]) 8 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3405

theorem s_M8_rim_p_3460 : FcLB (evalCNF [[11, 15], [1, 8, 16], [6, 12, 17], [11, 12, 16]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3459

set_option maxHeartbeats 4000000 in
theorem s_M8_rim_p_3461 : FcLB (evalCNF [[9, 18], [11, 15], [1, 8, 16], [6, 12, 17], [8, 9, 17], [11, 12, 16]]) 13 :=
  have hn : isNormCNF [[9, 18], [11, 15], [1, 8, 16], [6, 12, 17], [8, 9, 17], [11, 12, 16]] = true := rfl
  have hr0_1 : restrictCNF [[9, 18], [11, 15], [1, 8, 16], [6, 12, 17], [8, 9, 17], [11, 12, 16]] 1 false = [[8, 16], [9, 18], [11, 15], [6, 12, 17], [8, 9, 17], [11, 12, 16]] := rfl
  have hn0_1 : isNormCNF [[8, 16], [9, 18], [11, 15], [6, 12, 17], [8, 9, 17], [11, 12, 16]] = true := rfl
  have hr1_1 : restrictCNF [[9, 18], [11, 15], [1, 8, 16], [6, 12, 17], [8, 9, 17], [11, 12, 16]] 1 true = [[9, 18], [11, 15], [6, 12, 17], [8, 9, 17], [11, 12, 16]] := rfl
  have hn1_1 : isNormCNF [[9, 18], [11, 15], [6, 12, 17], [8, 9, 17], [11, 12, 16]] = true := rfl
  have hr0_6 : restrictCNF [[9, 18], [11, 15], [1, 8, 16], [6, 12, 17], [8, 9, 17], [11, 12, 16]] 6 false = [[9, 18], [11, 15], [12, 17], [1, 8, 16], [8, 9, 17], [11, 12, 16]] := rfl
  have hn0_6 : isNormCNF [[9, 18], [11, 15], [12, 17], [1, 8, 16], [8, 9, 17], [11, 12, 16]] = true := rfl
  have hr1_6 : restrictCNF [[9, 18], [11, 15], [1, 8, 16], [6, 12, 17], [8, 9, 17], [11, 12, 16]] 6 true = [[9, 18], [11, 15], [1, 8, 16], [8, 9, 17], [11, 12, 16]] := rfl
  have hn1_6 : isNormCNF [[9, 18], [11, 15], [1, 8, 16], [8, 9, 17], [11, 12, 16]] = true := rfl
  have hr0_8 : restrictCNF [[9, 18], [11, 15], [1, 8, 16], [6, 12, 17], [8, 9, 17], [11, 12, 16]] 8 false = [[1, 16], [9, 17], [9, 18], [11, 15], [6, 12, 17], [11, 12, 16]] := rfl
  have hn0_8 : isNormCNF [[1, 16], [9, 17], [9, 18], [11, 15], [6, 12, 17], [11, 12, 16]] = true := rfl
  have hr1_8 : restrictCNF [[9, 18], [11, 15], [1, 8, 16], [6, 12, 17], [8, 9, 17], [11, 12, 16]] 8 true = [[9, 18], [11, 15], [6, 12, 17], [11, 12, 16]] := rfl
  have hn1_8 : isNormCNF [[9, 18], [11, 15], [6, 12, 17], [11, 12, 16]] = true := rfl
  have hr0_9 : restrictCNF [[9, 18], [11, 15], [1, 8, 16], [6, 12, 17], [8, 9, 17], [11, 12, 16]] 9 false = [[18], [8, 17], [11, 15], [1, 8, 16], [6, 12, 17], [11, 12, 16]] := rfl
  have hn0_9 : isNormCNF [[18], [8, 17], [11, 15], [1, 8, 16], [6, 12, 17], [11, 12, 16]] = true := rfl
  have hr1_9 : restrictCNF [[9, 18], [11, 15], [1, 8, 16], [6, 12, 17], [8, 9, 17], [11, 12, 16]] 9 true = [[11, 15], [1, 8, 16], [6, 12, 17], [11, 12, 16]] := rfl
  have hn1_9 : isNormCNF [[11, 15], [1, 8, 16], [6, 12, 17], [11, 12, 16]] = true := rfl
  have hr0_11 : restrictCNF [[9, 18], [11, 15], [1, 8, 16], [6, 12, 17], [8, 9, 17], [11, 12, 16]] 11 false = [[15], [9, 18], [12, 16], [1, 8, 16], [6, 12, 17], [8, 9, 17]] := rfl
  have hn0_11 : isNormCNF [[15], [9, 18], [12, 16], [1, 8, 16], [6, 12, 17], [8, 9, 17]] = true := rfl
  have hr1_11 : restrictCNF [[9, 18], [11, 15], [1, 8, 16], [6, 12, 17], [8, 9, 17], [11, 12, 16]] 11 true = [[9, 18], [1, 8, 16], [6, 12, 17], [8, 9, 17]] := rfl
  have hn1_11 : isNormCNF [[9, 18], [1, 8, 16], [6, 12, 17], [8, 9, 17]] = true := rfl
  have hr0_12 : restrictCNF [[9, 18], [11, 15], [1, 8, 16], [6, 12, 17], [8, 9, 17], [11, 12, 16]] 12 false = [[6, 17], [9, 18], [11, 15], [11, 16], [1, 8, 16], [8, 9, 17]] := rfl
  have hn0_12 : isNormCNF [[6, 17], [9, 18], [11, 15], [11, 16], [1, 8, 16], [8, 9, 17]] = true := rfl
  have hr1_12 : restrictCNF [[9, 18], [11, 15], [1, 8, 16], [6, 12, 17], [8, 9, 17], [11, 12, 16]] 12 true = [[9, 18], [11, 15], [1, 8, 16], [8, 9, 17]] := rfl
  have hn1_12 : isNormCNF [[9, 18], [11, 15], [1, 8, 16], [8, 9, 17]] = true := rfl
  have hr0_15 : restrictCNF [[9, 18], [11, 15], [1, 8, 16], [6, 12, 17], [8, 9, 17], [11, 12, 16]] 15 false = [[11], [9, 18], [1, 8, 16], [6, 12, 17], [8, 9, 17]] := rfl
  have hn0_15 : isNormCNF [[11], [9, 18], [1, 8, 16], [6, 12, 17], [8, 9, 17]] = true := rfl
  have hr1_15 : restrictCNF [[9, 18], [11, 15], [1, 8, 16], [6, 12, 17], [8, 9, 17], [11, 12, 16]] 15 true = [[9, 18], [1, 8, 16], [6, 12, 17], [8, 9, 17], [11, 12, 16]] := rfl
  have hr0_16 : restrictCNF [[9, 18], [11, 15], [1, 8, 16], [6, 12, 17], [8, 9, 17], [11, 12, 16]] 16 false = [[1, 8], [9, 18], [11, 12], [11, 15], [6, 12, 17], [8, 9, 17]] := rfl
  have hn0_16 : isNormCNF [[1, 8], [9, 18], [11, 12], [11, 15], [6, 12, 17], [8, 9, 17]] = true := rfl
  have hr1_16 : restrictCNF [[9, 18], [11, 15], [1, 8, 16], [6, 12, 17], [8, 9, 17], [11, 12, 16]] 16 true = [[9, 18], [11, 15], [6, 12, 17], [8, 9, 17]] := rfl
  have hn1_16 : isNormCNF [[9, 18], [11, 15], [6, 12, 17], [8, 9, 17]] = true := rfl
  have hr0_17 : restrictCNF [[9, 18], [11, 15], [1, 8, 16], [6, 12, 17], [8, 9, 17], [11, 12, 16]] 17 false = [[6, 12], [8, 9], [9, 18], [11, 15], [1, 8, 16], [11, 12, 16]] := rfl
  have hn0_17 : isNormCNF [[6, 12], [8, 9], [9, 18], [11, 15], [1, 8, 16], [11, 12, 16]] = true := rfl
  have hr1_17 : restrictCNF [[9, 18], [11, 15], [1, 8, 16], [6, 12, 17], [8, 9, 17], [11, 12, 16]] 17 true = [[9, 18], [11, 15], [1, 8, 16], [11, 12, 16]] := rfl
  have hn1_17 : isNormCNF [[9, 18], [11, 15], [1, 8, 16], [11, 12, 16]] = true := rfl
  have hr0_18 : restrictCNF [[9, 18], [11, 15], [1, 8, 16], [6, 12, 17], [8, 9, 17], [11, 12, 16]] 18 false = [[9], [11, 15], [1, 8, 16], [6, 12, 17], [11, 12, 16]] := rfl
  have hn0_18 : isNormCNF [[9], [11, 15], [1, 8, 16], [6, 12, 17], [11, 12, 16]] = true := rfl
  have hr1_18 : restrictCNF [[9, 18], [11, 15], [1, 8, 16], [6, 12, 17], [8, 9, 17], [11, 12, 16]] 18 true = [[11, 15], [1, 8, 16], [6, 12, 17], [8, 9, 17], [11, 12, 16]] := rfl
  have hn1_18 : isNormCNF [[11, 15], [1, 8, 16], [6, 12, 17], [8, 9, 17], [11, 12, 16]] = true := rfl
  cnf_first_gate (vs := [1, 6, 8, 9, 11, 12, 15, 16, 17, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_M8_rim_p_3455) (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_M8_rim_p_3434) (fg_km2_d2 hn hn1_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_M8_rim_p_3455) (fg_km2_d2 hn hn1_1 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_M8_rim_p_3434)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_3398) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_M8_rim_p_3458) (fg_km2_d2 hn hn1_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_3398) (fg_km4 hn hn1_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_3398)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3458) (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3458) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3438) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3438)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3458) (fg_km1_d2 hn hn1_11 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3458) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3438) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3438)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3419) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3458) (fg_km2_d2 hn hn1_1 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3419) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3438)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3454) (fg_km2_d2 hn hn0_1 hr0_1 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3435) (fg_km2_d2 hn hn1_1 hr1_1 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3454) (fg_km2_d2 hn hn1_1 hr1_1 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3435)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_1 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3458) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_M8_rim_p_3458) (fg_km1_d2 hn hn0_16 hr1_1 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3438) (fg_km4 hn hn1_1 hr1_1 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3420)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3409) (fg_km1_d2 hn hn1_17 hr0_1 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3458) (fg_km2_d2 hn hn1_1 hr1_1 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3409) (fg_km1_d2 hn hn1_17 hr1_1 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3438)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3448) (fg_km2_d2 hn hn0_1 hr0_1 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3439) (fg_km2_d2 hn hn1_1 hr1_1 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3448) (fg_km2_d2 hn hn1_1 hr1_1 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3439)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_3455) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_3455) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_3434) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_3434)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3455) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3455) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3434) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3434)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3455) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3455) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3434) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3434)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3455) (fg_km1_d1 hn hr0_6 rfl (le_of_ble rfl) s_M8_rim_p_3455) (fg_km1_d2 hn hn0_12 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3434) (fg_km4 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3419)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3454) (fg_km2_d2 hn hn0_6 hr0_6 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3435) (fg_km2_d2 hn hn1_6 hr1_6 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3454) (fg_km2_d2 hn hn1_6 hr1_6 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3435)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_6 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3455) (fg_km1_d2 hn hn1_16 hr0_6 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3455) (fg_km1_d2 hn hn0_16 hr1_6 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3434) (fg_km1_d2 hn hn1_16 hr1_6 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3434)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_6 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3455) (fg_km1_d1 hn hr0_6 rfl (le_of_ble rfl) s_M8_rim_p_3455) (fg_km1_d2 hn hn0_17 hr1_6 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3434) (fg_km4 hn hn1_6 hr1_6 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3409)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_6 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3455) (fg_km1_d2 hn hn1_18 hr0_6 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3455) (fg_km1_d2 hn hn0_18 hr1_6 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3434) (fg_km1_d2 hn hn1_18 hr1_6 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3434)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3398) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3398) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3445) (fg_km3 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3398)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3398) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3398) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3433) (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3398)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3419) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3398) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3419) (fg_km4 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3419)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3454) (fg_km2_d2 hn hn0_8 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3435) (fg_km2_d2 hn hn1_8 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3454) (fg_km2_d2 hn hn1_8 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3435)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3398) (fg_km1_d2 hn hn1_16 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3398) (fg_km2_d2 hn hn1_8 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3420) (fg_km3 hn hn1_16 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3398)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3398) (fg_km1_d2 hn hn1_17 hr0_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3398) (fg_km2_d2 hn hn1_8 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3409) (fg_km3 hn hn1_17 hr0_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3398)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3398) (fg_km1_d2 hn hn1_18 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3398) (fg_km2_d2 hn hn1_8 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3448) (fg_km2_d2 hn hn1_8 hr1_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3439)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3433) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3445) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3433) (fg_km6 hn hn1_9 hr1_9 hr1_11 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3427 rfl (le_of_ble rfl) s_M8_rim_p_3433)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3419) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3445) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3419) (fg_km4 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3419)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3454) (fg_km2_d2 hn hn0_9 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3435) (fg_km2_d2 hn hn1_9 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3454) (fg_km2_d2 hn hn1_9 hr1_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3435)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3445) (fg_km1_d2 hn hn1_16 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3445) (fg_km2_d2 hn hn1_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3420) (fg_km4 hn hn1_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3420)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3409) (fg_km1_d2 hn hn1_17 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3445) (fg_km2_d2 hn hn1_9 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3409) (fg_km4 hn hn1_9 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3409)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3448) (fg_km2_d2 hn hn0_9 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3439) (fg_km5 hn hn0_18 hr1_9 hr0_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3460 rfl (le_of_ble rfl) s_M8_rim_p_3445) (fg_km2_d1 hn hr1_18 rfl (le_of_ble rfl) s_M8_rim_p_3439)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3419) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3433) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3419) (fg_km4 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3419)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3454) (fg_km2_d2 hn hn0_11 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3435) (fg_km5 hn hn0_15 hr1_11 hr0_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3427 rfl (le_of_ble rfl) s_M8_rim_p_3433) (fg_km2_d1 hn hr1_15 rfl (le_of_ble rfl) s_M8_rim_p_3435)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3433) (fg_km1_d2 hn hn1_16 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3433) (fg_km2_d2 hn hn1_11 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3420) (fg_km4 hn hn1_11 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3420)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3409) (fg_km1_d2 hn hn1_17 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3433) (fg_km2_d2 hn hn1_11 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3409) (fg_km4 hn hn1_11 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3409)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3448) (fg_km2_d2 hn hn0_11 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3439) (fg_km2_d2 hn hn1_11 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3448) (fg_km2_d2 hn hn1_11 hr1_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3439)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3454) (fg_km2_d2 hn hn0_12 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3435) (fg_km2_d2 hn hn1_12 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3454) (fg_km2_d2 hn hn1_12 hr1_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3435)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3419) (fg_km1_d2 hn hn1_16 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3419) (fg_km2_d2 hn hn1_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3420) (fg_km3 hn hn1_16 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3419)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3419) (fg_km1_d2 hn hn1_17 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3419) (fg_km2_d2 hn hn1_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3409) (fg_km3 hn hn1_17 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3419)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3419) (fg_km1_d2 hn hn1_18 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3419) (fg_km2_d2 hn hn1_12 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3448) (fg_km2_d2 hn hn1_12 hr1_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3439)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3454) (fg_km1_d2 hn hn1_16 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3454) (fg_km1_d2 hn hn0_16 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3435) (fg_km1_d2 hn hn1_16 hr1_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3435)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3454) (fg_km1_d2 hn hn1_17 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3454) (fg_km1_d2 hn hn0_17 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3435) (fg_km1_d2 hn hn1_17 hr1_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3435)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3454) (fg_km1_d2 hn hn1_18 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3454) (fg_km1_d2 hn hn0_18 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3435) (fg_km1_d2 hn hn1_18 hr1_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3435)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_16 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3409) (fg_km1_d2 hn hn1_17 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3420) (fg_km2_d2 hn hn1_16 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3409) (fg_km4 hn hn1_16 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3409)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_16 hr0_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3448) (fg_km2_d2 hn hn0_16 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3439) (fg_km2_d2 hn hn1_16 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3448) (fg_km2_d2 hn hn1_16 hr1_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3439)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3409) (fg_km1_d2 hn hn1_18 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3409) (fg_km2_d2 hn hn1_17 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3448) (fg_km2_d2 hn hn1_17 hr1_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3439)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rim_p_3462 : FcLB (evalCNF [[9, 18], [11, 15], [1, 8, 16], [6, 12, 17], [11, 12, 16], [2, 8, 9, 17]]) 14 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3461

theorem s_M8_rim_p_3463 : FcLB (evalCNF [[9, 18], [11, 15], [14, 15], [1, 8, 16], [6, 12, 17], [11, 12, 16], [2, 8, 9, 17]]) 15 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3462

theorem s_M8_rim_p_3464 : FcLB (evalCNF [[9, 10], [9, 17], [12, 17], [10, 11, 15], [11, 12, 16]]) 9 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1694

theorem s_M8_rim_p_3465 : FcLB (evalCNF [[9, 10], [9, 17], [12, 17], [14, 15], [10, 11, 15], [11, 12, 16]]) 10 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3464

theorem s_M8_rim_p_3466 : FcLB (evalCNF [[1, 16], [9, 10], [9, 17], [12, 17], [14, 15], [10, 11, 15], [11, 12, 16]]) 11 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3465

theorem s_M8_rim_p_3467 : FcLB (evalCNF [[9, 10], [14, 15], [10, 11, 15], [11, 12, 16]]) 8 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1759

theorem s_M8_rim_p_3468 : FcLB (evalCNF [[1, 16], [9, 10], [14, 15], [10, 11, 15], [11, 12, 16]]) 9 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3467

theorem s_M8_rim_p_3469 : FcLB (evalCNF [[9, 10], [14, 15], [10, 11, 15], [11, 12, 16]]) 8 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3374

theorem s_M8_rim_p_3470 : FcLB (evalCNF [[9, 10], [12, 17], [14, 15], [10, 11, 15], [11, 12, 16]]) 9 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3469

theorem s_M8_rim_p_3471 : FcLB (evalCNF [[16], [9, 10], [14, 15], [10, 11, 15]]) 6 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1752

theorem s_M8_rim_p_3472 : FcLB (evalCNF [[1, 16], [9, 10], [14, 15], [10, 11, 15]]) 7 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3471

theorem s_M8_rim_p_3473 : FcLB (evalCNF [[12], [1, 16], [9, 10], [14, 15], [10, 11, 15]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3472

theorem s_M8_rim_p_3474 : FcLB (evalCNF [[17], [9, 10], [14, 15], [10, 11, 15]]) 6 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1752

theorem s_M8_rim_p_3475 : FcLB (evalCNF [[9, 10], [12, 17], [14, 15], [10, 11, 15]]) 7 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3474

theorem s_M8_rim_p_3476 : FcLB (evalCNF [[16], [9, 10], [12, 17], [14, 15], [10, 11, 15]]) 8 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3475

theorem s_M8_rim_p_3477 : FcLB (evalCNF [[9, 10], [14, 15], [10, 11, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_3478 : FcLB (evalCNF [[12], [9, 10], [14, 15], [10, 11, 15]]) 6 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3477

theorem s_M8_rim_p_3479 : FcLB (evalCNF [[12], [16], [9, 10], [14, 15], [10, 11, 15]]) 7 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3478

theorem s_M8_rim_p_3480 : FcLB (evalCNF [[1, 16], [9, 10], [12, 17], [14, 15], [10, 11, 15], [11, 12, 16]]) 11 :=
  cnf_f1_pair_cc (v1 := 17) (v2 := 1) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_3468 s_M8_rim_p_3470 s_M8_rim_p_3473 s_M8_rim_p_3476 s_M8_rim_p_3479

theorem s_M8_rim_p_3481 : FcLB (evalCNF [[1, 16], [9, 10], [12, 17], [14, 15], [2, 9, 17], [10, 11, 15], [11, 12, 16]]) 13 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_3466 s_M8_rim_p_3480

theorem s_M8_rim_p_3482 : FcLB (evalCNF [[1, 16], [9, 10], [14, 15], [2, 9, 17], [6, 12, 17], [10, 11, 15], [11, 12, 16]]) 14 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3481

theorem s_M8_rim_p_3483 : FcLB (evalCNF [[1, 16], [14, 15], [2, 9, 17], [6, 12, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16]]) 15 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3482

theorem s_M8_rim_p_3484 : FcLB (evalCNF [[8, 9], [8, 16], [9, 10], [10, 11, 15], [11, 12, 16]]) 9 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2972

theorem s_M8_rim_p_3485 : FcLB (evalCNF [[6, 12], [8, 9], [8, 16], [9, 10], [10, 11, 15], [11, 12, 16]]) 10 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3484

theorem s_M8_rim_p_3486 : FcLB (evalCNF [[6, 12], [8, 9], [8, 16], [9, 10], [14, 15], [10, 11, 15], [11, 12, 16]]) 11 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3485

theorem s_M8_rim_p_3487 : FcLB (evalCNF [[6, 12], [8, 16], [11, 12, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_3488 : FcLB (evalCNF [[6, 12], [10, 11], [11, 12, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_3489 : FcLB (evalCNF [[6, 12], [8, 16]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2263

theorem s_M8_rim_p_3490 : FcLB (evalCNF [[11], [6, 12], [8, 16]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3489

theorem s_M8_rim_p_3491 : FcLB (evalCNF [[6, 12], [10, 11]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2479

theorem s_M8_rim_p_3492 : FcLB (evalCNF [[16], [6, 12], [10, 11]]) 4 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3491

theorem s_M8_rim_p_3493 : FcLB (evalCNF [[6, 12]]) 1 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_182

theorem s_M8_rim_p_3494 : FcLB (evalCNF [[16], [6, 12]]) 2 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3493

theorem s_M8_rim_p_3495 : FcLB (evalCNF [[11], [16], [6, 12]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3494

theorem s_M8_rim_p_3496 : FcLB (evalCNF [[6, 12], [8, 16], [10, 11], [11, 12, 16]]) 7 :=
  cnf_f1_pair_cc (v1 := 10) (v2 := 8) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_3487 s_M8_rim_p_3488 s_M8_rim_p_3490 s_M8_rim_p_3492 s_M8_rim_p_3495

theorem s_M8_rim_p_3497 : FcLB (evalCNF [[6, 12], [8, 16], [10, 11, 15], [11, 12, 16]]) 8 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3496

theorem s_M8_rim_p_3498 : FcLB (evalCNF [[6, 12], [8, 16], [14, 15], [10, 11, 15], [11, 12, 16]]) 9 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3497

theorem s_M8_rim_p_3499 : FcLB (evalCNF [[6, 12], [11, 15], [11, 12, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

end FcKernel.Certs
