import FcKernel.CertHelpers
import FcKernel.Certs.M8_rng_p_c0
import FcKernel.Certs.M8_rng_p_c1
import FcKernel.Certs.M8_rng_p_c2
import FcKernel.Certs.M8_rng_p_c3
import FcKernel.Certs.M8_rng_p_c4
import FcKernel.Certs.M8_rng_p_c5
import FcKernel.Certs.M8_rng_p_c6
import FcKernel.Certs.M8_rng_p_c7
import FcKernel.Certs.M8_rng_p_c8

namespace FcKernel.Certs

theorem s_M8_rng_p_2250 : FcLB (evalCNF [[0, 8], [14, 18], [8, 9, 16], [9, 10, 17], [13, 14, 17]]) 10 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2249

theorem s_M8_rng_p_2251 : FcLB (evalCNF [[14], [9, 16], [9, 17], [13, 16]]) 5 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1055

theorem s_M8_rng_p_2252 : FcLB (evalCNF [[9, 16], [9, 17], [13, 16], [14, 18], [13, 14, 17]]) 7 :=
  cnf_split2 (v := 18) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_2251 s_M8_rng_p_198

theorem s_M8_rng_p_2253 : FcLB (evalCNF [[9, 17], [13, 16], [14, 18], [8, 9, 16], [13, 14, 17]]) 9 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_2252 s_M8_rng_p_1113

theorem s_M8_rng_p_2254 : FcLB (evalCNF [[9, 17], [14, 18], [8, 9, 16], [12, 13, 16], [13, 14, 17]]) 10 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2253

theorem s_M8_rng_p_2255 : FcLB (evalCNF [[14, 18], [8, 9, 16], [9, 10, 17], [12, 13, 16], [13, 14, 17]]) 11 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2254

theorem s_M8_rng_p_2256 : FcLB (evalCNF [[9, 16], [9, 10, 17], [12, 13, 16], [13, 14, 17]]) 8 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1419

theorem s_M8_rng_p_2257 : FcLB (evalCNF [[9, 16], [14, 18], [9, 10, 17], [12, 13, 16], [13, 14, 17]]) 9 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2256

theorem s_M8_rng_p_2258 : FcLB (evalCNF [[0], [9, 16], [14, 18], [9, 10, 17], [12, 13, 16], [13, 14, 17]]) 10 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2257

theorem s_M8_rng_p_2259 : FcLB (evalCNF [[9, 17], [14, 18], [13, 14, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_2260 : FcLB (evalCNF [[9, 17], [14, 18]]) 3 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1714

theorem s_M8_rng_p_2261 : FcLB (evalCNF [[13], [9, 17], [14, 18]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2260

theorem s_M8_rng_p_2262 : FcLB (evalCNF [[12, 13]]) 1 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_111

theorem s_M8_rng_p_2263 : FcLB (evalCNF [[14], [12, 13]]) 2 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2262

theorem s_M8_rng_p_2264 : FcLB (evalCNF [[12, 13], [14, 18]]) 3 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2263

theorem s_M8_rng_p_2265 : FcLB (evalCNF [[17], [12, 13], [14, 18]]) 4 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2264

theorem s_M8_rng_p_2266 : FcLB (evalCNF [[17], [14, 18]]) 2 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_437

theorem s_M8_rng_p_2267 : FcLB (evalCNF [[13], [17], [14, 18]]) 3 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2266

theorem s_M8_rng_p_2268 : FcLB (evalCNF [[9, 17], [12, 13], [14, 18], [13, 14, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 12) (v2 := 9) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_2259 s_M8_rng_p_2120 s_M8_rng_p_2261 s_M8_rng_p_2265 s_M8_rng_p_2267

theorem s_M8_rng_p_2269 : FcLB (evalCNF [[9, 17], [14, 18], [12, 13, 16], [13, 14, 17]]) 8 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2268

theorem s_M8_rng_p_2270 : FcLB (evalCNF [[14, 18], [9, 10, 17], [12, 13, 16], [13, 14, 17]]) 9 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2269

theorem s_M8_rng_p_2271 : FcLB (evalCNF [[8], [14, 18], [9, 10, 17], [12, 13, 16], [13, 14, 17]]) 10 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2270

theorem s_M8_rng_p_2272 : FcLB (evalCNF [[0, 8], [9, 17], [13, 16], [8, 9, 16]]) 7 :=
  cnf_f1_pair_cc (v1 := 17) (v2 := 13) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_718 s_M8_rng_p_1980 s_M8_rng_p_721 s_M8_rng_p_1985 s_M8_rng_p_727

theorem s_M8_rng_p_2273 : FcLB (evalCNF [[0, 8], [13, 16], [8, 9, 16], [9, 10, 17]]) 8 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2272

theorem s_M8_rng_p_2274 : FcLB (evalCNF [[0, 8], [8, 9, 16], [9, 10, 17], [12, 13, 16]]) 9 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2273

theorem s_M8_rng_p_2275 : FcLB (evalCNF [[14], [0, 8], [8, 9, 16], [9, 10, 17], [12, 13, 16]]) 10 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2274

theorem s_M8_rng_p_2276 : FcLB (evalCNF [[0, 8], [9, 17], [14, 18], [8, 9, 16], [12, 13, 16], [13, 14, 17]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2254

theorem s_M8_rng_p_2277 : FcLB (evalCNF [[0, 8], [13, 16], [14, 18], [8, 9, 16], [9, 10, 17], [13, 14, 17]]) 11 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2146

theorem s_M8_rng_p_2278 : FcLB (evalCNF [[13, 16], [14, 18], [9, 10, 17], [13, 14, 17]]) 8 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1186

theorem s_M8_rng_p_2279 : FcLB (evalCNF [[14, 18], [9, 10, 17], [12, 13, 16], [13, 14, 17]]) 9 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2278

set_option maxHeartbeats 4000000 in
theorem s_M8_rng_p_2280 : FcLB (evalCNF [[0, 8], [14, 18], [8, 9, 16], [9, 10, 17], [12, 13, 16], [13, 14, 17]]) 13 :=
  have hn : isNormCNF [[0, 8], [14, 18], [8, 9, 16], [9, 10, 17], [12, 13, 16], [13, 14, 17]] = true := rfl
  have hr0_0 : restrictCNF [[0, 8], [14, 18], [8, 9, 16], [9, 10, 17], [12, 13, 16], [13, 14, 17]] 0 false = [[8], [14, 18], [9, 10, 17], [12, 13, 16], [13, 14, 17]] := rfl
  have hn0_0 : isNormCNF [[8], [14, 18], [9, 10, 17], [12, 13, 16], [13, 14, 17]] = true := rfl
  have hr1_0 : restrictCNF [[0, 8], [14, 18], [8, 9, 16], [9, 10, 17], [12, 13, 16], [13, 14, 17]] 0 true = [[14, 18], [8, 9, 16], [9, 10, 17], [12, 13, 16], [13, 14, 17]] := rfl
  have hn1_0 : isNormCNF [[14, 18], [8, 9, 16], [9, 10, 17], [12, 13, 16], [13, 14, 17]] = true := rfl
  have hr0_8 : restrictCNF [[0, 8], [14, 18], [8, 9, 16], [9, 10, 17], [12, 13, 16], [13, 14, 17]] 8 false = [[0], [9, 16], [14, 18], [9, 10, 17], [12, 13, 16], [13, 14, 17]] := rfl
  have hn0_8 : isNormCNF [[0], [9, 16], [14, 18], [9, 10, 17], [12, 13, 16], [13, 14, 17]] = true := rfl
  have hr1_8 : restrictCNF [[0, 8], [14, 18], [8, 9, 16], [9, 10, 17], [12, 13, 16], [13, 14, 17]] 8 true = [[14, 18], [9, 10, 17], [12, 13, 16], [13, 14, 17]] := rfl
  have hn1_8 : isNormCNF [[14, 18], [9, 10, 17], [12, 13, 16], [13, 14, 17]] = true := rfl
  have hr0_9 : restrictCNF [[0, 8], [14, 18], [8, 9, 16], [9, 10, 17], [12, 13, 16], [13, 14, 17]] 9 false = [[0, 8], [8, 16], [10, 17], [14, 18], [12, 13, 16], [13, 14, 17]] := rfl
  have hn0_9 : isNormCNF [[0, 8], [8, 16], [10, 17], [14, 18], [12, 13, 16], [13, 14, 17]] = true := rfl
  have hr1_9 : restrictCNF [[0, 8], [14, 18], [8, 9, 16], [9, 10, 17], [12, 13, 16], [13, 14, 17]] 9 true = [[0, 8], [14, 18], [12, 13, 16], [13, 14, 17]] := rfl
  have hn1_9 : isNormCNF [[0, 8], [14, 18], [12, 13, 16], [13, 14, 17]] = true := rfl
  have hr0_10 : restrictCNF [[0, 8], [14, 18], [8, 9, 16], [9, 10, 17], [12, 13, 16], [13, 14, 17]] 10 false = [[0, 8], [9, 17], [14, 18], [8, 9, 16], [12, 13, 16], [13, 14, 17]] := rfl
  have hn0_10 : isNormCNF [[0, 8], [9, 17], [14, 18], [8, 9, 16], [12, 13, 16], [13, 14, 17]] = true := rfl
  have hr1_10 : restrictCNF [[0, 8], [14, 18], [8, 9, 16], [9, 10, 17], [12, 13, 16], [13, 14, 17]] 10 true = [[0, 8], [14, 18], [8, 9, 16], [12, 13, 16], [13, 14, 17]] := rfl
  have hn1_10 : isNormCNF [[0, 8], [14, 18], [8, 9, 16], [12, 13, 16], [13, 14, 17]] = true := rfl
  have hr0_12 : restrictCNF [[0, 8], [14, 18], [8, 9, 16], [9, 10, 17], [12, 13, 16], [13, 14, 17]] 12 false = [[0, 8], [13, 16], [14, 18], [8, 9, 16], [9, 10, 17], [13, 14, 17]] := rfl
  have hn0_12 : isNormCNF [[0, 8], [13, 16], [14, 18], [8, 9, 16], [9, 10, 17], [13, 14, 17]] = true := rfl
  have hr1_12 : restrictCNF [[0, 8], [14, 18], [8, 9, 16], [9, 10, 17], [12, 13, 16], [13, 14, 17]] 12 true = [[0, 8], [14, 18], [8, 9, 16], [9, 10, 17], [13, 14, 17]] := rfl
  have hn1_12 : isNormCNF [[0, 8], [14, 18], [8, 9, 16], [9, 10, 17], [13, 14, 17]] = true := rfl
  have hr0_13 : restrictCNF [[0, 8], [14, 18], [8, 9, 16], [9, 10, 17], [12, 13, 16], [13, 14, 17]] 13 false = [[0, 8], [12, 16], [14, 17], [14, 18], [8, 9, 16], [9, 10, 17]] := rfl
  have hn0_13 : isNormCNF [[0, 8], [12, 16], [14, 17], [14, 18], [8, 9, 16], [9, 10, 17]] = true := rfl
  have hr1_13 : restrictCNF [[0, 8], [14, 18], [8, 9, 16], [9, 10, 17], [12, 13, 16], [13, 14, 17]] 13 true = [[0, 8], [14, 18], [8, 9, 16], [9, 10, 17]] := rfl
  have hn1_13 : isNormCNF [[0, 8], [14, 18], [8, 9, 16], [9, 10, 17]] = true := rfl
  have hr0_14 : restrictCNF [[0, 8], [14, 18], [8, 9, 16], [9, 10, 17], [12, 13, 16], [13, 14, 17]] 14 false = [[18], [0, 8], [13, 17], [8, 9, 16], [9, 10, 17], [12, 13, 16]] := rfl
  have hn0_14 : isNormCNF [[18], [0, 8], [13, 17], [8, 9, 16], [9, 10, 17], [12, 13, 16]] = true := rfl
  have hr1_14 : restrictCNF [[0, 8], [14, 18], [8, 9, 16], [9, 10, 17], [12, 13, 16], [13, 14, 17]] 14 true = [[0, 8], [8, 9, 16], [9, 10, 17], [12, 13, 16]] := rfl
  have hn1_14 : isNormCNF [[0, 8], [8, 9, 16], [9, 10, 17], [12, 13, 16]] = true := rfl
  have hr0_16 : restrictCNF [[0, 8], [14, 18], [8, 9, 16], [9, 10, 17], [12, 13, 16], [13, 14, 17]] 16 false = [[0, 8], [8, 9], [12, 13], [14, 18], [9, 10, 17], [13, 14, 17]] := rfl
  have hn0_16 : isNormCNF [[0, 8], [8, 9], [12, 13], [14, 18], [9, 10, 17], [13, 14, 17]] = true := rfl
  have hr1_16 : restrictCNF [[0, 8], [14, 18], [8, 9, 16], [9, 10, 17], [12, 13, 16], [13, 14, 17]] 16 true = [[0, 8], [14, 18], [9, 10, 17], [13, 14, 17]] := rfl
  have hn1_16 : isNormCNF [[0, 8], [14, 18], [9, 10, 17], [13, 14, 17]] = true := rfl
  have hr0_17 : restrictCNF [[0, 8], [14, 18], [8, 9, 16], [9, 10, 17], [12, 13, 16], [13, 14, 17]] 17 false = [[0, 8], [9, 10], [13, 14], [14, 18], [8, 9, 16], [12, 13, 16]] := rfl
  have hn0_17 : isNormCNF [[0, 8], [9, 10], [13, 14], [14, 18], [8, 9, 16], [12, 13, 16]] = true := rfl
  have hr1_17 : restrictCNF [[0, 8], [14, 18], [8, 9, 16], [9, 10, 17], [12, 13, 16], [13, 14, 17]] 17 true = [[0, 8], [14, 18], [8, 9, 16], [12, 13, 16]] := rfl
  have hn1_17 : isNormCNF [[0, 8], [14, 18], [8, 9, 16], [12, 13, 16]] = true := rfl
  have hr0_18 : restrictCNF [[0, 8], [14, 18], [8, 9, 16], [9, 10, 17], [12, 13, 16], [13, 14, 17]] 18 false = [[14], [0, 8], [8, 9, 16], [9, 10, 17], [12, 13, 16]] := rfl
  have hn0_18 : isNormCNF [[14], [0, 8], [8, 9, 16], [9, 10, 17], [12, 13, 16]] = true := rfl
  have hr1_18 : restrictCNF [[0, 8], [14, 18], [8, 9, 16], [9, 10, 17], [12, 13, 16], [13, 14, 17]] 18 true = [[0, 8], [8, 9, 16], [9, 10, 17], [12, 13, 16], [13, 14, 17]] := rfl
  cnf_first_gate (vs := [0, 8, 9, 10, 12, 13, 14, 16, 17, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rng_p_2271) (fg_km6 hn hn0_0 hr0_0 hr1_8 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rng_p_2279 rfl (le_of_ble rfl) s_M8_rng_p_2258) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rng_p_2255) (fg_km1_d1 hn hr1_0 rfl (le_of_ble rfl) s_M8_rng_p_2255)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_2203) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_2271) (fg_km2_d2 hn hn1_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_2203) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_2255)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_2276) (fg_km2_d2 hn hn0_0 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_2238) (fg_km2_d2 hn hn1_0 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_2276) (fg_km2_d2 hn hn1_0 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_2238)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2271) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2271) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2255) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2255)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2271) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2271) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2255) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2255)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2271) (fg_km1_d2 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2271) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2255) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2255)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2199) (fg_km1_d2 hn hn1_16 hr0_0 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2271) (fg_km2_d2 hn hn1_0 hr1_0 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2199) (fg_km1_d2 hn hn1_16 hr1_0 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2255)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2211) (fg_km1_d2 hn hn1_17 hr0_0 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2271) (fg_km2_d2 hn hn1_0 hr1_0 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2211) (fg_km1_d2 hn hn1_17 hr1_0 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2255)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2275) (fg_km2_d2 hn hn0_0 hr0_0 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2243) (fg_km2_d2 hn hn1_0 hr1_0 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2275) (fg_km2_d2 hn hn1_0 hr1_0 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2243)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_2203) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_2258) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_2203) (fg_km4 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_2203)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_2276) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_2238) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_2276) (fg_km2_d2 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_2238)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2277) (fg_km2_d2 hn hn0_8 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2250) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2277) (fg_km2_d2 hn hn1_8 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2250)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2258) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2258) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2222) (fg_km4 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2222)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2231) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2258) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2231) (fg_km6 hn hn1_8 hr1_8 hr1_14 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2227 rfl (le_of_ble rfl) s_M8_rng_p_2231)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2199) (fg_km1_d2 hn hn1_16 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2258) (fg_km2_d2 hn hn1_8 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2199) (fg_km4 hn hn1_8 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2199)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2211) (fg_km1_d2 hn hn1_17 hr0_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2258) (fg_km2_d2 hn hn1_8 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2211) (fg_km4 hn hn1_8 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2211)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2275) (fg_km2_d2 hn hn0_8 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2243) (fg_km2_d2 hn hn1_8 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2275) (fg_km2_d2 hn hn1_8 hr1_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2243)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_2276) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_2238) (fg_km2_d1 hn hr0_10 rfl (le_of_ble rfl) s_M8_rng_p_2276) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_2203)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2203) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2203) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2277) (fg_km2_d2 hn hn1_9 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2250)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2203) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2203) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2222) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2203)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2203) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2203) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2231) (fg_km3 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2203)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2199) (fg_km1_d2 hn hn1_16 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2203) (fg_km2_d2 hn hn1_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2199) (fg_km4 hn hn1_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2199)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2211) (fg_km1_d2 hn hn1_17 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2203) (fg_km2_d2 hn hn1_9 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2211) (fg_km4 hn hn1_9 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2211)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2275) (fg_km2_d2 hn hn0_9 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2243) (fg_km2_d2 hn hn1_9 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2275) (fg_km2_d2 hn hn1_9 hr1_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2243)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2276) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2276) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2238) (fg_km1_d2 hn hn1_12 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2238)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2276) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2276) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2238) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2238)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2276) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2276) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2238) (fg_km1_d2 hn hn1_14 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2238)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2276) (fg_km1_d2 hn hn1_16 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2276) (fg_km1_d2 hn hn0_16 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2238) (fg_km1_d2 hn hn1_16 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2238)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2276) (fg_km1_d1 hn hr0_10 rfl (le_of_ble rfl) s_M8_rng_p_2276) (fg_km1_d2 hn hn0_17 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2238) (fg_km4 hn hn1_10 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2211)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2275) (fg_km2_d2 hn hn0_10 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2243) (fg_km2_d2 hn hn1_10 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2275) (fg_km2_d2 hn hn1_10 hr1_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2243)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2277) (fg_km1_d1 hn hr0_12 rfl (le_of_ble rfl) s_M8_rng_p_2277) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2250) (fg_km4 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2222)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2277) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2277) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2250) (fg_km1_d2 hn hn1_14 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2250)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2199) (fg_km1_d1 hn hr0_12 rfl (le_of_ble rfl) s_M8_rng_p_2277) (fg_km2_d2 hn hn1_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2199) (fg_km4 hn hn1_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2199)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2211) (fg_km1_d2 hn hn1_17 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2277) (fg_km2_d2 hn hn1_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2211) (fg_km1_d2 hn hn1_17 hr1_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2250)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2275) (fg_km2_d2 hn hn0_12 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2243) (fg_km2_d2 hn hn1_12 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2275) (fg_km2_d2 hn hn1_12 hr1_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2243)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2231) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2222) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2231) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2222)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2199) (fg_km1_d2 hn hn1_16 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2222) (fg_km2_d2 hn hn1_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2199) (fg_km4 hn hn1_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2199)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2211) (fg_km1_d2 hn hn1_17 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2222) (fg_km2_d2 hn hn1_13 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2211) (fg_km4 hn hn1_13 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2211)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2275) (fg_km2_d2 hn hn0_13 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2243) (fg_km2_d2 hn hn1_13 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2275) (fg_km2_d2 hn hn1_13 hr1_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2243)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2199) (fg_km1_d2 hn hn1_16 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2231) (fg_km2_d2 hn hn1_14 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2199) (fg_km4 hn hn1_14 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2199)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2211) (fg_km1_d2 hn hn1_17 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2231) (fg_km2_d2 hn hn1_14 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2211) (fg_km4 hn hn1_14 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2211)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2275) (fg_km2_d2 hn hn0_14 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2243) (fg_km5 hn hn0_18 hr1_14 hr0_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2227 rfl (le_of_ble rfl) s_M8_rng_p_2231) (fg_km2_d1 hn hr1_18 rfl (le_of_ble rfl) s_M8_rng_p_2243)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_16 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2211) (fg_km1_d2 hn hn1_17 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2199) (fg_km2_d2 hn hn1_16 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2211) (fg_km4 hn hn1_16 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2211)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_16 hr0_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2275) (fg_km2_d2 hn hn0_16 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2243) (fg_km2_d2 hn hn1_16 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2275) (fg_km2_d2 hn hn1_16 hr1_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2243)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_17 hr0_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2275) (fg_km2_d2 hn hn0_17 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2243) (fg_km2_d2 hn hn1_17 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2275) (fg_km2_d2 hn hn1_17 hr1_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2243)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rng_p_2281 : FcLB (evalCNF [[0, 8], [14, 18], [8, 9, 16], [9, 10, 17], [10, 11, 18], [12, 13, 16], [13, 14, 17]]) 15 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_2184 s_M8_rng_p_2280

theorem s_M8_rng_p_2282 : FcLB (evalCNF [[0, 8], [14, 18], [4, 11, 12], [8, 9, 16], [9, 10, 17], [10, 11, 18], [12, 13, 16], [13, 14, 17]]) 17 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_2133 s_M8_rng_p_2281

theorem s_M8_rng_p_2283 : FcLB (evalCNF [[0, 8], [14, 18], [4, 11, 12], [8, 9, 16], [10, 11, 18], [12, 13, 16], [13, 14, 17], [2, 9, 10, 17]]) 18 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2282

theorem s_M8_rng_p_2284 : FcLB (evalCNF [[0, 8], [14, 18], [4, 11, 12], [8, 9, 16], [10, 11, 18], [12, 13, 16], [2, 9, 10, 17], [6, 13, 14, 17]]) 19 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2283

theorem s_M8_rng_p_2285 : FcLB (evalCNF [[10, 11], [11, 12], [12, 13]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_2286 : FcLB (evalCNF [[11], [12, 13]]) 2 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2262

theorem s_M8_rng_p_2287 : FcLB (evalCNF [[11], [17], [12, 13]]) 3 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2286

theorem s_M8_rng_p_2288 : FcLB (evalCNF [[10], [13], [11, 12]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_496

theorem s_M8_rng_p_2289 : FcLB (evalCNF [[10, 11], [10, 17], [11, 12], [12, 13], [13, 17]]) 7 :=
  have hn : isNormCNF [[10, 11], [10, 17], [11, 12], [12, 13], [13, 17]] = true := rfl
  have hr0_10 : restrictCNF [[10, 11], [10, 17], [11, 12], [12, 13], [13, 17]] 10 false = [[11], [17], [12, 13]] := rfl
  have hn0_10 : isNormCNF [[11], [17], [12, 13]] = true := rfl
  have hr1_10 : restrictCNF [[10, 11], [10, 17], [11, 12], [12, 13], [13, 17]] 10 true = [[11, 12], [12, 13], [13, 17]] := rfl
  have hn1_10 : isNormCNF [[11, 12], [12, 13], [13, 17]] = true := rfl
  have hr0_11 : restrictCNF [[10, 11], [10, 17], [11, 12], [12, 13], [13, 17]] 11 false = [[10], [12], [13, 17]] := rfl
  have hn0_11 : isNormCNF [[10], [12], [13, 17]] = true := rfl
  have hr1_11 : restrictCNF [[10, 11], [10, 17], [11, 12], [12, 13], [13, 17]] 11 true = [[10, 17], [12, 13], [13, 17]] := rfl
  have hn1_11 : isNormCNF [[10, 17], [12, 13], [13, 17]] = true := rfl
  have hr0_12 : restrictCNF [[10, 11], [10, 17], [11, 12], [12, 13], [13, 17]] 12 false = [[11], [13], [10, 17]] := rfl
  have hn0_12 : isNormCNF [[11], [13], [10, 17]] = true := rfl
  have hr1_12 : restrictCNF [[10, 11], [10, 17], [11, 12], [12, 13], [13, 17]] 12 true = [[10, 11], [10, 17], [13, 17]] := rfl
  have hn1_12 : isNormCNF [[10, 11], [10, 17], [13, 17]] = true := rfl
  have hr0_13 : restrictCNF [[10, 11], [10, 17], [11, 12], [12, 13], [13, 17]] 13 false = [[12], [17], [10, 11]] := rfl
  have hn0_13 : isNormCNF [[12], [17], [10, 11]] = true := rfl
  have hr1_13 : restrictCNF [[10, 11], [10, 17], [11, 12], [12, 13], [13, 17]] 13 true = [[10, 11], [10, 17], [11, 12]] := rfl
  have hn1_13 : isNormCNF [[10, 11], [10, 17], [11, 12]] = true := rfl
  have hr0_17 : restrictCNF [[10, 11], [10, 17], [11, 12], [12, 13], [13, 17]] 17 false = [[10], [13], [11, 12]] := rfl
  have hn0_17 : isNormCNF [[10], [13], [11, 12]] = true := rfl
  have hr1_17 : restrictCNF [[10, 11], [10, 17], [11, 12], [12, 13], [13, 17]] 17 true = [[10, 11], [11, 12], [12, 13]] := rfl
  cnf_first_gate (vs := [10, 11, 12, 13, 17]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2287 rfl (le_of_ble rfl) s_M8_rng_p_1441) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1225) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1441) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1441)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1233 rfl (le_of_ble rfl) s_M8_rng_p_1223) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1223) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1441) (fg_km2_d2 hn hn1_10 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1223)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2287 rfl (le_of_ble rfl) s_M8_rng_p_1441) (fg_km2_d2 hn hn0_10 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1794) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1441) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1441)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2288 rfl (le_of_ble rfl) s_M8_rng_p_2285) (fg_km2_d2 hn hn0_10 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2285) (fg_km1_d2 hn hn0_17 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1441) (fg_km2_d2 hn hn1_10 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2285)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1233 rfl (le_of_ble rfl) s_M8_rng_p_1223) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1223) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1225) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1223)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1232 rfl (le_of_ble rfl) s_M8_rng_p_1225) (fg_km2_d2 hn hn0_11 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1794) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1225) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1225)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2288 rfl (le_of_ble rfl) s_M8_rng_p_2285) (fg_km2_d2 hn hn0_11 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2285) (fg_km1_d2 hn hn0_17 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1225) (fg_km2_d2 hn hn1_11 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2285)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1233 rfl (le_of_ble rfl) s_M8_rng_p_1223) (fg_km2_d2 hn hn0_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1794) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1223) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1223)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2288 rfl (le_of_ble rfl) s_M8_rng_p_2285) (fg_km2_d2 hn hn0_12 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2285) (fg_km1_d2 hn hn0_17 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1223) (fg_km2_d2 hn hn1_12 hr1_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2285)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2288 rfl (le_of_ble rfl) s_M8_rng_p_2285) (fg_km2_d2 hn hn0_13 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2285) (fg_km1_d2 hn hn0_17 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1794) (fg_km2_d2 hn hn1_13 hr1_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2285)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_M8_rng_p_2290 : FcLB (evalCNF [[10, 11], [10, 17], [11, 12], [13, 17], [12, 13, 16]]) 8 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2289

theorem s_M8_rng_p_2291 : FcLB (evalCNF [[10, 11], [10, 17], [11, 12], [12, 13, 16], [13, 14, 17]]) 9 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2290

theorem s_M8_rng_p_2292 : FcLB (evalCNF [[10, 17], [11, 12], [10, 11, 18], [12, 13, 16], [13, 14, 17]]) 10 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2291

theorem s_M8_rng_p_2293 : FcLB (evalCNF [[8, 16], [10, 17], [11, 12], [10, 11, 18], [12, 13, 16], [13, 14, 17]]) 11 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2292

theorem s_M8_rng_p_2294 : FcLB (evalCNF [[8, 15], [8, 16], [10, 17], [11, 12], [10, 11, 18], [14, 15, 18]]) 11 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1629

theorem s_M8_rng_p_2295 : FcLB (evalCNF [[10, 17], [14, 18], [10, 11, 18], [13, 14, 17]]) 7 :=
  cnf_split2 (v := 13) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_1031 s_M8_rng_p_1014

theorem s_M8_rng_p_2296 : FcLB (evalCNF [[11, 12], [14, 18]]) 3 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1024

theorem s_M8_rng_p_2297 : FcLB (evalCNF [[10], [11, 12], [14, 18]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2296

theorem s_M8_rng_p_2298 : FcLB (evalCNF [[10, 17], [11, 12], [14, 18], [10, 11, 18]]) 7 :=
  cnf_f1_pair_cc (v1 := 17) (v2 := 14) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_1927 s_M8_rng_p_1620 s_M8_rng_p_2297 s_M8_rng_p_1624 s_M8_rng_p_1625

theorem s_M8_rng_p_2299 : FcLB (evalCNF [[12], [10, 17], [14, 17], [14, 18], [10, 11, 18]]) 6 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1162

theorem s_M8_rng_p_2300 : FcLB (evalCNF [[10, 11], [10, 17], [11, 12], [12, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_2301 : FcLB (evalCNF [[14], [10, 11], [10, 17], [11, 12], [12, 13]]) 6 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2300

theorem s_M8_rng_p_2302 : FcLB (evalCNF [[11, 12], [11, 18], [12, 13], [14, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_2303 : FcLB (evalCNF [[17], [11, 12], [11, 18], [12, 13], [14, 18]]) 6 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2302

theorem s_M8_rng_p_2304 : FcLB (evalCNF [[10, 17], [12, 13], [13, 14, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_2305 : FcLB (evalCNF [[10, 17], [14, 18], [13, 14, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_2306 : FcLB (evalCNF [[10, 17], [12, 13]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2193

theorem s_M8_rng_p_2307 : FcLB (evalCNF [[14], [10, 17], [12, 13]]) 4 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2306

theorem s_M8_rng_p_2308 : FcLB (evalCNF [[17], [14, 18]]) 2 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1023

theorem s_M8_rng_p_2309 : FcLB (evalCNF [[10, 17], [14, 18]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2308

theorem s_M8_rng_p_2310 : FcLB (evalCNF [[13], [10, 17], [14, 18]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2309

theorem s_M8_rng_p_2311 : FcLB (evalCNF [[13], [14], [10, 17]]) 3 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1195

theorem s_M8_rng_p_2312 : FcLB (evalCNF [[10, 17], [12, 13], [14, 18], [13, 14, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 18) (v2 := 12) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_2304 s_M8_rng_p_2305 s_M8_rng_p_2307 s_M8_rng_p_2310 s_M8_rng_p_2311

theorem s_M8_rng_p_2313 : FcLB (evalCNF [[12], [10, 17], [10, 18], [14, 18], [13, 14, 17]]) 6 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_178

theorem s_M8_rng_p_2314 : FcLB (evalCNF [[10, 17], [11, 12], [12, 13], [14, 18], [10, 11, 18], [13, 14, 17]]) 9 :=
  have hn : isNormCNF [[10, 17], [11, 12], [12, 13], [14, 18], [10, 11, 18], [13, 14, 17]] = true := rfl
  have hr0_10 : restrictCNF [[10, 17], [11, 12], [12, 13], [14, 18], [10, 11, 18], [13, 14, 17]] 10 false = [[17], [11, 12], [11, 18], [12, 13], [14, 18]] := rfl
  have hr1_10 : restrictCNF [[10, 17], [11, 12], [12, 13], [14, 18], [10, 11, 18], [13, 14, 17]] 10 true = [[11, 12], [12, 13], [14, 18], [13, 14, 17]] := rfl
  have hr0_11 : restrictCNF [[10, 17], [11, 12], [12, 13], [14, 18], [10, 11, 18], [13, 14, 17]] 11 false = [[12], [10, 17], [10, 18], [14, 18], [13, 14, 17]] := rfl
  have hn0_11 : isNormCNF [[12], [10, 17], [10, 18], [14, 18], [13, 14, 17]] = true := rfl
  have hr1_11 : restrictCNF [[10, 17], [11, 12], [12, 13], [14, 18], [10, 11, 18], [13, 14, 17]] 11 true = [[10, 17], [12, 13], [14, 18], [13, 14, 17]] := rfl
  have hn1_11 : isNormCNF [[10, 17], [12, 13], [14, 18], [13, 14, 17]] = true := rfl
  have hr0_12 : restrictCNF [[10, 17], [11, 12], [12, 13], [14, 18], [10, 11, 18], [13, 14, 17]] 12 false = [[11], [13], [10, 17], [14, 18]] := rfl
  have hn0_12 : isNormCNF [[11], [13], [10, 17], [14, 18]] = true := rfl
  have hr1_12 : restrictCNF [[10, 17], [11, 12], [12, 13], [14, 18], [10, 11, 18], [13, 14, 17]] 12 true = [[10, 17], [14, 18], [10, 11, 18], [13, 14, 17]] := rfl
  have hn1_12 : isNormCNF [[10, 17], [14, 18], [10, 11, 18], [13, 14, 17]] = true := rfl
  have hr0_13 : restrictCNF [[10, 17], [11, 12], [12, 13], [14, 18], [10, 11, 18], [13, 14, 17]] 13 false = [[12], [10, 17], [14, 17], [14, 18], [10, 11, 18]] := rfl
  have hn0_13 : isNormCNF [[12], [10, 17], [14, 17], [14, 18], [10, 11, 18]] = true := rfl
  have hr1_13 : restrictCNF [[10, 17], [11, 12], [12, 13], [14, 18], [10, 11, 18], [13, 14, 17]] 13 true = [[10, 17], [11, 12], [14, 18], [10, 11, 18]] := rfl
  have hn1_13 : isNormCNF [[10, 17], [11, 12], [14, 18], [10, 11, 18]] = true := rfl
  have hr0_14 : restrictCNF [[10, 17], [11, 12], [12, 13], [14, 18], [10, 11, 18], [13, 14, 17]] 14 false = [[18], [10, 17], [11, 12], [12, 13], [13, 17]] := rfl
  have hn0_14 : isNormCNF [[18], [10, 17], [11, 12], [12, 13], [13, 17]] = true := rfl
  have hr1_14 : restrictCNF [[10, 17], [11, 12], [12, 13], [14, 18], [10, 11, 18], [13, 14, 17]] 14 true = [[10, 17], [11, 12], [12, 13], [10, 11, 18]] := rfl
  have hn1_14 : isNormCNF [[10, 17], [11, 12], [12, 13], [10, 11, 18]] = true := rfl
  have hr0_17 : restrictCNF [[10, 17], [11, 12], [12, 13], [14, 18], [10, 11, 18], [13, 14, 17]] 17 false = [[10], [11, 12], [12, 13], [13, 14], [14, 18]] := rfl
  have hn0_17 : isNormCNF [[10], [11, 12], [12, 13], [13, 14], [14, 18]] = true := rfl
  have hr1_17 : restrictCNF [[10, 17], [11, 12], [12, 13], [14, 18], [10, 11, 18], [13, 14, 17]] 17 true = [[11, 12], [12, 13], [14, 18], [10, 11, 18]] := rfl
  have hn1_17 : isNormCNF [[11, 12], [12, 13], [14, 18], [10, 11, 18]] = true := rfl
  have hr0_18 : restrictCNF [[10, 17], [11, 12], [12, 13], [14, 18], [10, 11, 18], [13, 14, 17]] 18 false = [[14], [10, 11], [10, 17], [11, 12], [12, 13]] := rfl
  have hn0_18 : isNormCNF [[14], [10, 11], [10, 17], [11, 12], [12, 13]] = true := rfl
  have hr1_18 : restrictCNF [[10, 17], [11, 12], [12, 13], [14, 18], [10, 11, 18], [13, 14, 17]] 18 true = [[10, 17], [11, 12], [12, 13], [13, 14, 17]] := rfl
  have hn1_18 : isNormCNF [[10, 17], [11, 12], [12, 13], [13, 14, 17]] = true := rfl
  cnf_first_gate (vs := [10, 11, 12, 13, 14, 17, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2303) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2303) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2110) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2110)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2303) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2303) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2110) (fg_km1_d2 hn hn1_12 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2110)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2303) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2303) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2110) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2110)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2303) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2303) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2110) (fg_km1_d2 hn hn1_14 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2110)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2303) (fg_km1_d2 hn hn1_17 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2303) (fg_km1_d2 hn hn0_17 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2110) (fg_km1_d2 hn hn1_17 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2110)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2303) (fg_km1_d2 hn hn1_18 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2303) (fg_km1_d2 hn hn0_18 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2110) (fg_km1_d2 hn hn1_18 hr1_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2110)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2313) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2295) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2312) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2295)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2299) (fg_km2_d2 hn hn0_11 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2298) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2299) (fg_km2_d2 hn hn1_11 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2298)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2114) (fg_km2_d2 hn hn0_11 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2103) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2114) (fg_km2_d2 hn hn1_11 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2103)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2112) (fg_km2_d2 hn hn0_11 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2105) (fg_km2_d2 hn hn1_11 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2112) (fg_km2_d2 hn hn1_11 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2105)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2301) (fg_km2_d2 hn hn0_11 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2106) (fg_km2_d2 hn hn1_11 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2301) (fg_km2_d2 hn hn1_11 hr1_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2106)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2299) (fg_km2_d2 hn hn0_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2298) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2295) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2295)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2114) (fg_km2_d2 hn hn0_12 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2103) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2295) (fg_km1_d2 hn hn1_14 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2295)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2112) (fg_km2_d2 hn hn0_12 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2105) (fg_km1_d2 hn hn0_17 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2295) (fg_km1_d2 hn hn1_17 hr1_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2295)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2301) (fg_km2_d2 hn hn0_12 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2106) (fg_km1_d2 hn hn0_18 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2295) (fg_km1_d2 hn hn1_18 hr1_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2295)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2114) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2103) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2114) (fg_km2_d2 hn hn1_13 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2103)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2112) (fg_km2_d2 hn hn0_13 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2105) (fg_km2_d2 hn hn1_13 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2112) (fg_km2_d2 hn hn1_13 hr1_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2105)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2301) (fg_km2_d2 hn hn0_13 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2106) (fg_km2_d2 hn hn1_13 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2301) (fg_km2_d2 hn hn1_13 hr1_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2106)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2114) (fg_km1_d2 hn hn1_17 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2114) (fg_km1_d2 hn hn0_17 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2103) (fg_km1_d2 hn hn1_17 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2103)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2114) (fg_km1_d2 hn hn1_18 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2114) (fg_km1_d2 hn hn0_18 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2103) (fg_km1_d2 hn hn1_18 hr1_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2103)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2112) (fg_km1_d2 hn hn1_18 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2112) (fg_km1_d2 hn hn0_18 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2105) (fg_km1_d2 hn hn1_18 hr1_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2105)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rng_p_2315 : FcLB (evalCNF [[10, 17], [11, 12], [14, 17], [14, 18], [10, 11, 18]]) 7 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_1161 s_M8_rng_p_1162

theorem s_M8_rng_p_2316 : FcLB (evalCNF [[10, 17], [11, 12], [14, 18], [10, 11, 18], [13, 14, 17]]) 9 :=
  cnf_split2 (v := 13) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_2315 s_M8_rng_p_1941

theorem s_M8_rng_p_2317 : FcLB (evalCNF [[10, 17], [11, 12], [14, 18], [10, 11, 18], [12, 13, 16], [13, 14, 17]]) 11 :=
  cnf_split2 (v := 16) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_2314 s_M8_rng_p_2316

theorem s_M8_rng_p_2318 : FcLB (evalCNF [[10, 17], [11, 12], [10, 11, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]]) 12 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2317

theorem s_M8_rng_p_2319 : FcLB (evalCNF [[8, 16], [12, 16]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_M8_rng_p_2320 : FcLB (evalCNF [[11], [8, 16], [12, 16]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2319

theorem s_M8_rng_p_2321 : FcLB (evalCNF [[11], [15], [8, 16], [12, 16]]) 4 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2320

theorem s_M8_rng_p_2322 : FcLB (evalCNF [[8, 15], [8, 16], [11, 12], [11, 18], [12, 16], [15, 18]]) 8 :=
  have hn : isNormCNF [[8, 15], [8, 16], [11, 12], [11, 18], [12, 16], [15, 18]] = true := rfl
  have hr0_8 : restrictCNF [[8, 15], [8, 16], [11, 12], [11, 18], [12, 16], [15, 18]] 8 false = [[15], [16], [11, 12], [11, 18]] := rfl
  have hn0_8 : isNormCNF [[15], [16], [11, 12], [11, 18]] = true := rfl
  have hr1_8 : restrictCNF [[8, 15], [8, 16], [11, 12], [11, 18], [12, 16], [15, 18]] 8 true = [[11, 12], [11, 18], [12, 16], [15, 18]] := rfl
  have hr0_11 : restrictCNF [[8, 15], [8, 16], [11, 12], [11, 18], [12, 16], [15, 18]] 11 false = [[12], [18], [8, 15], [8, 16]] := rfl
  have hn0_11 : isNormCNF [[12], [18], [8, 15], [8, 16]] = true := rfl
  have hr1_11 : restrictCNF [[8, 15], [8, 16], [11, 12], [11, 18], [12, 16], [15, 18]] 11 true = [[8, 15], [8, 16], [12, 16], [15, 18]] := rfl
  have hn1_11 : isNormCNF [[8, 15], [8, 16], [12, 16], [15, 18]] = true := rfl
  have hr0_12 : restrictCNF [[8, 15], [8, 16], [11, 12], [11, 18], [12, 16], [15, 18]] 12 false = [[11], [16], [8, 15], [15, 18]] := rfl
  have hn0_12 : isNormCNF [[11], [16], [8, 15], [15, 18]] = true := rfl
  have hr1_12 : restrictCNF [[8, 15], [8, 16], [11, 12], [11, 18], [12, 16], [15, 18]] 12 true = [[8, 15], [8, 16], [11, 18], [15, 18]] := rfl
  have hn1_12 : isNormCNF [[8, 15], [8, 16], [11, 18], [15, 18]] = true := rfl
  have hr0_15 : restrictCNF [[8, 15], [8, 16], [11, 12], [11, 18], [12, 16], [15, 18]] 15 false = [[8], [18], [11, 12], [12, 16]] := rfl
  have hn0_15 : isNormCNF [[8], [18], [11, 12], [12, 16]] = true := rfl
  have hr1_15 : restrictCNF [[8, 15], [8, 16], [11, 12], [11, 18], [12, 16], [15, 18]] 15 true = [[8, 16], [11, 12], [11, 18], [12, 16]] := rfl
  have hn1_15 : isNormCNF [[8, 16], [11, 12], [11, 18], [12, 16]] = true := rfl
  have hr0_16 : restrictCNF [[8, 15], [8, 16], [11, 12], [11, 18], [12, 16], [15, 18]] 16 false = [[8], [12], [11, 18], [15, 18]] := rfl
  have hn0_16 : isNormCNF [[8], [12], [11, 18], [15, 18]] = true := rfl
  have hr1_16 : restrictCNF [[8, 15], [8, 16], [11, 12], [11, 18], [12, 16], [15, 18]] 16 true = [[8, 15], [11, 12], [11, 18], [15, 18]] := rfl
  have hn1_16 : isNormCNF [[8, 15], [11, 12], [11, 18], [15, 18]] = true := rfl
  have hr0_18 : restrictCNF [[8, 15], [8, 16], [11, 12], [11, 18], [12, 16], [15, 18]] 18 false = [[11], [15], [8, 16], [12, 16]] := rfl
  have hn0_18 : isNormCNF [[11], [15], [8, 16], [12, 16]] = true := rfl
  have hr1_18 : restrictCNF [[8, 15], [8, 16], [11, 12], [11, 18], [12, 16], [15, 18]] 18 true = [[8, 15], [8, 16], [11, 12], [12, 16]] := rfl
  have hn1_18 : isNormCNF [[8, 15], [8, 16], [11, 12], [12, 16]] = true := rfl
  cnf_first_gate (vs := [8, 11, 12, 15, 16, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1308 rfl (le_of_ble rfl) s_M8_rng_p_1295) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1293) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1295) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1295)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1308 rfl (le_of_ble rfl) s_M8_rng_p_1295) (fg_km2_d2 hn hn0_8 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1292) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1295) (fg_km1_d2 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1295)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_8 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1308 rfl (le_of_ble rfl) s_M8_rng_p_1295) (fg_km2_d2 hn hn0_8 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1291) (fg_km1_d2 hn hn0_15 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1295) (fg_km1_d2 hn hn1_15 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1295)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_8 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1308 rfl (le_of_ble rfl) s_M8_rng_p_1295) (fg_km2_d2 hn hn0_8 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1369) (fg_km1_d2 hn hn0_16 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1295) (fg_km1_d2 hn hn1_16 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1295)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_8 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1308 rfl (le_of_ble rfl) s_M8_rng_p_1295) (fg_km2_d2 hn hn0_8 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1814) (fg_km1_d2 hn hn0_18 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1295) (fg_km1_d2 hn hn1_18 hr1_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1295)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1299 rfl (le_of_ble rfl) s_M8_rng_p_1293) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1292) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1293) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1293)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_11 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1299 rfl (le_of_ble rfl) s_M8_rng_p_1293) (fg_km2_d2 hn hn0_11 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1291) (fg_km1_d2 hn hn0_15 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1293) (fg_km1_d2 hn hn1_15 hr1_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1293)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_11 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1299 rfl (le_of_ble rfl) s_M8_rng_p_1293) (fg_km2_d2 hn hn0_11 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1369) (fg_km1_d2 hn hn0_16 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1293) (fg_km1_d2 hn hn1_16 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1293)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_11 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1299 rfl (le_of_ble rfl) s_M8_rng_p_1293) (fg_km2_d2 hn hn0_11 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1814) (fg_km1_d2 hn hn0_18 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1293) (fg_km1_d2 hn hn1_18 hr1_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1293)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_12 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1305 rfl (le_of_ble rfl) s_M8_rng_p_1292) (fg_km2_d2 hn hn0_12 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1291) (fg_km1_d2 hn hn0_15 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1292) (fg_km1_d2 hn hn1_15 hr1_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1292)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1305 rfl (le_of_ble rfl) s_M8_rng_p_1292) (fg_km2_d2 hn hn0_12 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1369) (fg_km1_d2 hn hn0_16 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1292) (fg_km1_d2 hn hn1_16 hr1_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1292)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_12 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1305 rfl (le_of_ble rfl) s_M8_rng_p_1292) (fg_km2_d2 hn hn0_12 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1814) (fg_km1_d2 hn hn0_18 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1292) (fg_km1_d2 hn hn1_18 hr1_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1292)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_15 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1302 rfl (le_of_ble rfl) s_M8_rng_p_1291) (fg_km2_d2 hn hn0_15 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1369) (fg_km1_d2 hn hn0_16 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1291) (fg_km1_d2 hn hn1_16 hr1_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1291)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_15 hr0_15 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2321 rfl (le_of_ble rfl) s_M8_rng_p_1814) (fg_km2_d2 hn hn0_15 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1814) (fg_km1_d2 hn hn0_18 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1291) (fg_km2_d2 hn hn1_15 hr1_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1814)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_16 hr0_16 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2321 rfl (le_of_ble rfl) s_M8_rng_p_1814) (fg_km2_d2 hn hn0_16 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1814) (fg_km1_d2 hn hn0_18 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1369) (fg_km2_d2 hn hn1_16 hr1_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1814)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_M8_rng_p_2323 : FcLB (evalCNF [[8, 15], [8, 16], [11, 12], [11, 18], [15, 18], [12, 13, 16]]) 9 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2322

theorem s_M8_rng_p_2324 : FcLB (evalCNF [[8, 15], [8, 16], [11, 12], [11, 18], [12, 13, 16], [14, 15, 18]]) 10 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2323

theorem s_M8_rng_p_2325 : FcLB (evalCNF [[8, 15], [8, 16], [11, 12], [10, 11, 18], [12, 13, 16], [14, 15, 18]]) 11 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2324

theorem s_M8_rng_p_2326 : FcLB (evalCNF [[8, 15], [8, 16], [12, 13, 16], [13, 14, 17], [14, 15, 18]]) 10 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_588

theorem s_M8_rng_p_2327 : FcLB (evalCNF [[8, 15], [8, 16], [11, 12], [12, 13, 16], [13, 14, 17], [14, 15, 18]]) 11 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2326

theorem s_M8_rng_p_2328 : FcLB (evalCNF [[8], [10, 17], [14, 17], [10, 11, 18], [14, 15, 18]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1772

theorem s_M8_rng_p_2329 : FcLB (evalCNF [[8, 15], [10, 17], [14, 17], [10, 11, 18], [14, 15, 18]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1769

theorem s_M8_rng_p_2330 : FcLB (evalCNF [[8, 15], [8, 16], [10, 17], [14, 17], [10, 11, 18], [14, 15, 18]]) 10 :=
  cnf_split2 (v := 16) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_2328 s_M8_rng_p_2329

theorem s_M8_rng_p_2331 : FcLB (evalCNF [[8, 15], [8, 16], [10, 17], [10, 11, 18], [13, 14, 17], [14, 15, 18]]) 11 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2330

theorem s_M8_rng_p_2332 : FcLB (evalCNF [[8, 15], [8, 16], [13, 14], [12, 13, 16], [14, 15, 18]]) 9 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_714

theorem s_M8_rng_p_2333 : FcLB (evalCNF [[8, 15], [8, 16], [12, 13, 16], [13, 14, 17], [14, 15, 18]]) 10 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2332

theorem s_M8_rng_p_2334 : FcLB (evalCNF [[8, 15], [8, 16], [10, 17], [12, 13, 16], [13, 14, 17], [14, 15, 18]]) 11 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2333

theorem s_M8_rng_p_2335 : FcLB (evalCNF [[10, 17], [11, 12], [10, 11, 18], [13, 14, 17], [14, 15, 18]]) 10 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2316

theorem s_M8_rng_p_2336 : FcLB (evalCNF [[8, 15], [10, 17], [11, 12], [10, 11, 18], [13, 14, 17], [14, 15, 18]]) 11 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2335

theorem s_M8_rng_p_2337 : FcLB (evalCNF [[17], [8, 15], [8, 16], [11, 12], [11, 18], [15, 18], [12, 13, 16]]) 10 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2323

theorem s_M8_rng_p_2338 : FcLB (evalCNF [[8, 16], [13, 17], [12, 13, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_2339 : FcLB (evalCNF [[8, 16], [13, 17]]) 3 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_755

theorem s_M8_rng_p_2340 : FcLB (evalCNF [[12], [8, 16], [13, 17]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2339

theorem s_M8_rng_p_2341 : FcLB (evalCNF [[13], [11, 12]]) 2 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_433

theorem s_M8_rng_p_2342 : FcLB (evalCNF [[11, 12], [13, 17]]) 3 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2341

theorem s_M8_rng_p_2343 : FcLB (evalCNF [[16], [11, 12], [13, 17]]) 4 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2342

theorem s_M8_rng_p_2344 : FcLB (evalCNF [[16], [13, 17]]) 2 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_142

theorem s_M8_rng_p_2345 : FcLB (evalCNF [[12], [16], [13, 17]]) 3 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2344

theorem s_M8_rng_p_2346 : FcLB (evalCNF [[8, 16], [11, 12], [13, 17], [12, 13, 16]]) 7 :=
  cnf_f1_pair_cc (v1 := 11) (v2 := 8) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_2338 s_M8_rng_p_1435 s_M8_rng_p_2340 s_M8_rng_p_2343 s_M8_rng_p_2345

theorem s_M8_rng_p_2347 : FcLB (evalCNF [[15], [8, 16], [11, 12], [13, 17], [12, 13, 16]]) 8 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2346

theorem s_M8_rng_p_2348 : FcLB (evalCNF [[8, 15], [8, 16], [11, 12], [13, 17], [12, 13, 16]]) 8 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2346

theorem s_M8_rng_p_2349 : FcLB (evalCNF [[8, 15], [8, 16], [11, 12], [13, 17], [15, 18], [12, 13, 16]]) 10 :=
  cnf_split2 (v := 18) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_2347 s_M8_rng_p_2348

theorem s_M8_rng_p_2350 : FcLB (evalCNF [[8, 15], [8, 16], [10, 17], [11, 12], [13, 17], [15, 18], [10, 11, 18], [12, 13, 16]]) 12 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_2337 s_M8_rng_p_2349

theorem s_M8_rng_p_2351 : FcLB (evalCNF [[16], [8, 15], [14, 15], [14, 17]]) 5 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1708

theorem s_M8_rng_p_2352 : FcLB (evalCNF [[8, 15], [8, 16], [14, 15], [14, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_2353 : FcLB (evalCNF [[8, 15], [8, 16], [12, 16], [14, 15], [14, 17]]) 7 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_2351 s_M8_rng_p_2352

theorem s_M8_rng_p_2354 : FcLB (evalCNF [[8, 15], [8, 16], [11, 12], [12, 16], [14, 15], [14, 17]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2353

theorem s_M8_rng_p_2355 : FcLB (evalCNF [[10, 17], [14, 15], [14, 17]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_2356 : FcLB (evalCNF [[11], [10, 17], [14, 15], [14, 17]]) 5 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2355

theorem s_M8_rng_p_2357 : FcLB (evalCNF [[10, 11], [10, 17], [14, 15], [14, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_2358 : FcLB (evalCNF [[10, 11], [10, 17], [11, 12], [14, 15], [14, 17]]) 7 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_2356 s_M8_rng_p_2357

theorem s_M8_rng_p_2359 : FcLB (evalCNF [[10, 11], [10, 17], [11, 12], [12, 16], [14, 15], [14, 17]]) 8 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2358

theorem s_M8_rng_p_2360 : FcLB (evalCNF [[17], [8, 15], [8, 16], [14, 15]]) 5 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_392

theorem s_M8_rng_p_2361 : FcLB (evalCNF [[8, 15], [8, 16], [10, 17], [14, 15], [14, 17]]) 7 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_2360 s_M8_rng_p_1835

theorem s_M8_rng_p_2362 : FcLB (evalCNF [[8, 15], [8, 16], [10, 11], [10, 17], [14, 15], [14, 17]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2361

theorem s_M8_rng_p_2363 : FcLB (evalCNF [[12], [8, 15], [8, 16], [14, 15]]) 5 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_733

theorem s_M8_rng_p_2364 : FcLB (evalCNF [[8, 15], [8, 16], [12, 16], [14, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_2365 : FcLB (evalCNF [[8, 15], [8, 16], [11, 12], [12, 16], [14, 15]]) 7 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_2363 s_M8_rng_p_2364

theorem s_M8_rng_p_2366 : FcLB (evalCNF [[8, 15], [8, 16], [10, 11], [11, 12], [12, 16], [14, 15]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2365

theorem s_M8_rng_p_2367 : FcLB (evalCNF [[8, 15], [8, 16], [12, 16]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_2368 : FcLB (evalCNF [[11], [8, 15], [8, 16], [12, 16]]) 5 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2367

theorem s_M8_rng_p_2369 : FcLB (evalCNF [[8, 15], [8, 16], [10, 11], [11, 12], [12, 16]]) 7 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_2368 s_M8_rng_p_1296

theorem s_M8_rng_p_2370 : FcLB (evalCNF [[8, 15], [8, 16], [10, 11], [10, 17], [11, 12], [12, 16]]) 8 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2369

theorem s_M8_rng_p_2371 : FcLB (evalCNF [[10], [8, 15], [14, 15], [14, 17]]) 5 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1868

theorem s_M8_rng_p_2372 : FcLB (evalCNF [[8, 15], [10, 11], [10, 17], [14, 15], [14, 17]]) 7 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_2371 s_M8_rng_p_1842

theorem s_M8_rng_p_2373 : FcLB (evalCNF [[8, 15], [10, 11], [10, 17], [11, 12], [14, 15], [14, 17]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2372

theorem s_M8_rng_p_2374 : FcLB (evalCNF [[10], [8, 15], [8, 16], [14, 15], [14, 17]]) 6 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2352

theorem s_M8_rng_p_2375 : FcLB (evalCNF [[10], [12], [8, 15], [8, 16], [14, 15], [14, 17]]) 7 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2374

theorem s_M8_rng_p_2376 : FcLB (evalCNF [[8], [10, 11], [10, 17], [11, 12], [12, 16]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1805

theorem s_M8_rng_p_2377 : FcLB (evalCNF [[8], [14], [10, 11], [10, 17], [11, 12], [12, 16]]) 7 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2376

theorem s_M8_rng_p_2378 : FcLB (evalCNF [[10], [8, 15], [8, 16], [11, 12], [12, 16]]) 6 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1296

theorem s_M8_rng_p_2379 : FcLB (evalCNF [[10], [14], [8, 15], [8, 16], [11, 12], [12, 16]]) 7 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2378

theorem s_M8_rng_p_2380 : FcLB (evalCNF [[8, 15], [8, 16], [10, 11], [10, 17], [11, 12], [12, 16], [14, 15], [14, 17]]) 11 :=
  have hn : isNormCNF [[8, 15], [8, 16], [10, 11], [10, 17], [11, 12], [12, 16], [14, 15], [14, 17]] = true := rfl
  have hr0_8 : restrictCNF [[8, 15], [8, 16], [10, 11], [10, 17], [11, 12], [12, 16], [14, 15], [14, 17]] 8 false = [[15], [16], [10, 11], [10, 17], [11, 12], [14, 17]] := rfl
  have hn0_8 : isNormCNF [[15], [16], [10, 11], [10, 17], [11, 12], [14, 17]] = true := rfl
  have hr1_8 : restrictCNF [[8, 15], [8, 16], [10, 11], [10, 17], [11, 12], [12, 16], [14, 15], [14, 17]] 8 true = [[10, 11], [10, 17], [11, 12], [12, 16], [14, 15], [14, 17]] := rfl
  have hn1_8 : isNormCNF [[10, 11], [10, 17], [11, 12], [12, 16], [14, 15], [14, 17]] = true := rfl
  have hr0_10 : restrictCNF [[8, 15], [8, 16], [10, 11], [10, 17], [11, 12], [12, 16], [14, 15], [14, 17]] 10 false = [[11], [17], [8, 15], [8, 16], [12, 16], [14, 15]] := rfl
  have hn0_10 : isNormCNF [[11], [17], [8, 15], [8, 16], [12, 16], [14, 15]] = true := rfl
  have hr1_10 : restrictCNF [[8, 15], [8, 16], [10, 11], [10, 17], [11, 12], [12, 16], [14, 15], [14, 17]] 10 true = [[8, 15], [8, 16], [11, 12], [12, 16], [14, 15], [14, 17]] := rfl
  have hr0_11 : restrictCNF [[8, 15], [8, 16], [10, 11], [10, 17], [11, 12], [12, 16], [14, 15], [14, 17]] 11 false = [[10], [12], [8, 15], [8, 16], [14, 15], [14, 17]] := rfl
  have hn0_11 : isNormCNF [[10], [12], [8, 15], [8, 16], [14, 15], [14, 17]] = true := rfl
  have hr1_11 : restrictCNF [[8, 15], [8, 16], [10, 11], [10, 17], [11, 12], [12, 16], [14, 15], [14, 17]] 11 true = [[8, 15], [8, 16], [10, 17], [12, 16], [14, 15], [14, 17]] := rfl
  have hn1_11 : isNormCNF [[8, 15], [8, 16], [10, 17], [12, 16], [14, 15], [14, 17]] = true := rfl
  have hr0_12 : restrictCNF [[8, 15], [8, 16], [10, 11], [10, 17], [11, 12], [12, 16], [14, 15], [14, 17]] 12 false = [[11], [16], [8, 15], [10, 17], [14, 15], [14, 17]] := rfl
  have hn0_12 : isNormCNF [[11], [16], [8, 15], [10, 17], [14, 15], [14, 17]] = true := rfl
  have hr1_12 : restrictCNF [[8, 15], [8, 16], [10, 11], [10, 17], [11, 12], [12, 16], [14, 15], [14, 17]] 12 true = [[8, 15], [8, 16], [10, 11], [10, 17], [14, 15], [14, 17]] := rfl
  have hn1_12 : isNormCNF [[8, 15], [8, 16], [10, 11], [10, 17], [14, 15], [14, 17]] = true := rfl
  have hr0_14 : restrictCNF [[8, 15], [8, 16], [10, 11], [10, 17], [11, 12], [12, 16], [14, 15], [14, 17]] 14 false = [[15], [17], [8, 16], [10, 11], [11, 12], [12, 16]] := rfl
  have hn0_14 : isNormCNF [[15], [17], [8, 16], [10, 11], [11, 12], [12, 16]] = true := rfl
  have hr1_14 : restrictCNF [[8, 15], [8, 16], [10, 11], [10, 17], [11, 12], [12, 16], [14, 15], [14, 17]] 14 true = [[8, 15], [8, 16], [10, 11], [10, 17], [11, 12], [12, 16]] := rfl
  have hn1_14 : isNormCNF [[8, 15], [8, 16], [10, 11], [10, 17], [11, 12], [12, 16]] = true := rfl
  have hr0_15 : restrictCNF [[8, 15], [8, 16], [10, 11], [10, 17], [11, 12], [12, 16], [14, 15], [14, 17]] 15 false = [[8], [14], [10, 11], [10, 17], [11, 12], [12, 16]] := rfl
  have hn0_15 : isNormCNF [[8], [14], [10, 11], [10, 17], [11, 12], [12, 16]] = true := rfl
  have hr1_15 : restrictCNF [[8, 15], [8, 16], [10, 11], [10, 17], [11, 12], [12, 16], [14, 15], [14, 17]] 15 true = [[8, 16], [10, 11], [10, 17], [11, 12], [12, 16], [14, 17]] := rfl
  have hn1_15 : isNormCNF [[8, 16], [10, 11], [10, 17], [11, 12], [12, 16], [14, 17]] = true := rfl
  have hr0_16 : restrictCNF [[8, 15], [8, 16], [10, 11], [10, 17], [11, 12], [12, 16], [14, 15], [14, 17]] 16 false = [[8], [12], [10, 11], [10, 17], [14, 15], [14, 17]] := rfl
  have hn0_16 : isNormCNF [[8], [12], [10, 11], [10, 17], [14, 15], [14, 17]] = true := rfl
  have hr1_16 : restrictCNF [[8, 15], [8, 16], [10, 11], [10, 17], [11, 12], [12, 16], [14, 15], [14, 17]] 16 true = [[8, 15], [10, 11], [10, 17], [11, 12], [14, 15], [14, 17]] := rfl
  have hn1_16 : isNormCNF [[8, 15], [10, 11], [10, 17], [11, 12], [14, 15], [14, 17]] = true := rfl
  have hr0_17 : restrictCNF [[8, 15], [8, 16], [10, 11], [10, 17], [11, 12], [12, 16], [14, 15], [14, 17]] 17 false = [[10], [14], [8, 15], [8, 16], [11, 12], [12, 16]] := rfl
  have hn0_17 : isNormCNF [[10], [14], [8, 15], [8, 16], [11, 12], [12, 16]] = true := rfl
  have hr1_17 : restrictCNF [[8, 15], [8, 16], [10, 11], [10, 17], [11, 12], [12, 16], [14, 15], [14, 17]] 17 true = [[8, 15], [8, 16], [10, 11], [11, 12], [12, 16], [14, 15]] := rfl
  have hn1_17 : isNormCNF [[8, 15], [8, 16], [10, 11], [11, 12], [12, 16], [14, 15]] = true := rfl
  cnf_first_gate (vs := [8, 10, 11, 12, 14, 15, 16, 17]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_1839 rfl (le_of_ble rfl) s_M8_rng_p_2354) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_2354) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_2359) (fg_km2_d2 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_2354)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1846 rfl (le_of_ble rfl) s_M8_rng_p_2359) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1826) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2359) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2359)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1844 rfl (le_of_ble rfl) s_M8_rng_p_2362) (fg_km2_d2 hn hn0_8 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2362) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2359) (fg_km2_d2 hn hn1_8 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2362)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1846 rfl (le_of_ble rfl) s_M8_rng_p_2359) (fg_km2_d2 hn hn0_8 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2370) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2359) (fg_km1_d2 hn hn1_14 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2359)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_8 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1846 rfl (le_of_ble rfl) s_M8_rng_p_2359) (fg_km2_d2 hn hn0_8 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1821) (fg_km1_d2 hn hn0_15 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2359) (fg_km1_d2 hn hn1_15 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2359)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_8 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1846 rfl (le_of_ble rfl) s_M8_rng_p_2359) (fg_km2_d2 hn hn0_8 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2373) (fg_km1_d2 hn hn0_16 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2359) (fg_km1_d2 hn hn1_16 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2359)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2379 rfl (le_of_ble rfl) s_M8_rng_p_2366) (fg_km2_d2 hn hn0_8 hr0_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2366) (fg_km1_d2 hn hn0_17 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2359) (fg_km2_d2 hn hn1_8 hr1_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2366)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1839 rfl (le_of_ble rfl) s_M8_rng_p_2354) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1826) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2354) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2354)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1839 rfl (le_of_ble rfl) s_M8_rng_p_2354) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2362) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2354) (fg_km1_d2 hn hn1_12 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2354)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1839 rfl (le_of_ble rfl) s_M8_rng_p_2354) (fg_km2_d2 hn hn0_10 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2370) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2354) (fg_km1_d2 hn hn1_14 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2354)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_10 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1839 rfl (le_of_ble rfl) s_M8_rng_p_2354) (fg_km2_d2 hn hn0_10 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1821) (fg_km1_d2 hn hn0_15 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2354) (fg_km1_d2 hn hn1_15 hr1_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2354)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_10 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1839 rfl (le_of_ble rfl) s_M8_rng_p_2354) (fg_km2_d2 hn hn0_10 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2373) (fg_km1_d2 hn hn0_16 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2354) (fg_km1_d2 hn hn1_16 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2354)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_10 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1839 rfl (le_of_ble rfl) s_M8_rng_p_2354) (fg_km2_d2 hn hn0_10 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2366) (fg_km1_d2 hn hn0_17 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2354) (fg_km1_d2 hn hn1_17 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2354)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1844 rfl (le_of_ble rfl) s_M8_rng_p_2362) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2362) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1826) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2362)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1832 rfl (le_of_ble rfl) s_M8_rng_p_2370) (fg_km2_d2 hn hn0_11 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2370) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1826) (fg_km2_d2 hn hn1_11 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2370)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_11 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2375 rfl (le_of_ble rfl) s_M8_rng_p_1826) (fg_km2_d2 hn hn0_11 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1821) (fg_km1_d2 hn hn0_15 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1826) (fg_km1_d2 hn hn1_15 hr1_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1826)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_11 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2375 rfl (le_of_ble rfl) s_M8_rng_p_1826) (fg_km2_d2 hn hn0_11 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2373) (fg_km1_d2 hn hn0_16 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1826) (fg_km1_d2 hn hn1_16 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1826)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2379 rfl (le_of_ble rfl) s_M8_rng_p_2366) (fg_km2_d2 hn hn0_11 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2366) (fg_km1_d2 hn hn0_17 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1826) (fg_km2_d2 hn hn1_11 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2366)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1844 rfl (le_of_ble rfl) s_M8_rng_p_2362) (fg_km2_d2 hn hn0_12 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2370) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2362) (fg_km1_d2 hn hn1_14 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2362)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_12 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1844 rfl (le_of_ble rfl) s_M8_rng_p_2362) (fg_km2_d2 hn hn0_12 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1821) (fg_km1_d2 hn hn0_15 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2362) (fg_km1_d2 hn hn1_15 hr1_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2362)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1844 rfl (le_of_ble rfl) s_M8_rng_p_2362) (fg_km2_d2 hn hn0_12 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2373) (fg_km1_d2 hn hn0_16 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2362) (fg_km1_d2 hn hn1_16 hr1_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2362)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1844 rfl (le_of_ble rfl) s_M8_rng_p_2362) (fg_km2_d2 hn hn0_12 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2366) (fg_km1_d2 hn hn0_17 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2362) (fg_km1_d2 hn hn1_17 hr1_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2362)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_14 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1832 rfl (le_of_ble rfl) s_M8_rng_p_2370) (fg_km2_d2 hn hn0_14 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1821) (fg_km1_d2 hn hn0_15 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2370) (fg_km1_d2 hn hn1_15 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2370)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_14 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1832 rfl (le_of_ble rfl) s_M8_rng_p_2370) (fg_km2_d2 hn hn0_14 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2373) (fg_km1_d2 hn hn0_16 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2370) (fg_km1_d2 hn hn1_16 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2370)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_14 hr0_14 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2379 rfl (le_of_ble rfl) s_M8_rng_p_2366) (fg_km2_d2 hn hn0_14 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2366) (fg_km1_d2 hn hn0_17 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2370) (fg_km2_d2 hn hn1_14 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2366)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_15 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2377 rfl (le_of_ble rfl) s_M8_rng_p_1821) (fg_km2_d2 hn hn0_15 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2373) (fg_km1_d2 hn hn0_16 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1821) (fg_km1_d2 hn hn1_16 hr1_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1821)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_15 hr0_15 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2379 rfl (le_of_ble rfl) s_M8_rng_p_2366) (fg_km2_d2 hn hn0_15 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2366) (fg_km1_d2 hn hn0_17 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1821) (fg_km2_d2 hn hn1_15 hr1_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2366)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_16 hr0_16 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2379 rfl (le_of_ble rfl) s_M8_rng_p_2366) (fg_km2_d2 hn hn0_16 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2366) (fg_km1_d2 hn hn0_17 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2373) (fg_km2_d2 hn hn1_16 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2366)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rng_p_2381 : FcLB (evalCNF [[8, 15], [8, 16], [10, 11], [10, 17], [11, 12], [14, 15], [12, 13, 16], [13, 14, 17]]) 12 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2380

theorem s_M8_rng_p_2382 : FcLB (evalCNF [[10, 17], [10, 18], [14, 15, 18]]) 5 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2168

theorem s_M8_rng_p_2383 : FcLB (evalCNF [[10, 17], [10, 18], [13, 14, 17], [14, 15, 18]]) 7 :=
  cnf_split2 (v := 13) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_71 s_M8_rng_p_2382

theorem s_M8_rng_p_2384 : FcLB (evalCNF [[8], [10, 17], [10, 18], [13, 14, 17], [14, 15, 18]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2383

theorem s_M8_rng_p_2385 : FcLB (evalCNF [[10, 17], [10, 18], [13, 14, 17]]) 5 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1751

theorem s_M8_rng_p_2386 : FcLB (evalCNF [[10, 17], [10, 18], [13, 14, 17], [14, 15, 18]]) 7 :=
  cnf_split2 (v := 15) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_1176 s_M8_rng_p_2385

theorem s_M8_rng_p_2387 : FcLB (evalCNF [[8, 15], [10, 17], [10, 18], [13, 14, 17], [14, 15, 18]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2386

theorem s_M8_rng_p_2388 : FcLB (evalCNF [[8, 15], [8, 16], [10, 17], [10, 18], [13, 14, 17], [14, 15, 18]]) 10 :=
  cnf_split2 (v := 16) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_2384 s_M8_rng_p_2387

theorem s_M8_rng_p_2389 : FcLB (evalCNF [[12], [8, 15], [8, 16], [10, 17], [10, 18], [13, 14, 17], [14, 15, 18]]) 11 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2388

theorem s_M8_rng_p_2390 : FcLB (evalCNF [[8, 15], [8, 16], [13, 14], [13, 16], [14, 15]]) 7 :=
  have hn : isNormCNF [[8, 15], [8, 16], [13, 14], [13, 16], [14, 15]] = true := rfl
  have hr0_8 : restrictCNF [[8, 15], [8, 16], [13, 14], [13, 16], [14, 15]] 8 false = [[15], [16], [13, 14]] := rfl
  have hn0_8 : isNormCNF [[15], [16], [13, 14]] = true := rfl
  have hr1_8 : restrictCNF [[8, 15], [8, 16], [13, 14], [13, 16], [14, 15]] 8 true = [[13, 14], [13, 16], [14, 15]] := rfl
  have hn1_8 : isNormCNF [[13, 14], [13, 16], [14, 15]] = true := rfl
  have hr0_13 : restrictCNF [[8, 15], [8, 16], [13, 14], [13, 16], [14, 15]] 13 false = [[14], [16], [8, 15]] := rfl
  have hn0_13 : isNormCNF [[14], [16], [8, 15]] = true := rfl
  have hr1_13 : restrictCNF [[8, 15], [8, 16], [13, 14], [13, 16], [14, 15]] 13 true = [[8, 15], [8, 16], [14, 15]] := rfl
  have hn1_13 : isNormCNF [[8, 15], [8, 16], [14, 15]] = true := rfl
  have hr0_14 : restrictCNF [[8, 15], [8, 16], [13, 14], [13, 16], [14, 15]] 14 false = [[13], [15], [8, 16]] := rfl
  have hn0_14 : isNormCNF [[13], [15], [8, 16]] = true := rfl
  have hr1_14 : restrictCNF [[8, 15], [8, 16], [13, 14], [13, 16], [14, 15]] 14 true = [[8, 15], [8, 16], [13, 16]] := rfl
  have hn1_14 : isNormCNF [[8, 15], [8, 16], [13, 16]] = true := rfl
  have hr0_15 : restrictCNF [[8, 15], [8, 16], [13, 14], [13, 16], [14, 15]] 15 false = [[8], [14], [13, 16]] := rfl
  have hn0_15 : isNormCNF [[8], [14], [13, 16]] = true := rfl
  have hr1_15 : restrictCNF [[8, 15], [8, 16], [13, 14], [13, 16], [14, 15]] 15 true = [[8, 16], [13, 14], [13, 16]] := rfl
  have hr0_16 : restrictCNF [[8, 15], [8, 16], [13, 14], [13, 16], [14, 15]] 16 false = [[8], [13], [14, 15]] := rfl
  have hn0_16 : isNormCNF [[8], [13], [14, 15]] = true := rfl
  have hr1_16 : restrictCNF [[8, 15], [8, 16], [13, 14], [13, 16], [14, 15]] 16 true = [[8, 15], [13, 14], [14, 15]] := rfl
  have hn1_16 : isNormCNF [[8, 15], [13, 14], [14, 15]] = true := rfl
  cnf_first_gate (vs := [8, 13, 14, 15, 16]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_738 rfl (le_of_ble rfl) s_M8_rng_p_733) (fg_km2_d2 hn hn0_8 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_733) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_393) (fg_km2_d2 hn hn1_8 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_733)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_401 rfl (le_of_ble rfl) s_M8_rng_p_393) (fg_km2_d2 hn hn0_8 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_4) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_393) (fg_km1_d2 hn hn1_14 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_393)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_404 rfl (le_of_ble rfl) s_M8_rng_p_391) (fg_km2_d2 hn hn0_8 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_391) (fg_km1_d2 hn hn0_15 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_393) (fg_km2_d2 hn hn1_8 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_391)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_8 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_401 rfl (le_of_ble rfl) s_M8_rng_p_393) (fg_km2_d2 hn hn0_8 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_469) (fg_km1_d2 hn hn0_16 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_393) (fg_km1_d2 hn hn1_16 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_393)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_738 rfl (le_of_ble rfl) s_M8_rng_p_733) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_4) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_733) (fg_km1_d2 hn hn1_14 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_733)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_404 rfl (le_of_ble rfl) s_M8_rng_p_391) (fg_km2_d2 hn hn0_13 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_391) (fg_km1_d2 hn hn0_15 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_733) (fg_km2_d2 hn hn1_13 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_391)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_738 rfl (le_of_ble rfl) s_M8_rng_p_733) (fg_km2_d2 hn hn0_13 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_469) (fg_km1_d2 hn hn0_16 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_733) (fg_km1_d2 hn hn1_16 hr1_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_733)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_14 hr0_14 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_404 rfl (le_of_ble rfl) s_M8_rng_p_391) (fg_km2_d2 hn hn0_14 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_391) (fg_km1_d2 hn hn0_15 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_4) (fg_km2_d2 hn hn1_14 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_391)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_14 hr0_14 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_737 rfl (le_of_ble rfl) s_M8_rng_p_469) (fg_km2_d2 hn hn0_14 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_469) (fg_km1_d2 hn hn0_16 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_4) (fg_km2_d2 hn hn1_14 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_469)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_15 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_404 rfl (le_of_ble rfl) s_M8_rng_p_391) (fg_km2_d2 hn hn0_15 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_469) (fg_km1_d2 hn hn0_16 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_391) (fg_km1_d2 hn hn1_16 hr1_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_391)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_M8_rng_p_2391 : FcLB (evalCNF [[8, 15], [8, 16], [13, 16], [14, 15], [13, 14, 17]]) 8 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2390

theorem s_M8_rng_p_2392 : FcLB (evalCNF [[8, 15], [8, 16], [13, 16], [13, 14, 17], [14, 15, 18]]) 9 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2391

theorem s_M8_rng_p_2393 : FcLB (evalCNF [[8, 15], [8, 16], [10, 17], [13, 16], [13, 14, 17], [14, 15, 18]]) 10 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2392

theorem s_M8_rng_p_2394 : FcLB (evalCNF [[11], [8, 15], [8, 16], [10, 17], [13, 16], [13, 14, 17], [14, 15, 18]]) 11 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2393

theorem s_M8_rng_p_2395 : FcLB (evalCNF [[10, 17], [14, 18], [10, 11, 18], [13, 14, 17]]) 7 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_178 s_M8_rng_p_1179

theorem s_M8_rng_p_2396 : FcLB (evalCNF [[10, 17], [12, 13], [13, 14, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_2397 : FcLB (evalCNF [[12, 13], [14, 18]]) 3 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_480

theorem s_M8_rng_p_2398 : FcLB (evalCNF [[17], [12, 13], [14, 18]]) 4 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2397

theorem s_M8_rng_p_2399 : FcLB (evalCNF [[13], [10, 17]]) 2 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1040

theorem s_M8_rng_p_2400 : FcLB (evalCNF [[10, 17], [12, 13]]) 3 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2399

theorem s_M8_rng_p_2401 : FcLB (evalCNF [[14], [10, 17], [12, 13]]) 4 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2400

theorem s_M8_rng_p_2402 : FcLB (evalCNF [[14], [17], [12, 13]]) 3 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2122

theorem s_M8_rng_p_2403 : FcLB (evalCNF [[10, 17], [12, 13], [14, 18], [13, 14, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 10) (v2 := 18) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_2186 s_M8_rng_p_2396 s_M8_rng_p_2398 s_M8_rng_p_2401 s_M8_rng_p_2402

theorem s_M8_rng_p_2404 : FcLB (evalCNF [[10, 17], [11, 12], [12, 13], [13, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_2405 : FcLB (evalCNF [[18], [10, 17], [11, 12], [12, 13], [13, 17]]) 6 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2404

theorem s_M8_rng_p_2406 : FcLB (evalCNF [[10, 17], [11, 12], [12, 13], [14, 18], [10, 11, 18], [13, 14, 17]]) 9 :=
  have hn : isNormCNF [[10, 17], [11, 12], [12, 13], [14, 18], [10, 11, 18], [13, 14, 17]] = true := rfl
  have hr0_10 : restrictCNF [[10, 17], [11, 12], [12, 13], [14, 18], [10, 11, 18], [13, 14, 17]] 10 false = [[17], [11, 12], [11, 18], [12, 13], [14, 18]] := rfl
  have hn0_10 : isNormCNF [[17], [11, 12], [11, 18], [12, 13], [14, 18]] = true := rfl
  have hr1_10 : restrictCNF [[10, 17], [11, 12], [12, 13], [14, 18], [10, 11, 18], [13, 14, 17]] 10 true = [[11, 12], [12, 13], [14, 18], [13, 14, 17]] := rfl
  have hn1_10 : isNormCNF [[11, 12], [12, 13], [14, 18], [13, 14, 17]] = true := rfl
  have hr0_11 : restrictCNF [[10, 17], [11, 12], [12, 13], [14, 18], [10, 11, 18], [13, 14, 17]] 11 false = [[12], [10, 17], [10, 18], [14, 18], [13, 14, 17]] := rfl
  have hn0_11 : isNormCNF [[12], [10, 17], [10, 18], [14, 18], [13, 14, 17]] = true := rfl
  have hr1_11 : restrictCNF [[10, 17], [11, 12], [12, 13], [14, 18], [10, 11, 18], [13, 14, 17]] 11 true = [[10, 17], [12, 13], [14, 18], [13, 14, 17]] := rfl
  have hn1_11 : isNormCNF [[10, 17], [12, 13], [14, 18], [13, 14, 17]] = true := rfl
  have hr0_12 : restrictCNF [[10, 17], [11, 12], [12, 13], [14, 18], [10, 11, 18], [13, 14, 17]] 12 false = [[11], [13], [10, 17], [14, 18]] := rfl
  have hn0_12 : isNormCNF [[11], [13], [10, 17], [14, 18]] = true := rfl
  have hr1_12 : restrictCNF [[10, 17], [11, 12], [12, 13], [14, 18], [10, 11, 18], [13, 14, 17]] 12 true = [[10, 17], [14, 18], [10, 11, 18], [13, 14, 17]] := rfl
  have hn1_12 : isNormCNF [[10, 17], [14, 18], [10, 11, 18], [13, 14, 17]] = true := rfl
  have hr0_13 : restrictCNF [[10, 17], [11, 12], [12, 13], [14, 18], [10, 11, 18], [13, 14, 17]] 13 false = [[12], [10, 17], [14, 17], [14, 18], [10, 11, 18]] := rfl
  have hn0_13 : isNormCNF [[12], [10, 17], [14, 17], [14, 18], [10, 11, 18]] = true := rfl
  have hr1_13 : restrictCNF [[10, 17], [11, 12], [12, 13], [14, 18], [10, 11, 18], [13, 14, 17]] 13 true = [[10, 17], [11, 12], [14, 18], [10, 11, 18]] := rfl
  have hn1_13 : isNormCNF [[10, 17], [11, 12], [14, 18], [10, 11, 18]] = true := rfl
  have hr0_14 : restrictCNF [[10, 17], [11, 12], [12, 13], [14, 18], [10, 11, 18], [13, 14, 17]] 14 false = [[18], [10, 17], [11, 12], [12, 13], [13, 17]] := rfl
  have hn0_14 : isNormCNF [[18], [10, 17], [11, 12], [12, 13], [13, 17]] = true := rfl
  have hr1_14 : restrictCNF [[10, 17], [11, 12], [12, 13], [14, 18], [10, 11, 18], [13, 14, 17]] 14 true = [[10, 17], [11, 12], [12, 13], [10, 11, 18]] := rfl
  have hn1_14 : isNormCNF [[10, 17], [11, 12], [12, 13], [10, 11, 18]] = true := rfl
  have hr0_17 : restrictCNF [[10, 17], [11, 12], [12, 13], [14, 18], [10, 11, 18], [13, 14, 17]] 17 false = [[10], [11, 12], [12, 13], [13, 14], [14, 18]] := rfl
  have hr1_17 : restrictCNF [[10, 17], [11, 12], [12, 13], [14, 18], [10, 11, 18], [13, 14, 17]] 17 true = [[11, 12], [12, 13], [14, 18], [10, 11, 18]] := rfl
  have hr0_18 : restrictCNF [[10, 17], [11, 12], [12, 13], [14, 18], [10, 11, 18], [13, 14, 17]] 18 false = [[14], [10, 11], [10, 17], [11, 12], [12, 13]] := rfl
  have hn0_18 : isNormCNF [[14], [10, 11], [10, 17], [11, 12], [12, 13]] = true := rfl
  have hr1_18 : restrictCNF [[10, 17], [11, 12], [12, 13], [14, 18], [10, 11, 18], [13, 14, 17]] 18 true = [[10, 17], [11, 12], [12, 13], [13, 14, 17]] := rfl
  have hn1_18 : isNormCNF [[10, 17], [11, 12], [12, 13], [13, 14, 17]] = true := rfl
  cnf_first_gate (vs := [10, 11, 12, 13, 14, 17, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2303) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2303) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2110) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2110)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2303) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2395) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2110) (fg_km2_d2 hn hn1_10 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2395)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2303) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2303) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2110) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2110)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2303) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2303) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2110) (fg_km1_d2 hn hn1_14 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2110)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2112) (fg_km2_d2 hn hn0_10 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2105) (fg_km2_d2 hn hn1_10 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2112) (fg_km2_d2 hn hn1_10 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2105)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2119) (fg_km2_d2 hn hn0_10 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2106) (fg_km2_d2 hn hn1_10 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2119) (fg_km2_d2 hn hn1_10 hr1_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2106)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2126) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2395) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2403) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2395)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2126) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2126) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2403) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2403)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2405) (fg_km2_d2 hn hn0_11 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2103) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2405) (fg_km2_d2 hn hn1_11 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2103)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2112) (fg_km2_d2 hn hn0_11 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2105) (fg_km2_d2 hn hn1_11 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2112) (fg_km2_d2 hn hn1_11 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2105)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2119) (fg_km2_d2 hn hn0_11 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2106) (fg_km2_d2 hn hn1_11 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2119) (fg_km2_d2 hn hn1_11 hr1_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2106)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2115) (fg_km2_d2 hn hn0_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2030) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2395) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2395)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2405) (fg_km2_d2 hn hn0_12 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2103) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2395) (fg_km1_d2 hn hn1_14 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2395)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2112) (fg_km2_d2 hn hn0_12 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2105) (fg_km2_d2 hn hn1_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2112) (fg_km2_d2 hn hn1_12 hr1_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2105)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2119) (fg_km2_d2 hn hn0_12 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2106) (fg_km1_d2 hn hn0_18 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2395) (fg_km1_d2 hn hn1_18 hr1_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2395)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2405) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2103) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2405) (fg_km2_d2 hn hn1_13 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2103)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2112) (fg_km2_d2 hn hn0_13 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2105) (fg_km2_d2 hn hn1_13 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2112) (fg_km2_d2 hn hn1_13 hr1_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2105)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2119) (fg_km2_d2 hn hn0_13 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2106) (fg_km2_d2 hn hn1_13 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2119) (fg_km2_d2 hn hn1_13 hr1_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2106)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2112) (fg_km2_d2 hn hn0_14 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2105) (fg_km2_d2 hn hn1_14 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2112) (fg_km2_d2 hn hn1_14 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2105)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2119) (fg_km2_d2 hn hn0_14 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2106) (fg_km2_d2 hn hn1_14 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2119) (fg_km2_d2 hn hn1_14 hr1_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2106)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2112) (fg_km1_d2 hn hn1_18 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2112) (fg_km1_d2 hn hn0_18 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2105) (fg_km1_d2 hn hn1_18 hr1_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2105)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rng_p_2407 : FcLB (evalCNF [[10, 11], [10, 17], [11, 12], [12, 13], [13, 17]]) 7 :=
  have hn : isNormCNF [[10, 11], [10, 17], [11, 12], [12, 13], [13, 17]] = true := rfl
  have hr0_10 : restrictCNF [[10, 11], [10, 17], [11, 12], [12, 13], [13, 17]] 10 false = [[11], [17], [12, 13]] := rfl
  have hn0_10 : isNormCNF [[11], [17], [12, 13]] = true := rfl
  have hr1_10 : restrictCNF [[10, 11], [10, 17], [11, 12], [12, 13], [13, 17]] 10 true = [[11, 12], [12, 13], [13, 17]] := rfl
  have hn1_10 : isNormCNF [[11, 12], [12, 13], [13, 17]] = true := rfl
  have hr0_11 : restrictCNF [[10, 11], [10, 17], [11, 12], [12, 13], [13, 17]] 11 false = [[10], [12], [13, 17]] := rfl
  have hn0_11 : isNormCNF [[10], [12], [13, 17]] = true := rfl
  have hr1_11 : restrictCNF [[10, 11], [10, 17], [11, 12], [12, 13], [13, 17]] 11 true = [[10, 17], [12, 13], [13, 17]] := rfl
  have hn1_11 : isNormCNF [[10, 17], [12, 13], [13, 17]] = true := rfl
  have hr0_12 : restrictCNF [[10, 11], [10, 17], [11, 12], [12, 13], [13, 17]] 12 false = [[11], [13], [10, 17]] := rfl
  have hn0_12 : isNormCNF [[11], [13], [10, 17]] = true := rfl
  have hr1_12 : restrictCNF [[10, 11], [10, 17], [11, 12], [12, 13], [13, 17]] 12 true = [[10, 11], [10, 17], [13, 17]] := rfl
  have hr0_13 : restrictCNF [[10, 11], [10, 17], [11, 12], [12, 13], [13, 17]] 13 false = [[12], [17], [10, 11]] := rfl
  have hn0_13 : isNormCNF [[12], [17], [10, 11]] = true := rfl
  have hr1_13 : restrictCNF [[10, 11], [10, 17], [11, 12], [12, 13], [13, 17]] 13 true = [[10, 11], [10, 17], [11, 12]] := rfl
  have hn1_13 : isNormCNF [[10, 11], [10, 17], [11, 12]] = true := rfl
  have hr0_17 : restrictCNF [[10, 11], [10, 17], [11, 12], [12, 13], [13, 17]] 17 false = [[10], [13], [11, 12]] := rfl
  have hn0_17 : isNormCNF [[10], [13], [11, 12]] = true := rfl
  have hr1_17 : restrictCNF [[10, 11], [10, 17], [11, 12], [12, 13], [13, 17]] 17 true = [[10, 11], [11, 12], [12, 13]] := rfl
  have hn1_17 : isNormCNF [[10, 11], [11, 12], [12, 13]] = true := rfl
  cnf_first_gate (vs := [10, 11, 12, 13, 17]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1232 rfl (le_of_ble rfl) s_M8_rng_p_1225) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1225) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1441) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1225)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1233 rfl (le_of_ble rfl) s_M8_rng_p_1223) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1223) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1441) (fg_km2_d2 hn hn1_10 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1223)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2287 rfl (le_of_ble rfl) s_M8_rng_p_1441) (fg_km2_d2 hn hn0_10 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1226) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1441) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1441)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2288 rfl (le_of_ble rfl) s_M8_rng_p_2285) (fg_km2_d2 hn hn0_10 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2285) (fg_km1_d2 hn hn0_17 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1441) (fg_km2_d2 hn hn1_10 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2285)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1233 rfl (le_of_ble rfl) s_M8_rng_p_1223) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1223) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1225) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1223)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1232 rfl (le_of_ble rfl) s_M8_rng_p_1225) (fg_km2_d2 hn hn0_11 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1226) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1225) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1225)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2288 rfl (le_of_ble rfl) s_M8_rng_p_2285) (fg_km2_d2 hn hn0_11 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2285) (fg_km1_d2 hn hn0_17 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1225) (fg_km2_d2 hn hn1_11 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2285)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1233 rfl (le_of_ble rfl) s_M8_rng_p_1223) (fg_km2_d2 hn hn0_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1226) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1223) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1223)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1233 rfl (le_of_ble rfl) s_M8_rng_p_1223) (fg_km2_d2 hn hn0_12 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2285) (fg_km1_d2 hn hn0_17 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1223) (fg_km1_d2 hn hn1_17 hr1_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1223)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2288 rfl (le_of_ble rfl) s_M8_rng_p_2285) (fg_km2_d2 hn hn0_13 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2285) (fg_km1_d2 hn hn0_17 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1226) (fg_km2_d2 hn hn1_13 hr1_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2285)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_M8_rng_p_2408 : FcLB (evalCNF [[10, 11], [10, 17], [11, 12], [12, 13], [13, 14, 17]]) 8 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2407

theorem s_M8_rng_p_2409 : FcLB (evalCNF [[10, 17], [11, 12], [12, 13], [10, 11, 18], [13, 14, 17]]) 9 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2408

theorem s_M8_rng_p_2410 : FcLB (evalCNF [[10, 17], [11, 12], [12, 13], [10, 11, 18], [13, 14, 17], [14, 15, 18]]) 11 :=
  cnf_split2 (v := 15) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_2406 s_M8_rng_p_2409

theorem s_M8_rng_p_2411 : FcLB (evalCNF [[8], [10, 17], [11, 12], [12, 13], [10, 11, 18], [13, 14, 17], [14, 15, 18]]) 12 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2410

theorem s_M8_rng_p_2412 : FcLB (evalCNF [[8], [10, 17], [11, 12], [14, 18], [10, 11, 18], [12, 13, 16], [13, 14, 17]]) 12 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2130

theorem s_M8_rng_p_2413 : FcLB (evalCNF [[11], [8, 15], [10, 17], [14, 15], [14, 17]]) 6 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1882

theorem s_M8_rng_p_2414 : FcLB (evalCNF [[11], [16], [8, 15], [10, 17], [14, 15], [14, 17]]) 7 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2413

theorem s_M8_rng_p_2415 : FcLB (evalCNF [[15], [8, 16], [10, 11], [11, 12], [12, 16]]) 6 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1819

theorem s_M8_rng_p_2416 : FcLB (evalCNF [[15], [17], [8, 16], [10, 11], [11, 12], [12, 16]]) 7 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2415

theorem s_M8_rng_p_2417 : FcLB (evalCNF [[11], [8, 15], [8, 16], [12, 16], [14, 15]]) 6 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2364

theorem s_M8_rng_p_2418 : FcLB (evalCNF [[11], [17], [8, 15], [8, 16], [12, 16], [14, 15]]) 7 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2417

theorem s_M8_rng_p_2419 : FcLB (evalCNF [[12], [10, 11], [10, 17], [14, 15], [14, 17]]) 6 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2357

theorem s_M8_rng_p_2420 : FcLB (evalCNF [[8], [12], [10, 11], [10, 17], [14, 15], [14, 17]]) 7 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2419

theorem s_M8_rng_p_2421 : FcLB (evalCNF [[8, 15], [8, 16], [10, 11], [10, 17], [11, 12], [12, 16], [14, 15], [14, 17]]) 11 :=
  have hn : isNormCNF [[8, 15], [8, 16], [10, 11], [10, 17], [11, 12], [12, 16], [14, 15], [14, 17]] = true := rfl
  have hr0_8 : restrictCNF [[8, 15], [8, 16], [10, 11], [10, 17], [11, 12], [12, 16], [14, 15], [14, 17]] 8 false = [[15], [16], [10, 11], [10, 17], [11, 12], [14, 17]] := rfl
  have hn0_8 : isNormCNF [[15], [16], [10, 11], [10, 17], [11, 12], [14, 17]] = true := rfl
  have hr1_8 : restrictCNF [[8, 15], [8, 16], [10, 11], [10, 17], [11, 12], [12, 16], [14, 15], [14, 17]] 8 true = [[10, 11], [10, 17], [11, 12], [12, 16], [14, 15], [14, 17]] := rfl
  have hn1_8 : isNormCNF [[10, 11], [10, 17], [11, 12], [12, 16], [14, 15], [14, 17]] = true := rfl
  have hr0_10 : restrictCNF [[8, 15], [8, 16], [10, 11], [10, 17], [11, 12], [12, 16], [14, 15], [14, 17]] 10 false = [[11], [17], [8, 15], [8, 16], [12, 16], [14, 15]] := rfl
  have hn0_10 : isNormCNF [[11], [17], [8, 15], [8, 16], [12, 16], [14, 15]] = true := rfl
  have hr1_10 : restrictCNF [[8, 15], [8, 16], [10, 11], [10, 17], [11, 12], [12, 16], [14, 15], [14, 17]] 10 true = [[8, 15], [8, 16], [11, 12], [12, 16], [14, 15], [14, 17]] := rfl
  have hn1_10 : isNormCNF [[8, 15], [8, 16], [11, 12], [12, 16], [14, 15], [14, 17]] = true := rfl
  have hr0_11 : restrictCNF [[8, 15], [8, 16], [10, 11], [10, 17], [11, 12], [12, 16], [14, 15], [14, 17]] 11 false = [[10], [12], [8, 15], [8, 16], [14, 15], [14, 17]] := rfl
  have hn0_11 : isNormCNF [[10], [12], [8, 15], [8, 16], [14, 15], [14, 17]] = true := rfl
  have hr1_11 : restrictCNF [[8, 15], [8, 16], [10, 11], [10, 17], [11, 12], [12, 16], [14, 15], [14, 17]] 11 true = [[8, 15], [8, 16], [10, 17], [12, 16], [14, 15], [14, 17]] := rfl
  have hr0_12 : restrictCNF [[8, 15], [8, 16], [10, 11], [10, 17], [11, 12], [12, 16], [14, 15], [14, 17]] 12 false = [[11], [16], [8, 15], [10, 17], [14, 15], [14, 17]] := rfl
  have hn0_12 : isNormCNF [[11], [16], [8, 15], [10, 17], [14, 15], [14, 17]] = true := rfl
  have hr1_12 : restrictCNF [[8, 15], [8, 16], [10, 11], [10, 17], [11, 12], [12, 16], [14, 15], [14, 17]] 12 true = [[8, 15], [8, 16], [10, 11], [10, 17], [14, 15], [14, 17]] := rfl
  have hn1_12 : isNormCNF [[8, 15], [8, 16], [10, 11], [10, 17], [14, 15], [14, 17]] = true := rfl
  have hr0_14 : restrictCNF [[8, 15], [8, 16], [10, 11], [10, 17], [11, 12], [12, 16], [14, 15], [14, 17]] 14 false = [[15], [17], [8, 16], [10, 11], [11, 12], [12, 16]] := rfl
  have hn0_14 : isNormCNF [[15], [17], [8, 16], [10, 11], [11, 12], [12, 16]] = true := rfl
  have hr1_14 : restrictCNF [[8, 15], [8, 16], [10, 11], [10, 17], [11, 12], [12, 16], [14, 15], [14, 17]] 14 true = [[8, 15], [8, 16], [10, 11], [10, 17], [11, 12], [12, 16]] := rfl
  have hn1_14 : isNormCNF [[8, 15], [8, 16], [10, 11], [10, 17], [11, 12], [12, 16]] = true := rfl
  have hr0_15 : restrictCNF [[8, 15], [8, 16], [10, 11], [10, 17], [11, 12], [12, 16], [14, 15], [14, 17]] 15 false = [[8], [14], [10, 11], [10, 17], [11, 12], [12, 16]] := rfl
  have hn0_15 : isNormCNF [[8], [14], [10, 11], [10, 17], [11, 12], [12, 16]] = true := rfl
  have hr1_15 : restrictCNF [[8, 15], [8, 16], [10, 11], [10, 17], [11, 12], [12, 16], [14, 15], [14, 17]] 15 true = [[8, 16], [10, 11], [10, 17], [11, 12], [12, 16], [14, 17]] := rfl
  have hn1_15 : isNormCNF [[8, 16], [10, 11], [10, 17], [11, 12], [12, 16], [14, 17]] = true := rfl
  have hr0_16 : restrictCNF [[8, 15], [8, 16], [10, 11], [10, 17], [11, 12], [12, 16], [14, 15], [14, 17]] 16 false = [[8], [12], [10, 11], [10, 17], [14, 15], [14, 17]] := rfl
  have hn0_16 : isNormCNF [[8], [12], [10, 11], [10, 17], [14, 15], [14, 17]] = true := rfl
  have hr1_16 : restrictCNF [[8, 15], [8, 16], [10, 11], [10, 17], [11, 12], [12, 16], [14, 15], [14, 17]] 16 true = [[8, 15], [10, 11], [10, 17], [11, 12], [14, 15], [14, 17]] := rfl
  have hn1_16 : isNormCNF [[8, 15], [10, 11], [10, 17], [11, 12], [14, 15], [14, 17]] = true := rfl
  have hr0_17 : restrictCNF [[8, 15], [8, 16], [10, 11], [10, 17], [11, 12], [12, 16], [14, 15], [14, 17]] 17 false = [[10], [14], [8, 15], [8, 16], [11, 12], [12, 16]] := rfl
  have hn0_17 : isNormCNF [[10], [14], [8, 15], [8, 16], [11, 12], [12, 16]] = true := rfl
  have hr1_17 : restrictCNF [[8, 15], [8, 16], [10, 11], [10, 17], [11, 12], [12, 16], [14, 15], [14, 17]] 17 true = [[8, 15], [8, 16], [10, 11], [11, 12], [12, 16], [14, 15]] := rfl
  have hn1_17 : isNormCNF [[8, 15], [8, 16], [10, 11], [11, 12], [12, 16], [14, 15]] = true := rfl
  cnf_first_gate (vs := [8, 10, 11, 12, 14, 15, 16, 17]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_2418 rfl (le_of_ble rfl) s_M8_rng_p_2354) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_2354) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_2359) (fg_km2_d2 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_2354)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1894 rfl (le_of_ble rfl) s_M8_rng_p_1884) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1884) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2359) (fg_km2_d2 hn hn1_8 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1884)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2414 rfl (le_of_ble rfl) s_M8_rng_p_2362) (fg_km2_d2 hn hn0_8 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2362) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2359) (fg_km2_d2 hn hn1_8 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2362)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2416 rfl (le_of_ble rfl) s_M8_rng_p_2370) (fg_km2_d2 hn hn0_8 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2370) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2359) (fg_km2_d2 hn hn1_8 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2370)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1886 rfl (le_of_ble rfl) s_M8_rng_p_1879) (fg_km2_d2 hn hn0_8 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1879) (fg_km1_d2 hn hn0_15 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2359) (fg_km2_d2 hn hn1_8 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1879)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2420 rfl (le_of_ble rfl) s_M8_rng_p_2373) (fg_km2_d2 hn hn0_8 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2373) (fg_km1_d2 hn hn0_16 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2359) (fg_km2_d2 hn hn1_8 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2373)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2379 rfl (le_of_ble rfl) s_M8_rng_p_2366) (fg_km2_d2 hn hn0_8 hr0_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2366) (fg_km1_d2 hn hn0_17 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2359) (fg_km2_d2 hn hn1_8 hr1_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2366)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1894 rfl (le_of_ble rfl) s_M8_rng_p_1884) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1884) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2354) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1884)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2418 rfl (le_of_ble rfl) s_M8_rng_p_2354) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2362) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2354) (fg_km1_d2 hn hn1_12 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2354)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2418 rfl (le_of_ble rfl) s_M8_rng_p_2354) (fg_km2_d2 hn hn0_10 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2370) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2354) (fg_km1_d2 hn hn1_14 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2354)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_10 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2418 rfl (le_of_ble rfl) s_M8_rng_p_2354) (fg_km2_d2 hn hn0_10 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1879) (fg_km1_d2 hn hn0_15 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2354) (fg_km1_d2 hn hn1_15 hr1_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2354)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2420 rfl (le_of_ble rfl) s_M8_rng_p_2373) (fg_km2_d2 hn hn0_10 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2373) (fg_km1_d2 hn hn0_16 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2354) (fg_km2_d2 hn hn1_10 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2373)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_10 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2418 rfl (le_of_ble rfl) s_M8_rng_p_2354) (fg_km2_d2 hn hn0_10 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2366) (fg_km1_d2 hn hn0_17 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2354) (fg_km1_d2 hn hn1_17 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2354)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1894 rfl (le_of_ble rfl) s_M8_rng_p_1884) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2362) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1884) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1884)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1894 rfl (le_of_ble rfl) s_M8_rng_p_1884) (fg_km2_d2 hn hn0_11 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2370) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1884) (fg_km1_d2 hn hn1_14 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1884)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_11 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1894 rfl (le_of_ble rfl) s_M8_rng_p_1884) (fg_km2_d2 hn hn0_11 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1879) (fg_km1_d2 hn hn0_15 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1884) (fg_km1_d2 hn hn1_15 hr1_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1884)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_11 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1894 rfl (le_of_ble rfl) s_M8_rng_p_1884) (fg_km2_d2 hn hn0_11 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2373) (fg_km1_d2 hn hn0_16 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1884) (fg_km1_d2 hn hn1_16 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1884)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_11 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1894 rfl (le_of_ble rfl) s_M8_rng_p_1884) (fg_km2_d2 hn hn0_11 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2366) (fg_km1_d2 hn hn0_17 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1884) (fg_km1_d2 hn hn1_17 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1884)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2414 rfl (le_of_ble rfl) s_M8_rng_p_2362) (fg_km2_d2 hn hn0_12 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2370) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2362) (fg_km1_d2 hn hn1_14 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2362)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1886 rfl (le_of_ble rfl) s_M8_rng_p_1879) (fg_km2_d2 hn hn0_12 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1879) (fg_km1_d2 hn hn0_15 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2362) (fg_km2_d2 hn hn1_12 hr1_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1879)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2420 rfl (le_of_ble rfl) s_M8_rng_p_2373) (fg_km2_d2 hn hn0_12 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2373) (fg_km1_d2 hn hn0_16 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2362) (fg_km2_d2 hn hn1_12 hr1_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2373)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2379 rfl (le_of_ble rfl) s_M8_rng_p_2366) (fg_km2_d2 hn hn0_12 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2366) (fg_km1_d2 hn hn0_17 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2362) (fg_km2_d2 hn hn1_12 hr1_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2366)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_14 hr0_14 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1886 rfl (le_of_ble rfl) s_M8_rng_p_1879) (fg_km2_d2 hn hn0_14 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1879) (fg_km1_d2 hn hn0_15 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2370) (fg_km2_d2 hn hn1_14 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1879)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_14 hr0_14 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2420 rfl (le_of_ble rfl) s_M8_rng_p_2373) (fg_km2_d2 hn hn0_14 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2373) (fg_km1_d2 hn hn0_16 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2370) (fg_km2_d2 hn hn1_14 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2373)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_14 hr0_14 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2379 rfl (le_of_ble rfl) s_M8_rng_p_2366) (fg_km2_d2 hn hn0_14 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2366) (fg_km1_d2 hn hn0_17 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2370) (fg_km2_d2 hn hn1_14 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2366)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_15 hr0_15 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2420 rfl (le_of_ble rfl) s_M8_rng_p_2373) (fg_km2_d2 hn hn0_15 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2373) (fg_km1_d2 hn hn0_16 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1879) (fg_km2_d2 hn hn1_15 hr1_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2373)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_15 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1886 rfl (le_of_ble rfl) s_M8_rng_p_1879) (fg_km2_d2 hn hn0_15 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2366) (fg_km1_d2 hn hn0_17 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1879) (fg_km1_d2 hn hn1_17 hr1_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1879)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_16 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2420 rfl (le_of_ble rfl) s_M8_rng_p_2373) (fg_km2_d2 hn hn0_16 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2366) (fg_km1_d2 hn hn0_17 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2373) (fg_km1_d2 hn hn1_17 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2373)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rng_p_2422 : FcLB (evalCNF [[8, 15], [8, 16], [10, 17], [11, 12], [12, 16], [14, 17], [10, 11, 18], [14, 15, 18]]) 12 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2421

theorem s_M8_rng_p_2423 : FcLB (evalCNF [[11, 12], [11, 18], [12, 16], [15, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_2424 : FcLB (evalCNF [[8, 15], [8, 16], [12, 16], [15, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_2425 : FcLB (evalCNF [[11, 12], [11, 18]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_M8_rng_p_2426 : FcLB (evalCNF [[16], [11, 12], [11, 18]]) 3 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2425

theorem s_M8_rng_p_2427 : FcLB (evalCNF [[15], [16], [11, 12], [11, 18]]) 4 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2426

theorem s_M8_rng_p_2428 : FcLB (evalCNF [[8, 15], [8, 16]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_M8_rng_p_2429 : FcLB (evalCNF [[18], [8, 15], [8, 16]]) 3 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2428

theorem s_M8_rng_p_2430 : FcLB (evalCNF [[12], [18], [8, 15], [8, 16]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2429

theorem s_M8_rng_p_2431 : FcLB (evalCNF [[11, 18], [15, 18]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_M8_rng_p_2432 : FcLB (evalCNF [[8], [11, 18], [15, 18]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2431

theorem s_M8_rng_p_2433 : FcLB (evalCNF [[8], [12], [11, 18], [15, 18]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2432

theorem s_M8_rng_p_2434 : FcLB (evalCNF [[8, 15], [8, 16], [11, 12], [11, 18], [12, 16], [15, 18]]) 8 :=
  have hn : isNormCNF [[8, 15], [8, 16], [11, 12], [11, 18], [12, 16], [15, 18]] = true := rfl
  have hr0_8 : restrictCNF [[8, 15], [8, 16], [11, 12], [11, 18], [12, 16], [15, 18]] 8 false = [[15], [16], [11, 12], [11, 18]] := rfl
  have hn0_8 : isNormCNF [[15], [16], [11, 12], [11, 18]] = true := rfl
  have hr1_8 : restrictCNF [[8, 15], [8, 16], [11, 12], [11, 18], [12, 16], [15, 18]] 8 true = [[11, 12], [11, 18], [12, 16], [15, 18]] := rfl
  have hr0_11 : restrictCNF [[8, 15], [8, 16], [11, 12], [11, 18], [12, 16], [15, 18]] 11 false = [[12], [18], [8, 15], [8, 16]] := rfl
  have hn0_11 : isNormCNF [[12], [18], [8, 15], [8, 16]] = true := rfl
  have hr1_11 : restrictCNF [[8, 15], [8, 16], [11, 12], [11, 18], [12, 16], [15, 18]] 11 true = [[8, 15], [8, 16], [12, 16], [15, 18]] := rfl
  have hn1_11 : isNormCNF [[8, 15], [8, 16], [12, 16], [15, 18]] = true := rfl
  have hr0_12 : restrictCNF [[8, 15], [8, 16], [11, 12], [11, 18], [12, 16], [15, 18]] 12 false = [[11], [16], [8, 15], [15, 18]] := rfl
  have hn0_12 : isNormCNF [[11], [16], [8, 15], [15, 18]] = true := rfl
  have hr1_12 : restrictCNF [[8, 15], [8, 16], [11, 12], [11, 18], [12, 16], [15, 18]] 12 true = [[8, 15], [8, 16], [11, 18], [15, 18]] := rfl
  have hn1_12 : isNormCNF [[8, 15], [8, 16], [11, 18], [15, 18]] = true := rfl
  have hr0_15 : restrictCNF [[8, 15], [8, 16], [11, 12], [11, 18], [12, 16], [15, 18]] 15 false = [[8], [18], [11, 12], [12, 16]] := rfl
  have hn0_15 : isNormCNF [[8], [18], [11, 12], [12, 16]] = true := rfl
  have hr1_15 : restrictCNF [[8, 15], [8, 16], [11, 12], [11, 18], [12, 16], [15, 18]] 15 true = [[8, 16], [11, 12], [11, 18], [12, 16]] := rfl
  have hn1_15 : isNormCNF [[8, 16], [11, 12], [11, 18], [12, 16]] = true := rfl
  have hr0_16 : restrictCNF [[8, 15], [8, 16], [11, 12], [11, 18], [12, 16], [15, 18]] 16 false = [[8], [12], [11, 18], [15, 18]] := rfl
  have hn0_16 : isNormCNF [[8], [12], [11, 18], [15, 18]] = true := rfl
  have hr1_16 : restrictCNF [[8, 15], [8, 16], [11, 12], [11, 18], [12, 16], [15, 18]] 16 true = [[8, 15], [11, 12], [11, 18], [15, 18]] := rfl
  have hn1_16 : isNormCNF [[8, 15], [11, 12], [11, 18], [15, 18]] = true := rfl
  have hr0_18 : restrictCNF [[8, 15], [8, 16], [11, 12], [11, 18], [12, 16], [15, 18]] 18 false = [[11], [15], [8, 16], [12, 16]] := rfl
  have hn0_18 : isNormCNF [[11], [15], [8, 16], [12, 16]] = true := rfl
  have hr1_18 : restrictCNF [[8, 15], [8, 16], [11, 12], [11, 18], [12, 16], [15, 18]] 18 true = [[8, 15], [8, 16], [11, 12], [12, 16]] := rfl
  have hn1_18 : isNormCNF [[8, 15], [8, 16], [11, 12], [12, 16]] = true := rfl
  cnf_first_gate (vs := [8, 11, 12, 15, 16, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2427 rfl (le_of_ble rfl) s_M8_rng_p_2423) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2424) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2423) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2423)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2427 rfl (le_of_ble rfl) s_M8_rng_p_2423) (fg_km2_d2 hn hn0_8 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1292) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2423) (fg_km1_d2 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2423)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_8 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2427 rfl (le_of_ble rfl) s_M8_rng_p_2423) (fg_km2_d2 hn hn0_8 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1291) (fg_km1_d2 hn hn0_15 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2423) (fg_km1_d2 hn hn1_15 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2423)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_8 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2427 rfl (le_of_ble rfl) s_M8_rng_p_2423) (fg_km2_d2 hn hn0_8 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1369) (fg_km1_d2 hn hn0_16 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2423) (fg_km1_d2 hn hn1_16 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2423)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_8 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2427 rfl (le_of_ble rfl) s_M8_rng_p_2423) (fg_km2_d2 hn hn0_8 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1814) (fg_km1_d2 hn hn0_18 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2423) (fg_km1_d2 hn hn1_18 hr1_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2423)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2430 rfl (le_of_ble rfl) s_M8_rng_p_2424) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1292) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2424) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2424)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_11 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2430 rfl (le_of_ble rfl) s_M8_rng_p_2424) (fg_km2_d2 hn hn0_11 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1291) (fg_km1_d2 hn hn0_15 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2424) (fg_km1_d2 hn hn1_15 hr1_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2424)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_11 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2430 rfl (le_of_ble rfl) s_M8_rng_p_2424) (fg_km2_d2 hn hn0_11 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1369) (fg_km1_d2 hn hn0_16 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2424) (fg_km1_d2 hn hn1_16 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2424)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_11 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2430 rfl (le_of_ble rfl) s_M8_rng_p_2424) (fg_km2_d2 hn hn0_11 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1814) (fg_km1_d2 hn hn0_18 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2424) (fg_km1_d2 hn hn1_18 hr1_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2424)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_12 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1305 rfl (le_of_ble rfl) s_M8_rng_p_1292) (fg_km2_d2 hn hn0_12 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1291) (fg_km1_d2 hn hn0_15 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1292) (fg_km1_d2 hn hn1_15 hr1_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1292)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1305 rfl (le_of_ble rfl) s_M8_rng_p_1292) (fg_km2_d2 hn hn0_12 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1369) (fg_km1_d2 hn hn0_16 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1292) (fg_km1_d2 hn hn1_16 hr1_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1292)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2321 rfl (le_of_ble rfl) s_M8_rng_p_1814) (fg_km2_d2 hn hn0_12 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1814) (fg_km1_d2 hn hn0_18 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1292) (fg_km2_d2 hn hn1_12 hr1_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1814)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_15 hr0_15 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2433 rfl (le_of_ble rfl) s_M8_rng_p_1369) (fg_km2_d2 hn hn0_15 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1369) (fg_km1_d2 hn hn0_16 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1291) (fg_km2_d2 hn hn1_15 hr1_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1369)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_15 hr0_15 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2321 rfl (le_of_ble rfl) s_M8_rng_p_1814) (fg_km2_d2 hn hn0_15 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1814) (fg_km1_d2 hn hn0_18 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1291) (fg_km2_d2 hn hn1_15 hr1_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1814)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_16 hr0_16 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2321 rfl (le_of_ble rfl) s_M8_rng_p_1814) (fg_km2_d2 hn hn0_16 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1814) (fg_km1_d2 hn hn0_18 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1369) (fg_km2_d2 hn hn1_16 hr1_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1814)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_M8_rng_p_2435 : FcLB (evalCNF [[8, 15], [8, 16], [11, 12], [11, 18], [12, 16], [14, 15, 18]]) 9 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2434

theorem s_M8_rng_p_2436 : FcLB (evalCNF [[8, 15], [8, 16], [11, 12], [11, 18], [12, 13, 16], [14, 15, 18]]) 10 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2435

theorem s_M8_rng_p_2437 : FcLB (evalCNF [[17], [8, 15], [8, 16], [11, 12], [11, 18], [12, 13, 16], [14, 15, 18]]) 11 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2436

set_option maxHeartbeats 4000000 in
theorem s_M8_rng_p_2438 : FcLB (evalCNF [[8, 15], [8, 16], [10, 17], [11, 12], [10, 11, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]]) 14 :=
  have hn : isNormCNF [[8, 15], [8, 16], [10, 17], [11, 12], [10, 11, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]] = true := rfl
  have hr0_8 : restrictCNF [[8, 15], [8, 16], [10, 17], [11, 12], [10, 11, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 8 false = [[15], [16], [10, 17], [11, 12], [10, 11, 18], [13, 14, 17]] := rfl
  have hn0_8 : isNormCNF [[15], [16], [10, 17], [11, 12], [10, 11, 18], [13, 14, 17]] = true := rfl
  have hr1_8 : restrictCNF [[8, 15], [8, 16], [10, 17], [11, 12], [10, 11, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 8 true = [[10, 17], [11, 12], [10, 11, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]] := rfl
  have hn1_8 : isNormCNF [[10, 17], [11, 12], [10, 11, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]] = true := rfl
  have hr0_10 : restrictCNF [[8, 15], [8, 16], [10, 17], [11, 12], [10, 11, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 10 false = [[17], [8, 15], [8, 16], [11, 12], [11, 18], [12, 13, 16], [14, 15, 18]] := rfl
  have hn0_10 : isNormCNF [[17], [8, 15], [8, 16], [11, 12], [11, 18], [12, 13, 16], [14, 15, 18]] = true := rfl
  have hr1_10 : restrictCNF [[8, 15], [8, 16], [10, 17], [11, 12], [10, 11, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 10 true = [[8, 15], [8, 16], [11, 12], [12, 13, 16], [13, 14, 17], [14, 15, 18]] := rfl
  have hn1_10 : isNormCNF [[8, 15], [8, 16], [11, 12], [12, 13, 16], [13, 14, 17], [14, 15, 18]] = true := rfl
  have hr0_11 : restrictCNF [[8, 15], [8, 16], [10, 17], [11, 12], [10, 11, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 11 false = [[12], [8, 15], [8, 16], [10, 17], [10, 18], [13, 14, 17], [14, 15, 18]] := rfl
  have hn0_11 : isNormCNF [[12], [8, 15], [8, 16], [10, 17], [10, 18], [13, 14, 17], [14, 15, 18]] = true := rfl
  have hr1_11 : restrictCNF [[8, 15], [8, 16], [10, 17], [11, 12], [10, 11, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 11 true = [[8, 15], [8, 16], [10, 17], [12, 13, 16], [13, 14, 17], [14, 15, 18]] := rfl
  have hn1_11 : isNormCNF [[8, 15], [8, 16], [10, 17], [12, 13, 16], [13, 14, 17], [14, 15, 18]] = true := rfl
  have hr0_12 : restrictCNF [[8, 15], [8, 16], [10, 17], [11, 12], [10, 11, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 12 false = [[11], [8, 15], [8, 16], [10, 17], [13, 16], [13, 14, 17], [14, 15, 18]] := rfl
  have hn0_12 : isNormCNF [[11], [8, 15], [8, 16], [10, 17], [13, 16], [13, 14, 17], [14, 15, 18]] = true := rfl
  have hr1_12 : restrictCNF [[8, 15], [8, 16], [10, 17], [11, 12], [10, 11, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 12 true = [[8, 15], [8, 16], [10, 17], [10, 11, 18], [13, 14, 17], [14, 15, 18]] := rfl
  have hn1_12 : isNormCNF [[8, 15], [8, 16], [10, 17], [10, 11, 18], [13, 14, 17], [14, 15, 18]] = true := rfl
  have hr0_13 : restrictCNF [[8, 15], [8, 16], [10, 17], [11, 12], [10, 11, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 13 false = [[8, 15], [8, 16], [10, 17], [11, 12], [12, 16], [14, 17], [10, 11, 18], [14, 15, 18]] := rfl
  have hr1_13 : restrictCNF [[8, 15], [8, 16], [10, 17], [11, 12], [10, 11, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 13 true = [[8, 15], [8, 16], [10, 17], [11, 12], [10, 11, 18], [14, 15, 18]] := rfl
  have hr0_14 : restrictCNF [[8, 15], [8, 16], [10, 17], [11, 12], [10, 11, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 14 false = [[8, 15], [8, 16], [10, 17], [11, 12], [13, 17], [15, 18], [10, 11, 18], [12, 13, 16]] := rfl
  have hn0_14 : isNormCNF [[8, 15], [8, 16], [10, 17], [11, 12], [13, 17], [15, 18], [10, 11, 18], [12, 13, 16]] = true := rfl
  have hr1_14 : restrictCNF [[8, 15], [8, 16], [10, 17], [11, 12], [10, 11, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 14 true = [[8, 15], [8, 16], [10, 17], [11, 12], [10, 11, 18], [12, 13, 16]] := rfl
  have hn1_14 : isNormCNF [[8, 15], [8, 16], [10, 17], [11, 12], [10, 11, 18], [12, 13, 16]] = true := rfl
  have hr0_15 : restrictCNF [[8, 15], [8, 16], [10, 17], [11, 12], [10, 11, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 15 false = [[8], [10, 17], [11, 12], [14, 18], [10, 11, 18], [12, 13, 16], [13, 14, 17]] := rfl
  have hn0_15 : isNormCNF [[8], [10, 17], [11, 12], [14, 18], [10, 11, 18], [12, 13, 16], [13, 14, 17]] = true := rfl
  have hr1_15 : restrictCNF [[8, 15], [8, 16], [10, 17], [11, 12], [10, 11, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 15 true = [[8, 16], [10, 17], [11, 12], [10, 11, 18], [12, 13, 16], [13, 14, 17]] := rfl
  have hn1_15 : isNormCNF [[8, 16], [10, 17], [11, 12], [10, 11, 18], [12, 13, 16], [13, 14, 17]] = true := rfl
  have hr0_16 : restrictCNF [[8, 15], [8, 16], [10, 17], [11, 12], [10, 11, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 16 false = [[8], [10, 17], [11, 12], [12, 13], [10, 11, 18], [13, 14, 17], [14, 15, 18]] := rfl
  have hn0_16 : isNormCNF [[8], [10, 17], [11, 12], [12, 13], [10, 11, 18], [13, 14, 17], [14, 15, 18]] = true := rfl
  have hr1_16 : restrictCNF [[8, 15], [8, 16], [10, 17], [11, 12], [10, 11, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 16 true = [[8, 15], [10, 17], [11, 12], [10, 11, 18], [13, 14, 17], [14, 15, 18]] := rfl
  have hn1_16 : isNormCNF [[8, 15], [10, 17], [11, 12], [10, 11, 18], [13, 14, 17], [14, 15, 18]] = true := rfl
  have hr0_17 : restrictCNF [[8, 15], [8, 16], [10, 17], [11, 12], [10, 11, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 17 false = [[10], [8, 15], [8, 16], [11, 12], [13, 14], [12, 13, 16], [14, 15, 18]] := rfl
  have hn0_17 : isNormCNF [[10], [8, 15], [8, 16], [11, 12], [13, 14], [12, 13, 16], [14, 15, 18]] = true := rfl
  have hr1_17 : restrictCNF [[8, 15], [8, 16], [10, 17], [11, 12], [10, 11, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 17 true = [[8, 15], [8, 16], [11, 12], [10, 11, 18], [12, 13, 16], [14, 15, 18]] := rfl
  have hn1_17 : isNormCNF [[8, 15], [8, 16], [11, 12], [10, 11, 18], [12, 13, 16], [14, 15, 18]] = true := rfl
  have hr0_18 : restrictCNF [[8, 15], [8, 16], [10, 17], [11, 12], [10, 11, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 18 false = [[8, 15], [8, 16], [10, 11], [10, 17], [11, 12], [14, 15], [12, 13, 16], [13, 14, 17]] := rfl
  have hn0_18 : isNormCNF [[8, 15], [8, 16], [10, 11], [10, 17], [11, 12], [14, 15], [12, 13, 16], [13, 14, 17]] = true := rfl
  have hr1_18 : restrictCNF [[8, 15], [8, 16], [10, 17], [11, 12], [10, 11, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]] 18 true = [[8, 15], [8, 16], [10, 17], [11, 12], [12, 13, 16], [13, 14, 17]] := rfl
  have hn1_18 : isNormCNF [[8, 15], [8, 16], [10, 17], [11, 12], [12, 13, 16], [13, 14, 17]] = true := rfl
  cnf_first_gate (vs := [8, 10, 11, 12, 13, 14, 15, 16, 17, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_2437) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_2327) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_2437) (fg_km2_d2 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_2327)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2389) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2334) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2318) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2318)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2394) (fg_km2_d2 hn hn0_8 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2331) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2394) (fg_km2_d2 hn hn1_8 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2331)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2422) (fg_km2_d2 hn hn0_8 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2294) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2422) (fg_km2_d2 hn hn1_8 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2294)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2350) (fg_km4 hn hn0_8 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2350) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2350) (fg_km1_d2 hn hn1_14 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2318)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2412) (fg_km2_d2 hn hn0_8 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2293) (fg_km1_d2 hn hn0_15 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2318) (fg_km1_d2 hn hn1_15 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2318)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2411) (fg_km2_d2 hn hn0_8 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2336) (fg_km2_d2 hn hn1_8 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2411) (fg_km2_d2 hn hn1_8 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2336)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_590) (fg_km2_d2 hn hn0_8 hr0_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2325) (fg_km2_d2 hn hn1_8 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_590) (fg_km2_d2 hn hn1_8 hr1_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2325)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2381) (fg_km4 hn hn0_8 hr0_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2381) (fg_km2_d2 hn hn1_8 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2381) (fg_km1_d2 hn hn1_18 hr1_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2318)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2437) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2437) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2327) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2327)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2437) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2437) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2327) (fg_km1_d2 hn hn1_12 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2327)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2422) (fg_km2_d2 hn hn0_10 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2294) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2422) (fg_km2_d2 hn hn1_10 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2294)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2437) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2437) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2327) (fg_km1_d2 hn hn1_14 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2327)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2437) (fg_km1_d2 hn hn1_15 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2437) (fg_km1_d2 hn hn0_15 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2327) (fg_km1_d2 hn hn1_15 hr1_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2327)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2437) (fg_km1_d2 hn hn1_16 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2437) (fg_km1_d2 hn hn0_16 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2327) (fg_km1_d2 hn hn1_16 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2327)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2437) (fg_km1_d2 hn hn1_17 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2437) (fg_km1_d2 hn hn0_17 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2327) (fg_km1_d2 hn hn1_17 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2327)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2437) (fg_km1_d2 hn hn1_18 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2437) (fg_km1_d2 hn hn0_18 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2327) (fg_km1_d2 hn hn1_18 hr1_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2327)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2394) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2331) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2394) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2331)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2422) (fg_km2_d2 hn hn0_11 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2294) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2422) (fg_km2_d2 hn hn1_11 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2294)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2350) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2389) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2350) (fg_km1_d2 hn hn1_14 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2334)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2389) (fg_km1_d2 hn hn1_15 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2389) (fg_km1_d2 hn hn0_15 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2334) (fg_km1_d2 hn hn1_15 hr1_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2334)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2411) (fg_km2_d2 hn hn0_11 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2336) (fg_km2_d2 hn hn1_11 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2411) (fg_km2_d2 hn hn1_11 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2336)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_590) (fg_km2_d2 hn hn0_11 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2325) (fg_km2_d2 hn hn1_11 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_590) (fg_km2_d2 hn hn1_11 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2325)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2381) (fg_km1_d2 hn hn1_18 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2389) (fg_km2_d2 hn hn1_11 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2381) (fg_km1_d2 hn hn1_18 hr1_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2334)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2422) (fg_km2_d2 hn hn0_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2294) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2422) (fg_km2_d2 hn hn1_12 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2294)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2350) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2394) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2350) (fg_km1_d2 hn hn1_14 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2331)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2394) (fg_km1_d2 hn hn1_15 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2394) (fg_km1_d2 hn hn0_15 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2331) (fg_km1_d2 hn hn1_15 hr1_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2331)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2411) (fg_km2_d2 hn hn0_12 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2336) (fg_km2_d2 hn hn1_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2411) (fg_km2_d2 hn hn1_12 hr1_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2336)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2394) (fg_km1_d2 hn hn1_17 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2394) (fg_km1_d2 hn hn0_17 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2331) (fg_km1_d2 hn hn1_17 hr1_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2331)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2394) (fg_km1_d2 hn hn1_18 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2394) (fg_km1_d2 hn hn0_18 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2331) (fg_km1_d2 hn hn1_18 hr1_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2331)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2422) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2422) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2294) (fg_km1_d2 hn hn1_14 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2294)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2422) (fg_km1_d2 hn hn1_15 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2422) (fg_km1_d2 hn hn0_15 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2294) (fg_km1_d2 hn hn1_15 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2294)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2422) (fg_km1_d2 hn hn1_16 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2422) (fg_km1_d2 hn hn0_16 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2294) (fg_km1_d2 hn hn1_16 hr1_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2294)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2422) (fg_km1_d2 hn hn1_17 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2422) (fg_km1_d2 hn hn0_17 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2294) (fg_km1_d2 hn hn1_17 hr1_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2294)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2422) (fg_km1_d2 hn hn1_18 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2422) (fg_km1_d2 hn hn0_18 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2294) (fg_km1_d2 hn hn1_18 hr1_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2294)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2350) (fg_km1_d2 hn hn1_15 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2350) (fg_km2_d2 hn hn1_14 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2412) (fg_km2_d2 hn hn1_14 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2293)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2411) (fg_km2_d2 hn hn0_14 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2336) (fg_km2_d2 hn hn1_14 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2411) (fg_km2_d2 hn hn1_14 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2336)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2350) (fg_km1_d2 hn hn1_17 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2350) (fg_km2_d2 hn hn1_14 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_590) (fg_km2_d2 hn hn1_14 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2325)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2350) (fg_km1_d2 hn hn1_18 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2350) (fg_km2_d2 hn hn1_14 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2381) (fg_km3 hn hn1_18 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2350)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2411) (fg_km2_d2 hn hn0_15 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2336) (fg_km2_d2 hn hn1_15 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2411) (fg_km2_d2 hn hn1_15 hr1_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2336)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_590) (fg_km2_d2 hn hn0_15 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2325) (fg_km2_d2 hn hn1_15 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_590) (fg_km2_d2 hn hn1_15 hr1_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2325)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2381) (fg_km1_d2 hn hn1_18 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2412) (fg_km2_d2 hn hn1_15 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2381) (fg_km1_d2 hn hn1_18 hr1_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2293)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2411) (fg_km1_d2 hn hn1_17 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2411) (fg_km1_d2 hn hn0_17 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2336) (fg_km1_d2 hn hn1_17 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2336)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2411) (fg_km1_d2 hn hn1_18 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2411) (fg_km1_d2 hn hn0_18 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2336) (fg_km1_d2 hn hn1_18 hr1_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2336)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_17 hr0_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2381) (fg_km1_d2 hn hn1_18 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_590) (fg_km2_d2 hn hn1_17 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2381) (fg_km1_d2 hn hn1_18 hr1_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2325)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rng_p_2439 : FcLB (evalCNF [[8, 15], [8, 16], [10, 17], [4, 11, 12], [10, 11, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]]) 15 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2438

theorem s_M8_rng_p_2440 : FcLB (evalCNF [[11, 18], [13, 14], [14, 18]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_2441 : FcLB (evalCNF [[12, 13], [13, 14], [14, 18]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_2442 : FcLB (evalCNF [[12], [18], [13, 14]]) 3 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_290

theorem s_M8_rng_p_2443 : FcLB (evalCNF [[11], [14], [12, 13]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2122

theorem s_M8_rng_p_2444 : FcLB (evalCNF [[12], [14], [11, 18]]) 3 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_700

theorem s_M8_rng_p_2445 : FcLB (evalCNF [[11], [13], [14, 18]]) 3 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1024

theorem s_M8_rng_p_2446 : FcLB (evalCNF [[11, 12], [11, 18], [12, 13], [13, 14], [14, 18]]) 7 :=
  have hn : isNormCNF [[11, 12], [11, 18], [12, 13], [13, 14], [14, 18]] = true := rfl
  have hr0_11 : restrictCNF [[11, 12], [11, 18], [12, 13], [13, 14], [14, 18]] 11 false = [[12], [18], [13, 14]] := rfl
  have hn0_11 : isNormCNF [[12], [18], [13, 14]] = true := rfl
  have hr1_11 : restrictCNF [[11, 12], [11, 18], [12, 13], [13, 14], [14, 18]] 11 true = [[12, 13], [13, 14], [14, 18]] := rfl
  have hn1_11 : isNormCNF [[12, 13], [13, 14], [14, 18]] = true := rfl
  have hr0_12 : restrictCNF [[11, 12], [11, 18], [12, 13], [13, 14], [14, 18]] 12 false = [[11], [13], [14, 18]] := rfl
  have hn0_12 : isNormCNF [[11], [13], [14, 18]] = true := rfl
  have hr1_12 : restrictCNF [[11, 12], [11, 18], [12, 13], [13, 14], [14, 18]] 12 true = [[11, 18], [13, 14], [14, 18]] := rfl
  have hn1_12 : isNormCNF [[11, 18], [13, 14], [14, 18]] = true := rfl
  have hr0_13 : restrictCNF [[11, 12], [11, 18], [12, 13], [13, 14], [14, 18]] 13 false = [[12], [14], [11, 18]] := rfl
  have hn0_13 : isNormCNF [[12], [14], [11, 18]] = true := rfl
  have hr1_13 : restrictCNF [[11, 12], [11, 18], [12, 13], [13, 14], [14, 18]] 13 true = [[11, 12], [11, 18], [14, 18]] := rfl
  have hn1_13 : isNormCNF [[11, 12], [11, 18], [14, 18]] = true := rfl
  have hr0_14 : restrictCNF [[11, 12], [11, 18], [12, 13], [13, 14], [14, 18]] 14 false = [[13], [18], [11, 12]] := rfl
  have hn0_14 : isNormCNF [[13], [18], [11, 12]] = true := rfl
  have hr1_14 : restrictCNF [[11, 12], [11, 18], [12, 13], [13, 14], [14, 18]] 14 true = [[11, 12], [11, 18], [12, 13]] := rfl
  have hn1_14 : isNormCNF [[11, 12], [11, 18], [12, 13]] = true := rfl
  have hr0_18 : restrictCNF [[11, 12], [11, 18], [12, 13], [13, 14], [14, 18]] 18 false = [[11], [14], [12, 13]] := rfl
  have hn0_18 : isNormCNF [[11], [14], [12, 13]] = true := rfl
  have hr1_18 : restrictCNF [[11, 12], [11, 18], [12, 13], [13, 14], [14, 18]] 18 true = [[11, 12], [12, 13], [13, 14]] := rfl
  cnf_first_gate (vs := [11, 12, 13, 14, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2442 rfl (le_of_ble rfl) s_M8_rng_p_2441) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2440) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2441) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2441)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2444 rfl (le_of_ble rfl) s_M8_rng_p_2084) (fg_km2_d2 hn hn0_11 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2084) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2441) (fg_km2_d2 hn hn1_11 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2084)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2442 rfl (le_of_ble rfl) s_M8_rng_p_2441) (fg_km2_d2 hn hn0_11 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_477) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2441) (fg_km1_d2 hn hn1_14 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2441)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2443 rfl (le_of_ble rfl) s_M8_rng_p_522) (fg_km2_d2 hn hn0_11 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_522) (fg_km1_d2 hn hn0_18 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2441) (fg_km2_d2 hn hn1_11 hr1_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_522)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2444 rfl (le_of_ble rfl) s_M8_rng_p_2084) (fg_km2_d2 hn hn0_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2084) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2440) (fg_km2_d2 hn hn1_12 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2084)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2445 rfl (le_of_ble rfl) s_M8_rng_p_2440) (fg_km2_d2 hn hn0_12 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_477) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2440) (fg_km1_d2 hn hn1_14 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2440)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2443 rfl (le_of_ble rfl) s_M8_rng_p_522) (fg_km2_d2 hn hn0_12 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_522) (fg_km1_d2 hn hn0_18 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2440) (fg_km2_d2 hn hn1_12 hr1_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_522)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2444 rfl (le_of_ble rfl) s_M8_rng_p_2084) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_477) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2084) (fg_km1_d2 hn hn1_14 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2084)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2443 rfl (le_of_ble rfl) s_M8_rng_p_522) (fg_km2_d2 hn hn0_13 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_522) (fg_km1_d2 hn hn0_18 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2084) (fg_km2_d2 hn hn1_13 hr1_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_522)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_14 hr0_14 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2443 rfl (le_of_ble rfl) s_M8_rng_p_522) (fg_km2_d2 hn hn0_14 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_522) (fg_km1_d2 hn hn0_18 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_477) (fg_km2_d2 hn hn1_14 hr1_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_522)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_M8_rng_p_2447 : FcLB (evalCNF [[11, 12], [11, 18], [12, 13], [14, 18], [13, 14, 17]]) 8 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2446

theorem s_M8_rng_p_2448 : FcLB (evalCNF [[11, 12], [11, 18], [12, 13], [13, 14, 17], [14, 15, 18]]) 9 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2447

theorem s_M8_rng_p_2449 : FcLB (evalCNF [[11, 18], [12, 13], [4, 11, 12], [13, 14, 17], [14, 15, 18]]) 10 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2448

theorem s_M8_rng_p_2450 : FcLB (evalCNF [[12, 13], [4, 11, 12], [10, 11, 18], [13, 14, 17], [14, 15, 18]]) 11 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2449

theorem s_M8_rng_p_2451 : FcLB (evalCNF [[4, 11, 12], [10, 11, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]]) 12 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2450

theorem s_M8_rng_p_2452 : FcLB (evalCNF [[8, 16], [13, 14], [12, 13, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_2453 : FcLB (evalCNF [[4, 12], [8, 16], [12, 13, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_2454 : FcLB (evalCNF [[8, 16], [13, 14]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_400

theorem s_M8_rng_p_2455 : FcLB (evalCNF [[12], [8, 16], [13, 14]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2454

theorem s_M8_rng_p_2456 : FcLB (evalCNF [[4, 12]]) 1 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1526

theorem s_M8_rng_p_2457 : FcLB (evalCNF [[16], [4, 12]]) 2 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2456

theorem s_M8_rng_p_2458 : FcLB (evalCNF [[4, 12], [8, 16]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2457

theorem s_M8_rng_p_2459 : FcLB (evalCNF [[13], [4, 12], [8, 16]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2458

theorem s_M8_rng_p_2460 : FcLB (evalCNF [[12], [13], [8, 16]]) 3 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_755

theorem s_M8_rng_p_2461 : FcLB (evalCNF [[4, 12], [8, 16], [13, 14], [12, 13, 16]]) 7 :=
  cnf_f1_pair_cc (v1 := 4) (v2 := 14) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_2452 s_M8_rng_p_2453 s_M8_rng_p_2455 s_M8_rng_p_2459 s_M8_rng_p_2460

theorem s_M8_rng_p_2462 : FcLB (evalCNF [[18], [4, 12], [8, 16], [13, 14], [12, 13, 16]]) 8 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2461

theorem s_M8_rng_p_2463 : FcLB (evalCNF [[4, 12], [8, 16], [10, 18], [13, 14], [12, 13, 16]]) 9 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2462

theorem s_M8_rng_p_2464 : FcLB (evalCNF [[4, 12], [8, 16], [10, 18], [12, 13, 16], [13, 14, 17]]) 10 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2463

theorem s_M8_rng_p_2465 : FcLB (evalCNF [[4, 12], [10, 18], [13, 14], [12, 13, 16], [14, 15, 18]]) 9 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_188

theorem s_M8_rng_p_2466 : FcLB (evalCNF [[4, 12], [10, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]]) 10 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2465

theorem s_M8_rng_p_2467 : FcLB (evalCNF [[4], [8, 15], [10, 18], [13, 14], [14, 15, 18]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_877

theorem s_M8_rng_p_2468 : FcLB (evalCNF [[4, 12], [8, 15], [10, 18], [13, 14], [14, 15, 18]]) 9 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2467

theorem s_M8_rng_p_2469 : FcLB (evalCNF [[4, 12], [8, 15], [10, 18], [13, 14, 17], [14, 15, 18]]) 10 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2468

theorem s_M8_rng_p_2470 : FcLB (evalCNF [[16], [8, 15], [10, 18], [14, 17], [14, 15, 18]]) 8 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1760

theorem s_M8_rng_p_2471 : FcLB (evalCNF [[8, 15], [8, 16], [10, 18], [14, 17], [14, 15, 18]]) 8 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1760

theorem s_M8_rng_p_2472 : FcLB (evalCNF [[8, 15], [8, 16], [10, 18], [12, 16], [14, 17], [14, 15, 18]]) 10 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_2470 s_M8_rng_p_2471

theorem s_M8_rng_p_2473 : FcLB (evalCNF [[4, 12], [8, 15], [8, 16], [10, 18], [12, 16], [14, 17], [14, 15, 18]]) 11 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2472

theorem s_M8_rng_p_2474 : FcLB (evalCNF [[8, 15], [8, 16], [13, 16], [13, 14, 17], [14, 15, 18]]) 9 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_740

theorem s_M8_rng_p_2475 : FcLB (evalCNF [[8, 15], [8, 16], [10, 18], [13, 16], [13, 14, 17], [14, 15, 18]]) 10 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2474

theorem s_M8_rng_p_2476 : FcLB (evalCNF [[4], [8, 15], [8, 16], [10, 18], [13, 16], [13, 14, 17], [14, 15, 18]]) 11 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2475

theorem s_M8_rng_p_2477 : FcLB (evalCNF [[13], [4, 12]]) 2 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2456

theorem s_M8_rng_p_2478 : FcLB (evalCNF [[4, 12], [13, 17]]) 3 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2477

theorem s_M8_rng_p_2479 : FcLB (evalCNF [[16], [4, 12], [13, 17]]) 4 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2478

theorem s_M8_rng_p_2480 : FcLB (evalCNF [[4, 12], [8, 16], [13, 17], [12, 13, 16]]) 7 :=
  cnf_f1_pair_cc (v1 := 4) (v2 := 8) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_2338 s_M8_rng_p_132 s_M8_rng_p_2340 s_M8_rng_p_2479 s_M8_rng_p_2345

theorem s_M8_rng_p_2481 : FcLB (evalCNF [[15], [4, 12], [8, 16], [13, 17], [12, 13, 16]]) 8 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2480

theorem s_M8_rng_p_2482 : FcLB (evalCNF [[4, 12], [8, 15], [8, 16], [13, 17], [12, 13, 16]]) 8 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2480

theorem s_M8_rng_p_2483 : FcLB (evalCNF [[4, 12], [8, 15], [8, 16], [13, 17], [15, 18], [12, 13, 16]]) 10 :=
  cnf_split2 (v := 18) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_2481 s_M8_rng_p_2482

theorem s_M8_rng_p_2484 : FcLB (evalCNF [[4, 12], [8, 15], [8, 16], [10, 18], [13, 17], [15, 18], [12, 13, 16]]) 11 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2483

theorem s_M8_rng_p_2485 : FcLB (evalCNF [[8, 15], [8, 16], [10, 18], [12, 13, 16], [13, 14, 17], [14, 15, 18]]) 11 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2333

theorem s_M8_rng_p_2486 : FcLB (evalCNF [[4, 12], [8, 15], [8, 16], [12, 16], [14, 15]]) 7 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_2363 s_M8_rng_p_2364

theorem s_M8_rng_p_2487 : FcLB (evalCNF [[4, 12], [8, 15], [8, 16], [14, 15], [12, 13, 16]]) 8 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2486

theorem s_M8_rng_p_2488 : FcLB (evalCNF [[4, 12], [8, 15], [8, 16], [12, 13, 16], [14, 15, 18]]) 9 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2487

theorem s_M8_rng_p_2489 : FcLB (evalCNF [[4, 12], [8, 15], [8, 16], [10, 18], [12, 13, 16], [14, 15, 18]]) 10 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2488

theorem s_M8_rng_p_2490 : FcLB (evalCNF [[4, 12], [8, 15], [8, 16], [12, 13, 16], [13, 14, 17], [14, 15, 18]]) 11 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2326

theorem s_M8_rng_p_2491 : FcLB (evalCNF [[8], [4, 12], [10, 18], [14, 18], [12, 13, 16], [13, 14, 17]]) 10 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_189

theorem s_M8_rng_p_2492 : FcLB (evalCNF [[8, 15], [8, 16], [13, 14], [13, 16], [14, 15]]) 7 :=
  have hn : isNormCNF [[8, 15], [8, 16], [13, 14], [13, 16], [14, 15]] = true := rfl
  have hr0_8 : restrictCNF [[8, 15], [8, 16], [13, 14], [13, 16], [14, 15]] 8 false = [[15], [16], [13, 14]] := rfl
  have hn0_8 : isNormCNF [[15], [16], [13, 14]] = true := rfl
  have hr1_8 : restrictCNF [[8, 15], [8, 16], [13, 14], [13, 16], [14, 15]] 8 true = [[13, 14], [13, 16], [14, 15]] := rfl
  have hn1_8 : isNormCNF [[13, 14], [13, 16], [14, 15]] = true := rfl
  have hr0_13 : restrictCNF [[8, 15], [8, 16], [13, 14], [13, 16], [14, 15]] 13 false = [[14], [16], [8, 15]] := rfl
  have hn0_13 : isNormCNF [[14], [16], [8, 15]] = true := rfl
  have hr1_13 : restrictCNF [[8, 15], [8, 16], [13, 14], [13, 16], [14, 15]] 13 true = [[8, 15], [8, 16], [14, 15]] := rfl
  have hn1_13 : isNormCNF [[8, 15], [8, 16], [14, 15]] = true := rfl
  have hr0_14 : restrictCNF [[8, 15], [8, 16], [13, 14], [13, 16], [14, 15]] 14 false = [[13], [15], [8, 16]] := rfl
  have hn0_14 : isNormCNF [[13], [15], [8, 16]] = true := rfl
  have hr1_14 : restrictCNF [[8, 15], [8, 16], [13, 14], [13, 16], [14, 15]] 14 true = [[8, 15], [8, 16], [13, 16]] := rfl
  have hr0_15 : restrictCNF [[8, 15], [8, 16], [13, 14], [13, 16], [14, 15]] 15 false = [[8], [14], [13, 16]] := rfl
  have hn0_15 : isNormCNF [[8], [14], [13, 16]] = true := rfl
  have hr1_15 : restrictCNF [[8, 15], [8, 16], [13, 14], [13, 16], [14, 15]] 15 true = [[8, 16], [13, 14], [13, 16]] := rfl
  have hn1_15 : isNormCNF [[8, 16], [13, 14], [13, 16]] = true := rfl
  have hr0_16 : restrictCNF [[8, 15], [8, 16], [13, 14], [13, 16], [14, 15]] 16 false = [[8], [13], [14, 15]] := rfl
  have hn0_16 : isNormCNF [[8], [13], [14, 15]] = true := rfl
  have hr1_16 : restrictCNF [[8, 15], [8, 16], [13, 14], [13, 16], [14, 15]] 16 true = [[8, 15], [13, 14], [14, 15]] := rfl
  have hn1_16 : isNormCNF [[8, 15], [13, 14], [14, 15]] = true := rfl
  cnf_first_gate (vs := [8, 13, 14, 15, 16]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_712 rfl (le_of_ble rfl) s_M8_rng_p_707) (fg_km2_d2 hn hn0_8 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_733) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_707) (fg_km1_d2 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_707)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_756 rfl (le_of_ble rfl) s_M8_rng_p_734) (fg_km2_d2 hn hn0_8 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_734) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_707) (fg_km2_d2 hn hn1_8 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_734)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_757 rfl (le_of_ble rfl) s_M8_rng_p_708) (fg_km2_d2 hn hn0_8 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_708) (fg_km1_d2 hn hn0_15 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_707) (fg_km2_d2 hn hn1_8 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_708)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_711 rfl (le_of_ble rfl) s_M8_rng_p_394) (fg_km2_d2 hn hn0_8 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_394) (fg_km1_d2 hn hn0_16 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_707) (fg_km2_d2 hn hn1_8 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_394)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_756 rfl (le_of_ble rfl) s_M8_rng_p_734) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_734) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_733) (fg_km2_d2 hn hn1_13 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_734)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_757 rfl (le_of_ble rfl) s_M8_rng_p_708) (fg_km2_d2 hn hn0_13 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_708) (fg_km1_d2 hn hn0_15 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_733) (fg_km2_d2 hn hn1_13 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_708)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_711 rfl (le_of_ble rfl) s_M8_rng_p_394) (fg_km2_d2 hn hn0_13 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_394) (fg_km1_d2 hn hn0_16 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_733) (fg_km2_d2 hn hn1_13 hr1_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_394)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_14 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_756 rfl (le_of_ble rfl) s_M8_rng_p_734) (fg_km2_d2 hn hn0_14 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_708) (fg_km1_d2 hn hn0_15 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_734) (fg_km1_d2 hn hn1_15 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_734)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_14 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_756 rfl (le_of_ble rfl) s_M8_rng_p_734) (fg_km2_d2 hn hn0_14 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_394) (fg_km1_d2 hn hn0_16 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_734) (fg_km1_d2 hn hn1_16 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_734)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_15 hr0_15 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_711 rfl (le_of_ble rfl) s_M8_rng_p_394) (fg_km2_d2 hn hn0_15 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_394) (fg_km1_d2 hn hn0_16 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_708) (fg_km2_d2 hn hn1_15 hr1_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_394)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_M8_rng_p_2493 : FcLB (evalCNF [[8, 15], [8, 16], [13, 14], [14, 15], [12, 13, 16]]) 8 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2492

theorem s_M8_rng_p_2494 : FcLB (evalCNF [[8, 15], [8, 16], [14, 15], [12, 13, 16], [13, 14, 17]]) 9 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2493

theorem s_M8_rng_p_2495 : FcLB (evalCNF [[4, 12], [8, 15], [8, 16], [14, 15], [12, 13, 16], [13, 14, 17]]) 10 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2494

theorem s_M8_rng_p_2496 : FcLB (evalCNF [[10], [4, 12], [8, 15], [8, 16], [14, 15], [12, 13, 16], [13, 14, 17]]) 11 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2495

theorem s_M8_rng_p_2497 : FcLB (evalCNF [[4, 12], [10, 18], [12, 13], [13, 14], [14, 15, 18]]) 8 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_207

theorem s_M8_rng_p_2498 : FcLB (evalCNF [[4, 12], [10, 18], [12, 13], [13, 14, 17], [14, 15, 18]]) 9 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2497

theorem s_M8_rng_p_2499 : FcLB (evalCNF [[8], [4, 12], [10, 18], [12, 13], [13, 14, 17], [14, 15, 18]]) 10 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2498

end FcKernel.Certs
