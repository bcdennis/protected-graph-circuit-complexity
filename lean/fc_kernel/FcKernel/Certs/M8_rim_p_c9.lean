import FcKernel.CertHelpers
import FcKernel.Certs.M8_rim_p_c0
import FcKernel.Certs.M8_rim_p_c1
import FcKernel.Certs.M8_rim_p_c2
import FcKernel.Certs.M8_rim_p_c3
import FcKernel.Certs.M8_rim_p_c4
import FcKernel.Certs.M8_rim_p_c6
import FcKernel.Certs.M8_rim_p_c7
import FcKernel.Certs.M8_rim_p_c8

namespace FcKernel.Certs

theorem s_M8_rim_p_2250 : FcLB (evalCNF [[11, 15], [12, 13], [13, 14], [14, 15], [11, 12, 16]]) 8 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2249

theorem s_M8_rim_p_2251 : FcLB (evalCNF [[11, 15], [12, 13], [14, 15], [11, 12, 16], [13, 14, 18]]) 9 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2250

theorem s_M8_rim_p_2252 : FcLB (evalCNF [[8, 16], [11, 15], [12, 13], [14, 15], [11, 12, 16], [13, 14, 18]]) 10 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2251

theorem s_M8_rim_p_2253 : FcLB (evalCNF [[3, 18], [8, 16], [11, 15], [12, 13], [14, 15], [11, 12, 16], [13, 14, 18]]) 11 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2252

theorem s_M8_rim_p_2254 : FcLB (evalCNF [[8, 16], [12, 13], [11, 12, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_2255 : FcLB (evalCNF [[8, 16], [11, 15], [11, 12, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_2256 : FcLB (evalCNF [[16], [12, 13]]) 2 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_857

theorem s_M8_rim_p_2257 : FcLB (evalCNF [[8, 16], [12, 13]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2256

theorem s_M8_rim_p_2258 : FcLB (evalCNF [[11], [8, 16], [12, 13]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2257

theorem s_M8_rim_p_2259 : FcLB (evalCNF [[16], [11, 15]]) 2 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1182

theorem s_M8_rim_p_2260 : FcLB (evalCNF [[8, 16], [11, 15]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2259

theorem s_M8_rim_p_2261 : FcLB (evalCNF [[12], [8, 16], [11, 15]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2260

theorem s_M8_rim_p_2262 : FcLB (evalCNF [[8, 16]]) 1 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1833

theorem s_M8_rim_p_2263 : FcLB (evalCNF [[12], [8, 16]]) 2 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2262

theorem s_M8_rim_p_2264 : FcLB (evalCNF [[11], [12], [8, 16]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2263

theorem s_M8_rim_p_2265 : FcLB (evalCNF [[8, 16], [11, 15], [12, 13], [11, 12, 16]]) 7 :=
  cnf_f1_pair_cc (v1 := 15) (v2 := 13) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_2254 s_M8_rim_p_2255 s_M8_rim_p_2258 s_M8_rim_p_2261 s_M8_rim_p_2264

theorem s_M8_rim_p_2266 : FcLB (evalCNF [[18], [8, 16], [11, 15], [12, 13], [11, 12, 16]]) 8 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2265

theorem s_M8_rim_p_2267 : FcLB (evalCNF [[8, 16], [11, 15], [12, 13], [13, 18], [11, 12, 16]]) 8 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2265

theorem s_M8_rim_p_2268 : FcLB (evalCNF [[3, 18], [8, 16], [11, 15], [12, 13], [13, 18], [11, 12, 16]]) 10 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_2266 s_M8_rim_p_2267

theorem s_M8_rim_p_2269 : FcLB (evalCNF [[3, 18], [8, 16], [11, 15], [12, 13], [11, 12, 16], [13, 14, 18]]) 11 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2268

theorem s_M8_rim_p_2270 : FcLB (evalCNF [[3, 18], [8, 16], [11, 15], [12, 13], [0, 14, 15], [11, 12, 16], [13, 14, 18]]) 13 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_2253 s_M8_rim_p_2269

theorem s_M8_rim_p_2271 : FcLB (evalCNF [[3, 18], [8, 16], [11, 15], [12, 13], [0, 14, 15], [11, 12, 16], [7, 13, 14, 18]]) 14 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2270

theorem s_M8_rim_p_2272 : FcLB (evalCNF [[3, 18], [8, 16], [11, 15], [0, 14, 15], [11, 12, 16], [12, 13, 17], [7, 13, 14, 18]]) 15 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2271

theorem s_M8_rim_p_2273 : FcLB (evalCNF [[10, 11], [10, 18], [11, 12], [12, 13], [13, 18]]) 7 :=
  have hn : isNormCNF [[10, 11], [10, 18], [11, 12], [12, 13], [13, 18]] = true := rfl
  have hr0_10 : restrictCNF [[10, 11], [10, 18], [11, 12], [12, 13], [13, 18]] 10 false = [[11], [18], [12, 13]] := rfl
  have hn0_10 : isNormCNF [[11], [18], [12, 13]] = true := rfl
  have hr1_10 : restrictCNF [[10, 11], [10, 18], [11, 12], [12, 13], [13, 18]] 10 true = [[11, 12], [12, 13], [13, 18]] := rfl
  have hr0_11 : restrictCNF [[10, 11], [10, 18], [11, 12], [12, 13], [13, 18]] 11 false = [[10], [12], [13, 18]] := rfl
  have hn0_11 : isNormCNF [[10], [12], [13, 18]] = true := rfl
  have hr1_11 : restrictCNF [[10, 11], [10, 18], [11, 12], [12, 13], [13, 18]] 11 true = [[10, 18], [12, 13], [13, 18]] := rfl
  have hn1_11 : isNormCNF [[10, 18], [12, 13], [13, 18]] = true := rfl
  have hr0_12 : restrictCNF [[10, 11], [10, 18], [11, 12], [12, 13], [13, 18]] 12 false = [[11], [13], [10, 18]] := rfl
  have hn0_12 : isNormCNF [[11], [13], [10, 18]] = true := rfl
  have hr1_12 : restrictCNF [[10, 11], [10, 18], [11, 12], [12, 13], [13, 18]] 12 true = [[10, 11], [10, 18], [13, 18]] := rfl
  have hn1_12 : isNormCNF [[10, 11], [10, 18], [13, 18]] = true := rfl
  have hr0_13 : restrictCNF [[10, 11], [10, 18], [11, 12], [12, 13], [13, 18]] 13 false = [[12], [18], [10, 11]] := rfl
  have hn0_13 : isNormCNF [[12], [18], [10, 11]] = true := rfl
  have hr1_13 : restrictCNF [[10, 11], [10, 18], [11, 12], [12, 13], [13, 18]] 13 true = [[10, 11], [10, 18], [11, 12]] := rfl
  have hn1_13 : isNormCNF [[10, 11], [10, 18], [11, 12]] = true := rfl
  have hr0_18 : restrictCNF [[10, 11], [10, 18], [11, 12], [12, 13], [13, 18]] 18 false = [[10], [13], [11, 12]] := rfl
  have hn0_18 : isNormCNF [[10], [13], [11, 12]] = true := rfl
  have hr1_18 : restrictCNF [[10, 11], [10, 18], [11, 12], [12, 13], [13, 18]] 18 true = [[10, 11], [11, 12], [12, 13]] := rfl
  have hn1_18 : isNormCNF [[10, 11], [11, 12], [12, 13]] = true := rfl
  cnf_first_gate (vs := [10, 11, 12, 13, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_859 rfl (le_of_ble rfl) s_M8_rim_p_631) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_535) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_631) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_631)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_859 rfl (le_of_ble rfl) s_M8_rim_p_631) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_429) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_631) (fg_km1_d2 hn hn1_12 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_631)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_859 rfl (le_of_ble rfl) s_M8_rim_p_631) (fg_km2_d2 hn hn0_10 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1593) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_631) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_631)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_10 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_859 rfl (le_of_ble rfl) s_M8_rim_p_631) (fg_km2_d2 hn hn0_10 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_855) (fg_km1_d2 hn hn0_18 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_631) (fg_km1_d2 hn hn1_18 hr1_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_631)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1594 rfl (le_of_ble rfl) s_M8_rim_p_429) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_429) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_535) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_429)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1595 rfl (le_of_ble rfl) s_M8_rim_p_1593) (fg_km2_d2 hn hn0_11 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1593) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_535) (fg_km2_d2 hn hn1_11 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1593)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_856 rfl (le_of_ble rfl) s_M8_rim_p_855) (fg_km2_d2 hn hn0_11 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_855) (fg_km1_d2 hn hn0_18 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_535) (fg_km2_d2 hn hn1_11 hr1_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_855)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1594 rfl (le_of_ble rfl) s_M8_rim_p_429) (fg_km2_d2 hn hn0_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1593) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_429) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_429)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_12 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1594 rfl (le_of_ble rfl) s_M8_rim_p_429) (fg_km2_d2 hn hn0_12 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_855) (fg_km1_d2 hn hn0_18 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_429) (fg_km1_d2 hn hn1_18 hr1_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_429)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_856 rfl (le_of_ble rfl) s_M8_rim_p_855) (fg_km2_d2 hn hn0_13 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_855) (fg_km1_d2 hn hn0_18 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1593) (fg_km2_d2 hn hn1_13 hr1_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_855)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_M8_rim_p_2274 : FcLB (evalCNF [[10, 11], [10, 18], [12, 13], [13, 18], [11, 12, 16]]) 8 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2273

theorem s_M8_rim_p_2275 : FcLB (evalCNF [[10, 11], [10, 18], [12, 13], [11, 12, 16], [13, 14, 18]]) 9 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2274

theorem s_M8_rim_p_2276 : FcLB (evalCNF [[8, 16], [10, 11], [10, 18], [12, 13], [11, 12, 16], [13, 14, 18]]) 10 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2275

theorem s_M8_rim_p_2277 : FcLB (evalCNF [[0, 14], [8, 16], [10, 11], [10, 18], [12, 13], [11, 12, 16], [13, 14, 18]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2276

theorem s_M8_rim_p_2278 : FcLB (evalCNF [[8, 16], [10, 11], [11, 12, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_2279 : FcLB (evalCNF [[16], [10, 11]]) 2 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_609

theorem s_M8_rim_p_2280 : FcLB (evalCNF [[8, 16], [10, 11]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2279

theorem s_M8_rim_p_2281 : FcLB (evalCNF [[12], [8, 16], [10, 11]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2280

theorem s_M8_rim_p_2282 : FcLB (evalCNF [[8, 16], [10, 11], [12, 13], [11, 12, 16]]) 7 :=
  cnf_f1_pair_cc (v1 := 10) (v2 := 13) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_2254 s_M8_rim_p_2278 s_M8_rim_p_2258 s_M8_rim_p_2281 s_M8_rim_p_2264

theorem s_M8_rim_p_2283 : FcLB (evalCNF [[14], [8, 16], [10, 11], [12, 13], [11, 12, 16]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2282

theorem s_M8_rim_p_2284 : FcLB (evalCNF [[8, 16], [10, 11], [12, 13], [13, 14], [11, 12, 16]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2282

theorem s_M8_rim_p_2285 : FcLB (evalCNF [[0, 14], [8, 16], [10, 11], [12, 13], [13, 14], [11, 12, 16]]) 10 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_2283 s_M8_rim_p_2284

theorem s_M8_rim_p_2286 : FcLB (evalCNF [[0, 14], [8, 16], [10, 11], [12, 13], [11, 12, 16], [13, 14, 18]]) 11 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2285

theorem s_M8_rim_p_2287 : FcLB (evalCNF [[0, 14], [8, 16], [10, 11], [12, 13], [3, 10, 18], [11, 12, 16], [13, 14, 18]]) 13 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_2277 s_M8_rim_p_2286

theorem s_M8_rim_p_2288 : FcLB (evalCNF [[0, 14], [8, 16], [10, 11], [12, 13], [3, 10, 18], [11, 12, 16], [7, 13, 14, 18]]) 14 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2287

theorem s_M8_rim_p_2289 : FcLB (evalCNF [[0, 14], [8, 16], [10, 11], [3, 10, 18], [11, 12, 16], [12, 13, 17], [7, 13, 14, 18]]) 15 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2288

theorem s_M8_rim_p_2290 : FcLB (evalCNF [[11, 12], [12, 13], [14, 15], [3, 10, 18], [10, 11, 15], [13, 14, 18]]) 11 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_1180 s_M8_rim_p_1190

theorem s_M8_rim_p_2291 : FcLB (evalCNF [[11, 12], [12, 13], [14, 15], [3, 10, 18], [10, 11, 15], [7, 13, 14, 18]]) 12 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2290

theorem s_M8_rim_p_2292 : FcLB (evalCNF [[11, 12], [12, 13], [0, 14, 15], [3, 10, 18], [10, 11, 15], [7, 13, 14, 18]]) 13 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2291

theorem s_M8_rim_p_2293 : FcLB (evalCNF [[11, 12], [0, 14, 15], [3, 10, 18], [10, 11, 15], [12, 13, 17], [7, 13, 14, 18]]) 14 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2292

theorem s_M8_rim_p_2294 : FcLB (evalCNF [[8], [11, 12], [0, 14, 15], [3, 10, 18], [10, 11, 15], [12, 13, 17], [7, 13, 14, 18]]) 15 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2293

theorem s_M8_rim_p_2295 : FcLB (evalCNF [[15], [10, 18]]) 2 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1147

theorem s_M8_rim_p_2296 : FcLB (evalCNF [[0, 15], [10, 18]]) 3 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2295

theorem s_M8_rim_p_2297 : FcLB (evalCNF [[11], [0, 15], [10, 18]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2296

theorem s_M8_rim_p_2298 : FcLB (evalCNF [[11, 16]]) 1 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1833

theorem s_M8_rim_p_2299 : FcLB (evalCNF [[15], [11, 16]]) 2 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2298

theorem s_M8_rim_p_2300 : FcLB (evalCNF [[0, 15], [11, 16]]) 3 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2299

theorem s_M8_rim_p_2301 : FcLB (evalCNF [[10], [0, 15], [11, 16]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2300

theorem s_M8_rim_p_2302 : FcLB (evalCNF [[0, 15], [10, 18], [11, 16], [10, 11, 15]]) 7 :=
  cnf_f1_pair_cc (v1 := 16) (v2 := 18) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_552 s_M8_rim_p_804 s_M8_rim_p_2297 s_M8_rim_p_2301 s_M8_rim_p_1738

theorem s_M8_rim_p_2303 : FcLB (evalCNF [[13], [0, 15], [10, 18], [11, 16], [10, 11, 15]]) 8 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2302

theorem s_M8_rim_p_2304 : FcLB (evalCNF [[0, 15], [10, 18], [11, 16], [13, 18], [10, 11, 15]]) 8 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2302

theorem s_M8_rim_p_2305 : FcLB (evalCNF [[0, 15], [10, 18], [11, 16], [13, 17], [13, 18], [10, 11, 15]]) 10 :=
  cnf_split2 (v := 17) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_2303 s_M8_rim_p_2304

theorem s_M8_rim_p_2306 : FcLB (evalCNF [[0, 15], [11, 16], [13, 17], [13, 18], [3, 10, 18], [10, 11, 15]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2305

theorem s_M8_rim_p_2307 : FcLB (evalCNF [[3, 10], [11, 16], [10, 11, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_2308 : FcLB (evalCNF [[11, 16], [14, 15]]) 3 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1186

theorem s_M8_rim_p_2309 : FcLB (evalCNF [[10], [11, 16], [14, 15]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2308

theorem s_M8_rim_p_2310 : FcLB (evalCNF [[3]]) 0 :=
  cnf_triv [[3]]

theorem s_M8_rim_p_2311 : FcLB (evalCNF [[3, 10]]) 1 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2310

theorem s_M8_rim_p_2312 : FcLB (evalCNF [[11], [3, 10]]) 2 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2311

theorem s_M8_rim_p_2313 : FcLB (evalCNF [[3, 10], [11, 16]]) 3 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2312

theorem s_M8_rim_p_2314 : FcLB (evalCNF [[15], [3, 10], [11, 16]]) 4 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2313

theorem s_M8_rim_p_2315 : FcLB (evalCNF [[3, 10], [11, 16], [14, 15], [10, 11, 15]]) 7 :=
  cnf_f1_pair_cc (v1 := 3) (v2 := 14) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_2177 s_M8_rim_p_2307 s_M8_rim_p_2309 s_M8_rim_p_2314 s_M8_rim_p_787

theorem s_M8_rim_p_2316 : FcLB (evalCNF [[13], [3, 10], [11, 16], [14, 15], [10, 11, 15]]) 8 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2315

theorem s_M8_rim_p_2317 : FcLB (evalCNF [[3, 10], [11, 16], [13, 14], [14, 15], [10, 11, 15]]) 8 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2315

theorem s_M8_rim_p_2318 : FcLB (evalCNF [[3, 10], [11, 16], [13, 14], [13, 17], [14, 15], [10, 11, 15]]) 10 :=
  cnf_split2 (v := 17) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_2316 s_M8_rim_p_2317

theorem s_M8_rim_p_2319 : FcLB (evalCNF [[3, 10], [11, 16], [13, 14], [13, 17], [0, 14, 15], [10, 11, 15]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2318

theorem s_M8_rim_p_2320 : FcLB (evalCNF [[3, 18], [13, 17], [13, 14, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_2321 : FcLB (evalCNF [[3, 18]]) 1 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2310

theorem s_M8_rim_p_2322 : FcLB (evalCNF [[13], [3, 18]]) 2 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2321

theorem s_M8_rim_p_2323 : FcLB (evalCNF [[3, 18], [13, 17]]) 3 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2322

theorem s_M8_rim_p_2324 : FcLB (evalCNF [[14], [3, 18], [13, 17]]) 4 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2323

theorem s_M8_rim_p_2325 : FcLB (evalCNF [[3, 18], [13, 17], [14, 15], [13, 14, 18]]) 7 :=
  cnf_f1_pair_cc (v1 := 3) (v2 := 15) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_1073 s_M8_rim_p_2320 s_M8_rim_p_1075 s_M8_rim_p_2324 s_M8_rim_p_1082

theorem s_M8_rim_p_2326 : FcLB (evalCNF [[11], [3, 18], [13, 17], [14, 15], [13, 14, 18]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2325

theorem s_M8_rim_p_2327 : FcLB (evalCNF [[3, 18], [11, 15], [13, 17], [14, 15], [13, 14, 18]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2325

theorem s_M8_rim_p_2328 : FcLB (evalCNF [[3, 18], [11, 15], [11, 16], [13, 17], [14, 15], [13, 14, 18]]) 10 :=
  cnf_split2 (v := 16) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_2326 s_M8_rim_p_2327

theorem s_M8_rim_p_2329 : FcLB (evalCNF [[3, 18], [11, 15], [11, 16], [13, 17], [0, 14, 15], [13, 14, 18]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2328

theorem s_M8_rim_p_2330 : FcLB (evalCNF [[10, 18], [13, 17], [13, 14, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_2331 : FcLB (evalCNF [[10, 18], [13, 17]]) 3 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_544

theorem s_M8_rim_p_2332 : FcLB (evalCNF [[14], [10, 18], [13, 17]]) 4 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2331

theorem s_M8_rim_p_2333 : FcLB (evalCNF [[0]]) 0 :=
  cnf_triv [[0]]

theorem s_M8_rim_p_2334 : FcLB (evalCNF [[0, 14]]) 1 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2333

theorem s_M8_rim_p_2335 : FcLB (evalCNF [[13], [0, 14]]) 2 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2334

theorem s_M8_rim_p_2336 : FcLB (evalCNF [[0, 14], [13, 17]]) 3 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2335

theorem s_M8_rim_p_2337 : FcLB (evalCNF [[18], [0, 14], [13, 17]]) 4 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2336

theorem s_M8_rim_p_2338 : FcLB (evalCNF [[14], [18], [13, 17]]) 3 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2200

theorem s_M8_rim_p_2339 : FcLB (evalCNF [[0, 14], [10, 18], [13, 17], [13, 14, 18]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 10) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_2330 s_M8_rim_p_1565 s_M8_rim_p_2332 s_M8_rim_p_2337 s_M8_rim_p_2338

theorem s_M8_rim_p_2340 : FcLB (evalCNF [[11], [0, 14], [10, 18], [13, 17], [13, 14, 18]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2339

theorem s_M8_rim_p_2341 : FcLB (evalCNF [[0, 14], [10, 11], [10, 18], [13, 17], [13, 14, 18]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2339

theorem s_M8_rim_p_2342 : FcLB (evalCNF [[0, 14], [10, 11], [10, 18], [11, 16], [13, 17], [13, 14, 18]]) 10 :=
  cnf_split2 (v := 16) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_2340 s_M8_rim_p_2341

theorem s_M8_rim_p_2343 : FcLB (evalCNF [[0, 14], [10, 11], [11, 16], [13, 17], [3, 10, 18], [13, 14, 18]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2342

theorem s_M8_rim_p_2344 : FcLB (evalCNF [[3, 18]]) 1 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_71

theorem s_M8_rim_p_2345 : FcLB (evalCNF [[13], [3, 18]]) 2 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2344

theorem s_M8_rim_p_2346 : FcLB (evalCNF [[3, 18], [13, 17]]) 3 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2345

theorem s_M8_rim_p_2347 : FcLB (evalCNF [[14], [3, 18], [13, 17]]) 4 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2346

theorem s_M8_rim_p_2348 : FcLB (evalCNF [[0, 14], [3, 18], [13, 17], [13, 14, 18]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 3) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_2320 s_M8_rim_p_1565 s_M8_rim_p_2347 s_M8_rim_p_2337 s_M8_rim_p_2338

theorem s_M8_rim_p_2349 : FcLB (evalCNF [[3, 18], [13, 17], [0, 14, 15], [13, 14, 18]]) 8 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2348

theorem s_M8_rim_p_2350 : FcLB (evalCNF [[13, 17], [0, 14, 15], [3, 10, 18], [13, 14, 18]]) 9 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2349

theorem s_M8_rim_p_2351 : FcLB (evalCNF [[10, 15], [14, 15], [14, 18], [3, 10, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_2352 : FcLB (evalCNF [[10, 15], [14, 18], [3, 10, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_2353 : FcLB (evalCNF [[10, 15], [14, 18], [0, 14, 15], [3, 10, 18]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_2351 s_M8_rim_p_2352

theorem s_M8_rim_p_2354 : FcLB (evalCNF [[10, 15], [0, 14, 15], [3, 10, 18], [13, 14, 18]]) 8 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2353

theorem s_M8_rim_p_2355 : FcLB (evalCNF [[10, 15], [13, 17], [0, 14, 15], [3, 10, 18], [13, 14, 18]]) 9 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2354

theorem s_M8_rim_p_2356 : FcLB (evalCNF [[16], [10, 15], [13, 17], [0, 14, 15], [3, 10, 18], [13, 14, 18]]) 10 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2355

theorem s_M8_rim_p_2357 : FcLB (evalCNF [[11, 15], [11, 16], [14, 15]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_2358 : FcLB (evalCNF [[13], [11, 15], [11, 16], [14, 15]]) 5 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2357

theorem s_M8_rim_p_2359 : FcLB (evalCNF [[11, 15], [11, 16], [13, 14], [14, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_2360 : FcLB (evalCNF [[11, 15], [11, 16], [13, 14], [13, 17], [14, 15]]) 7 :=
  cnf_split2 (v := 17) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_2358 s_M8_rim_p_2359

theorem s_M8_rim_p_2361 : FcLB (evalCNF [[11, 15], [11, 16], [13, 17], [14, 15], [13, 14, 18]]) 8 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2360

theorem s_M8_rim_p_2362 : FcLB (evalCNF [[11, 16], [13, 17], [14, 15], [10, 11, 15], [13, 14, 18]]) 9 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2361

theorem s_M8_rim_p_2363 : FcLB (evalCNF [[11, 16], [13, 17], [0, 14, 15], [10, 11, 15], [13, 14, 18]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2362

theorem s_M8_rim_p_2364 : FcLB (evalCNF [[10, 18], [13, 17], [0, 14, 15], [10, 11, 15], [13, 14, 18]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2143

theorem s_M8_rim_p_2365 : FcLB (evalCNF [[13, 17], [0, 14, 15], [3, 10, 18], [10, 11, 15], [13, 14, 18]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2364

theorem s_M8_rim_p_2366 : FcLB (evalCNF [[10, 18], [11, 16], [13, 17], [13, 18], [10, 11, 15]]) 8 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_448

theorem s_M8_rim_p_2367 : FcLB (evalCNF [[10, 18], [11, 16], [13, 17], [10, 11, 15], [13, 14, 18]]) 9 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2366

theorem s_M8_rim_p_2368 : FcLB (evalCNF [[11, 16], [13, 17], [3, 10, 18], [10, 11, 15], [13, 14, 18]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2367

theorem s_M8_rim_p_2369 : FcLB (evalCNF [[10, 18], [11, 16], [0, 14, 15], [10, 11, 15], [13, 14, 18]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2156

theorem s_M8_rim_p_2370 : FcLB (evalCNF [[11, 16], [0, 14, 15], [3, 10, 18], [10, 11, 15], [13, 14, 18]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2369

theorem s_M8_rim_p_2371 : FcLB (evalCNF [[10, 15], [14, 15], [14, 18], [3, 10, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_2372 : FcLB (evalCNF [[10, 15], [14, 18], [3, 10, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_2373 : FcLB (evalCNF [[10, 15], [14, 18], [0, 14, 15], [3, 10, 18]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_2371 s_M8_rim_p_2372

theorem s_M8_rim_p_2374 : FcLB (evalCNF [[14, 18], [0, 14, 15], [3, 10, 18], [10, 11, 15]]) 8 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2373

theorem s_M8_rim_p_2375 : FcLB (evalCNF [[11, 16], [14, 18], [0, 14, 15], [3, 10, 18], [10, 11, 15]]) 9 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2374

theorem s_M8_rim_p_2376 : FcLB (evalCNF [[17], [11, 16], [14, 18], [0, 14, 15], [3, 10, 18], [10, 11, 15]]) 10 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2375

theorem s_M8_rim_p_2377 : FcLB (evalCNF [[0, 15]]) 1 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2333

theorem s_M8_rim_p_2378 : FcLB (evalCNF [[11], [0, 15]]) 2 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2377

theorem s_M8_rim_p_2379 : FcLB (evalCNF [[0, 15], [11, 16]]) 3 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2378

theorem s_M8_rim_p_2380 : FcLB (evalCNF [[10], [0, 15], [11, 16]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2379

theorem s_M8_rim_p_2381 : FcLB (evalCNF [[0, 15], [10, 18], [11, 16], [10, 11, 15]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 18) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_779 s_M8_rim_p_778 s_M8_rim_p_2179 s_M8_rim_p_2380 s_M8_rim_p_2182

theorem s_M8_rim_p_2382 : FcLB (evalCNF [[10, 18], [11, 16], [0, 14, 15], [10, 11, 15]]) 8 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2381

theorem s_M8_rim_p_2383 : FcLB (evalCNF [[11, 16], [0, 14, 15], [3, 10, 18], [10, 11, 15]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2382

theorem s_M8_rim_p_2384 : FcLB (evalCNF [[13], [11, 16], [0, 14, 15], [3, 10, 18], [10, 11, 15]]) 10 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2383

theorem s_M8_rim_p_2385 : FcLB (evalCNF [[13], [10, 18]]) 2 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1147

theorem s_M8_rim_p_2386 : FcLB (evalCNF [[10, 18], [13, 17]]) 3 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2385

theorem s_M8_rim_p_2387 : FcLB (evalCNF [[14], [10, 18], [13, 17]]) 4 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2386

theorem s_M8_rim_p_2388 : FcLB (evalCNF [[10, 18], [13, 17], [14, 15], [13, 14, 18]]) 7 :=
  cnf_f1_pair_cc (v1 := 10) (v2 := 15) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_1073 s_M8_rim_p_2330 s_M8_rim_p_1075 s_M8_rim_p_2387 s_M8_rim_p_1082

theorem s_M8_rim_p_2389 : FcLB (evalCNF [[13, 17], [14, 15], [3, 10, 18], [13, 14, 18]]) 8 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2388

theorem s_M8_rim_p_2390 : FcLB (evalCNF [[13, 17], [0, 14, 15], [3, 10, 18], [13, 14, 18]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2389

theorem s_M8_rim_p_2391 : FcLB (evalCNF [[11], [13, 17], [0, 14, 15], [3, 10, 18], [13, 14, 18]]) 10 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2390

theorem s_M8_rim_p_2392 : FcLB (evalCNF [[10, 18], [11, 16], [13, 17], [0, 14, 15], [10, 11, 15], [13, 14, 18]]) 11 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2369

theorem s_M8_rim_p_2393 : FcLB (evalCNF [[10, 18], [13, 17], [14, 15], [10, 11, 15], [13, 14, 18]]) 9 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_2196 s_M8_rim_p_2203

theorem s_M8_rim_p_2394 : FcLB (evalCNF [[13, 17], [14, 15], [3, 10, 18], [10, 11, 15], [13, 14, 18]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2393

theorem s_M8_rim_p_2395 : FcLB (evalCNF [[11, 16], [13, 17], [14, 15], [3, 10, 18], [10, 11, 15], [13, 14, 18]]) 11 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2394

theorem s_M8_rim_p_2396 : FcLB (evalCNF [[11, 16], [14, 15], [3, 10, 18], [10, 11, 15]]) 8 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2315

theorem s_M8_rim_p_2397 : FcLB (evalCNF [[11, 16], [0, 14, 15], [3, 10, 18], [10, 11, 15]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2396

set_option maxHeartbeats 4000000 in
theorem s_M8_rim_p_2398 : FcLB (evalCNF [[11, 16], [13, 17], [0, 14, 15], [3, 10, 18], [10, 11, 15], [13, 14, 18]]) 13 :=
  have hn : isNormCNF [[11, 16], [13, 17], [0, 14, 15], [3, 10, 18], [10, 11, 15], [13, 14, 18]] = true := rfl
  have hr0_0 : restrictCNF [[11, 16], [13, 17], [0, 14, 15], [3, 10, 18], [10, 11, 15], [13, 14, 18]] 0 false = [[11, 16], [13, 17], [14, 15], [3, 10, 18], [10, 11, 15], [13, 14, 18]] := rfl
  have hn0_0 : isNormCNF [[11, 16], [13, 17], [14, 15], [3, 10, 18], [10, 11, 15], [13, 14, 18]] = true := rfl
  have hr1_0 : restrictCNF [[11, 16], [13, 17], [0, 14, 15], [3, 10, 18], [10, 11, 15], [13, 14, 18]] 0 true = [[11, 16], [13, 17], [3, 10, 18], [10, 11, 15], [13, 14, 18]] := rfl
  have hn1_0 : isNormCNF [[11, 16], [13, 17], [3, 10, 18], [10, 11, 15], [13, 14, 18]] = true := rfl
  have hr0_3 : restrictCNF [[11, 16], [13, 17], [0, 14, 15], [3, 10, 18], [10, 11, 15], [13, 14, 18]] 3 false = [[10, 18], [11, 16], [13, 17], [0, 14, 15], [10, 11, 15], [13, 14, 18]] := rfl
  have hn0_3 : isNormCNF [[10, 18], [11, 16], [13, 17], [0, 14, 15], [10, 11, 15], [13, 14, 18]] = true := rfl
  have hr1_3 : restrictCNF [[11, 16], [13, 17], [0, 14, 15], [3, 10, 18], [10, 11, 15], [13, 14, 18]] 3 true = [[11, 16], [13, 17], [0, 14, 15], [10, 11, 15], [13, 14, 18]] := rfl
  have hn1_3 : isNormCNF [[11, 16], [13, 17], [0, 14, 15], [10, 11, 15], [13, 14, 18]] = true := rfl
  have hr0_10 : restrictCNF [[11, 16], [13, 17], [0, 14, 15], [3, 10, 18], [10, 11, 15], [13, 14, 18]] 10 false = [[3, 18], [11, 15], [11, 16], [13, 17], [0, 14, 15], [13, 14, 18]] := rfl
  have hn0_10 : isNormCNF [[3, 18], [11, 15], [11, 16], [13, 17], [0, 14, 15], [13, 14, 18]] = true := rfl
  have hr1_10 : restrictCNF [[11, 16], [13, 17], [0, 14, 15], [3, 10, 18], [10, 11, 15], [13, 14, 18]] 10 true = [[11, 16], [13, 17], [0, 14, 15], [13, 14, 18]] := rfl
  have hn1_10 : isNormCNF [[11, 16], [13, 17], [0, 14, 15], [13, 14, 18]] = true := rfl
  have hr0_11 : restrictCNF [[11, 16], [13, 17], [0, 14, 15], [3, 10, 18], [10, 11, 15], [13, 14, 18]] 11 false = [[16], [10, 15], [13, 17], [0, 14, 15], [3, 10, 18], [13, 14, 18]] := rfl
  have hn0_11 : isNormCNF [[16], [10, 15], [13, 17], [0, 14, 15], [3, 10, 18], [13, 14, 18]] = true := rfl
  have hr1_11 : restrictCNF [[11, 16], [13, 17], [0, 14, 15], [3, 10, 18], [10, 11, 15], [13, 14, 18]] 11 true = [[13, 17], [0, 14, 15], [3, 10, 18], [13, 14, 18]] := rfl
  have hn1_11 : isNormCNF [[13, 17], [0, 14, 15], [3, 10, 18], [13, 14, 18]] = true := rfl
  have hr0_13 : restrictCNF [[11, 16], [13, 17], [0, 14, 15], [3, 10, 18], [10, 11, 15], [13, 14, 18]] 13 false = [[17], [11, 16], [14, 18], [0, 14, 15], [3, 10, 18], [10, 11, 15]] := rfl
  have hn0_13 : isNormCNF [[17], [11, 16], [14, 18], [0, 14, 15], [3, 10, 18], [10, 11, 15]] = true := rfl
  have hr1_13 : restrictCNF [[11, 16], [13, 17], [0, 14, 15], [3, 10, 18], [10, 11, 15], [13, 14, 18]] 13 true = [[11, 16], [0, 14, 15], [3, 10, 18], [10, 11, 15]] := rfl
  have hn1_13 : isNormCNF [[11, 16], [0, 14, 15], [3, 10, 18], [10, 11, 15]] = true := rfl
  have hr0_14 : restrictCNF [[11, 16], [13, 17], [0, 14, 15], [3, 10, 18], [10, 11, 15], [13, 14, 18]] 14 false = [[0, 15], [11, 16], [13, 17], [13, 18], [3, 10, 18], [10, 11, 15]] := rfl
  have hn0_14 : isNormCNF [[0, 15], [11, 16], [13, 17], [13, 18], [3, 10, 18], [10, 11, 15]] = true := rfl
  have hr1_14 : restrictCNF [[11, 16], [13, 17], [0, 14, 15], [3, 10, 18], [10, 11, 15], [13, 14, 18]] 14 true = [[11, 16], [13, 17], [3, 10, 18], [10, 11, 15]] := rfl
  have hn1_14 : isNormCNF [[11, 16], [13, 17], [3, 10, 18], [10, 11, 15]] = true := rfl
  have hr0_15 : restrictCNF [[11, 16], [13, 17], [0, 14, 15], [3, 10, 18], [10, 11, 15], [13, 14, 18]] 15 false = [[0, 14], [10, 11], [11, 16], [13, 17], [3, 10, 18], [13, 14, 18]] := rfl
  have hn0_15 : isNormCNF [[0, 14], [10, 11], [11, 16], [13, 17], [3, 10, 18], [13, 14, 18]] = true := rfl
  have hr1_15 : restrictCNF [[11, 16], [13, 17], [0, 14, 15], [3, 10, 18], [10, 11, 15], [13, 14, 18]] 15 true = [[11, 16], [13, 17], [3, 10, 18], [13, 14, 18]] := rfl
  have hn1_15 : isNormCNF [[11, 16], [13, 17], [3, 10, 18], [13, 14, 18]] = true := rfl
  have hr0_16 : restrictCNF [[11, 16], [13, 17], [0, 14, 15], [3, 10, 18], [10, 11, 15], [13, 14, 18]] 16 false = [[11], [13, 17], [0, 14, 15], [3, 10, 18], [13, 14, 18]] := rfl
  have hn0_16 : isNormCNF [[11], [13, 17], [0, 14, 15], [3, 10, 18], [13, 14, 18]] = true := rfl
  have hr1_16 : restrictCNF [[11, 16], [13, 17], [0, 14, 15], [3, 10, 18], [10, 11, 15], [13, 14, 18]] 16 true = [[13, 17], [0, 14, 15], [3, 10, 18], [10, 11, 15], [13, 14, 18]] := rfl
  have hr0_17 : restrictCNF [[11, 16], [13, 17], [0, 14, 15], [3, 10, 18], [10, 11, 15], [13, 14, 18]] 17 false = [[13], [11, 16], [0, 14, 15], [3, 10, 18], [10, 11, 15]] := rfl
  have hn0_17 : isNormCNF [[13], [11, 16], [0, 14, 15], [3, 10, 18], [10, 11, 15]] = true := rfl
  have hr1_17 : restrictCNF [[11, 16], [13, 17], [0, 14, 15], [3, 10, 18], [10, 11, 15], [13, 14, 18]] 17 true = [[11, 16], [0, 14, 15], [3, 10, 18], [10, 11, 15], [13, 14, 18]] := rfl
  have hn1_17 : isNormCNF [[11, 16], [0, 14, 15], [3, 10, 18], [10, 11, 15], [13, 14, 18]] = true := rfl
  have hr0_18 : restrictCNF [[11, 16], [13, 17], [0, 14, 15], [3, 10, 18], [10, 11, 15], [13, 14, 18]] 18 false = [[3, 10], [11, 16], [13, 14], [13, 17], [0, 14, 15], [10, 11, 15]] := rfl
  have hn0_18 : isNormCNF [[3, 10], [11, 16], [13, 14], [13, 17], [0, 14, 15], [10, 11, 15]] = true := rfl
  have hr1_18 : restrictCNF [[11, 16], [13, 17], [0, 14, 15], [3, 10, 18], [10, 11, 15], [13, 14, 18]] 18 true = [[11, 16], [13, 17], [0, 14, 15], [10, 11, 15]] := rfl
  have hn1_18 : isNormCNF [[11, 16], [13, 17], [0, 14, 15], [10, 11, 15]] = true := rfl
  cnf_first_gate (vs := [0, 3, 10, 11, 13, 14, 15, 16, 17, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_M8_rim_p_2392) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_M8_rim_p_2363) (fg_km2_d2 hn hn1_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_M8_rim_p_2392) (fg_km2_d2 hn hn1_0 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_M8_rim_p_2363)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2329) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2395) (fg_km2_d2 hn hn1_0 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2329) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2368)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2395) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2395) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2368) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2368)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2395) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2395) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2368) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2368)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2306) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_M8_rim_p_2395) (fg_km2_d2 hn hn1_0 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2306) (fg_km4 hn hn1_0 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2306)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_0 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2395) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_M8_rim_p_2395) (fg_km1_d2 hn hn0_15 hr1_0 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2368) (fg_km4 hn hn1_0 hr1_0 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2343)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2391) (fg_km2_d2 hn hn0_0 hr0_0 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2365) (fg_km2_d2 hn hn1_0 hr1_0 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2391) (fg_km2_d2 hn hn1_0 hr1_0 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2365)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2384) (fg_km2_d2 hn hn0_0 hr0_0 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2370) (fg_km2_d2 hn hn1_0 hr1_0 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2384) (fg_km2_d2 hn hn1_0 hr1_0 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2370)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2319) (fg_km1_d2 hn hn1_18 hr0_0 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2395) (fg_km2_d2 hn hn1_0 hr1_0 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2319) (fg_km1_d2 hn hn1_18 hr1_0 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2368)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2392) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_M8_rim_p_2392) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2363) (fg_km4 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2329)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2392) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2392) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2363) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2363)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2392) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2392) (fg_km1_d2 hn hn0_13 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2363) (fg_km1_d2 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2363)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2392) (fg_km1_d2 hn hn1_14 hr0_3 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2392) (fg_km1_d2 hn hn0_14 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2363) (fg_km1_d2 hn hn1_14 hr1_3 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2363)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_3 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2392) (fg_km1_d2 hn hn1_15 hr0_3 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2392) (fg_km1_d2 hn hn0_15 hr1_3 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2363) (fg_km1_d2 hn hn1_15 hr1_3 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2363)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2391) (fg_km2_d2 hn hn0_3 hr0_3 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2365) (fg_km2_d2 hn hn1_3 hr1_3 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2391) (fg_km2_d2 hn hn1_3 hr1_3 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2365)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_3 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2392) (fg_km1_d2 hn hn1_17 hr0_3 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2392) (fg_km1_d2 hn hn0_17 hr1_3 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2363) (fg_km1_d2 hn hn1_17 hr1_3 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2363)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_3 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2392) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_M8_rim_p_2392) (fg_km1_d2 hn hn0_18 hr1_3 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2363) (fg_km4 hn hn1_3 hr1_3 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2319)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2329) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2329) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2356) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2329)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2329) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2329) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2376) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2329)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2329) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2329) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2306) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2329)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2329) (fg_km1_d2 hn hn1_15 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2329) (fg_km2_d2 hn hn1_10 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2343) (fg_km3 hn hn1_15 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2329)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2391) (fg_km2_d2 hn hn0_10 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2365) (fg_km2_d2 hn hn1_10 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2391) (fg_km2_d2 hn hn1_10 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2365)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2329) (fg_km1_d2 hn hn1_17 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2329) (fg_km2_d2 hn hn1_10 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2384) (fg_km2_d2 hn hn1_10 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2370)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2329) (fg_km1_d2 hn hn1_18 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2329) (fg_km2_d2 hn hn1_10 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2319) (fg_km3 hn hn1_18 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2329)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2356) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2356) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2376) (fg_km5 hn hn1_13 hr1_11 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2350 rfl (le_of_ble rfl) s_M8_rim_p_2356)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2306) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2356) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2306) (fg_km4 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2306)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2356) (fg_km1_d2 hn hn1_15 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2356) (fg_km2_d2 hn hn1_11 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2343) (fg_km4 hn hn1_11 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2343)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2391) (fg_km2_d2 hn hn0_11 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2365) (fg_km5 hn hn0_16 hr1_11 hr0_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2350 rfl (le_of_ble rfl) s_M8_rim_p_2356) (fg_km2_d1 hn hr1_16 rfl (le_of_ble rfl) s_M8_rim_p_2365)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2384) (fg_km2_d2 hn hn0_11 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2370) (fg_km2_d2 hn hn1_11 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2384) (fg_km2_d2 hn hn1_11 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2370)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2319) (fg_km1_d2 hn hn1_18 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2356) (fg_km2_d2 hn hn1_11 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2319) (fg_km4 hn hn1_11 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2319)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2306) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2376) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2306) (fg_km4 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2306)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2376) (fg_km1_d2 hn hn1_15 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2376) (fg_km2_d2 hn hn1_13 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2343) (fg_km4 hn hn1_13 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2343)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2391) (fg_km2_d2 hn hn0_13 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2365) (fg_km2_d2 hn hn1_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2391) (fg_km2_d2 hn hn1_13 hr1_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2365)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2384) (fg_km2_d2 hn hn0_13 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2370) (fg_km5 hn hn0_17 hr1_13 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2397 rfl (le_of_ble rfl) s_M8_rim_p_2376) (fg_km2_d1 hn hr1_17 rfl (le_of_ble rfl) s_M8_rim_p_2370)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2319) (fg_km1_d2 hn hn1_18 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2376) (fg_km2_d2 hn hn1_13 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2319) (fg_km4 hn hn1_13 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2319)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2306) (fg_km1_d2 hn hn1_15 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2306) (fg_km2_d2 hn hn1_14 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2343) (fg_km3 hn hn1_15 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2306)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2391) (fg_km2_d2 hn hn0_14 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2365) (fg_km2_d2 hn hn1_14 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2391) (fg_km2_d2 hn hn1_14 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2365)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2306) (fg_km1_d2 hn hn1_17 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2306) (fg_km2_d2 hn hn1_14 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2384) (fg_km2_d2 hn hn1_14 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2370)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2306) (fg_km1_d2 hn hn1_18 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2306) (fg_km2_d2 hn hn1_14 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2319) (fg_km3 hn hn1_18 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2306)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2391) (fg_km2_d2 hn hn0_15 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2365) (fg_km2_d2 hn hn1_15 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2391) (fg_km2_d2 hn hn1_15 hr1_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2365)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2384) (fg_km2_d2 hn hn0_15 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2370) (fg_km2_d2 hn hn1_15 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2384) (fg_km2_d2 hn hn1_15 hr1_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2370)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2319) (fg_km1_d2 hn hn1_18 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2343) (fg_km2_d2 hn hn1_15 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2319) (fg_km4 hn hn1_15 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2319)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2391) (fg_km1_d2 hn hn1_17 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2391) (fg_km1_d2 hn hn0_17 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2365) (fg_km1_d2 hn hn1_17 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2365)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2391) (fg_km1_d2 hn hn1_18 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2391) (fg_km1_d2 hn hn0_18 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2365) (fg_km1_d2 hn hn1_18 hr1_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2365)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_17 hr0_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2319) (fg_km1_d2 hn hn1_18 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2384) (fg_km2_d2 hn hn1_17 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2319) (fg_km1_d2 hn hn1_18 hr1_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2370)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rim_p_2399 : FcLB (evalCNF [[11, 16], [13, 17], [0, 14, 15], [3, 10, 18], [10, 11, 15], [7, 13, 14, 18]]) 14 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2398

theorem s_M8_rim_p_2400 : FcLB (evalCNF [[8, 16], [11, 16], [13, 17], [0, 14, 15], [3, 10, 18], [10, 11, 15], [7, 13, 14, 18]]) 15 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2399

theorem s_M8_rim_p_2401 : FcLB (evalCNF [[10, 18], [12, 13], [13, 18], [10, 11, 15], [11, 12, 16]]) 9 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2274

theorem s_M8_rim_p_2402 : FcLB (evalCNF [[8, 16], [10, 18], [12, 13], [13, 18], [10, 11, 15], [11, 12, 16]]) 10 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2401

theorem s_M8_rim_p_2403 : FcLB (evalCNF [[0, 15], [8, 16], [10, 18], [12, 13], [13, 18], [10, 11, 15], [11, 12, 16]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2402

theorem s_M8_rim_p_2404 : FcLB (evalCNF [[8, 16], [12, 13], [10, 11, 15], [11, 12, 16]]) 8 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2282

theorem s_M8_rim_p_2405 : FcLB (evalCNF [[0, 15], [8, 16], [12, 13], [10, 11, 15], [11, 12, 16]]) 9 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2404

theorem s_M8_rim_p_2406 : FcLB (evalCNF [[8, 16], [12, 13], [10, 11, 15], [11, 12, 16]]) 8 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2265

theorem s_M8_rim_p_2407 : FcLB (evalCNF [[8, 16], [10, 18], [12, 13], [10, 11, 15], [11, 12, 16]]) 9 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2406

theorem s_M8_rim_p_2408 : FcLB (evalCNF [[15], [8, 16], [12, 13], [11, 12, 16]]) 6 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2254

theorem s_M8_rim_p_2409 : FcLB (evalCNF [[0, 15], [8, 16], [12, 13], [11, 12, 16]]) 7 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2408

theorem s_M8_rim_p_2410 : FcLB (evalCNF [[10], [0, 15], [8, 16], [12, 13], [11, 12, 16]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2409

theorem s_M8_rim_p_2411 : FcLB (evalCNF [[18], [8, 16], [12, 13], [11, 12, 16]]) 6 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2254

theorem s_M8_rim_p_2412 : FcLB (evalCNF [[8, 16], [10, 18], [12, 13], [11, 12, 16]]) 7 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2411

theorem s_M8_rim_p_2413 : FcLB (evalCNF [[15], [8, 16], [10, 18], [12, 13], [11, 12, 16]]) 8 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2412

theorem s_M8_rim_p_2414 : FcLB (evalCNF [[8, 16], [12, 13], [11, 12, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_2415 : FcLB (evalCNF [[10], [8, 16], [12, 13], [11, 12, 16]]) 6 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2414

theorem s_M8_rim_p_2416 : FcLB (evalCNF [[10], [15], [8, 16], [12, 13], [11, 12, 16]]) 7 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2415

theorem s_M8_rim_p_2417 : FcLB (evalCNF [[0, 15], [8, 16], [10, 18], [12, 13], [10, 11, 15], [11, 12, 16]]) 11 :=
  cnf_f1_pair_cc (v1 := 18) (v2 := 0) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_2405 s_M8_rim_p_2407 s_M8_rim_p_2410 s_M8_rim_p_2413 s_M8_rim_p_2416

theorem s_M8_rim_p_2418 : FcLB (evalCNF [[0, 15], [8, 16], [10, 18], [12, 13], [7, 13, 18], [10, 11, 15], [11, 12, 16]]) 13 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_2403 s_M8_rim_p_2417

theorem s_M8_rim_p_2419 : FcLB (evalCNF [[0, 15], [8, 16], [12, 13], [3, 10, 18], [7, 13, 18], [10, 11, 15], [11, 12, 16]]) 14 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2418

theorem s_M8_rim_p_2420 : FcLB (evalCNF [[0, 15], [8, 16], [3, 10, 18], [7, 13, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17]]) 15 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2419

theorem s_M8_rim_p_2421 : FcLB (evalCNF [[12, 13], [13, 14], [14, 15], [10, 11, 15], [11, 12, 16]]) 9 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1189

theorem s_M8_rim_p_2422 : FcLB (evalCNF [[3, 10], [12, 13], [13, 14], [14, 15], [10, 11, 15], [11, 12, 16]]) 10 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2421

theorem s_M8_rim_p_2423 : FcLB (evalCNF [[3, 10], [8, 16], [12, 13], [13, 14], [14, 15], [10, 11, 15], [11, 12, 16]]) 11 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2422

theorem s_M8_rim_p_2424 : FcLB (evalCNF [[3, 10], [14, 15], [10, 11, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_2425 : FcLB (evalCNF [[3, 10], [11, 12], [10, 11, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_2426 : FcLB (evalCNF [[3, 10], [14, 15]]) 3 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1757

theorem s_M8_rim_p_2427 : FcLB (evalCNF [[11], [3, 10], [14, 15]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2426

theorem s_M8_rim_p_2428 : FcLB (evalCNF [[10], [11, 12]]) 2 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_624

theorem s_M8_rim_p_2429 : FcLB (evalCNF [[3, 10], [11, 12]]) 3 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2428

theorem s_M8_rim_p_2430 : FcLB (evalCNF [[15], [3, 10], [11, 12]]) 4 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2429

theorem s_M8_rim_p_2431 : FcLB (evalCNF [[3, 10]]) 1 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_61

theorem s_M8_rim_p_2432 : FcLB (evalCNF [[15], [3, 10]]) 2 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2431

theorem s_M8_rim_p_2433 : FcLB (evalCNF [[11], [15], [3, 10]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2432

theorem s_M8_rim_p_2434 : FcLB (evalCNF [[3, 10], [11, 12], [14, 15], [10, 11, 15]]) 7 :=
  cnf_f1_pair_cc (v1 := 12) (v2 := 14) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_2424 s_M8_rim_p_2425 s_M8_rim_p_2427 s_M8_rim_p_2430 s_M8_rim_p_2433

theorem s_M8_rim_p_2435 : FcLB (evalCNF [[3, 10], [14, 15], [10, 11, 15], [11, 12, 16]]) 8 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2434

theorem s_M8_rim_p_2436 : FcLB (evalCNF [[3, 10], [8, 16], [14, 15], [10, 11, 15], [11, 12, 16]]) 9 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2435

theorem s_M8_rim_p_2437 : FcLB (evalCNF [[3, 10], [11, 16], [10, 11, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_2438 : FcLB (evalCNF [[10], [11, 16]]) 2 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2298

theorem s_M8_rim_p_2439 : FcLB (evalCNF [[3, 10], [11, 16]]) 3 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2438

theorem s_M8_rim_p_2440 : FcLB (evalCNF [[15], [3, 10], [11, 16]]) 4 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2439

theorem s_M8_rim_p_2441 : FcLB (evalCNF [[3, 10], [11, 16], [14, 15], [10, 11, 15]]) 7 :=
  cnf_f1_pair_cc (v1 := 16) (v2 := 14) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_2424 s_M8_rim_p_2437 s_M8_rim_p_2427 s_M8_rim_p_2440 s_M8_rim_p_2433

theorem s_M8_rim_p_2442 : FcLB (evalCNF [[3, 10], [14, 15], [10, 11, 15], [11, 12, 16]]) 8 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2441

theorem s_M8_rim_p_2443 : FcLB (evalCNF [[3, 10], [12, 13], [14, 15], [10, 11, 15], [11, 12, 16]]) 9 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2442

theorem s_M8_rim_p_2444 : FcLB (evalCNF [[16], [3, 10], [14, 15], [10, 11, 15]]) 6 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2424

theorem s_M8_rim_p_2445 : FcLB (evalCNF [[3, 10], [8, 16], [14, 15], [10, 11, 15]]) 7 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2444

theorem s_M8_rim_p_2446 : FcLB (evalCNF [[12], [3, 10], [8, 16], [14, 15], [10, 11, 15]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2445

theorem s_M8_rim_p_2447 : FcLB (evalCNF [[13], [3, 10], [14, 15], [10, 11, 15]]) 6 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2424

theorem s_M8_rim_p_2448 : FcLB (evalCNF [[3, 10], [12, 13], [14, 15], [10, 11, 15]]) 7 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2447

theorem s_M8_rim_p_2449 : FcLB (evalCNF [[16], [3, 10], [12, 13], [14, 15], [10, 11, 15]]) 8 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2448

theorem s_M8_rim_p_2450 : FcLB (evalCNF [[3, 10], [14, 15], [10, 11, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_2451 : FcLB (evalCNF [[12], [3, 10], [14, 15], [10, 11, 15]]) 6 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2450

theorem s_M8_rim_p_2452 : FcLB (evalCNF [[12], [16], [3, 10], [14, 15], [10, 11, 15]]) 7 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2451

theorem s_M8_rim_p_2453 : FcLB (evalCNF [[3, 10], [8, 16], [12, 13], [14, 15], [10, 11, 15], [11, 12, 16]]) 11 :=
  cnf_f1_pair_cc (v1 := 13) (v2 := 8) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_2436 s_M8_rim_p_2443 s_M8_rim_p_2446 s_M8_rim_p_2449 s_M8_rim_p_2452

theorem s_M8_rim_p_2454 : FcLB (evalCNF [[3, 10], [8, 16], [12, 13], [14, 15], [7, 13, 14], [10, 11, 15], [11, 12, 16]]) 13 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_2423 s_M8_rim_p_2453

theorem s_M8_rim_p_2455 : FcLB (evalCNF [[3, 10], [8, 16], [14, 15], [7, 13, 14], [10, 11, 15], [11, 12, 16], [12, 13, 17]]) 14 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2454

theorem s_M8_rim_p_2456 : FcLB (evalCNF [[3, 10], [8, 16], [0, 14, 15], [7, 13, 14], [10, 11, 15], [11, 12, 16], [12, 13, 17]]) 15 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2455

theorem s_M8_rim_p_2457 : FcLB (evalCNF [[10, 18], [14, 15], [14, 18], [10, 11, 15], [11, 12, 16]]) 8 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1795

theorem s_M8_rim_p_2458 : FcLB (evalCNF [[8, 16], [10, 18], [14, 15], [14, 18], [10, 11, 15], [11, 12, 16]]) 9 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2457

theorem s_M8_rim_p_2459 : FcLB (evalCNF [[10, 18], [14, 15], [14, 18], [10, 11, 15], [11, 12, 16]]) 8 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2186

theorem s_M8_rim_p_2460 : FcLB (evalCNF [[10, 18], [12, 17], [14, 15], [14, 18], [10, 11, 15], [11, 12, 16]]) 9 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2459

theorem s_M8_rim_p_2461 : FcLB (evalCNF [[16], [10, 18], [14, 15], [14, 18], [10, 11, 15]]) 6 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1161

theorem s_M8_rim_p_2462 : FcLB (evalCNF [[8, 16], [10, 18], [14, 15], [14, 18], [10, 11, 15]]) 7 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2461

theorem s_M8_rim_p_2463 : FcLB (evalCNF [[12], [8, 16], [10, 18], [14, 15], [14, 18], [10, 11, 15]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2462

theorem s_M8_rim_p_2464 : FcLB (evalCNF [[10, 18], [12, 17], [14, 15], [14, 18], [10, 11, 15]]) 7 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1162

theorem s_M8_rim_p_2465 : FcLB (evalCNF [[16], [10, 18], [12, 17], [14, 15], [14, 18], [10, 11, 15]]) 8 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2464

theorem s_M8_rim_p_2466 : FcLB (evalCNF [[12], [16], [10, 18], [14, 15], [14, 18], [10, 11, 15]]) 7 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2461

theorem s_M8_rim_p_2467 : FcLB (evalCNF [[8, 16], [10, 18], [12, 17], [14, 15], [14, 18], [10, 11, 15], [11, 12, 16]]) 11 :=
  cnf_f1_pair_cc (v1 := 17) (v2 := 8) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_2458 s_M8_rim_p_2460 s_M8_rim_p_2463 s_M8_rim_p_2465 s_M8_rim_p_2466

theorem s_M8_rim_p_2468 : FcLB (evalCNF [[11, 15], [12, 17], [11, 12, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_2469 : FcLB (evalCNF [[8, 16], [12, 17]]) 3 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2263

theorem s_M8_rim_p_2470 : FcLB (evalCNF [[11], [8, 16], [12, 17]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2469

theorem s_M8_rim_p_2471 : FcLB (evalCNF [[12], [11, 15]]) 2 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1182

theorem s_M8_rim_p_2472 : FcLB (evalCNF [[11, 15], [12, 17]]) 3 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2471

theorem s_M8_rim_p_2473 : FcLB (evalCNF [[16], [11, 15], [12, 17]]) 4 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2472

theorem s_M8_rim_p_2474 : FcLB (evalCNF [[16], [12, 17]]) 2 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_476

theorem s_M8_rim_p_2475 : FcLB (evalCNF [[11], [16], [12, 17]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2474

theorem s_M8_rim_p_2476 : FcLB (evalCNF [[8, 16], [11, 15], [12, 17], [11, 12, 16]]) 7 :=
  cnf_f1_pair_cc (v1 := 15) (v2 := 8) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_470 s_M8_rim_p_2468 s_M8_rim_p_2470 s_M8_rim_p_2473 s_M8_rim_p_2475

theorem s_M8_rim_p_2477 : FcLB (evalCNF [[8, 16], [12, 17], [10, 11, 15], [11, 12, 16]]) 8 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2476

theorem s_M8_rim_p_2478 : FcLB (evalCNF [[8, 16], [10, 18], [12, 17], [10, 11, 15], [11, 12, 16]]) 9 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2477

theorem s_M8_rim_p_2479 : FcLB (evalCNF [[12], [10, 11]]) 2 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_609

theorem s_M8_rim_p_2480 : FcLB (evalCNF [[10, 11], [12, 17]]) 3 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2479

theorem s_M8_rim_p_2481 : FcLB (evalCNF [[16], [10, 11], [12, 17]]) 4 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2480

theorem s_M8_rim_p_2482 : FcLB (evalCNF [[8, 16], [10, 11], [12, 17], [11, 12, 16]]) 7 :=
  cnf_f1_pair_cc (v1 := 10) (v2 := 8) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_470 s_M8_rim_p_518 s_M8_rim_p_2470 s_M8_rim_p_2481 s_M8_rim_p_2475

theorem s_M8_rim_p_2483 : FcLB (evalCNF [[8, 16], [12, 17], [10, 11, 15], [11, 12, 16]]) 8 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2482

theorem s_M8_rim_p_2484 : FcLB (evalCNF [[8, 16], [12, 17], [14, 15], [10, 11, 15], [11, 12, 16]]) 9 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2483

theorem s_M8_rim_p_2485 : FcLB (evalCNF [[10], [8, 16], [12, 17], [11, 12, 16]]) 6 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_470

theorem s_M8_rim_p_2486 : FcLB (evalCNF [[8, 16], [10, 18], [12, 17], [11, 12, 16]]) 7 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2485

theorem s_M8_rim_p_2487 : FcLB (evalCNF [[15], [8, 16], [10, 18], [12, 17], [11, 12, 16]]) 8 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2486

theorem s_M8_rim_p_2488 : FcLB (evalCNF [[14], [8, 16], [12, 17], [11, 12, 16]]) 6 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_470

theorem s_M8_rim_p_2489 : FcLB (evalCNF [[8, 16], [12, 17], [14, 15], [11, 12, 16]]) 7 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2488

theorem s_M8_rim_p_2490 : FcLB (evalCNF [[10], [8, 16], [12, 17], [14, 15], [11, 12, 16]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2489

theorem s_M8_rim_p_2491 : FcLB (evalCNF [[8, 16], [12, 17], [11, 12, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_2492 : FcLB (evalCNF [[15], [8, 16], [12, 17], [11, 12, 16]]) 6 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2491

theorem s_M8_rim_p_2493 : FcLB (evalCNF [[10], [15], [8, 16], [12, 17], [11, 12, 16]]) 7 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2492

theorem s_M8_rim_p_2494 : FcLB (evalCNF [[8, 16], [10, 18], [12, 17], [14, 15], [10, 11, 15], [11, 12, 16]]) 11 :=
  cnf_f1_pair_cc (v1 := 14) (v2 := 18) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_2478 s_M8_rim_p_2484 s_M8_rim_p_2487 s_M8_rim_p_2490 s_M8_rim_p_2493

theorem s_M8_rim_p_2495 : FcLB (evalCNF [[8, 16], [10, 18], [12, 17], [14, 15], [7, 14, 18], [10, 11, 15], [11, 12, 16]]) 13 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_2467 s_M8_rim_p_2494

theorem s_M8_rim_p_2496 : FcLB (evalCNF [[8, 16], [10, 18], [12, 17], [0, 14, 15], [7, 14, 18], [10, 11, 15], [11, 12, 16]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2495

theorem s_M8_rim_p_2497 : FcLB (evalCNF [[8, 16], [12, 17], [0, 14, 15], [3, 10, 18], [7, 14, 18], [10, 11, 15], [11, 12, 16]]) 15 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2496

theorem s_M8_rim_p_2498 : FcLB (evalCNF [[3, 10], [8, 16], [12, 13], [10, 11, 15], [11, 12, 16]]) 9 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2406

theorem s_M8_rim_p_2499 : FcLB (evalCNF [[3], [8, 16], [12, 13], [11, 12, 16]]) 6 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2254

end FcKernel.Certs
